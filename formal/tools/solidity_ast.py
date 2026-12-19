"""Read solc's typed AST from the verifier's Foundry deploy builds."""

from __future__ import annotations

import hashlib
import json
import re
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

Node = dict[str, Any]

# The deploy profile emits the top-level verifier twice. Only the artifact
# with its own optimizer settings belongs to the four-contract deployment.
DEPLOY = {
    2000: ("LeanVmGroupedTerminalVerifier.verify",),
    5000: ("LeanVmExecutionClaims.claimProof",),
    900: ("LeanVmWhirRounds.verify", "LeanVmConstraints.evaluate"),
}


def nodes(value: Any) -> Iterator[Node]:
    if isinstance(value, list):
        for item in value:
            yield from nodes(item)
    elif isinstance(value, dict):
        if "nodeType" in value:
            yield value
        for item in value.values():
            yield from nodes(item)


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Function:
    name: str
    ast: Node
    path: str
    source: bytes
    declarations: dict[int, str]

    @property
    def body(self) -> list[Node]:
        return self.ast["body"]["statements"]

    def text(self, node: Node) -> str:
        start, size, _ = map(int, node["src"].split(":"))
        return self.source[start : start + size].decode()

    def error(self, node: Node, message: str) -> ValueError:
        line = self.source[: int(node["src"].split(":")[0])].count(b"\n") + 1
        return ValueError(f"{self.path}:{line} ({self.name}): {message}")

    def target(self, call: Node) -> str:
        expr = call["expression"]
        target = self.declarations.get(expr.get("referencedDeclaration"))
        if target is not None:
            return target
        return expr.get("name", expr.get("memberName", ""))

    def compact(self, n: Node) -> str:
        # Match whole typed statements, never substrings of the Solidity file.
        text = re.sub(r'//[^\n]*|/\*.*?\*/', '', self.text(n), flags=re.S)
        return ''.join(text.split())

    def calls(self, n: Node, target: str) -> list[Node]:
        return [v for v in nodes(n) if v["nodeType"] == "FunctionCall"
                and self.target(v) == target]

    def call(self, n: Node, target: str) -> Node:
        matches = self.calls(n, target)
        if len(matches) != 1:
            raise self.error(n, f"expected one call to {target}")
        return matches[0]

    def arg(self, n: Node, target: str, index: int) -> str:
        return self.compact(self.call(n, target)["arguments"][index])


def literal(n: Node) -> str:
    if n.get("kind") == "typeConversion" and n["typeDescriptions"]["typeString"] == "uint256":
        n, = n["arguments"]
    check(n.get("kind") == "number", "expected a numeric literal")
    value = n["value"].replace("_", "")
    check(re.fullmatch(r"0x[a-fA-F0-9]+|[0-9]+", value) is not None, f"bad number {value}")
    return value


def loop(f: Function, s: Node, stop: str, var: str = "i") -> list[Node]:
    check(s["nodeType"] == "ForStatement" and
          [f.compact(s[k]) for k in ("initializationExpression", "condition", "loopExpression")] ==
          ["uint256" + var, var + "<" + stop, "++" + var], f"{f.name}: expected loop over {stop}")
    return s["body"]["statements"]


def args(f: Function, s: Node, target: str) -> list[str]:
    return [f.compact(a) for a in f.call(s, target)["arguments"]]


def matches(f: Function, s: Node, text: str) -> None:
    if f.compact(s) != text:
        raise f.error(s, "expected " + text)


@dataclass
class Deployment:
    functions: dict[str, Function]
    selectors: dict[str, str]
    constants: dict[str, int]
    layouts: dict[str, list[str]]
    sources: dict[str, str]

    def add(self, job: Node, roots: tuple[str, ...], base: Path) -> None:
        sources = job["input"]["sources"]
        names: dict[int, str] = {}
        definitions: dict[int, Function] = {}
        by_name: dict[str, int] = {}
        for path, src in job["output"]["sources"].items():
            if not path.startswith("src/"):
                continue
            text = sources[path]["content"].encode()
            check(text == (base / path).read_bytes(), f"stale compiler input for {path}")
            self.sources[path] = hashlib.sha256(text).hexdigest()
            for contract in src["ast"]["nodes"]:
                if contract["nodeType"] != "ContractDefinition":
                    continue
                owner = contract["name"]
                names[contract["id"]] = owner
                counts = Counter(n["name"] for n in contract["nodes"]
                                 if n["nodeType"] == "FunctionDefinition")
                for child in contract["nodes"]:
                    key = owner + "." + child.get("name", "")
                    if child["nodeType"] == "FunctionDefinition" and counts[child["name"]] > 1:
                        types = [p["typeDescriptions"]["typeString"]
                                 for p in child["parameters"]["parameters"]]
                        key += "(" + ",".join(types) + ")"
                    names[child["id"]] = key
                    if child["nodeType"] == "FunctionDefinition" and child["implemented"]:
                        definitions[child["id"]] = Function(key, child, path, text, names)
                        by_name[key] = child["id"]
                    if child["nodeType"] == "StructDefinition":
                        self.layouts[key] = [
                            m["typeDescriptions"]["typeString"] + " " + m["name"]
                            for m in child["members"]
                        ]
                    if child.get("constant") and child.get("value", {}).get("kind") == "number":
                        self.constants[key] = int(child["value"]["value"].replace("_", ""), 0)

        todo = [by_name[root] for root in roots]
        seen: set[int] = set()
        while todo:
            ident = todo.pop()
            if ident in seen:
                continue
            seen.add(ident)
            fn = definitions[ident]
            other = self.functions.get(fn.name, fn)
            check((fn.path, fn.text(fn.ast)) == (other.path, other.text(other.ast)),
                  f"conflicting overloads or sources for {fn.name}")
            check(not fn.ast["modifiers"], f"unexpected modifier on {fn.name}")
            self.functions[fn.name] = fn
            for n in nodes(fn.ast["body"]):
                ref = n.get("referencedDeclaration")
                if ref in definitions:
                    todo.append(ref)

        for root in roots:
            fn = self.functions[root]
            contract, method = root.split(".")
            out = job["output"]["contracts"][fn.path][contract]
            methods = out["evm"]["methodIdentifiers"]
            signature, = [sig for sig in methods if sig.startswith(method + "(")]
            self.selectors[root] = methods[signature]
            check(fn.ast.get("functionSelector") == self.selectors[root],
                  f"selector mismatch for {root}")

    @classmethod
    def load(cls, base: Path) -> Deployment:
        result = cls({}, {}, {}, {}, {})
        found: set[int] = set()
        for file in sorted((base / "out-deploy/build-info").glob("*.json")):
            job = json.loads(file.read_bytes())
            if "input" not in job or "output" not in job:
                continue
            settings = job["input"]["settings"]
            runs = settings["optimizer"]["runs"]
            if runs not in DEPLOY or not all(
                "ast" in x for x in job["output"]["sources"].values()
            ):
                continue
            check(job["solcVersion"] == "0.8.28" and settings["viaIR"] and
                  settings["optimizer"]["enabled"], f"unexpected deploy build {file}")
            check(runs not in found, f"ambiguous builds for {runs} runs, rebuild with --force")
            result.add(job, DEPLOY[runs], base)
            found.add(runs)
        check(found == set(DEPLOY), "missing deploy ASTs, run ./check-all.sh solidity")
        return result
