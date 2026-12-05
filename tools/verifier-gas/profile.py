"""Gas profile of the verification transaction by source function, from an anvil opcode trace.

usage: profile.py <artifact.json> <calldata.bin> <project_root> [function ...]
Prints gas per (file, function); for each named function also its opcode counts and gas per source line.
The verifier runs in four contracts (see txgas.py); a function inlined into several is reported once.
"spill" is gas spent on MLOAD/MSTORE of fixed low addresses, i.e. variables solc moved from the stack to memory.
"""
import bisect, collections, glob, json, os, re, socket, subprocess, sys, time, urllib.request
from pathlib import Path

artifact, calldata_path, root, wanted = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4:]
PARTS = ("LeanVmConstraints", "LeanVmExecutionClaims", "LeanVmWhirRounds")
arts = {n: json.loads((artifact.parent.parent / f"{n}.sol/{n}.json").read_text()) for n in (artifact.stem,) + PARTS}
# Source ids differ between builds, and one out directory can hold artifacts of several: take each
# artifact's own build from forge's cache.
out = artifact.parent.parent
cache = next(c for c in (json.loads(f.read_text()) for f in root.glob("*/solidity-files-cache.json")) if c["paths"]["artifacts"] == out.name)
build = {a["path"]: a["build_id"] for f in cache["files"].values() for versions in f["artifacts"].values() for profiles in versions.values() for a in profiles.values()}
def source_paths(name):
    info = json.loads((out / f"build-info/{build[f'{name}.sol/{name}.json']}.json").read_text())
    return {int(k): v for k, v in info["source_id_to_path"].items()}

spans = {}                                          # file -> sorted [(start, end, name)]
def function_at(file, offset):
    if file not in spans:
        text = (root / file).read_text(); out = []
        for m in re.finditer(r"\bfunction (\w+)\(", text):
            i = text.find("{", m.end()); depth, j = 1, i + 1
            while depth and j < len(text): depth += (text[j] == "{") - (text[j] == "}"); j += 1
            out.append((m.start(), j, m.group(1)))
        spans[file] = (text, out)
    text, out = spans[file]
    inner = [s for s in out if s[0] <= offset < s[1]]
    return (max(inner)[2] if inner else "<file scope>"), text.count("\n", 0, offset) + 1

with socket.socket() as s:
    s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
url = f"http://127.0.0.1:{port}"
def rpc(method, params):
    req = urllib.request.Request(url, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(), {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=1800) as r: out = json.load(r)
    if "error" in out: raise RuntimeError(out["error"])
    return out["result"]
node = subprocess.Popen(["anvil", "--silent", "--host", "127.0.0.1", "--port", str(port), "--hardfork", "cancun",
                         "--gas-limit", "1000000000", "--steps-tracing"])
try:
    for _ in range(100):
        try: sender = rpc("eth_accounts", [])[0]; break
        except OSError: time.sleep(0.1)
    def send(tx):
        h = rpc("eth_sendTransaction", [dict(tx, **{"from": sender, "gas": hex(900_000_000)})])
        while (r := rpc("eth_getTransactionReceipt", [h])) is None: time.sleep(0.05)
        assert int(r["status"], 16) == 1, "reverted"
        return h, r
    def deploy(name, *args):  # constructor arguments are addresses
        return send({"data": arts[name]["bytecode"]["object"] + "".join(x[2:].rjust(64, "0") for x in args)})[1]["contractAddress"]
    address = {n: deploy(n) for n in ("LeanVmConstraints", "LeanVmWhirRounds")}
    address["LeanVmExecutionClaims"] = deploy("LeanVmExecutionClaims", address["LeanVmConstraints"])
    address[artifact.stem] = deploy(artifact.stem, address["LeanVmExecutionClaims"], address["LeanVmWhirRounds"])
    h, _ = send({"to": address[artifact.stem], "data": "0x" + calldata_path.read_bytes().hex()})
    logs = rpc("debug_traceTransaction", [h, {"disableStack": True, "disableStorage": True, "disableMemory": True}])["structLogs"]
    calls = rpc("debug_traceTransaction", [h, {"tracer": "callTracer"}])
finally:
    node.terminate()

LEAF = ("KoalaBearExt5.sol", "KoalaBearPackedField.sol", "KoalaBear.sol", "-")   # charged to whoever ran last
def load(name, art):
    """Source location and spill flag of every pc of one contract."""
    paths = source_paths(name)
    code = bytes.fromhex(art["deployedBytecode"]["object"][2:])
    pc_to_ins, ins, pc = {}, [], 0                  # instruction index of each pc, and (pc, opcode, immediate)
    while pc < len(code):
        op = code[pc]; n = op - 0x5f if 0x60 <= op <= 0x7f else 0
        pc_to_ins[pc] = len(ins); ins.append((pc, op, int.from_bytes(code[pc + 1:pc + 1 + n], "big") if n else None)); pc += 1 + n
    srcmap, cur = [], [0, 0, -1]
    for entry in art["deployedBytecode"]["sourceMap"].split(";"):
        for i, field in enumerate(entry.split(":")[:3]):
            if field: cur[i] = int(field)
        srcmap.append(tuple(cur))
    def locate(i):
        # A literal push carries the location of some equal literal elsewhere; use its consumer's location.
        while i + 1 < len(ins) and 0x5f <= ins[i][1] <= 0x7f: i += 1
        start, _, file = srcmap[i] if i < len(srcmap) else (0, 0, -1)
        fn, line = function_at(paths[file], start) if file in paths else ("<generated>", 0)
        return (paths.get(file, "-").split("/")[-1], fn), line
    where = {pc: locate(i) for pc, i in pc_to_ins.items()}
    is_spill = {pc for pc, i in pc_to_ins.items() if ins[i][1] in (0x51, 0x52) and i and ins[i - 1][1] in (0x60, 0x61) and 0x80 <= ins[i - 1][2] < 0x4000}
    return where, is_spill
maps = {address[n].lower(): (n,) + load(n, a) for n, a in arts.items()}
def call_order(call):                                 # addresses in the order their frames start in the step trace
    yield call["to"].lower()
    for inner in call.get("calls", []): yield from call_order(inner)
callees = call_order(calls)

self_gas, with_leaves, field, spill_fn, by_line, by_contract, crossing = (collections.Counter() for _ in range(7))
total = spill = 0; ops = collections.Counter()
class Frame:
    def __init__(self):
        self.name, self.where, self.is_spill = maps[next(callees)]; self.context = ("-", "<entry>")
def charge(frame, a, g):
    global total, spill
    key, line = frame.where[a["pc"]]
    if key[0] not in LEAF and key[1] != "<file scope>": frame.context = key   # solc tags inlined helper code with the contract itself
    context = frame.context
    ops[(key[1], a["op"])] += 1
    self_gas[key] += g; with_leaves[context] += g; field[context] += g * key[0].startswith("KoalaBear"); by_line[context + (line if key == context else 0,)] += g
    total += g; by_contract[frame.name] += g
    if a["pc"] in frame.is_spill: spill += 6; spill_fn[key] += 6
frames, pending = [Frame()], []                     # pending: the call step and the gas its callee started with
for a, b in zip(logs, logs[1:] + [None]):
    if b and b["depth"] > a["depth"]:               # a call: what it costs beyond the callee's own steps is known on return
        pending.append((a, b["gas"])); frames.append(Frame())
    elif b and b["depth"] < a["depth"]:
        charge(frames.pop(), a, a["gasCost"])
        call, started = pending.pop()
        overhead = call["gas"] - b["gas"] - (started - a["gas"] + a["gasCost"])
        charge(frames[-1], call, overhead); crossing[frames[-1].name] += overhead
    else:
        charge(frames[-1], a, a["gas"] - b["gas"] if b else a["gasCost"])
print(f"{len(logs):,} steps, {total:,} gas traced, {spill:,} gas on memory-spilled variable accesses")
print("     total          own code   helper glue   field arithmetic (glue and field arithmetic are charged to the function that ran last)")
for key, g in with_leaves.most_common(int(os.environ.get("TOP", 40))):
    print(f"{g:>10,} {100 * g / total:5.1f}% {self_gas[key]:>10,} {g - self_gas[key] - field[key]:>10,} {field[key]:>10,}  spill {spill_fn[key]:>7,}  {key[0]}:{key[1]}")
print("by contract (of which the calls it makes, beyond what the callee spends): " + ", ".join(f"{n} {g:,} ({crossing[n]:,})" for n, g in by_contract.most_common()))
print("field arithmetic and helpers by themselves:")
for key, g in self_gas.most_common():
    if (key[0] in LEAF or key[1] == "<file scope>") and g > 20000: print(f"{g:>10,} {100 * g / total:5.1f}%  {key[0]}:{key[1]}")
for name in wanted:
    print(f"--- opcodes executed in {name}:", ", ".join(f"{op} {n:,}" for (fn, op), n in ops.most_common() if fn == name and n > 500))
    print(f"--- lines of {name} (line 0 = field arithmetic and helpers)")
    for key, g in sorted((k, g) for k, g in by_line.items() if k[1] == name):
        if g > 1500: print(f"{g:>10,}  {key[0]}:{key[2]}")
