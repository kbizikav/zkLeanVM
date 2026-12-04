"""Gas profile of the verification transaction by source function, from an anvil opcode trace.

usage: profile.py <artifact.json> <calldata.bin> <project_root> [function ...]
Prints gas per (file, function); for each named function also its opcode counts and gas per source line.
"spill" is gas spent on MLOAD/MSTORE of fixed low addresses, i.e. variables solc moved from the stack to memory.
"""
import bisect, collections, glob, json, os, re, socket, subprocess, sys, time, urllib.request
from pathlib import Path

artifact, calldata_path, root, wanted = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4:]
art = json.loads(artifact.read_text())
code = bytes.fromhex(art["deployedBytecode"]["object"][2:])
info = json.loads(Path(max(glob.glob(str(artifact.parent.parent / "build-info/*.json")), key=os.path.getmtime)).read_text())
paths = {int(k): v for k, v in info["source_id_to_path"].items()}

pc_to_ins, ins, pc = {}, [], 0                      # instruction index of each pc, and (pc, opcode, immediate)
while pc < len(code):
    op = code[pc]; n = op - 0x5f if 0x60 <= op <= 0x7f else 0
    pc_to_ins[pc] = len(ins); ins.append((pc, op, int.from_bytes(code[pc + 1:pc + 1 + n], "big") if n else None)); pc += 1 + n
srcmap, cur = [], [0, 0, -1]
for entry in art["deployedBytecode"]["sourceMap"].split(";"):
    for i, field in enumerate(entry.split(":")[:3]):
        if field: cur[i] = int(field)
    srcmap.append(tuple(cur))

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
                         "--code-size-limit", "1048576", "--gas-limit", "1000000000", "--steps-tracing"])
try:
    for _ in range(100):
        try: sender = rpc("eth_accounts", [])[0]; break
        except OSError: time.sleep(0.1)
    def send(tx):
        h = rpc("eth_sendTransaction", [dict(tx, **{"from": sender, "gas": hex(900_000_000)})])
        while (r := rpc("eth_getTransactionReceipt", [h])) is None: time.sleep(0.05)
        assert int(r["status"], 16) == 1, "reverted"
        return h, r
    addr = send({"data": art["bytecode"]["object"]})[1]["contractAddress"]
    h, _ = send({"to": addr, "data": "0x" + calldata_path.read_bytes().hex()})
    logs = rpc("debug_traceTransaction", [h, {"disableStack": True, "disableStorage": True, "disableMemory": True}])["structLogs"]
finally:
    node.terminate()

LEAF = ("KoalaBearExt5.sol", "KoalaBearPackedField.sol", "KoalaBear.sol", "-")   # charged to whoever ran last
def locate(i):
    # A literal push carries the location of some equal literal elsewhere; use its consumer's location.
    while i + 1 < len(ins) and 0x5f <= ins[i][1] <= 0x7f: i += 1
    start, _, file = srcmap[i] if i < len(srcmap) else (0, 0, -1)
    fn, line = function_at(paths[file], start) if file in paths else ("<generated>", 0)
    return (paths.get(file, "-").split("/")[-1], fn), line
where = {pc: locate(i) for pc, i in pc_to_ins.items()}
is_spill = {pc for pc, i in pc_to_ins.items() if ins[i][1] in (0x51, 0x52) and i and ins[i - 1][1] in (0x60, 0x61) and 0x80 <= ins[i - 1][2] < 0x4000}
self_gas, with_leaves, field, spill_fn, by_line = (collections.Counter() for _ in range(5))
total = spill = 0; context = ("-", "<entry>"); ops = collections.Counter()
for a, b in zip(logs, logs[1:]):
    g = a["gas"] - b["gas"]; key, line = where[a["pc"]]
    if key[0] not in LEAF and key[1] != "<file scope>": context = key   # solc tags inlined helper code with the contract itself
    ops[(key[1], a["op"])] += 1
    self_gas[key] += g; with_leaves[context] += g; field[context] += g * key[0].startswith("KoalaBear"); by_line[context + (line if key == context else 0,)] += g; total += g
    if a["pc"] in is_spill: spill += 6; spill_fn[key] += 6
print(f"{len(logs):,} steps, {total:,} gas traced, {spill:,} gas on memory-spilled variable accesses")
print("     total          own code   helper glue   field arithmetic (glue and field arithmetic are charged to the function that ran last)")
for key, g in with_leaves.most_common(int(os.environ.get("TOP", 40))):
    print(f"{g:>10,} {100 * g / total:5.1f}% {self_gas[key]:>10,} {g - self_gas[key] - field[key]:>10,} {field[key]:>10,}  spill {spill_fn[key]:>7,}  {key[0]}:{key[1]}")
print("field arithmetic and helpers by themselves:")
for key, g in self_gas.most_common():
    if (key[0] in LEAF or key[1] == "<file scope>") and g > 20000: print(f"{g:>10,} {100 * g / total:5.1f}%  {key[0]}:{key[1]}")
for name in wanted:
    print(f"--- opcodes executed in {name}:", ", ".join(f"{op} {n:,}" for (fn, op), n in ops.most_common() if fn == name and n > 500))
    print(f"--- lines of {name} (line 0 = field arithmetic and helpers)")
    for key, g in sorted((k, g) for k, g in by_line.items() if k[1] == name):
        if g > 1500: print(f"{g:>10,}  {key[0]}:{key[2]}")
