"""Deploy a verifier artifact on a throwaway local anvil and report the verification tx gas."""
import json, socket, subprocess, sys, time, urllib.request
from pathlib import Path

artifact, calldata_path = Path(sys.argv[1]), Path(sys.argv[2])
hardfork = sys.argv[3] if len(sys.argv) > 3 else "cancun"
art = json.loads(artifact.read_text())
initcode, runtime = art["bytecode"]["object"], art["deployedBytecode"]["object"]
data = calldata_path.read_bytes()
with socket.socket() as s:
    s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
url = f"http://127.0.0.1:{port}"

def rpc(method, params):
    req = urllib.request.Request(url, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(), {"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=120) as r:
        out = json.load(r)
    if "error" in out: raise RuntimeError(out["error"])
    return out["result"]

node = subprocess.Popen(["anvil", "--silent", "--host", "127.0.0.1", "--port", str(port), "--hardfork", hardfork,
                         "--code-size-limit", "1048576", "--gas-limit", "1000000000"])
try:
    for _ in range(100):
        try: sender = rpc("eth_accounts", [])[0]; break
        except OSError: time.sleep(0.1)
    def send(tx):
        h = rpc("eth_sendTransaction", [dict(tx, **{"from": sender, "gas": hex(900_000_000)})])
        while (r := rpc("eth_getTransactionReceipt", [h])) is None: time.sleep(0.05)
        assert int(r["status"], 16) == 1, "reverted"
        return r
    addr = send({"data": initcode})["contractAddress"]
    used = int(send({"to": addr, "data": "0x" + data.hex()})["gasUsed"], 16)
    bad = bytearray(data); bad[len(bad) // 2] ^= 1          # the same build must reject a corrupted proof
    try: rpc("eth_call", [{"from": sender, "to": addr, "data": "0x" + bad.hex(), "gas": hex(900_000_000)}, "latest"]); rejected = False
    except RuntimeError: rejected = True
    assert rejected, "corrupted proof was accepted"
finally:
    node.terminate()
cd = sum(4 if b == 0 else 16 for b in data)
tokens = sum(1 if b == 0 else 4 for b in data)
print(json.dumps({"hardfork": hardfork, "tx_gas": used, "calldata_bytes": len(data), "calldata_gas": cd,
                  "execution_gas": used - 21000 - cd, "eip7623_floor": 21000 + 10 * tokens,
                  "runtime_bytes": (len(runtime) - 2) // 2, "fits_64KiB": (len(runtime) - 2) // 2 <= 65536, "rejects_corrupted": rejected}))
