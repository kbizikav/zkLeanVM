import { createGrinder, serveGrinder, SLOT_WORDS } from "./gpu-grind.js";
import { address, connect, send } from "./send.js";
import init from "../pkg/xmss_terminal.js";

const PROFILES = "../profiles/demo_90_n3.json";
const SEPOLIA = 11155111n;
// TerminalDemo.submit(Program, Proof); the prover's calldata is for verify, same arguments.
const SUBMIT = [0x2d, 0x2d, 0x7e, 0x23];
const GAS = 12_000_000n; // submit needs 7.9M (server, 100 bit) to 9.3M (this tab, 90 bit)
const TIP = 50_000_000n; // priority fee per gas, in wei (0.05 gwei): raise it if transactions wait
const $ = (id) => document.getElementById(id);
const log = (line) => ($("log").textContent += line + "\n");

$("threads").value = navigator.hardwareConcurrency ?? 4;
$("verifier").value = new URLSearchParams(location.search).get("verifier") ?? "";

// The sender: a key made here once and kept in this browser, or one pasted in.
for (const id of ["rpc", "key"]) $(id).value = localStorage.getItem(id) ?? "";
if (!$("key").value) {
  const random = crypto.getRandomValues(new Uint8Array(32));
  $("key").value = "0x" + Array.from(random, (byte) => byte.toString(16).padStart(2, "0")).join("");
}
const endpoint = () => {
  const url = $("rpc").value.trim();
  if (!/^https?:\/\//.test(url)) throw new Error("enter the RPC endpoint");
  return connect(url);
};
const showSender = async () => {
  for (const id of ["rpc", "key"]) localStorage.setItem(id, $(id).value.trim());
  $("balance").textContent = "";
  try {
    const from = address(BigInt($("key").value.trim()));
    $("sender").textContent = from;
    const balance = BigInt(await endpoint()("eth_getBalance", [from, "latest"]));
    $("balance").textContent = `holds ${Number(balance) / 1e18} ETH`;
  } catch (error) {
    $("balance").textContent = `(${error.message})`;
  }
};
$("rpc").onchange = $("key").onchange = showSender;
showSender();

const compiled = WebAssembly.compileStreaming(fetch("../pkg/xmss_terminal_bg.wasm"));
const grinder = createGrinder().catch(() => null);
let workers = [];
let calldata;
/** Clears the log and returns a logger that stamps the time since now. */
const started = () => {
  $("prove").disabled = $("remote").disabled = $("send").disabled = true;
  $("log").textContent = "";
  const begin = performance.now();
  return (line) => log(`[${((performance.now() - begin) / 1000).toFixed(1)}s] ${line}`);
};
const ready = (stamp, bytes) => {
  calldata = bytes;
  stamp(`proof ready: ${calldata.length} bytes of calldata`);
  $("prove").disabled = $("remote").disabled = $("send").disabled = false;
};

// The server's native prover: 100 bits at a terminal rate of 1/64, which needs 11 GiB.
$("remote").onclick = async () => {
  const stamp = started();
  try {
    const response = await fetch(`/prove?count=${Number($("count").value)}`, { method: "POST" });
    if (!response.ok) throw new Error(await response.text());
    const reader = response.body.pipeThrough(new TextDecoderStream()).getReader();
    let proof;
    for (let pending = ""; ; ) {
      const { value, done } = await reader.read();
      const lines = (pending + (value ?? "")).split("\n");
      pending = lines.pop();
      for (const line of lines) {
        if (line.startsWith("calldata 0x")) proof = Uint8Array.from(line.slice(11).match(/../g), (pair) => parseInt(pair, 16));
        else stamp(line);
      }
      if (done) break;
    }
    if (!proof) throw new Error("the server sent no proof");
    ready(stamp, proof);
  } catch (error) {
    stamp(`failed: ${error.message}`);
    $("prove").disabled = $("remote").disabled = false;
  }
};

$("prove").onclick = async () => {
  if (!crossOriginIsolated) return log("This page is not cross-origin isolated: serve it with web/serve.mjs.");
  const stamp = started();
  workers.forEach((worker) => worker.terminate());

  const [module, profiles, grind] = await Promise.all([compiled, fetch(PROFILES).then((r) => r.text()), grinder]);
  // A fresh memory per run; every worker instantiates the module on it.
  const { memory } = await init({ module_or_path: module });
  const threads = Number($("threads").value);
  stamp(`${threads} threads, Keccak grinding on the ${grind ? "GPU" : "CPU (no WebGPU)"}`);
  let slot;
  if (grind) {
    slot = new Int32Array(new SharedArrayBuffer(4 * SLOT_WORDS));
    serveGrinder(slot, grind);
  }
  const start = (data) => {
    const worker = new Worker("worker.js", { type: "module" });
    worker.postMessage({ module, memory, threads, ...data });
    return worker;
  };
  workers = Array.from({ length: threads - 1 }, (_, i) => start({ id: i + 1 }));
  const prover = start({ count: Number($("count").value), profiles, slot });
  workers.push(prover);
  prover.onerror = (event) => {
    stamp(`failed: ${event.message}`);
    $("prove").disabled = $("remote").disabled = false;
  };
  prover.onmessage = ({ data }) => {
    if (data.log) return stamp(data.log);
    ready(stamp, data.calldata);
  };
};

$("send").onclick = async () => {
  try {
    const to = $("verifier").value.trim();
    if (!/^0x[0-9a-fA-F]{40}$/.test(to)) throw new Error("enter the verifier contract address");
    const rpc = endpoint();
    const data = Uint8Array.from(calldata);
    data.set(SUBMIT);
    const key = BigInt($("key").value.trim());
    const hash = await send(rpc, key, to, data, { chainId: SEPOLIA, gas: GAS, tip: TIP });
    log(`sent: https://sepolia.etherscan.io/tx/${hash}`);
    let receipt;
    while (!(receipt = await rpc("eth_getTransactionReceipt", [hash]))) {
      await new Promise((resolve) => setTimeout(resolve, 4000));
    }
    const outcome = receipt.status === "0x1" ? "verified on chain" : "reverted";
    log(`${outcome}: block ${Number(receipt.blockNumber)}, ${Number(receipt.gasUsed)} gas`);
    showSender();
  } catch (error) {
    log(`not sent: ${error.message}`);
  }
};
