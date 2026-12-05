import { createGrinder, serveGrinder, SLOT_WORDS } from "./gpu-grind.js";
import init from "../pkg/xmss_terminal.js";

const PROFILES = "../profiles/demo_90_n3.json";
const SEPOLIA = "0xaa36a7";
// TerminalDemo.submit(Program, Proof); the prover's calldata is for verify, same arguments.
const SUBMIT = "2d2d7e23";
const $ = (id) => document.getElementById(id);
const log = (line) => ($("log").textContent += line + "\n");

$("threads").value = navigator.hardwareConcurrency ?? 4;
$("verifier").value = new URLSearchParams(location.search).get("verifier") ?? "";
const compiled = WebAssembly.compileStreaming(fetch("../pkg/xmss_terminal_bg.wasm"));
const grinder = createGrinder().catch(() => null);
let workers = [];
let calldata;

$("prove").onclick = async () => {
  if (!crossOriginIsolated) return log("This page is not cross-origin isolated: serve it with web/serve.mjs.");
  $("prove").disabled = $("send").disabled = true;
  $("log").textContent = "";
  workers.forEach((worker) => worker.terminate());
  const begin = performance.now();
  const stamp = (line) => log(`[${((performance.now() - begin) / 1000).toFixed(1)}s] ${line}`);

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
    $("prove").disabled = false;
  };
  prover.onmessage = ({ data }) => {
    if (data.log) return stamp(data.log);
    calldata = data.calldata;
    stamp(`proof ready: ${calldata.length} bytes of calldata`);
    $("prove").disabled = $("send").disabled = false;
  };
};

$("send").onclick = async () => {
  try {
    if (!window.ethereum) throw new Error("no wallet found");
    const to = $("verifier").value.trim();
    if (!/^0x[0-9a-fA-F]{40}$/.test(to)) throw new Error("enter the verifier contract address");
    const [from] = await ethereum.request({ method: "eth_requestAccounts" });
    await ethereum.request({ method: "wallet_switchEthereumChain", params: [{ chainId: SEPOLIA }] });
    const body = Array.from(calldata.subarray(4), (byte) => byte.toString(16).padStart(2, "0")).join("");
    const hash = await ethereum.request({
      method: "eth_sendTransaction",
      params: [{ from, to, data: "0x" + SUBMIT + body }],
    });
    log(`sent: https://sepolia.etherscan.io/tx/${hash}`);
  } catch (error) {
    log(`not sent: ${error.message}`);
  }
};
