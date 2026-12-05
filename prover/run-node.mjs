// usage: node run-node.mjs <signatures> <profiles.json> <threads> [output directory]
// Runs the wasm prover the way a browser page does: the prover and every pool thread in a
// worker of their own, all on one shared memory. Build first with ./build-wasm.sh.
import fs from "node:fs";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { initSync, pool_worker, prove_demo } from "./pkg/xmss_terminal.js";

if (isMainThread) {
  const [count, profiles, threads, out] = process.argv.slice(2);
  const module = new WebAssembly.Module(fs.readFileSync(new URL("./pkg/xmss_terminal_bg.wasm", import.meta.url)));
  const shared = { module, memory: initSync({ module }).memory, threads: Number(threads) };
  const start = (data) => new Worker(new URL(import.meta.url), { workerData: { ...shared, ...data } });
  for (let id = 1; id < shared.threads; id++) start({ id });
  const prover = start({ count: Number(count), profiles: fs.readFileSync(profiles, "utf8") });
  prover.on("error", (error) => {
    console.error(error);
    process.exit(1);
  });
  prover.on("message", (message) => {
    if (typeof message === "string") return console.log(message);
    const [calldata, contract] = message;
    console.log(`calldata ${calldata.length} B`);
    if (out) {
      fs.writeFileSync(`${out}/calldata.bin`, calldata);
      fs.writeFileSync(`${out}/XmssTerminal.sol`, contract);
    }
    process.exit(0); // the pool workers never return
  });
} else {
  const { module, memory, threads, id, count, profiles } = workerData;
  if (id) {
    initSync({ module, memory, thread_stack_size: 4 << 20 });
    pool_worker(id, threads);
  } else {
    // The prover and the zkDSL compiler recurse deeply.
    initSync({ module, memory, thread_stack_size: 128 << 20 });
    const begin = Date.now();
    const log = (line) => parentPort.postMessage(`[${((Date.now() - begin) / 1000).toFixed(1)}s] ${line}`);
    parentPort.postMessage(prove_demo(count, profiles, threads, log));
  }
}
