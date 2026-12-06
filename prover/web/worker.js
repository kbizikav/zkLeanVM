// One worker per thread: the prover itself (no id) or pool worker `id`. All share one memory.
import { blockingGrinder } from "./gpu-grind.js";
import { grinder_works, initSync, pool_worker, prove_application, prove_demo, prove_zerc20_demo } from "../pkg/xmss_terminal.js";

onmessage = ({ data: { module, memory, threads, id, count, profiles, slot, application, zerc20 } }) => {
  if (id) {
    initSync({ module, memory, thread_stack_size: 4 << 20 });
    pool_worker(id, threads); // never returns
  }
  // The prover and the zkDSL compiler recurse deeply.
  initSync({ module, memory, thread_stack_size: 128 << 20 });
  const log = (line) => postMessage({ log: line });
  // zerc20.html: what a zERC20 wallet proves and checks; only the log comes back.
  if (zerc20) return postMessage({ done: prove_zerc20_demo(new Uint32Array(zerc20), profiles, threads, log) ?? true });
  // The application layer alone: it hashes with Poseidon, so there is no Keccak to grind.
  if (application) return postMessage({ application: prove_application(count, profiles, threads, log) });
  let grind = slot && blockingGrinder(slot);
  if (grind && !grinder_works(grind)) {
    log("GPU grinding failed its self-test: using the CPU");
    grind = undefined;
  }
  postMessage({ calldata: prove_demo(count, profiles, threads, log, grind) });
};
