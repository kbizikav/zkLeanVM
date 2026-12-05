// One worker per thread: the prover itself (no id) or pool worker `id`. All share one memory.
import { blockingGrinder } from "./gpu-grind.js";
import { grinder_works, initSync, pool_worker, prove_demo } from "../pkg/xmss_terminal.js";

onmessage = ({ data: { module, memory, threads, id, count, profiles, slot } }) => {
  if (id) {
    initSync({ module, memory, thread_stack_size: 4 << 20 });
    pool_worker(id, threads); // never returns
  }
  // The prover and the zkDSL compiler recurse deeply.
  initSync({ module, memory, thread_stack_size: 128 << 20 });
  const log = (line) => postMessage({ log: line });
  let grind = slot && blockingGrinder(slot);
  if (grind && !grinder_works(grind)) {
    log("GPU grinding failed its self-test: using the CPU");
    grind = undefined;
  }
  const [calldata] = prove_demo(count, profiles, threads, log, grind);
  postMessage({ calldata });
};
