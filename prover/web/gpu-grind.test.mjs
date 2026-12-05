// usage: node web/gpu-grind.test.mjs   (after ./build-wasm.sh)
// Checks the grinding protocol without a GPU: a CPU transcription of the shader solves the
// prover's self-test jobs through the blocking bridge the page uses. When the `webgpu` package
// is installed and a GPU is in reach, the shader itself is checked the same way.
import fs from "node:fs";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { grinder_works, initSync } from "../pkg/xmss_terminal.js";
import {
  blockingGrinder,
  createGrinder,
  LANE,
  ROTATION,
  ROUND_CONSTANTS,
  serveGrinder,
  SLOT_WORDS,
} from "./gpu-grind.js";

const xor = (...lanes) => [0, 1].map((half) => lanes.reduce((acc, lane) => (acc ^ lane[half]) >>> 0, 0));

function rotl([low, high], n) {
  if (n >= 32) [low, high, n] = [high, low, n - 32];
  return [((low << n) | (high >>> (32 - n))) >>> 0, ((high << n) | (low >>> (32 - n))) >>> 0];
}

function keccakF(s) {
  for (let round = 0; round < 24; round++) {
    const c = [0, 1, 2, 3, 4].map((x) => xor(s[x], s[x + 5], s[x + 10], s[x + 15], s[x + 20]));
    for (let x = 0; x < 5; x++) {
      const d = xor(c[(x + 4) % 5], rotl(c[(x + 1) % 5], 1));
      for (let y = 0; y < 25; y += 5) s[x + y] = xor(s[x + y], d);
    }
    let last = s[1];
    for (let i = 0; i < 24; i++) {
      const next = s[LANE[i]];
      s[LANE[i]] = rotl(last, ROTATION[i]);
      last = next;
    }
    for (let y = 0; y < 25; y += 5) {
      const row = s.slice(y, y + 5);
      for (let x = 0; x < 5; x++) {
        s[y + x] = [0, 1].map((half) => (row[x][half] ^ (~row[(x + 1) % 5][half] & row[(x + 2) % 5][half])) >>> 0);
      }
    }
    s[0] = xor(s[0], ROUND_CONSTANTS[round]);
  }
}

// The shader's main(), statement for statement.
function accepts(job, witness) {
  const at = job[119] >>> 2;
  const shift = 8 * (job[119] % 4);
  const low = (witness << shift) >>> 0;
  const high = shift === 0 ? 0 : witness >>> (32 - shift);
  const s = Array.from({ length: 25 }, (_, i) => [job[2 * i], job[2 * i + 1]]);
  for (let block = 0; block < job[118]; block++) {
    for (let i = 0; i < 34; i++) {
      const word = 34 * block + i;
      let value = job[50 + word];
      if (word === at) value ^= low;
      if (word === at + 1) value ^= high;
      s[i >>> 1][i % 2] = (s[i >>> 1][i % 2] ^ value) >>> 0;
    }
    keccakF(s);
  }
  const w = s[3][1];
  const swapped = ((w << 24) | ((w & 0xff00) << 8) | ((w >>> 8) & 0xff00) | (w >>> 24)) >>> 0;
  return (swapped & ((1 << job[120]) - 1)) === 0;
}

async function reference(job) {
  for (let witness = 0; witness < 1 << 24; witness++) if (accepts(job, witness)) return witness;
}

if (isMainThread) {
  const module = new WebAssembly.Module(fs.readFileSync(new URL("../pkg/xmss_terminal_bg.wasm", import.meta.url)));
  const check = async (name, grind, expected = true) => {
    const slot = new Int32Array(new SharedArrayBuffer(4 * SLOT_WORDS));
    serveGrinder(slot, grind);
    const worker = new Worker(new URL(import.meta.url), { workerData: { module, slot } });
    const passed = await new Promise((resolve, reject) => worker.once("message", resolve).once("error", reject));
    console.log(`${passed === expected ? "ok    " : "FAILED"} ${name}`);
    if (passed !== expected) process.exitCode = 1;
  };
  await check("CPU transcription of the shader, through the blocking bridge", reference);
  await check("a wrong solver is rejected", async () => 12345, false);
  await check("a solver that gives up is rejected", async () => undefined, false);
  let gpu = null;
  try {
    const { create, globals } = await import("webgpu");
    Object.assign(globalThis, globals);
    gpu = await createGrinder(create([]));
  } catch {}
  if (gpu) await check("WebGPU shader", gpu);
  else console.log("skipped WebGPU shader: needs `npm install webgpu` and a GPU in reach");
  process.exit();
} else {
  initSync({ module: workerData.module });
  parentPort.postMessage(grinder_works(blockingGrinder(workerData.slot)));
}
