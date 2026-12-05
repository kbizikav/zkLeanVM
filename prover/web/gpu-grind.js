// Keccak proof-of-work search on the GPU.
//
// A job is the word array the prover hands out (see KeccakGrindJob in leanvm's fiat-shamir):
// sponge state (50 words, lanes as low/high halves), the one or two padded blocks left (68
// words, witness bytes zero), block count, byte offset of the witness, bits. A witness w passes
// when, after absorbing the blocks with w written little-endian at the offset, the low `bits`
// bits of the byte-swapped high half of lane 3 are zero.

const BATCH = 1 << 22; // candidates per dispatch: long dispatches risk the GPU watchdog
const FIELD_ORDER = 0x7f000001; // witnesses are KoalaBear elements

// Keccak-f[1600] tables, shared with the CPU transcription in gpu-grind.test.mjs. Round
// constants are [low, high] halves; ROTATION and LANE describe the rho and pi steps.
export const ROUND_CONSTANTS = [
  [0x00000001, 0x00000000], [0x00008082, 0x00000000], [0x0000808a, 0x80000000],
  [0x80008000, 0x80000000], [0x0000808b, 0x00000000], [0x80000001, 0x00000000],
  [0x80008081, 0x80000000], [0x00008009, 0x80000000], [0x0000008a, 0x00000000],
  [0x00000088, 0x00000000], [0x80008009, 0x00000000], [0x8000000a, 0x00000000],
  [0x8000808b, 0x00000000], [0x0000008b, 0x80000000], [0x00008089, 0x80000000],
  [0x00008003, 0x80000000], [0x00008002, 0x80000000], [0x00000080, 0x80000000],
  [0x0000800a, 0x00000000], [0x8000000a, 0x80000000], [0x80008081, 0x80000000],
  [0x00008080, 0x80000000], [0x80000001, 0x00000000], [0x80008008, 0x80000000],
];
export const ROTATION = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44];
export const LANE = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1];
const unsigned = (values) => values.map((value) => `${value}u`).join(", ");

export const SHADER = /* wgsl */ `
@group(0) @binding(0) var<storage, read> job: array<u32, 122>; // job words, then the first candidate
@group(0) @binding(1) var<storage, read_write> found: atomic<u32>;

const RC = array<vec2<u32>, 24>(${ROUND_CONSTANTS.map((halves) => `vec2(${unsigned(halves)})`).join(", ")});
const ROTATION = array<u32, 24>(${unsigned(ROTATION)});
const LANE = array<u32, 24>(${unsigned(LANE)});

// Rotates the 64-bit lane (low, high) left by n, for n in 1..=63 other than 32.
fn rotl(x: vec2<u32>, n: u32) -> vec2<u32> {
  if (n < 32u) {
    return vec2((x.x << n) | (x.y >> (32u - n)), (x.y << n) | (x.x >> (32u - n)));
  }
  let m = n - 32u;
  return vec2((x.y << m) | (x.x >> (32u - m)), (x.x << m) | (x.y >> (32u - m)));
}

fn keccak_f(s: ptr<function, array<vec2<u32>, 25>>) {
  for (var round = 0u; round < 24u; round++) {
    var c: array<vec2<u32>, 5>;
    for (var x = 0u; x < 5u; x++) {
      c[x] = (*s)[x] ^ (*s)[x + 5u] ^ (*s)[x + 10u] ^ (*s)[x + 15u] ^ (*s)[x + 20u];
    }
    for (var x = 0u; x < 5u; x++) {
      let d = c[(x + 4u) % 5u] ^ rotl(c[(x + 1u) % 5u], 1u);
      for (var y = 0u; y < 25u; y += 5u) {
        (*s)[x + y] ^= d;
      }
    }
    var last = (*s)[1];
    for (var i = 0u; i < 24u; i++) {
      let next = (*s)[LANE[i]];
      (*s)[LANE[i]] = rotl(last, ROTATION[i]);
      last = next;
    }
    for (var y = 0u; y < 25u; y += 5u) {
      var row: array<vec2<u32>, 5>;
      for (var x = 0u; x < 5u; x++) {
        row[x] = (*s)[y + x];
      }
      for (var x = 0u; x < 5u; x++) {
        (*s)[y + x] = row[x] ^ (~row[(x + 1u) % 5u] & row[(x + 2u) % 5u]);
      }
    }
    (*s)[0] ^= RC[round];
  }
}

@compute @workgroup_size(256)
fn main(@builtin(global_invocation_id) id: vec3<u32>) {
  let witness = job[121] + id.x;
  // The witness lands in block word 'at', and in the next one unless it is word-aligned.
  let at = job[119] / 4u;
  let shift = 8u * (job[119] % 4u);
  let low = witness << shift;
  let high = select(witness >> (32u - shift), 0u, shift == 0u);

  var s: array<vec2<u32>, 25>;
  for (var i = 0u; i < 25u; i++) {
    s[i] = vec2(job[2u * i], job[2u * i + 1u]);
  }
  for (var block = 0u; block < job[118]; block++) {
    for (var i = 0u; i < 34u; i++) {
      let word = 34u * block + i;
      var value = job[50u + word];
      if (word == at) { value ^= low; }
      if (word == at + 1u) { value ^= high; }
      if (i % 2u == 0u) { s[i / 2u].x ^= value; } else { s[i / 2u].y ^= value; }
    }
    keccak_f(&s);
  }
  let w = s[3].y;
  let swapped = (w << 24u) | ((w & 0xff00u) << 8u) | ((w >> 8u) & 0xff00u) | (w >> 24u);
  if ((swapped & ((1u << job[120]) - 1u)) == 0u) {
    atomicMin(&found, witness);
  }
}`;

/// Returns `async (jobWords) => witness | undefined`, or null without a usable GPU.
export async function createGrinder(gpu = globalThis.navigator?.gpu) {
  const adapter = await gpu?.requestAdapter({ powerPreference: "high-performance" });
  if (!adapter) return null;
  const device = await adapter.requestDevice();
  const pipeline = await device.createComputePipelineAsync({
    layout: "auto",
    compute: { module: device.createShaderModule({ code: SHADER }), entryPoint: "main" },
  });
  const job = device.createBuffer({ size: 4 * 122, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
  const found = device.createBuffer({
    size: 4,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST,
  });
  const result = device.createBuffer({ size: 4, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
  const bindGroup = device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: job } },
      { binding: 1, resource: { buffer: found } },
    ],
  });
  return async (words) => {
    const data = new Uint32Array(122);
    data.set(words);
    for (let base = 0; base < FIELD_ORDER; base += BATCH) {
      data[121] = base;
      device.queue.writeBuffer(job, 0, data);
      device.queue.writeBuffer(found, 0, new Uint32Array([0xffffffff]));
      const encoder = device.createCommandEncoder();
      const pass = encoder.beginComputePass();
      pass.setPipeline(pipeline);
      pass.setBindGroup(0, bindGroup);
      pass.dispatchWorkgroups(BATCH / 256);
      pass.end();
      encoder.copyBufferToBuffer(found, 0, result, 0, 4);
      device.queue.submit([encoder.finish()]);
      await result.mapAsync(GPUMapMode.READ);
      const witness = new Uint32Array(result.getMappedRange())[0];
      result.unmap();
      if (witness !== 0xffffffff) return witness;
    }
  };
}

// The prover blocks inside wasm, so it cannot await the GPU. The two sides share `slot`
// (Int32Array on a SharedArrayBuffer): [status, witness, ...job words], with status
// 0 idle, 1 requested, 2 found, 3 failed.
export const SLOT_WORDS = 2 + 121;

/// Prover side (a worker, which may block): a synchronous solver for prove_demo.
export function blockingGrinder(slot) {
  return (words) => {
    slot.set(words, 2);
    Atomics.store(slot, 0, 1);
    Atomics.notify(slot, 0);
    Atomics.wait(slot, 0, 1);
    const status = Atomics.exchange(slot, 0, 0);
    Atomics.notify(slot, 0);
    return status === 2 ? slot[1] >>> 0 : undefined;
  };
}

/// GPU side (any thread with an event loop): answers requests forever.
export async function serveGrinder(slot, grind) {
  for (;;) {
    await Atomics.waitAsync(slot, 0, 0).value;
    const witness = await grind(new Uint32Array(slot.slice(2))).catch(() => undefined);
    const status = witness === undefined ? 3 : 2;
    slot[1] = witness ?? 0;
    Atomics.store(slot, 0, status);
    Atomics.notify(slot, 0);
    await Atomics.waitAsync(slot, 0, status).value;
  }
}
