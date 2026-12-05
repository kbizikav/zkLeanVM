// Signs an EIP-1559 transaction with a key the page holds and hands it to an RPC endpoint.
// A browser wallet cannot do it: MetaMask refuses the proof's 250 KB of hex ("Request too large").
// ponytail: for a throwaway testnet key. The scalar multiplication is not constant time and
// the nonce is random rather than RFC 6979; sign with a wallet or a vetted library otherwise.
import { LANE, ROTATION, ROUND_CONSTANTS } from "./gpu-grind.js";

const M64 = (1n << 64n) - 1n;
const RC = ROUND_CONSTANTS.map(([low, high]) => (BigInt(high) << 32n) | BigInt(low));
const rotl = (lane, n) => ((lane << n) | (lane >> (64n - n))) & M64;

export function keccak256(bytes) {
  const RATE = 136;
  const padded = new Uint8Array(Math.ceil((bytes.length + 1) / RATE) * RATE);
  padded.set(bytes);
  padded[bytes.length] ^= 0x01;
  padded[padded.length - 1] ^= 0x80;
  const input = new DataView(padded.buffer);
  const s = new Array(25).fill(0n);
  for (let offset = 0; offset < padded.length; offset += RATE) {
    for (let i = 0; i < RATE / 8; i++) s[i] ^= input.getBigUint64(offset + 8 * i, true);
    for (const constant of RC) {
      const c = [0, 1, 2, 3, 4].map((x) => s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]);
      for (let x = 0; x < 5; x++) {
        const d = c[(x + 4) % 5] ^ rotl(c[(x + 1) % 5], 1n);
        for (let y = 0; y < 25; y += 5) s[x + y] ^= d;
      }
      let moved = s[1];
      for (let i = 0; i < 24; i++) {
        [s[LANE[i]], moved] = [rotl(moved, BigInt(ROTATION[i])), s[LANE[i]]];
      }
      for (let y = 0; y < 25; y += 5) {
        const row = s.slice(y, y + 5);
        for (let x = 0; x < 5; x++) s[y + x] = row[x] ^ (~row[(x + 1) % 5] & row[(x + 2) % 5]);
      }
      s[0] ^= constant;
    }
  }
  const out = new DataView(new ArrayBuffer(32));
  for (let i = 0; i < 4; i++) out.setBigUint64(8 * i, s[i], true);
  return new Uint8Array(out.buffer);
}

const hex = (bytes) => Array.from(bytes, (byte) => byte.toString(16).padStart(2, "0")).join("");
const unhex = (text) => Uint8Array.from(text.match(/../g) ?? [], (pair) => parseInt(pair, 16));
const toBig = (bytes) => BigInt("0x" + hex(bytes));
const concat = (parts) => Uint8Array.from(parts.flatMap((part) => Array.from(part)));

// secp256k1: affine points, null for the point at infinity.
const P = 2n ** 256n - 2n ** 32n - 977n;
const N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n;
const G = [
  0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n,
  0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n,
];
const mod = (a, m) => ((a % m) + m) % m;

function inverse(a, m) {
  let [r0, r1, t0, t1] = [mod(a, m), m, 1n, 0n];
  while (r1) {
    const q = r0 / r1;
    [r0, r1, t0, t1] = [r1, r0 - q * r1, t1, t0 - q * t1];
  }
  return mod(t0, m);
}

function add(a, b) {
  if (!a || !b) return a ?? b;
  const [x1, y1] = a;
  const [x2, y2] = b;
  if (x1 === x2 && mod(y1 + y2, P) === 0n) return null;
  const slope = x1 === x2 ? 3n * x1 * x1 * inverse(2n * y1, P) : (y2 - y1) * inverse(x2 - x1, P);
  const x = mod(slope * slope - x1 - x2, P);
  return [x, mod(slope * (x1 - x) - y1, P)];
}

function multiply(k, point = G) {
  let out = null;
  for (; k; k >>= 1n, point = add(point, point)) if (k & 1n) out = add(out, point);
  return out;
}

/** Signature of a 32-byte hash as [y parity, r, s], with s in the lower half (EIP-2). */
function sign(hash, key) {
  for (;;) {
    const k = mod(toBig(crypto.getRandomValues(new Uint8Array(32))), N);
    if (!k) continue;
    const [x, y] = multiply(k);
    // An x past the group order would need another recovery id: about one nonce in 2^128.
    if (x >= N) continue;
    const s = mod(inverse(k, N) * (toBig(hash) + x * key), N);
    if (!s) continue;
    return s > N / 2n ? [1n - (y & 1n), x, N - s] : [y & 1n, x, s];
  }
}

function checked(key) {
  if (key <= 0n || key >= N) throw new Error("not a private key");
  return key;
}

/** The address of a private key (a BigInt), as 0x-prefixed lowercase hex. */
export function address(key) {
  const [x, y] = multiply(checked(key));
  return "0x" + hex(keccak256(unhex(x.toString(16).padStart(64, "0") + y.toString(16).padStart(64, "0"))).subarray(12));
}

/** An integer as RLP wants it: big-endian without leading zeros. */
function integer(value) {
  const digits = value.toString(16);
  return value ? unhex(digits.length % 2 ? "0" + digits : digits) : new Uint8Array();
}

/** RLP of a byte string or of a list of such items. */
function rlp(item) {
  const list = Array.isArray(item);
  const body = list ? concat(item.map(rlp)) : item;
  if (!list && body.length === 1 && body[0] < 0x80) return body;
  if (body.length < 56) return concat([[(list ? 0xc0 : 0x80) + body.length], body]);
  const length = integer(BigInt(body.length));
  return concat([[(list ? 0xf7 : 0xb7) + length.length], length, body]);
}

/** A JSON-RPC caller for `url`. */
export const connect = (url) => async (method, params = []) => {
  const response = await fetch(url, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
  });
  const { result, error } = await response.json();
  if (error) throw new Error(`${method}: ${error.message}`);
  return result;
};

/**
 * Sends `data` (bytes) to the contract `to` from `key` and returns the transaction hash.
 * Refuses an endpoint of any chain but `chainId`. `tip` is the priority fee per gas in wei;
 * the fee cap is twice the node's gas price on top of it.
 */
export async function send(rpc, key, to, data, { chainId, gas, tip }) {
  const from = address(key);
  const [chain, nonce, price] = (
    await Promise.all([rpc("eth_chainId"), rpc("eth_getTransactionCount", [from, "pending"]), rpc("eth_gasPrice")])
  ).map(BigInt);
  if (chain !== chainId) throw new Error(`the endpoint serves chain ${chain}, not ${chainId}`);
  const fields = [...[chain, nonce, tip, 2n * price + tip, gas].map(integer), unhex(to.slice(2)), integer(0n), data, []];
  const signature = sign(keccak256(concat([[2], rlp(fields)])), key).map(integer);
  return rpc("eth_sendRawTransaction", ["0x02" + hex(rlp([...fields, ...signature]))]);
}
