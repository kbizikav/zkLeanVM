// usage: node web/send.test.mjs   (needs anvil)
// Checks send.js against known vectors and against a node: a local anvil must accept a
// transaction of the demo's size signed by it, from the expected sender.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { address, connect, keccak256, send } from "./send.js";

const hex = (bytes) => Buffer.from(bytes).toString("hex");
assert.equal(hex(keccak256(new Uint8Array())), "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
// 200 bytes cross a block boundary of the sponge (136 bytes).
assert.equal(hex(keccak256(new Uint8Array(200).fill(0xa3))), "3a57666b048777f2c953dc4456f45a2588e1cb6f2da760122d530ac2ce607d4a");
assert.equal(address(1n), "0x7e5f4552091a69125d5dfcb7b8c2659029395bdf");

// The first account anvil funds, and its well-known key.
const KEY = 0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80n;
const SENDER = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266";
assert.equal(address(KEY), SENDER);

const port = 18545 + (process.pid % 1000);
const anvil = spawn("anvil", ["--silent", "--port", String(port)]);
try {
  const rpc = connect(`http://127.0.0.1:${port}`);
  for (let tries = 0; ; tries++) {
    try {
      await rpc("eth_chainId");
      break;
    } catch (error) {
      if (tries === 100) throw error;
      await new Promise((resolve) => setTimeout(resolve, 100));
    }
  }
  const data = crypto.getRandomValues(new Uint8Array(60_000));
  const big = Uint8Array.from({ length: 123_000 }, (_, i) => data[i % data.length]);
  const options = { chainId: 31337n, gas: 12_000_000n, tip: 50_000_000n };
  // Several signatures: the low-s and parity branches depend on the random nonce.
  for (const payload of [big, new Uint8Array(), big.subarray(0, 55), big.subarray(0, 56), Uint8Array.of(0x7f)]) {
    const hash = await send(rpc, KEY, "0x00000000000000000000000000000000000000aa", payload, options);
    let receipt;
    while (!(receipt = await rpc("eth_getTransactionReceipt", [hash]))) await new Promise((r) => setTimeout(r, 50));
    assert.equal(receipt.status, "0x1");
    assert.equal(receipt.from, SENDER);
    const sent = await rpc("eth_getTransactionByHash", [hash]);
    assert.equal(sent.input, "0x" + hex(payload));
  }
  await assert.rejects(send(rpc, KEY, SENDER, big, { ...options, chainId: 11155111n }), /chain 31337/);
  console.log("send.js: vectors and 5 transactions on anvil passed");
} finally {
  anvil.kill();
}
