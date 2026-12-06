// usage: node serve.mjs [port]
// Static server for prover/ (the pages, web/ and web/zerc20.html, need web/, pkg/ and profiles/). Wasm threads need a
// cross-origin isolated page, hence the two headers; any host that sets them works as well.
// POST /prove?count=N proves on this machine with the native prover (cargo build --release)
// under PROFILE, which a browser cannot hold in memory. The response is the prover's log, line
// by line, then one line "calldata 0x…".
// POST /wrap takes an application proof in the body (the tab's prove_application, under
// ZK_PROFILE) and proves the two layers over it: the server never sees the signatures.
// ponytail: one proof at a time, and /prove signs the demo message itself; a service queues.
import { spawn } from "node:child_process";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import { fileURLToPath } from "node:url";

const PROVER = fileURLToPath(new URL("../target/release/xmss-terminal", import.meta.url));
const PROFILE = fileURLToPath(new URL("../profiles/upstream_100.json", import.meta.url));
const ZK_PROFILE = fileURLToPath(new URL("../profiles/upstream_100_zk.json", import.meta.url));
const LARGEST_PROOF = 1 << 20; // an application proof is 0.3 MB
const types = { html: "text/html", js: "text/javascript", wasm: "application/wasm", json: "application/json" };
const headers = { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" };
const port = Number(process.argv[2] ?? 8080);
let proving = false;

const refuse = (response, status, reason) => response.writeHead(status, headers).end(reason);

/** Runs the prover with `args(directory)`, where `application`, if given, is `application.bin`. */
function prove(response, args, application) {
  if (proving) return refuse(response, 503, "the server is proving for someone else: try again in a minute");
  proving = true;
  const out = fs.mkdtempSync(os.tmpdir() + "/xmss-terminal-");
  if (application) fs.writeFileSync(out + "/application.bin", application);
  const prover = spawn(PROVER, args(out), { stdio: ["ignore", "pipe", "inherit"] });
  response.writeHead(200, { ...headers, "Content-Type": "text/plain; charset=utf-8" });
  prover.stdout.pipe(response, { end: false });
  response.on("close", () => prover.kill()); // the client went away
  const finish = (line) => {
    proving = false;
    response.end(line + "\n");
    fs.rmSync(out, { recursive: true, force: true });
  };
  prover.on("error", (error) => finish(`failed: ${error.message} (cargo build --release)`));
  prover.on("close", (code) => {
    if (code !== 0) return finish(`failed: the prover exited with ${code}`);
    finish("calldata 0x" + fs.readFileSync(out + "/testdata/xmss_terminal/calldata.bin").toString("hex"));
  });
}

http
  .createServer((request, response) => {
    const url = new URL(request.url, "http://localhost");
    const path = url.pathname;
    if (path === "/prove" && request.method === "POST") {
      const count = url.searchParams.get("count") ?? "";
      if (!/^[1-8]$/.test(count)) return refuse(response, 400, "count must be 1 to 8");
      return prove(response, (out) => [count, PROFILE, out]);
    }
    if (path === "/wrap" && request.method === "POST") {
      const chunks = [];
      let size = 0;
      request.on("data", (chunk) => {
        if ((size += chunk.length) <= LARGEST_PROOF) return chunks.push(chunk);
        refuse(response, 413, "too large for an application proof");
        request.destroy();
      });
      request.on("end", () => {
        prove(response, (out) => ["wrap", out + "/application.bin", ZK_PROFILE, out], Buffer.concat(chunks));
      });
      return;
    }
    const served = /^\/(web|pkg|profiles)\//.test(path);
    const file = new URL(".." + (path.endsWith("/") ? path + "index.html" : path), import.meta.url);
    fs.readFile(served ? file : "", (error, body) => {
      response.writeHead(error ? 404 : 200, {
        "Content-Type": types[file.pathname.split(".").pop()] ?? "application/octet-stream",
        ...headers,
      });
      response.end(error ? "not found" : body);
    });
  })
  .listen(port, "127.0.0.1", () => console.log(`http://127.0.0.1:${port}/web/`));
