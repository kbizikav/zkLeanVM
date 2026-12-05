// usage: node serve.mjs [port]
// Static server for prover/ (the page needs web/, pkg/ and profiles/). Wasm threads need a
// cross-origin isolated page, hence the two headers; any host that sets them works as well.
// POST /prove?count=N proves on this machine with the native prover (cargo build --release)
// under PROFILE, which a browser cannot hold in memory. The response is the prover's log, line
// by line, then one line "calldata 0x…".
// ponytail: one proof at a time, and the prover signs the demo message itself; a service for
// real signatures takes them in the request body and queues.
import { spawn } from "node:child_process";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import { fileURLToPath } from "node:url";

const PROVER = fileURLToPath(new URL("../target/release/xmss-terminal", import.meta.url));
const PROFILE = fileURLToPath(new URL("../profiles/upstream_100.json", import.meta.url));
const types = { html: "text/html", js: "text/javascript", wasm: "application/wasm", json: "application/json" };
const headers = { "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp" };
const port = Number(process.argv[2] ?? 8080);
let proving = false;

function prove(count, response) {
  const refuse = (status, reason) => response.writeHead(status, headers).end(reason);
  if (!/^[1-8]$/.test(count)) return refuse(400, "count must be 1 to 8");
  if (proving) return refuse(503, "the server is proving for someone else: try again in a minute");
  proving = true;
  const out = fs.mkdtempSync(os.tmpdir() + "/xmss-terminal-");
  const prover = spawn(PROVER, [count, PROFILE, out], { stdio: ["ignore", "pipe", "inherit"] });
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
    if (path === "/prove" && request.method === "POST") return prove(url.searchParams.get("count") ?? "", response);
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
