// usage: node serve.mjs [port]
// Static server for prover/ (the page needs web/, pkg/ and profiles/). Wasm threads need a
// cross-origin isolated page, hence the two headers; any host that sets them works as well.
import fs from "node:fs";
import http from "node:http";

const types = { html: "text/html", js: "text/javascript", wasm: "application/wasm", json: "application/json" };
const port = Number(process.argv[2] ?? 8080);
http
  .createServer((request, response) => {
    const path = new URL(request.url, "http://localhost").pathname;
    const served = /^\/(web|pkg|profiles)\//.test(path);
    const file = new URL(".." + (path.endsWith("/") ? path + "index.html" : path), import.meta.url);
    fs.readFile(served ? file : "", (error, body) => {
      response.writeHead(error ? 404 : 200, {
        "Content-Type": types[file.pathname.split(".").pop()] ?? "application/octet-stream",
        "Cross-Origin-Opener-Policy": "same-origin",
        "Cross-Origin-Embedder-Policy": "require-corp",
      });
      response.end(error ? "not found" : body);
    });
  })
  .listen(port, "127.0.0.1", () => console.log(`http://127.0.0.1:${port}/web/`));
