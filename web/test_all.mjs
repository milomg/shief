// End-to-end checks of every example app (test-cases.mjs), on the mock DOM; test.html runs them in a browser.
// Usage: node web/test_all.mjs [suite name filter]
import { readFile } from "node:fs/promises";
import { gzipSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";
import { mockEnv } from "./harness.mjs";
import { runSuites } from "./test-cases.mjs";

const DIST = process.env.SHIEF_DIST ?? resolve(dirname(fileURLToPath(import.meta.url)), "../dist");
const size = (bytes) => {
  const gz = gzipSync(bytes, { level: 9 }).byteLength;
  return `${(bytes.byteLength / 1024).toFixed(1)} KB raw, ${(gz / 1024).toFixed(1)} KB gzip`;
};
const env = mockEnv({ wasm: (f) => readFile(resolve(DIST, f)), size });
const results = await runSuites(env, { filter: process.argv[2] ?? null });

console.log("");
for (const r of results) {
  if (r.skip) { console.log(` SKIP  | ${r.suite.padEnd(10)} | ${r.name.padEnd(40)} | ${r.detail}`); continue; }
  console.log(`${r.pass ? " PASS " : " FAIL "} | ${r.suite.padEnd(10)} | ${r.name.padEnd(40)} | ${r.ms.toFixed(1).padStart(8)} ms | ${String(r.flushes).padStart(3)} flushes | ${String(r.ops).padStart(5)} ops | ${r.detail}`);
}
const passed = results.filter((r) => r.pass).length;
console.log(`\nSummary: ${passed}/${results.length} passed`);
if (passed !== results.length) process.exit(1);
