// Compiles each Solid app's JSX with that version's own compiler: X.jsx → X.js. Usage: node web/vs-solid/build.mjs
// main: the js-framework-benchmark table (vs-solid/index.html); stress: Examples/Stress.lean (bench.html?fw=solid1).
import { createRequire } from "node:module";
import { readFileSync, writeFileSync } from "node:fs";

const here = new URL(".", import.meta.url);
for (const [dir, use, files] of [
  ["solid1", { presets: ["babel-preset-solid"] }, ["main", "stress"]],
  ["solid2", { plugins: ["@solidjs/babel-plugin"] }, ["main"]],
]) {
  const at = new URL(`${dir}/`, here), require = createRequire(at);
  const resolve = (names) => names?.map((n) => require.resolve(n));
  for (const file of files) {
    const { code } = require("@babel/core").transformSync(readFileSync(new URL(`${file}.jsx`, at), "utf8"),
      { babelrc: false, configFile: false, filename: `${file}.jsx`, presets: resolve(use.presets), plugins: resolve(use.plugins) });
    writeFileSync(new URL(`${file}.js`, at), code);
    console.log(`${dir}/${file}.js`);
  }
}
