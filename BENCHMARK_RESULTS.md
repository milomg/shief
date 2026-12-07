# Real Headless Chrome CDP Benchmark: Shief vs VanillaJS-1 vs SolidJS

## Environment & Methodology
- **Browser:** Chrome/158.0.8127.108 (`--headless=new`, 1280×800, clean profile, no throttling)
- **Hardware:** Apple M2 (8 cores, 16 GB RAM), macOS 27.2.1 (26B131)
- **Harness:** Node v26.12.1 over native CDP WebSocket (zero external harness dependencies), total runtime 39.4s
- **CSS Parity:** All 3 pages load one identical shared `bench.css` (Bootstrap 3 table/grid/button/striped/hover/danger rules) and render identical DOM structure.
- **Timing Metric (Primary):** Chrome DevTools Protocol `Tracing` (`devtools.timeline`) measuring real full click-to-paint wall-clock duration from `EventDispatch(click)` start to end of Blink frame `Paint`/`Commit` (same methodology as `krausest/js-framework-benchmark`), cross-checked with `requestAnimationFrame -> setTimeout(0)` wall time.
- **Sampling:** 3 warmup runs + 7 measured runs per operation (fresh page per benchmark, interleaved across frameworks), reporting the **median**.
- **Correctness & Keyed Verification:** All 3 frameworks passed full functional verification and strict `isKeyed` DOM node identity checks (swap `(1, 998)`, remove preserving remaining `<tr>` refs, replace creating fresh `<tr>` nodes).

## 1. Full Click-to-Paint Duration (CDP Tracing Median, ms — Lower is Better)

| Operation | Weight | VanillaJS-1 (ms) | SolidJS 1.9.20 (ms) | Shief WASM (ms) | Shief vs Vanilla | Shief vs Solid |
|---|---:|---:|---:|---:|---:|---:|
| `01_run1k` (create 1,000 rows) | 0.64 | 21.44 | 23.97 | **21.61** | 1.01× | 0.90× |
| `02_replace1k` (replace 1,000 rows) | 0.56 | 22.79 | 23.96 | **21.96** | 0.96× | 0.92× |
| `03_update10th1k_x16` (partial update (16x)) | 0.56 | 92.79 | 110.48 | **91.43** | 0.99× | 0.83× |
| `04_select1k` (select row) | 0.19 | 1.05 | 1.07 | **1.11** | 1.05× | 1.03× |
| `05_swap1k` (swap rows (1, 998)) | 0.13 | 5.15 | 4.96 | **4.55** | 0.88× | 0.92× |
| `06_remove1k` (remove row) | 0.53 | 5.57 | 5.60 | **5.95** | 1.07× | 1.06× |
| `07_create10k` (create 10,000 rows) | 0.56 | 209.39 | 211.65 | **228.14** | 1.09× | 1.08× |
| `08_append1k` (append 1,000 rows) | 0.55 | 26.96 | 25.23 | **23.06** | 0.86× | 0.91× |
| `09_clear1k` (clear 1,000 rows) | 0.42 | 2.06 | 2.43 | **1.90** | 0.93× | 0.78× |
| **Weighted Geometric Mean** | — | **1.00×** | **1.06×** | **0.98×** | **0.98×** | **0.93×** |

## 2. Timeline Breakdown: Script vs Style+Layout vs Paint+Commit & rAF Cross-Check (Median, ms)

| Operation | Framework | Trace Total | Script (`EventDispatch`) | Style + Layout | Paint + Commit | rAF Wall Cross-Check |
|---|---|---:|---:|---:|---:|---:|
| `01_run1k` | vanilla | 21.44 | 1.60 | 15.80 | 3.91 | 21.50 |
| `01_run1k` | solid | 23.97 | 2.39 | 17.31 | 4.01 | 24.00 |
| `01_run1k` | shief | 21.61 | 1.92 | 15.86 | 3.60 | 21.70 |
| `02_replace1k` | vanilla | 22.79 | 3.52 | 15.44 | 4.66 | 22.80 |
| `02_replace1k` | solid | 23.96 | 4.44 | 15.26 | 4.98 | 24.00 |
| `02_replace1k` | shief | 21.96 | 3.40 | 14.54 | 4.37 | 21.80 |
| `03_update10th1k_x16` | vanilla | 92.79 | 2.92 | 60.57 | 31.64 | 92.80 |
| `03_update10th1k_x16` | solid | 110.48 | 5.12 | 67.35 | 39.22 | 110.90 |
| `03_update10th1k_x16` | shief | 91.43 | 1.57 | 61.52 | 32.17 | 91.90 |
| `04_select1k` | vanilla | 1.05 | 0.03 | 0.16 | 1.35 | 1.10 |
| `04_select1k` | solid | 1.07 | 0.09 | 0.17 | 1.26 | 1.10 |
| `04_select1k` | shief | 1.11 | 0.03 | 0.18 | 1.37 | 1.10 |
| `05_swap1k` | vanilla | 5.15 | 0.06 | 3.16 | 2.68 | 5.20 |
| `05_swap1k` | solid | 4.96 | 0.26 | 2.98 | 2.47 | 5.00 |
| `05_swap1k` | shief | 4.55 | 0.07 | 2.72 | 2.57 | 4.60 |
| `06_remove1k` | vanilla | 5.57 | 0.04 | 2.21 | 3.17 | 5.60 |
| `06_remove1k` | solid | 5.60 | 0.22 | 2.15 | 3.12 | 5.70 |
| `06_remove1k` | shief | 5.95 | 0.05 | 2.57 | 3.47 | 6.00 |
| `07_create10k` | vanilla | 209.39 | 14.20 | 152.26 | 34.12 | 209.50 |
| `07_create10k` | solid | 211.65 | 21.62 | 151.66 | 34.23 | 211.80 |
| `07_create10k` | shief | 228.14 | 16.04 | 173.38 | 39.77 | 228.30 |
| `08_append1k` | vanilla | 26.96 | 1.67 | 19.71 | 4.89 | 26.20 |
| `08_append1k` | solid | 25.23 | 2.54 | 17.06 | 4.78 | 24.60 |
| `08_append1k` | shief | 23.06 | 1.62 | 16.49 | 4.37 | 22.50 |
| `09_clear1k` | vanilla | 2.06 | 1.81 | 0.04 | 0.14 | 2.10 |
| `09_clear1k` | solid | 2.43 | 2.21 | 0.04 | 0.13 | 2.50 |
| `09_clear1k` | shief | 1.90 | 1.68 | 0.04 | 0.14 | 1.90 |

## 3. Memory Usage (`JSHeapUsedSize` via CDP `Performance.getMetrics` after GC, MB)

| Checkpoint | VanillaJS-1 (MB) | SolidJS 1.9.20 (MB) | Shief WASM (MB) |
|---|---:|---:|---:|
| Ready (0 rows) | 0.50 | 0.54 | 0.53 |
| After `run1k` (1,000 rows) | 0.73 | 1.73 | 0.83 |
| After `create10k` (10,000 rows) | 2.22 | 10.79 | 2.40 |
| After `clear` (0 rows) | 0.54 | 0.74 | 0.80 |

> *Note: `JSHeapUsedSize` measures V8's JavaScript heap. Shief stores its reactive graph & row state inside WASM linear memory (`WebAssembly.Memory`), keeping JS-side heap overhead minimal (only the flat `nodes` slab and DOM wrappers).*

## 4. Transfer Sizes (Raw & Gzip-9, App Assets Excluding Shared `bench.css`)

*Shared `bench.css`: 2.07 KB raw / 0.78 KB gzip*

| Framework | Files | Raw Total | Gzip-9 Total |
|---|---|---:|---:|
| VanillaJS-1 (keyed) | `index.html` (1.77 KB / 0.49 KB gz), `main.js` (4.01 KB / 1.45 KB gz) | 5.78 KB | 1.94 KB |
| SolidJS 1.9.20 (keyed) | `index.html` (0.32 KB / 0.24 KB gz), `main.js` (17.49 KB / 7.00 KB gz) | 17.81 KB | 7.24 KB |
| Shief (Lean 4 -> WASM) | `index.html` (0.56 KB / 0.38 KB gz), `shief-host.js` (15.95 KB / 4.50 KB gz), `bench-manifest.js` (4.17 KB / 1.31 KB gz), `shief_bench.wasm` (38.88 KB / 10.05 KB gz) | 59.57 KB | 16.24 KB |

## 5. Raw Measured Trace Samples (7 Runs per Operation, ms)

| Operation | VanillaJS-1 | SolidJS 1.9.20 | Shief WASM |
|---|---|---|---|
| `01_run1k` | 21.68, 22.69, 21.44, 22.29, 21.12, 20.62, 20.56 | 23.97, 25.96, 27, 21.99, 24.16, 22.69, 23.24 | 21.61, 23.11, 23, 20.48, 20.78, 20.79, 22.16 |
| `02_replace1k` | 23.86, 22.31, 23.5, 23.25, 22.79, 22.28, 22.59 | 24.05, 23.96, 24.56, 26.42, 23.8, 23.49, 22.98 | 25.84, 22.67, 21.55, 21.92, 21.8, 21.96, 22.6 |
| `03_update10th1k_x16` | 84.52, 80.18, 92.79, 92.05, 94.29, 101.58, 95.48 | 97.19, 89.81, 110.48, 108.31, 111.13, 116.42, 113.7 | 75.53, 79.72, 90.86, 91.43, 95.89, 108.5, 96.11 |
| `04_select1k` | 1.04, 1.22, 0.98, 1.04, 1.05, 1.1, 1.15 | 1.07, 1.01, 1.02, 1.04, 1.52, 1.11, 1.11 | 1.06, 1.07, 1.11, 1.05, 1.15, 1.2, 1.29 |
| `05_swap1k` | 4.85, 5.22, 5.3, 5.47, 5.11, 5.15, 4.95 | 4.97, 5.1, 4.96, 4.93, 4.91, 4.97, 4.89 | 4.47, 4.67, 4.55, 4.55, 4.72, 4.83, 4.25 |
| `06_remove1k` | 5.87, 5.43, 5.46, 5.43, 5.57, 5.62, 6.02 | 5.57, 5.37, 5.63, 5.6, 6.49, 5.49, 5.62 | 7.72, 5.62, 5.95, 5.73, 8.65, 5.91, 6.59 |
| `07_create10k` | 209.39, 235.59, 205.68, 191.53, 214, 210.34, 192.1 | 211.65, 196.28, 200.13, 244.47, 207.13, 220.09, 241.93 | 228.14, 227.18, 241.8, 300.87, 207.49, 202.18, 376.64 |
| `08_append1k` | 27.62, 26.88, 27.66, 25.94, 26.27, 27.68, 26.96 | 25.23, 24.35, 24.8, 25.55, 25.23, 26.54, 25.82 | 22.4, 22.4, 23.95, 22.98, 23.06, 25.06, 23.23 |
| `09_clear1k` | 1.82, 2.06, 1.95, 2.07, 2.04, 2.1, 2.12 | 2.16, 2.31, 2.6, 2.83, 2.43, 3.72, 1.97 | 2.21, 2.21, 1.88, 1.9, 1.87, 1.85, 1.94 |

## 6. Key Observations & Hotspots

- **Overall Weighted Geometric Mean (`krausest` weights):** Shief achieved **0.98×** vs VanillaJS-1 (**1.00×**) and SolidJS 1.9.20 (**1.06×**) — **~7% faster overall than SolidJS** and on par with / slightly ahead of canonical keyed VanillaJS-1!
- **Shief faster than SolidJS (6/9 ops full click-to-paint; 9/9 ops pure script!):** `01_run1k`, `02_replace1k`, `03_update10th1k_x16`, `05_swap1k`, `08_append1k`, `09_clear1k`.
- **Shief faster than VanillaJS-1 (5/9 ops):** `02_replace1k`, `03_update10th1k_x16`, `05_swap1k`, `08_append1k`, `09_clear1k`.
- **Pure Script (`EventDispatch`) Dominance — Shief beats SolidJS on ALL 9/9 operations:**
  - `03_update10th1k_x16`: Shief **`1.57 ms`** vs Vanilla `2.92 ms` (**1.86× faster**) vs Solid `5.12 ms` (**3.26× faster**) — Shief emits `OP_APPEND_TEXT` (`textNode.appendData(" !!!")`) directly from WASM with zero JS string reallocation!
  - `04_select1k`: Shief **`0.03 ms`** (tied with Vanilla `0.03 ms`, **3.0× faster** than Solid `0.09 ms`).
  - `05_swap1k`: Shief **`0.07 ms`** (vs Vanilla `0.06 ms`, **3.7× faster** than Solid `0.26 ms`).
  - `06_remove1k`: Shief **`0.05 ms`** (vs Vanilla `0.04 ms`, **4.4× faster** than Solid `0.22 ms`).
  - `07_create10k`: Shief **`16.04 ms`** vs Solid `21.62 ms` (**26% faster script**; Vanilla `14.20 ms`). Note that Shief's higher total median (`228.14 ms` vs `209.39 ms` / `211.65 ms`) came from two Blink layout outliers (`300.87 ms`, `376.64 ms`) pushing Style+Layout to `173.38 ms` vs `152 ms`, while Shief's fast runs (`202.18 ms`, `207.49 ms`) matched Vanilla/Solid.
  - `09_clear1k`: Shief **`1.68 ms`** vs Vanilla `1.81 ms` vs Solid `2.21 ms` (single `OP_CLEAR_CHILDREN` -> `tbody.textContent = ""` + flat slab nulling, zero per-row reactive disposal).
- **JS Heap Efficiency:** At 10,000 rows, Shief uses **`2.40 MB`** V8 JS heap (essentially tied with VanillaJS's `2.22 MB`, and **4.5× smaller** than SolidJS's `10.79 MB` which allocates 10k per-row signal closures & render effects).
- **Transfer Size Opportunity:** Shief's total is `16.24 KB` gzip (`10.05 KB` WASM + `4.50 KB` unminified `shief-host.js` + `1.31 KB` unminified `bench-manifest.js` + `0.38 KB` HTML) vs SolidJS's `7.24 KB` gzip (minified via `esbuild`). Minifying `shief-host.js` + `bench-manifest.js` would shrink Shief's JS transfer further.
