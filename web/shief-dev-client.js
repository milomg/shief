// shief-dev-client.js — injected into every page by `lake exe shief-dev`.
//
// Long-polls the dev server for build events. When a rebuild changes an app's wasm or
// manifest, apps mounted with URLs are remounted in place (their state resets); others
// reload the page. Build errors are shown in an overlay until the next successful build.

const apps = (globalThis.__shiefApps ??= new Set()); // filled in by mountShief
const pathOf = (url) => new URL(url, location.href).pathname;

let bootId = null;
let overlay = null;

function showError(text) {
  if (overlay === null) {
    overlay = document.createElement("div");
    overlay.style.cssText =
      "position:fixed;inset:0;z-index:2147483647;overflow:auto;padding:24px;" +
      "background:rgba(20,20,24,.94);color:#f5f5f5;font:13px/1.45 ui-monospace,Menlo,monospace";
    overlay.addEventListener("click", hideError);
    document.body.append(overlay);
  }
  overlay.replaceChildren();
  const title = document.createElement("div");
  title.textContent = "Shief build failed (click to dismiss)";
  title.style.cssText = "color:#ff6b6b;font-weight:600;margin-bottom:12px";
  const pre = document.createElement("pre");
  pre.textContent = text;
  pre.style.cssText = "margin:0;white-space:pre-wrap";
  overlay.append(title, pre);
}

function hideError() {
  overlay?.remove();
  overlay = null;
}

const handlers = {
  building: () => console.info("[shief] rebuilding…"),

  "build-error": (data) => {
    console.error("[shief] build failed\n" + data);
    showError(data);
  },

  built: async (data) => {
    hideError();
    const [ms, ...changed] = data.split(" ").filter(Boolean);
    const changedPaths = new Set(changed.map((p) => pathOf("/" + p)));
    const stale = [...apps].filter((app) =>
      changedPaths.has(pathOf(app.wasmUrl)) ||
      (app.manifestUrl !== null && changedPaths.has(pathOf(app.manifestUrl))));
    if (stale.length === 0) {
      console.info(`[shief] rebuilt in ${ms} ms, nothing on this page changed`);
      return;
    }
    if (stale.some((app) => app.remount === null)) {
      location.reload();
      return;
    }
    try {
      for (const app of stale) await app.remount();
      console.info(`[shief] rebuilt in ${ms} ms, remounted ${stale.length} app(s)`);
    } catch (err) {
      console.error("[shief] remount failed, reloading", err);
      location.reload();
    }
  },

  reload: () => location.reload(),
};

// Long-polls the server for events. A new boot id means the server restarted, so whatever it
// rebuilt meanwhile, start fresh.
async function poll() {
  let seq = null;
  let retryMs = 500;
  for (;;) {
    let reply;
    try {
      const query = seq === null ? "" : `?boot=${bootId}&since=${seq}`;
      const res = await fetch("/__shief/poll" + query, { cache: "no-store" });
      reply = await res.json();
    } catch {
      // Server down: retry, backing off to 5 s (each failed fetch logs a console error)
      await new Promise((resolve) => setTimeout(resolve, retryMs));
      retryMs = Math.min(retryMs * 2, 5000);
      continue;
    }
    retryMs = 500;
    if (bootId !== null && reply.boot !== bootId) {
      location.reload();
      return;
    }
    bootId = reply.boot;
    seq = reply.seq;
    for (const { event, data } of reply.events) await handlers[event]?.(data);
  }
}

poll();
