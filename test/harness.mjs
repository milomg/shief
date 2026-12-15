import { createMockDOM } from "./mock-dom.mjs";
import { mount as shiefMount } from "../web/shief-host.js";

export class Skip extends Error {}

export const kids = (el) => [...el.childNodes];
export const child = (el, i) => el.childNodes[i];
export const count = (el) => el.childNodes.length;
export const tag = (el) => el.tagName?.toUpperCase();
export const settle = async () => { for (let i = 0; i < 5; i++) await new Promise((r) => (globalThis.setImmediate ?? setTimeout)(r)); };

const NO_BUBBLE = new Set(["focus", "blur", "scroll", "mouseenter", "mouseleave", "load"]);
const tracker = () => {
  const apps = [], places = [];
  return { apps, places, track: (app) => { apps.push(app); return app; },
    cleanup: () => { for (const a of apps.splice(0)) a.destroy(); for (const p of places.splice(0)) p.remove?.(); } };
};

export function mockEnv({ wasm, size }) {
  const t = tracker();
  return {
    name: "mock DOM", wasm, size, track: t.track, cleanup: t.cleanup,
    mount: async (file, root, o) => shiefMount(await wasm(file), root, o),
    dom: () => { const d = createMockDOM(); return { ...d, styleRoot: d.body }; },
    fire(el, type, init) {
      if (init === undefined) return el.dispatchEvent({ type, bubbles: !NO_BUBBLE.has(type) });
      const { files, text, ...rest } = init, e = { type, bubbles: !NO_BUBBLE.has(type), ...rest };
      if (files !== undefined || text !== undefined) {
        const data = { files: (files ?? []).map(([name, body]) => ({ name, type: "text/plain", size: body.length, text: async () => body })),
          getData: (t) => (t === "text/plain" ? text ?? "" : "") };
        if (/^(paste|copy|cut)$/.test(type)) e.clipboardData = data; else e.dataTransfer = data;
      }
      return el.dispatchEvent(e);
    },
    frame: () => Promise.resolve(),
    svgNS: () => true,
  };
}

export function browserEnv({ base = new URL("../dist/", import.meta.url).href, width = null, tests = true, mount = null } = {}) {
  const t = tracker(), cache = new Map(), notes = new Map();
  const note = (s) => notes.set(s, (notes.get(s) ?? 0) + 1);
  let guarded = null;
  const guard = (e) => {
    if (e.defaultPrevented || !(e.type === "submit" || e.target?.closest?.("a[href]"))) return;
    guarded = e; e.preventDefault(); note(`${e.type} default (navigation) prevented by the test page`);
  };
  if (tests) { addEventListener("click", guard); addEventListener("submit", guard); }
  const patched = (tests ? [globalThis.HTMLElement, globalThis.SVGElement] : []).filter(Boolean).map((C) => [C.prototype, C.prototype.focus]);
  for (const [proto, focus] of patched) {
    proto.focus = function (...a) {
      if (document.hasFocus()) return focus.apply(this, a);
      const was = document.activeElement;
      let fired = false;
      const seen = () => { fired = true; };
      this.addEventListener("focus", seen, true);
      try { focus.apply(this, a); } finally { this.removeEventListener("focus", seen, true); }
      if (!fired && was !== this && document.activeElement === this) {
        note("window without focus: focus event sent after focus()");
        this.dispatchEvent(new FocusEvent("focus"));
      }
    };
  }
  const transfer = (files, text) => {
    let dt;
    try { dt = new DataTransfer(); } catch { throw new Skip("new DataTransfer() is not supported here"); }
    for (const [name, body] of files ?? []) dt.items.add(new File([body], name, { type: "text/plain" }));
    if (text !== undefined) dt.setData("text/plain", text);
    return dt;
  };
  const kind = (type) =>
    /^pointer/.test(type) ? (globalThis.PointerEvent ?? MouseEvent)
    : /^key/.test(type) ? KeyboardEvent
    : type === "wheel" ? WheelEvent
    : /^(click|dblclick|auxclick|contextmenu|mouse)/.test(type) ? MouseEvent
    : /^(focus|blur)/.test(type) ? FocusEvent
    : /^(drag|drop)/.test(type) ? (globalThis.DragEvent ?? MouseEvent)
    : /^(paste|copy|cut)$/.test(type) ? (globalThis.ClipboardEvent ?? Event)
    : type === "input" ? InputEvent
    : Event;
  return {
    name: "browser", track: t.track, notes,
    mount: mount ?? (async function (file, root, o) { return shiefMount(await this.wasm(file), root, o); }),
    async wasm(file) {
      if (!cache.has(file)) cache.set(file, fetch(new URL(file, base)).then((r) => {
        if (!r.ok) throw new Error(`${file}: HTTP ${r.status}`);
        return r.arrayBuffer();
      }));
      return cache.get(file);
    },
    async size(bytes) {
      const gz = await new Response(new Blob([bytes]).stream().pipeThrough(new CompressionStream("gzip"))).arrayBuffer();
      return `${(bytes.byteLength / 1024).toFixed(1)} KB raw, ${(gz.byteLength / 1024).toFixed(1)} KB gzip`;
    },
    dom() {
      const box = document.createElement("div"), rootEl = document.createElement("div");
      if (width !== null) box.style.width = `${width}px`;
      box.appendChild(rootEl);
      document.body.appendChild(box);
      t.places.push(box);
      return { document, rootEl, body: box, docRoot: box, styleRoot: document.head };
    },
    cleanup: t.cleanup,
    fire(el, type, init = {}) {
      const { files, text, ...rest } = init, C = kind(type);
      const opts = { bubbles: !NO_BUBBLE.has(type), cancelable: true, ...rest };
      if (files !== undefined || text !== undefined) {
        const dt = transfer(files, text);
        if (C === globalThis.ClipboardEvent) opts.clipboardData = dt; else opts.dataTransfer = dt;
      }
      const e = new C(type, opts);
      if (files !== undefined && e.dataTransfer?.files?.length !== files.length) throw new Skip(`a ${type} event with files cannot be made here`);
      if (text !== undefined && (e.clipboardData ?? e.dataTransfer)?.getData("text/plain") !== text) throw new Skip(`a ${type} event with text cannot be made here`);
      guarded = null;
      const ok = el.dispatchEvent(e);
      return ok && guarded !== e;
    },
    frame: () => new Promise((r) => {
      const timer = setTimeout(r, 250);
      requestAnimationFrame(() => requestAnimationFrame(() => { clearTimeout(timer); r(); }));
    }),
    svgNS: (el) => el.namespaceURI === "http://www.w3.org/2000/svg",
    close() {
      t.cleanup();
      removeEventListener("click", guard);
      removeEventListener("submit", guard);
      for (const [proto, focus] of patched) proto.focus = focus;
    },
  };
}

