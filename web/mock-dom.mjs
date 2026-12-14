// A DOM with just what web/shief-host.js and the tests use: templates, fragments, cloning, moving nodes, attributes,
// properties, classes, styles, events (capture, then bubble) and simple selectors (#id, .class, tag).

const VOID_TAGS = new Set([
  "area", "base", "br", "col", "embed", "hr", "img", "input",
  "link", "meta", "param", "source", "track", "wbr",
]);

export function createMockDOM() {
  class MockNode {
    constructor(nodeType) {
      this.nodeType = nodeType;
      this.parentNode = null;
      this.firstChild = null;
      this.lastChild = null;
      this.previousSibling = null;
      this.nextSibling = null;
      this.childCount = 0;
    }

    get isConnected() {
      let cur = this;
      while (cur.parentNode) cur = cur.parentNode;
      return cur === docRoot;
    }

    /** An array, not a live NodeList: enough for indexing, length and spreading. */
    get childNodes() {
      return this.childrenArray;
    }

    get childrenArray() {
      const out = [];
      for (let cur = this.firstChild; cur; cur = cur.nextSibling) out.push(cur);
      return out;
    }

    remove() {
      const p = this.parentNode;
      if (!p) return;
      if (this.previousSibling) this.previousSibling.nextSibling = this.nextSibling;
      else p.firstChild = this.nextSibling;
      if (this.nextSibling) this.nextSibling.previousSibling = this.previousSibling;
      else p.lastChild = this.previousSibling;
      p.childCount--;
      this.parentNode = this.previousSibling = this.nextSibling = null;
    }

    insertBefore(node, ref) {
      if (ref != null && ref.parentNode !== this) throw new Error("MockDOM.insertBefore: refNode is not a child of this node");
      // A fragment's children move, leaving it empty
      if (node.nodeType === 11) {
        while (node.firstChild) this.insertBefore(node.firstChild, ref);
        return node;
      }
      if (node === ref) return node;
      node.remove();
      const prev = ref == null ? this.lastChild : ref.previousSibling;
      node.parentNode = this;
      node.previousSibling = prev;
      node.nextSibling = ref ?? null;
      if (prev) prev.nextSibling = node; else this.firstChild = node;
      if (ref == null) this.lastChild = node; else ref.previousSibling = node;
      this.childCount++;
      return node;
    }

    appendChild(node) {
      return this.insertBefore(node, null);
    }

    cloneNode(deep = false) {
      const copy = this._copy();
      if (deep) for (let cur = this.firstChild; cur; cur = cur.nextSibling) copy.appendChild(cur.cloneNode(true));
      return copy;
    }
  }

  class MockText extends MockNode {
    constructor(data = "") {
      super(3);
      this._data = String(data);
    }

    get data() { return this._data; }
    set data(v) { this._data = String(v); }
    get textContent() { return this._data; }
    set textContent(v) { this.data = v; }
    _copy() { return new MockText(this._data); }
  }

  class MockComment extends MockNode {
    constructor(data = "") {
      super(8);
      this.data = String(data);
    }

    get textContent() { return ""; }
    _copy() { return new MockComment(this.data); }
  }

  class MockFragment extends MockNode {
    constructor() { super(11); }
    get textContent() { let out = ""; for (let cur = this.firstChild; cur; cur = cur.nextSibling) out += cur.textContent; return out; }
    _copy() { return new MockFragment(); }
  }

  class MockElement extends MockNode {
    constructor(tagName) {
      super(1);
      this.tagName = tagName.toUpperCase();
      this.attributes = Object.create(null);
      this._className = "";
      this.id = "";
      this._value = "";
      this._checked = false;
      this._disabled = false;
      this._listeners = Object.create(null);
      this._styles = Object.create(null);
      const self = this;
      this.style = {
        setProperty(k, v) {
          const sv = String(v);
          if (sv === "") delete self._styles[k];
          else self._styles[k] = sv;
        },
        removeProperty(k) {
          const prev = self._styles[k] ?? "";
          delete self._styles[k];
          return prev;
        },
        getPropertyValue(k) {
          return self._styles[k] ?? "";
        },
      };
      const classes = () => new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
      this.classList = {
        contains: (cls) => classes().has(cls),
        toggle(cls, force) {
          const set = classes();
          const enable = force === undefined ? !set.has(cls) : Boolean(force);
          if (enable) set.add(cls);
          else set.delete(cls);
          self.className = Array.from(set).join(" ");
          return enable;
        },
      };
    }

    get value() { return this._value; }
    set value(v) { this._value = String(v); }
    get checked() { return this._checked; }
    set checked(v) { this._checked = Boolean(v); }
    get disabled() { return this._disabled; }
    set disabled(v) { this._disabled = Boolean(v); }
    get className() { return this._className; }
    set className(v) {
      this._className = String(v);
      this.attributes.class = this._className;
    }

    setAttribute(k, v) {
      const sv = String(v);
      this.attributes[k] = sv;
      if (k === "id") this.id = sv;
      else if (k === "class") this._className = sv;
      else if (k === "value") this._value = sv;
      else if (k === "checked") this._checked = true;
      else if (k === "disabled") this._disabled = true;
    }

    removeAttribute(k) {
      delete this.attributes[k];
      if (k === "id") this.id = "";
      else if (k === "class") this._className = "";
      else if (k === "checked") this._checked = false;
      else if (k === "disabled") this._disabled = false;
    }

    hasAttribute(k) {
      return k in this.attributes;
    }

    getAttribute(k) {
      return k in this.attributes ? this.attributes[k] : null;
    }

    getBoundingClientRect() {
      return { left: 0, top: 0, width: 1000, height: 800 };
    }

    setPointerCapture(id) {
      this._capture = id;
    }

    get textContent() {
      let out = "";
      for (let cur = this.firstChild; cur; cur = cur.nextSibling) out += cur.textContent;
      return out;
    }

    set textContent(v) {
      while (this.firstChild) this.firstChild.remove();
      const sv = String(v);
      if (sv !== "") this.appendChild(new MockText(sv));
    }

    addEventListener(type, fn, capture = false) {
      (this._listeners[`${type}:${capture ? 1 : 0}`] ??= []).push(fn);
    }

    removeEventListener(type, fn, capture = false) {
      const list = this._listeners[`${type}:${capture ? 1 : 0}`];
      const idx = list ? list.indexOf(fn) : -1;
      if (idx !== -1) list.splice(idx, 1);
    }

    dispatchEvent(event) {
      const evt = {
        ...event,
        target: this,
        bubbles: event.bubbles ?? (event.type !== "focus" && event.type !== "blur"),
        defaultPrevented: false,
        preventDefault() { this.defaultPrevented = true; },
        stopPropagation() {},
      };
      const path = [];
      for (let cur = this; cur; cur = cur.parentNode) path.push(cur);
      const run = (node, phase) => { for (const fn of node._listeners?.[`${evt.type}:${phase}`]?.slice() ?? []) fn(evt); };
      for (let i = path.length - 1; i >= 0; i--) run(path[i], 1);
      for (let i = 0; i < (evt.bubbles ? path.length : 1); i++) run(path[i], 0);
      return !evt.defaultPrevented;
    }

    blur() {}

    focus() {
      this.dispatchEvent({ type: "focus", bubbles: false });
    }

    getElementById(id) {
      return this.id === id ? this : this.querySelector(`#${id}`);
    }

    matches(selector) {
      if (selector.startsWith("#")) return this.id === selector.slice(1);
      if (selector.startsWith(".")) return ` ${this._className ?? ""} `.includes(` ${selector.slice(1)} `);
      return this.tagName === selector.toUpperCase();
    }

    querySelectorAll(selector, out = []) {
      for (let cur = this.firstChild; cur; cur = cur.nextSibling) {
        if (cur.nodeType !== 1) continue;
        if (cur.matches(selector)) out.push(cur);
        cur.querySelectorAll(selector, out);
      }
      return out;
    }

    querySelector(selector) {
      for (let cur = this.firstChild; cur; cur = cur.nextSibling) {
        if (cur.nodeType !== 1) continue;
        const hit = cur.matches(selector) ? cur : cur.querySelector(selector);
        if (hit) return hit;
      }
      return null;
    }

    _copy() {
      const copy = new MockElement(this.tagName);
      Object.assign(copy, { _className: this._className, id: this.id, _value: this._value, _checked: this._checked, _disabled: this._disabled });
      Object.assign(copy.attributes, this.attributes);
      Object.assign(copy._styles, this._styles);
      return copy;
    }
  }

  class MockTemplateElement extends MockElement {
    constructor() {
      super("template");
      this.content = new MockFragment();
    }

    set innerHTML(html) {
      this.content = new MockFragment();
      const stack = [this.content];
      const tokenRe = /<!--([\s\S]*?)-->|<\/?([a-zA-Z0-9-]+)([^>]*?)\s*(\/?)>|([^<]+)/g;
      for (let m; (m = tokenRe.exec(html)) !== null; ) {
        const [all, comment, tagName, attrs, slash, txt] = m;
        const top = stack[stack.length - 1];
        if (comment !== undefined) top.appendChild(new MockComment(comment));
        else if (txt !== undefined) top.appendChild(new MockText(txt));
        else if (all.startsWith("</")) { if (stack.length > 1) stack.pop(); }
        else {
          const tag = tagName.toLowerCase();
          const el = new MockElement(tag);
          for (const am of (attrs ?? "").matchAll(/([a-zA-Z0-9_-]+)(?:="([^"]*)")?/g)) el.setAttribute(am[1], am[2] ?? "");
          top.appendChild(el);
          if (slash !== "/" && !VOID_TAGS.has(tag)) stack.push(el);
        }
      }
    }
  }

  const docRoot = new MockElement("html");
  const body = new MockElement("body");
  const rootEl = new MockElement("div");
  rootEl.setAttribute("id", "main");
  docRoot.appendChild(body);
  body.appendChild(rootEl);

  const document = {
    createElement: (tag) => (tag.toLowerCase() === "template" ? new MockTemplateElement() : new MockElement(tag)),
    createDocumentFragment: () => new MockFragment(),
    getElementById: (id) => docRoot.getElementById(id),
    querySelector: (sel) => docRoot.querySelector(sel),
    querySelectorAll: (sel) => docRoot.querySelectorAll(sel),
  };

  return { document, rootEl, docRoot, body };
}
