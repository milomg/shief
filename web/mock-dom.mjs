// mock-dom.mjs — a small mock DOM with operation counters, shared by test_all.mjs and bench.mjs

// ============================================================================
// 1. Faithful, O(1)-linked Mock DOM with exact operation telemetry
// ============================================================================

const VOID_TAGS = new Set([
  "area", "base", "br", "col", "embed", "hr", "img", "input",
  "link", "meta", "param", "source", "track", "wbr",
]);

export function createMockDOM() {
  const domStats = {
    cloneNode: 0,
    appendChild: 0,
    insertBefore: 0,
    remove: 0,
    setText: 0,
    appendData: 0,
    setClassName: 0,
    toggleClass: 0,
    setStyleProp: 0,
    setPropBool: 0,
    setInputValue: 0,
    clearChildren: 0,
  };

  const resetDomStats = () => {
    for (const k of Object.keys(domStats)) domStats[k] = 0;
  };

  class MockNode {
    constructor(nodeType) {
      this.nodeType = nodeType;
      this.parentNode = null;
      this.firstChild = null;
      this.lastChild = null;
      this.previousSibling = null;
      this.nextSibling = null;
      this._childCount = 0;
    }

    get isConnected() {
      let cur = this;
      while (cur.parentNode) cur = cur.parentNode;
      return cur === docRoot;
    }

    get childCount() {
      return this._childCount;
    }

    get childrenArray() {
      const out = [];
      let cur = this.firstChild;
      while (cur) {
        out.push(cur);
        cur = cur.nextSibling;
      }
      return out;
    }

    _detachFromParent() {
      const p = this.parentNode;
      if (!p) return;
      if (this.previousSibling) {
        this.previousSibling.nextSibling = this.nextSibling;
      } else {
        p.firstChild = this.nextSibling;
      }
      if (this.nextSibling) {
        this.nextSibling.previousSibling = this.previousSibling;
      } else {
        p.lastChild = this.previousSibling;
      }
      p._childCount--;
      this.parentNode = null;
      this.previousSibling = null;
      this.nextSibling = null;
    }

    _appendRaw(node) {
      if (node.nodeType === 11) {
        let cur = node.firstChild;
        while (cur) {
          const next = cur.nextSibling;
          cur.parentNode = this;
          cur.previousSibling = this.lastChild;
          cur.nextSibling = null;
          if (this.lastChild) this.lastChild.nextSibling = cur;
          else this.firstChild = cur;
          this.lastChild = cur;
          this._childCount++;
          cur = next;
        }
        node.firstChild = null;
        node.lastChild = null;
        node._childCount = 0;
        return node;
      }
      node._detachFromParent();
      node.parentNode = this;
      node.previousSibling = this.lastChild;
      node.nextSibling = null;
      if (this.lastChild) this.lastChild.nextSibling = node;
      else this.firstChild = node;
      this.lastChild = node;
      this._childCount++;
      return node;
    }

    _insertBeforeRaw(node, ref) {
      if (ref === null || ref === undefined) {
        return this._appendRaw(node);
      }
      if (ref.parentNode !== this) {
        throw new Error("MockDOM.insertBefore: refNode is not a child of this node");
      }
      if (node === ref) return node;
      if (node.nodeType === 11) {
        const first = node.firstChild;
        if (!first) return node;
        const last = node.lastChild;
        const count = node._childCount;
        let cur = first;
        while (cur) {
          cur.parentNode = this;
          cur = cur.nextSibling;
        }
        const prev = ref.previousSibling;
        if (prev) {
          prev.nextSibling = first;
          first.previousSibling = prev;
        } else {
          this.firstChild = first;
          first.previousSibling = null;
        }
        last.nextSibling = ref;
        ref.previousSibling = last;
        this._childCount += count;
        node.firstChild = null;
        node.lastChild = null;
        node._childCount = 0;
        return node;
      }
      node._detachFromParent();
      node.parentNode = this;
      const prev = ref.previousSibling;
      if (prev) {
        prev.nextSibling = node;
        node.previousSibling = prev;
      } else {
        this.firstChild = node;
        node.previousSibling = null;
      }
      node.nextSibling = ref;
      ref.previousSibling = node;
      this._childCount++;
      return node;
    }

    appendChild(node) {
      domStats.appendChild++;
      return this._appendRaw(node);
    }

    insertBefore(node, ref) {
      domStats.insertBefore++;
      return this._insertBeforeRaw(node, ref);
    }

    remove() {
      domStats.remove++;
      this._detachFromParent();
    }

    cloneNode(deep = false) {
      domStats.cloneNode++;
      return this._cloneInternal(deep);
    }
  }

  class MockText extends MockNode {
    constructor(data = "") {
      super(3);
      this._data = String(data);
    }

    get data() {
      return this._data;
    }

    set data(v) {
      domStats.setText++;
      this._data = String(v);
    }

    get textContent() {
      return this._data;
    }

    set textContent(v) {
      this.data = v;
    }

    appendData(s) {
      domStats.appendData++;
      this._data += String(s);
    }

    _cloneInternal() {
      return new MockText(this._data);
    }
  }

  class MockComment extends MockNode {
    constructor(data = "") {
      super(8);
      this.data = String(data);
    }

    get textContent() {
      return "";
    }

    _cloneInternal() {
      return new MockComment(this.data);
    }
  }

  class MockDocumentFragment extends MockNode {
    constructor() {
      super(11);
    }

    _cloneInternal(deep) {
      const copy = new MockDocumentFragment();
      if (deep) {
        let cur = this.firstChild;
        while (cur) {
          copy._appendRaw(cur._cloneInternal(true));
          cur = cur.nextSibling;
        }
      }
      return copy;
    }
  }

  class MockElement extends MockNode {
    constructor(tagName) {
      super(1);
      this.tagName = tagName.toUpperCase();
      this.attributes = Object.create(null);
      this._className = "";
      this.id = "";
      this._value = "";
      this.type = "";
      this._checked = false;
      this._hidden = false;
      this._disabled = false;
      this._listeners = Object.create(null);
      this._styles = Object.create(null);
      const self = this;
      this.style = {
        setProperty(k, v) {
          domStats.setStyleProp++;
          const sv = String(v);
          if (sv === "") {
            delete self._styles[k];
          } else {
            self._styles[k] = sv;
          }
        },
        removeProperty(k) {
          domStats.setStyleProp++;
          const prev = self._styles[k] ?? "";
          delete self._styles[k];
          return prev;
        },
        getPropertyValue(k) {
          return self._styles[k] ?? "";
        },
        get display() {
          return self._styles.display ?? "";
        },
        set display(v) {
          this.setProperty("display", v);
        },
      };
      this.classList = {
        contains(cls) {
          if (!self._className) return false;
          return self._className.split(/\s+/).includes(cls);
        },
        add(...classes) {
          const set = new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
          for (const cls of classes) if (cls) set.add(cls);
          self.className = Array.from(set).join(" ");
        },
        remove(...classes) {
          const set = new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
          for (const cls of classes) set.delete(cls);
          self.className = Array.from(set).join(" ");
        },
        toggle(cls, force) {
          domStats.toggleClass++;
          const set = new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
          const enable = force === undefined ? !set.has(cls) : Boolean(force);
          if (enable) set.add(cls);
          else set.delete(cls);
          self.className = Array.from(set).join(" ");
          return enable;
        },
      };
    }

    get value() {
      return this._value;
    }

    set value(v) {
      domStats.setInputValue++;
      this._value = String(v);
    }

    get checked() {
      return this._checked;
    }

    set checked(v) {
      domStats.setPropBool++;
      this._checked = Boolean(v);
    }

    get hidden() {
      return this._hidden;
    }

    set hidden(v) {
      domStats.setPropBool++;
      this._hidden = Boolean(v);
    }

    get disabled() {
      return this._disabled;
    }

    set disabled(v) {
      domStats.setPropBool++;
      this._disabled = Boolean(v);
    }

    get className() {
      return this._className;
    }

    set className(v) {
      domStats.setClassName++;
      this._className = String(v);
      this.attributes.class = this._className;
    }

    setAttribute(k, v) {
      const sv = String(v);
      this.attributes[k] = sv;
      if (k === "id") this.id = sv;
      else if (k === "class") this._className = sv;
      else if (k === "type") this.type = sv;
      else if (k === "value") this._value = sv;
      else if (k === "checked") this._checked = true;
      else if (k === "hidden") this._hidden = true;
      else if (k === "disabled") this._disabled = true;
    }

    hasAttribute(k) {
      return k in this.attributes;
    }

    getBoundingClientRect() {
      return { left: 0, top: 0, width: 1000, height: 800 };
    }

    setPointerCapture(id) {
      this._capture = id;
    }

    removeAttribute(k) {
      delete this.attributes[k];
      if (k === "id") this.id = "";
      else if (k === "class") this._className = "";
      else if (k === "checked") this._checked = false;
      else if (k === "hidden") this._hidden = false;
      else if (k === "disabled") this._disabled = false;
    }

    getAttribute(k) {
      return k in this.attributes ? this.attributes[k] : null;
    }

    get textContent() {
      let out = "";
      let cur = this.firstChild;
      while (cur) {
        out += cur.textContent;
        cur = cur.nextSibling;
      }
      return out;
    }

    set textContent(v) {
      const sv = String(v);
      if (sv === "") domStats.clearChildren++;
      let cur = this.firstChild;
      while (cur) {
        const next = cur.nextSibling;
        cur.parentNode = null;
        cur.previousSibling = null;
        cur.nextSibling = null;
        cur = next;
      }
      this.firstChild = null;
      this.lastChild = null;
      this._childCount = 0;
      if (sv !== "") {
        this._appendRaw(new MockText(sv));
      }
    }

    addEventListener(type, fn, capture = false) {
      const key = `${type}:${capture ? 1 : 0}`;
      if (!this._listeners[key]) this._listeners[key] = [];
      this._listeners[key].push(fn);
    }

    removeEventListener(type, fn, capture = false) {
      const key = `${type}:${capture ? 1 : 0}`;
      const list = this._listeners[key];
      if (!list) return;
      const idx = list.indexOf(fn);
      if (idx !== -1) list.splice(idx, 1);
    }

    dispatchEvent(event) {
      const evt = {
        ...event,
        type: event.type,
        target: this,
        keyCode: event.keyCode ?? 0,
        bubbles: event.bubbles ?? (event.type !== "focus" && event.type !== "blur"),
        defaultPrevented: false,
        preventDefault() {
          this.defaultPrevented = true;
        },
      };
      const path = [];
      let cur = this;
      while (cur) {
        path.push(cur);
        cur = cur.parentNode;
      }
      for (let i = path.length - 1; i >= 0; i--) {
        const node = path[i];
        const list = node._listeners?.[`${evt.type}:1`];
        if (list) {
          for (const fn of list.slice()) fn(evt);
        }
      }
      if (evt.bubbles) {
        for (let i = 0; i < path.length; i++) {
          const node = path[i];
          const list = node._listeners?.[`${evt.type}:0`];
          if (list) {
            for (const fn of list.slice()) fn(evt);
          }
        }
      } else {
        const list = this._listeners?.[`${evt.type}:0`];
        if (list) {
          for (const fn of list.slice()) fn(evt);
        }
      }
      return !evt.defaultPrevented;
    }

    focus() {
      this.dispatchEvent({ type: "focus", bubbles: false });
    }

    getElementById(id) {
      if (this.id === id) return this;
      let cur = this.firstChild;
      while (cur) {
        if (cur.nodeType === 1) {
          const found = cur.getElementById(id);
          if (found) return found;
        }
        cur = cur.nextSibling;
      }
      return null;
    }

    querySelectorAll(selector, out = []) {
      const matches = (el) => {
        if (selector.startsWith("#")) return el.id === selector.slice(1);
        if (selector.startsWith(".")) return el.classList.contains(selector.slice(1));
        const attrMatch = /^([a-zA-Z0-9-]+)\[([a-zA-Z0-9_-]+)="([^"]*)"\]$/.exec(selector);
        if (attrMatch) {
          return el.tagName === attrMatch[1].toUpperCase() && el.getAttribute(attrMatch[2]) === attrMatch[3];
        }
        return el.tagName === selector.toUpperCase();
      };
      let cur = this.firstChild;
      while (cur) {
        if (cur.nodeType === 1) {
          if (matches(cur)) out.push(cur);
          cur.querySelectorAll(selector, out);
        }
        cur = cur.nextSibling;
      }
      return out;
    }

    querySelector(selector) {
      return this.querySelectorAll(selector)[0] ?? null;
    }

    _cloneInternal(deep) {
      const copy = new MockElement(this.tagName);
      copy._className = this._className;
      copy.id = this.id;
      copy.type = this.type;
      copy._value = this._value;
      copy._checked = this._checked;
      copy._hidden = this._hidden;
      copy._disabled = this._disabled;
      for (const k of Object.keys(this.attributes)) {
        copy.attributes[k] = this.attributes[k];
      }
      for (const k of Object.keys(this._styles)) {
        copy._styles[k] = this._styles[k];
      }
      if (deep) {
        let cur = this.firstChild;
        while (cur) {
          copy._appendRaw(cur._cloneInternal(true));
          cur = cur.nextSibling;
        }
      }
      return copy;
    }
  }

  class MockTemplateElement extends MockElement {
    constructor() {
      super("template");
      this.content = new MockDocumentFragment();
    }

    set innerHTML(html) {
      this.content.firstChild = null;
      this.content.lastChild = null;
      this.content._childCount = 0;
      const stack = [this.content];
      const tokenRe = /<!--([\s\S]*?)-->|<\/?([a-zA-Z0-9-]+)([^>]*?)\s*(\/?)>|([^<]+)/g;
      let m;
      while ((m = tokenRe.exec(html)) !== null) {
        if (m[1] !== undefined) {
          stack[stack.length - 1]._appendRaw(new MockComment(m[1]));
          continue;
        }
        m = [m[0], m[2], m[3], m[4], m[5]];
        if (m[4] !== undefined) {
          stack[stack.length - 1]._appendRaw(new MockText(m[4]));
        } else if (m[0].startsWith("</")) {
          if (stack.length > 1) stack.pop();
        } else {
          const tag = m[1].toLowerCase();
          const attrsStr = m[2];
          const selfClose = m[3] === "/" || VOID_TAGS.has(tag);
          const el = new MockElement(tag);
          if (attrsStr) {
            const attrRe = /([a-zA-Z0-9_-]+)(?:="([^"]*)")?/g;
            let am;
            while ((am = attrRe.exec(attrsStr)) !== null) {
              el.setAttribute(am[1], am[2] ?? "");
            }
          }
          stack[stack.length - 1]._appendRaw(el);
          if (!selfClose) stack.push(el);
        }
      }
    }
  }

  const docRoot = new MockElement("html");
  const body = new MockElement("body");
  const rootEl = new MockElement("div");
  rootEl.setAttribute("id", "main");
  docRoot._appendRaw(body);
  body._appendRaw(rootEl);

  const document = {
    createElement(tag) {
      if (tag.toLowerCase() === "template") return new MockTemplateElement();
      return new MockElement(tag);
    },
    createDocumentFragment() {
      return new MockDocumentFragment();
    },
    createTextNode(text) {
      return new MockText(text);
    },
    getElementById(id) {
      return docRoot.getElementById(id);
    },
    querySelector(sel) {
      return docRoot.querySelector(sel);
    },
    querySelectorAll(sel) {
      return docRoot.querySelectorAll(sel);
    },
  };

  return { document, rootEl, docRoot, body, domStats, resetDomStats };
}

