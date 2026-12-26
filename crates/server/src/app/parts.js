// Pieces of the page. Text from users only ever becomes text here. The one
// exception is `rich`, for HTML that the server has made and escaped.

/** el("p.note", {title: "…"}, "text", other, …) */
export function el(what, ...rest) {
  const [tag, ...classes] = what.split(".");
  const node = document.createElement(tag);
  if (classes.length) node.className = classes.join(" ");
  for (const part of rest.flat(Infinity)) {
    if (part === null || part === undefined || part === false) continue;
    if (part instanceof Node) node.append(part);
    else if (typeof part === "object") attributes(node, part);
    else node.append(String(part));
  }
  return node;
}

function attributes(node, all) {
  for (const [name, value] of Object.entries(all)) {
    if (name.startsWith("on")) node.addEventListener(name.slice(2), value);
    else if (name in node && typeof value !== "string") node[name] = value;
    else if (value !== null && value !== undefined) node.setAttribute(name, value);
  }
}

export function rich(what, html) {
  const node = el(what);
  node.innerHTML = html;
  return node;
}

/** A button that cannot be pressed again while it works. */
export function button(label, work, options = {}) {
  const { kind = "", ...others } = options;
  const node = el(`button${kind && "." + kind}`, { type: "button", ...others }, label);
  node.addEventListener("click", async () => {
    node.disabled = true;
    try {
      await work();
    } catch (error) {
      say(error);
    } finally {
      node.disabled = false;
    }
  });
  return node;
}

let quiet;
/** Says something at the edge of the page; errors stay until the next one. */
export function say(what) {
  const place = document.getElementById("said");
  const wrong = what instanceof Error;
  place.className = wrong ? "wrong" : "fine";
  place.replaceChildren(wrong ? what.message : what);
  clearTimeout(quiet);
  if (!wrong) quiet = setTimeout(() => place.replaceChildren(), 6000);
}

export const badge = (tone, label) => el(`span.badge.${tone}`, label);

const VERDICTS = {
  proved: ["good", "proved"],
  refuted: ["bad", "refuted"],
  faulty: ["bad", "contract is wrong"],
  assumed: ["doubt", "assumed"],
  open: ["doubt", "rests on something open"],
  missing: ["doubt", "contract missing"],
  unmet: ["doubt", "not met, on purpose"],
  unknown: ["doubt", "no answer"],
  unsupported: ["doubt", "unsupported"],
  waiting: ["doubt", "waiting for a proof"],
  unchecked: ["doubt", "not checked"],
};
const APPROVALS = {
  approved: ["good", "approved"],
  own: ["doubt", "approved only by an author"],
  lapsed: ["doubt", "approval lapsed"],
  none: ["doubt", "not approved"],
};

/** How an item stands, in two words. A definition has nothing to prove. */
export function standing(item) {
  return el("span.standing",
    item.verdict && badge(...(VERDICTS[item.verdict] ?? ["doubt", item.verdict])),
    item.approval && badge(...(APPROVALS[item.approval] ?? ["doubt", item.approval])),
    item.changed && badge("draft", "your draft"));
}

export function code(source, label = "Source code") {
  const lines = source.text.split("\n");
  return el("div.source", { role: "group", "aria-label": label },
    el("pre.numbers", { "aria-hidden": "true" }, lines.map((_, i) => source.first + i).join("\n")),
    el("pre", el("code", source.text), source.cut && "\n…"));
}

function place(c) {
  return el("div.place",
    el("p", el("code", c.signature || c.place), " ", el("small", c.repo && `${c.repo}: `, c.place)),
    c.source ? code(c.source, c.place)
      : el("p.soft", "The text of this file has not been sent to the server."));
}

function samples(table) {
  if (!table?.rows.length) return null;
  const cell = (value) => el("td", value ?? el("em", "not specified"));
  return el("div.samples", el("h4", "Examples"), el("div.wide", el("table",
    el("thead", el("tr", table.head.map((name) => rich("th", name)))),
    el("tbody", table.rows.map((row) => el("tr", row.map(cell)))))));
}

export function mark(m) {
  return el(`div.mark.${m.tone}`, el("strong", m.label), m.lines.map((line) => el("p", line)));
}

/** A definition or contract with everything known about it. */
export function block(b, ...more) {
  if (b.gone) return el("section.formal", el("p.soft", "This item is no longer there."));
  const list = (lines) => el("ul", lines.map((line) => rich("li", line)));
  return el("section.formal", { id: b.item, "data-name": b.name },
    more,
    el("pre.spec", el("code", b.text)),
    el("div.english", el("h4", "In other words"), list(b.english),
      b.definitions.length > 0 && [el("p", "where"), list(b.definitions)]),
    samples(b.samples),
    b.code.length > 0 && el("div.live", el("h4", "The code"), b.code.map(place)),
    b.marks.map(mark));
}

/** Pairs the lines of two texts: [old, new], with null where one has none. */
export function pairs(old, now) {
  const [a, b] = [old.split("\n"), now.split("\n")];
  // Longest common subsequence; long texts are compared as a whole instead.
  if (a.length * b.length > 1e6) return [[old, null], [null, now]];
  const length = Array.from({ length: a.length + 1 }, () => new Uint32Array(b.length + 1));
  for (let i = a.length - 1; i >= 0; i--)
    for (let j = b.length - 1; j >= 0; j--)
      length[i][j] = a[i] === b[j]
        ? length[i + 1][j + 1] + 1 : Math.max(length[i + 1][j], length[i][j + 1]);
  const all = [];
  let [i, j, gone, come] = [0, 0, [], []];
  const flush = () => {
    for (let k = 0; k < Math.max(gone.length, come.length); k++)
      all.push([gone[k] ?? null, come[k] ?? null]);
    [gone, come] = [[], []];
  };
  while (i < a.length || j < b.length) {
    if (i < a.length && j < b.length && a[i] === b[j]) {
      flush();
      all.push([a[i++], b[j++]]);
    } else if (j >= b.length || (i < a.length && length[i + 1][j] >= length[i][j + 1])) {
      gone.push(a[i++]);
    } else {
      come.push(b[j++]);
    }
  }
  flush();
  return all;
}

/** Two texts beside each other. `null` stands for one that does not exist. */
export function beside(left, right, old, now) {
  const missing = (text) => text === null || text === undefined;
  const rows = missing(old) || missing(now)
    ? [[missing(old) ? null : old, missing(now) ? null : now]] : pairs(old, now);
  const cell = (text, other, side) => {
    const same = text === other;
    const kind = text === null ? "td.none" : same ? "td" : `td.${side}`;
    return el(kind, text === null ? "" : el("code", text));
  };
  return el("div.wide", el("table.beside",
    el("thead", el("tr", el("th", left), el("th", right))),
    el("tbody", rows.map(([a, b]) => el("tr", cell(a, b, "gone"), cell(b, a, "come"))))));
}

/** A text with the definitions it uses, as one text. */
export const whole = (w) => w && [w.text, ...w.definitions].join("\n\n");

/** An item of a chapter as text, or what can be said of the chapter itself. */
export const written = (side) => !side ? null
  : side.text ?? `(the chapter ${side.chapter}, with ${side.items} parts in some order)`;
