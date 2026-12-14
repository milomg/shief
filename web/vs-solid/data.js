// A row's label, from the js-framework-benchmark words (as Examples/Bench.lean has them)
const adjectives = ["pretty", "large", "big", "small", "tall", "short", "long", "handsome", "plain", "quaint", "clean", "elegant",
  "easy", "angry", "crazy", "helpful", "mushy", "odd", "unsightly", "adorable", "important", "inexpensive", "cheap", "expensive", "fancy"];
const colours = ["red", "yellow", "blue", "green", "pink", "brown", "purple", "brown", "white", "black", "orange"];
const nouns = ["table", "chair", "house", "bbq", "desk", "car", "pony", "cookie", "sandwich", "burger", "pizza", "mouse", "keyboard"];
const pick = (xs) => xs[Math.round(Math.random() * 1000) % xs.length];
export const label = () => `${pick(adjectives)} ${pick(colours)} ${pick(nouns)}`;
