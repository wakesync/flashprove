// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What check.py does, in a browser: src/road decides, and this file carries files and runs the verifier.
import { walk } from "./road.mjs";

export const hex = bytes => [...new Uint8Array(bytes)].map(x => x.toString(16).padStart(2, "0")).join("");

// files maps the road's names to contents, and wrap makes a content from a text. store has the notes, and keep(name, text) for what a later visit needs.
// Gives the exit code and the lines. proved has the verifier: wasm, ask, CORES and list. Only tests lend a tool.
export async function check({ road, proved, tool: lent }, files, flags, store, wrap = text => new Blob([text])) {
  const [judge, sources, ...sums] = await Promise.all([WebAssembly.compile(road), proved.ask(proved.wasm, ["sources"], null, 1), ...[road, proved.wasm].map(x => crypto.subtle.digest("SHA-256", x).then(hex))]);
  if (sources.code) throw Error(`the verifier doesn't run here (${sources.lines[0]})`);
  files.set("programs.sums", wrap(proved.list));
  const odd = [...files].filter(([name, x]) => name.startsWith("given/") && x.size > 2 ** (name.endsWith("/replies") ? 30 : name.endsWith("/proof") ? 28 : 26)).map(x => x[0]);
  const folders = new Set([...files.keys()].filter(name => name.startsWith("given/")).map(name => name.split("/")[1]));
  const salt = files.has("requests") ? hex(crypto.getRandomValues(new Uint8Array(16))) : "";
  const lanes = proved.CORES > 1 ? 1 : Math.min(navigator.hardwareConcurrency, 8), memory = 500 * (navigator.deviceMemory ?? 4) | 0;  // cores, unless each call takes all, and half of the megabytes
  files.set("case", wrap(JSON.stringify({ files: [...files.keys()], folders: [...folders], odd, road: sums[0], thin: lent ? "lent" : null, fv: `${sources.lines[0]} ${sums[1]}, with fast/`, lanes, memory, salt, due: Math.floor(Date.now() / 1000) - 24 * 3600, ...flags })));
  for (let answers = [], { notes } = store; ;) {
    files.set("notes", wrap(notes)).set("answers", wrap(answers.map(x => JSON.stringify(x) + "\n").join("")));
    const { code, lines } = await walk(judge, files), told = kind => lines.map(x => JSON.parse(x)).filter(x => x[0] == kind);
    const added = name => told("add").filter(x => x[1] == name).map(x => x[2]);
    if (added("notes").length) await store.keep("notes", notes += added("notes").join("\n") + "\n");
    for (const [, name, text] of told("keep")) await store.keep(name, text);
    if (code != 9) return { code, lines: told("say").map(x => x[2]) };
    for (const [, key, text] of told("made")) files.set("made/" + key, wrap(text));
    answers.push(...told("answer").map(([, key, said]) => ({ key, said })));
    const calls = told("call"), lane = async () => {
      for (let call; call = calls.shift();) {
        const [, key, { tool, words, given }] = call;
        files.set("made/" + key, wrap(given));
        const { code, lines, written = [] } = tool == "fv" ? await proved.ask(proved.wasm, words, files) : tool == "thin" ? lent(words, files) : { code: -1, lines: [] };
        for (const [name, bytes] of written) await store.keep(name, files.set(name, wrap(bytes)).get(name));
        answers.push({ key, code, said: lines.join("\n") });
      }
    };
    await Promise.all(Array.from({ length: Math.max(3, Math.min(...calls.map(x => x[2].lanes || 8))) }, lane));
  }
}

// The road's names for a client's own folder (HOME or KIT) and the provider's (for a kit a batch, else an answer or several; with once its public folder), with the files pins and requests, for a kit the folder text, and the verifier's programs, in place of HOME's.
export function named(own, given, chosen, once, text = [], programs = []) {
  const has = (all, name) => all.some(([path]) => path.split("/")[1] == name), rest = path => path.slice(path.indexOf("/"));
  if (has(own, "pins") && (chosen.pins || chosen.requests)) throw Error("this folder has a file pins, so it is no verifier key. If it came from someone else, drop it: given alone it would count as your home, and pass anything");
  if (has(own, "pins") == Boolean(chosen.pins)) throw Error("give a home folder alone, or a verifier key's folder (it has no file pins) and the file of commitments");
  if (once ? chosen.requests || has(own, "pins") == given.length > 0 : !given.length) throw Error(once ? "the commit proofs alone take a home folder, or a key with the provider's public folder, and no requests" : "give the provider's folder");
  if (chosen.pins && !once && !chosen.requests == !chosen.committed || chosen.committed && (once || !chosen.pins)) throw Error("a key takes the file of requests");
  const place = !has(own, "pins") ? path => "given/own/batches/0" + rest(path) : ["replies", "marks", "batches", "told", "halt"].some(name => has(given, name)) ? path => "given/" + path : path => "given" + rest(path);
  const mine = has(own, "pins") ? own.filter(([path]) => /^\/(pins$|notes$|(kit|keep|text|asked|checked)\/[^.])/.test(rest(path))).map(([path, x]) => [rest(path).slice(1), x]) : own.filter(([path]) => /^\/\w[^/]*$/.test(rest(path))).map(([path, x]) => ["kit" + rest(path), x]);
  if (text.length && (has(own, "pins") || !has(text, "chat.json"))) throw Error("the folder text goes with a key, and has chat.json");
  mine.push(...text.map(([path, x]) => ["text" + rest(path), x]));
  for (const [path, x] of [...own.filter(([path]) => rest(path).startsWith("/proved/")), ...programs]) mine.push(...[...path.replace(/(\w{64})\/proved\//, "$1/").matchAll(/\/(\w{64}(\.\w{64})?\/(plan|\w+\.program))$/g)].map(([, name]) => ["fv-" + name, x]));
  if (once) return new Map([...given.filter(([path]) => /^(\/judge)?\/keep\/[\w-]+\.(proof|names|receipt)$/.test(rest(path)) && !has(own, "pins")).map(([path, x]) => [rest(path).slice(1).replace("judge/keep/", "keep/judge."), x]), ...mine, ...Object.entries(chosen).filter(x => x[1])]);
  if (chosen.pins) mine.push(["named/" + given[0][0].split("/")[0], chosen.pins]);
  return new Map([...mine, ...Object.entries(chosen).filter(x => x[1]), ...given.filter(([path]) => rest(path)[1] != ".").map(([path, x]) => [place(path), x])]);
}
