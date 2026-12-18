// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The page's check under node, with check.py's words and one folder from the provider. It keeps nothing, and lends the provider's tool as check.py does, but with --alone.
import { spawnSync } from "child_process";
import { existsSync, readFileSync, readdirSync } from "fs";
import { basename, join, relative } from "path";
import { parseArgs } from "util";
import { check, named } from "../client/check.mjs";
import { ask } from "../client/out/door.mjs";

const of = (type, names) => names.split(" ").map(name => [name, { type }]);
const { values, positionals } = parseArgs({ options: Object.fromEntries([...of("string", "requests committed abreast text programs"), ...of("boolean", "exact close show brief toy once kept unkept alone")]), allowPositionals: true });
const below = top => readdirSync(top, { recursive: true, withFileTypes: true }).filter(x => x.isFile()).map(x => join(x.parentPath, x.name)).map(path => [join(basename(top), relative(top, path)), path]);
const { requests, committed, abreast, alone, text, programs = join(import.meta.dirname, "../client/out"), ...flags } = values;
const read = name => readFileSync(new URL("../client/" + name, import.meta.url)), [road, wasm, list] = ["road.wasm", "out/fv.wasm", "out/programs.sums"].map(read);
const own = join(import.meta.dirname, "../verifier/target/release/verifier");
function tool(words, files) {
  const input = files.get(words.find(x => x.startsWith("made/"))), place = x => x.replace(/[^=]*$/, name => name.startsWith("made/") ? "-" : files.get(name) ?? name);
  const { status, stdout } = spawnSync(own, words.map(place), { input, encoding: "utf8" });
  return { code: status ?? -1, lines: (stdout ?? "").trimEnd().split("\n") };
}
async function run() {
  const files = named(below(positionals[0]), positionals.length > 1 ? below(positionals.at(-1)) : [], { pins: positionals.length == 3 && positionals[1], requests, committed }, flags.once, text ? below(text) : [], below(programs));
  return check({ road, proved: { ask, wasm, list }, tool: (flags.toy || flags.unkept) && !alone && existsSync(own) && tool }, files, flags, { notes: files.has("notes") ? readFileSync(files.get("notes"), "utf8") : "", keep() {} }, text => Buffer.from(text));
}
const { code, lines } = await run().catch(why => ({ code: 3, lines: ["NO VERDICT: " + why.message] }));
console.log(lines.join("\n"));
process.exitCode = code;
