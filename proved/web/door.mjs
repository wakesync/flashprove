// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The verifier for client/check.mjs.
export { ask, CORES } from "./run.mjs";

// Adds the listed programs that lie beside this file, for the key among the files.
export async function served(list, files) {
  const facts = await new Blob([...files].filter(([name]) => /^kit\/.*facts$/.test(name)).map(x => x[1])).text();
  for (const [, name] of new TextDecoder().decode(list).matchAll(/ plan .* ([\w.]+)$/gm))
    for (const file of facts.includes(name.slice(0, 64)) ? ["plan", "weights.program", "safeguard.program", "batch.program"] : []) {
      const found = await fetch(new URL(`${name}/${file}`, import.meta.url));
      if (!found.ok) break;
      files.set(`fv-${name}/${file}`, await found.blob());
    }
}
