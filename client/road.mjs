// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The road in a browser or under node, in a worker that runs this file.
const node = globalThis.process?.getBuiltinModule, threads = node?.("worker_threads") ?? globalThis;
const parent = node ? threads.parentPort : globalThis.WorkerGlobalScope && self;
const listen = (port, hear) => node ? port.on("message", hear) : port.onmessage = event => hear(event.data);

const hired = new Set();

// As in ../proved/web/run.mjs.
function room(maximum = 2 ** 15) {
  try {
    return new WebAssembly.Memory({ initial: 2 ** 13, maximum, shared: true });
  } catch (why) {
    if (maximum == 2 ** 13) throw why;
    return room(maximum / 2);
  }
}

// Takes the compiled module and a map from names to Blobs, or under node to paths or bytes. Gives the exit code and the lines.
export function walk(module, files, memory) {
  const worker = new threads.Worker(new URL(import.meta.url), { type: "module" });
  hired.add(worker);
  return new Promise((resolve, reject) => {
    listen(worker, resolve);
    node ? worker.on("error", reject) : worker.onerror = reject;
    worker.postMessage({ module, files, memory });
  }).finally(() => (hired.delete(worker), worker.terminate()))
    .catch(why => memory || !globalThis.crossOriginIsolated ? Promise.reject(why) : walk(module, files, room()));
}

if (parent) parent.onmessageerror = () => { throw Error("a message didn't arrive"); };
parent && listen(parent, ({ module, files, memory = room() }) => {
  const lines = [];
  const bytes = (at, n) => (at + n > memory.buffer.byteLength && memory.grow(0), new Uint8Array(memory.buffer, at, n));
  const text = (at, n) => new TextDecoder().decode(bytes(at, n).slice());
  const load = node?.("fs").readFileSync ?? (blob => new Uint8Array(new FileReaderSync().readAsArrayBuffer(blob)));
  const read = (name, x = files.get(name)) => x instanceof Uint8Array ? x : load(x);
  let file;
  const host = {
    find(at, n) {
      try { file = n ? read(text(at, n)) : new Uint8Array(); } catch { return -1; }
      if (file.length >= 2 ** 30) throw Error("a file is too large for a browser");
      return file.length;
    },
    fetch: at => bytes(at, file.length).set(file),
    print: (at, n) => lines.push(text(at, n)),
    exit(code) { throw parent.postMessage({ code, lines }), host; },
  };
  const wasi = new Proxy({
    random_get: (at, n) => bytes(at, n).set(crypto.getRandomValues(new Uint8Array(n))),
    environ_sizes_get: (...places) => places.forEach(at => bytes(at, 4).fill(0)),
    fd_write() { throw Error("the road broke off, most likely for want of memory"); },
  }, { get: (known, name) => known[name] ?? (() => { throw Error(`the road has no ${name} here`); }) });
  try {
    new WebAssembly.Instance(module, { env: { memory }, host, wasi, wasi_snapshot_preview1: wasi }).exports._start();
  } catch (thrown) {
    if (thrown !== host) throw thrown;
  }
});
