#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# python3 tools/class_runs.py SET ..: called by runs.py; writes Sets/Hidden*/Run/ and Expands.lean in out/written, in which Lean's kernel runs the text of the classes in integers.
import sys
from collections import Counter
from pathlib import Path
# Namespace of the constants; for each key its choices, slots, spans and chunks; the most places that a batch reads; the key that reads them.
SETS = {'Hidden': ('Hidden', [('proof', 36, 32, 0)], 54, 0), 'Hidden8K': ('Hidden8', [('to1K', 36, 32, 0), ('to4K', 6, 128, 0), ('to8K', 2, 256, 0)], 54, 0),
        'Hidden128K': ('Hidden128', [(f'to{8 * n}K', 2, 256, n) for n in (2, 4, 8, 16)], 54, 0)}
SETS = {s: SETS[s] for s in sys.argv[1:] if s in SETS}
if not SETS: sys.exit()
PLACES, PROOFS = 'Hidden.places', 18990
FACTS = ''.join(' Readable.Kernel.' + n for n in 'inRounds sorted onWords onTensors onTrees'.split())
GAUGED = FACTS + ''.join(' Readable.Kernel.Gauged.' + n for n in 'onWords onTensors onTrees'.split())
def write(set, name, imports, text):
    p = Path(f'out/written/Sets/{set}/{name}.lean'); p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text('-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n/- Written by tools/class_runs.py. -/\n' + ''.join(f'import {m}\n' for m in imports) + text)
def numbers(set, i): return [w for w in Path(f'Sets/{set}/Inputs.lean').read_text().split(f'| {i} =>')[1].split() if w.isalnum() and w[0].isdigit()][:2]
H = 'Sets.Hidden.Run.'
plain = [('Link', 'frame', 'linkText frame', 'link'), ('Guard', 'outline', '@guardProof outline 24', 'guard'), ('GuardLink', 'outline', 'linkText (@guardFrame outline)', 'guardLink'),
         ('Twin', 'frame', 'twinText frame (2 ^ 32)', 'twin'), ('Root', 'frame', 'linkText { frame with n := 2 ^ 32 }', 'link')]
write('Hidden', 'Run/Plain', ['Run.ClassKeys', 'Sets.Hidden.Common'], '''open Readable
namespace Sets.Hidden.Run
def frame : Frame := ⟨8, 2 ^ 32, 2 ^ 20, 2 ^ 28, [2, 3, 1] ++ .replicate 24 16 ++ [3, 1], 1⟩
@[reducible] def outline : Outline :=
  { terms := ⟨{ question := 28, marked := true, strict := true, anchored := true, start := some 262143 }, 262144, 0, 0⟩, cards := 8, slots := 0, spans := 0, layers := 48
    channels := Menu.allChannels, embeddingLines := Model.cutLines (2 ^ 18) 8 11, spanAxes := [] }
''' + ''.join(f'#cut_plain {H}{n} {a} ({t}) Sets.Hidden.{c}\n#prove {H}{n} 0 / 1\n#conclude {H}{n}\n' for n, a, t, c in plain) + 'end Sets.Hidden.Run\n')
FIRST = {'far': 97, 'gauge': 91}  # The check of the first stage, for long requests.
def long(set, choices):
    lines = [l.split() for l in Path(f'Sets/{set}/choices/{choices}').read_text().splitlines()]; count = Counter(l[0] for l in lines)
    return [i for i, l in enumerate(l for l in lines if l[0] == 'descent') if count['script' + l[1]] > 2200]
def run(set, name, i, text, choices, FILES):
    full = f'Sets.{set}.Run.{name}'; K = f'Sets.{set}.Run.kind{i}'
    for cut, part, lib in [('far', '', 'Run.Far') if FILES > 191 else ('class', '', 'Run.Classes') if FILES > 97 else ('commit', '', 'Run.Commit'), ('gauge', 'Gauge', 'Run.Gauges') if FILES > 97 else ('gauged', 'Gauge', 'Run.GaugeCommit')]:
        names = 'reopened proved lowered closed claimed onTensors' if FILES == 97 else 'onPieces' * (cut != 'class')
        facts = {'commit': ' Readable.Kernel.dropped', 'gauged': '', 'gauge': GAUGED}.get(cut, FACTS) + ''.join(f' Readable.Kernel.{"Gauged." * (part != "")}{n}' for n in names.split())
        write(set, f'Run/{name}{part}Cut', [lib, f'Sets.{set}.Run.Kinds'], f'open Readable.Kernel\n#cut_{cut} {full}{part} {K} ({text(K)}) Sets.{set}.{choices}\n')
        for j in range(FILES): write(set, f'Run/{name}{part}Check{j:03}', [f'{full}{part}Cut'], f'#prove {full}{part} {j} / {FILES}{facts}\n')
        for j in [FIRST[cut] + s for s in long(set, choices)] if FILES > 191 else []:
            write(set, f'Run/{name}{part}Fine{j:03}', ['Run.Parts', f'{full}{part}Cut'], f'#refine {full}{part} {j}\n')
            for k in range(5): write(set, f'Run/{name}{part}Check{j:03}Part{k}', [f'{full}{part}Fine{j:03}'], f'#prove {full}{part}.Check{j} {k} / 5\n')
            write(set, f'Run/{name}{part}Check{j:03}', [f'{full}{part}Check{j:03}Part{k}' for k in range(5)], f'#close {full}{part} {j} / {FILES}{facts}\n')
        write(set, f'Run/{name}{part}Gives', [f'{full}{part}Check{j:03}' for j in range(FILES)], f'#conclude {full}{part}{facts}\n')
    return full
for set, (ns, keys, most, first) in SETS.items():
    write(set, 'Run/Kinds', [f'Sets.{set}.{m}' for m in ['Choices', 'Once', 'Terms']], f'namespace Sets.{set}.Run\n' + ''.join(
      f'def kind{i} : Readable.Menu.Class := {{ _root_.{ns}.onceClass with terms := terms {i}, slots := {a}, spans := {b}, chunks := {c} }}\n' for i, (_, a, b, c) in enumerate(keys)) + f'end Sets.{set}.Run\n')
    ranges = run(set, 'Ranges', 0, lambda K: f'commits {K}.once (shapesOf {K}) _root_.{ns}.P.lines {numbers(set, 0)[1]}', 'ranges', 97)
    head = f'open Readable Readable.Kernel\nnamespace Sets.{set}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.defProp false\n'
    for i, key in enumerate(keys):
        batch = run(set, f'Batch{i}', i, lambda K: f'{K}.batch (shapesOf {K}) 23 {numbers(set, i)[0]}', key[0], 191 + 10 * key[3])
        T = f'(inputs {i}) (framed {batch}.model {H}Link.model)'; forms = ['program', 'direct']
        tests = [f'keyTest {T} {most} {PLACES} {str(i == first).lower()}) ({batch}.{a}, {ranges}.{b}, {H}Link.program, {H}Guard.program, {H}GuardLink.program' for a in forms for b in forms]
        tests += [f'rootTest {T} (2 ^ 32) {PROOFS}) ({ranges}.{b}, {H}Link.program, {H}Twin.program, {H}Root.program' for b in forms if i == first]
        for j, t in enumerate(tests): write(set, f'Run/Test{i}{j}', [H + 'Plain', f'Sets.{set}.Inputs', batch + 'Cut', ranges + 'Cut'], head + f'theorem Run.test{i}{j} : Passes ({t}) := by by_kernel\nend Sets.{set}\n')
        write(set, f'Run/Key{i}', [f'Sets.{set}.Shaped'] + [f'Sets.{set}.Run.Test{i}{j}' for j in range(len(tests))] + [m + p + 'Gives' for m in (batch, ranges) for p in ('', 'Gauge')], head +
          f'def Run.keyed{i} := classed (x := inputs {i}) (C := {batch}.model) (lines := _root_.{ns}.P.lines) (by kern) shaped\n'
          f'  ({batch}.gives.yields (batch_clear {batch}Gauge.gives)) ({ranges}.gives.yields (commit_clear {ranges}Gauge.gives))\n'
          f'  {H}Link.gives {H}Guard.gives {H}GuardLink.gives ⟨by kern, by kern, by kern⟩\n'
          f'theorem Run.expands{i} (passes) : ∃ K, Readable.key (inputs {i}) passes = .ok K ∧ K.tested (inputs {i}) {most} {PLACES} {str(i == first).lower()} :=\n'
          f'  keyed{i}.tested rfl ⟨⟨test{i}0, test{i}1⟩, test{i}2, test{i}3⟩ passes\n' + (i == first) *
          (f'theorem twinExpands (passes) : ∃ K J, Readable.key (inputs {i}) passes = .ok K ∧ twinKey (inputs {i}) K.weights (2 ^ 32) (inputs {i}).choices = .ok J ∧ (J.small ∧ {PROOFS} ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare :=\n'
          f'  Run.keyed{i}.twin {H}Twin.gives {H}Root.gives ⟨by kern, by kern⟩ ⟨Run.test{i}4, Run.test{i}5⟩ passes\n') + f'end Sets.{set}\n')
    write(set, 'Expands', [f'Sets.{set}.Run.Key{i}' for i in range(len(keys))], f'open Readable\nnamespace Sets.{set}\n'
      f'theorem expands : ∀ i passes, ∃ K, Readable.key (inputs i) passes = .ok K ∧ K.tested (inputs i) {most} {PLACES} (i = {first})\n' + ''.join(f'  | {i} => Run.expands{i}\n' for i in range(len(keys))) + f'end Sets.{set}\n')
