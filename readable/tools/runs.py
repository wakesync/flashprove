#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# python3 tools/runs.py SET ..: called by build.sh; writes Sets/SET/Run/ and Sets/SET/Expands.lean in out/written, in which Lean's kernel runs the text.
import subprocess, sys
from pathlib import Path
# For each key the number of files of checks; the most places that a batch reads; whether the set has a safeguard proof of its own.
SETS = {'Fastest': ([23], 54, 1), 'FastestQuiet': ([23], 54, 0), 'FastestPacked': ([23], 54, 0), 'FastestClassifier': ([23], 54, 1),
        'Fastest8K': ([23] * 4, 54, 0), 'Fastest8KPacked': ([23] * 4, 54, 0), 'Fastest8KClassifier': ([23] * 4, 54, 1),
        'Fastest256K': ([29, 31, 37, 47, 79], 55, 0)}
PLACES = 'fun g => bif g then (1044480, 46, 46) else (1044480, 55, 55)'
def named(table): return [(s, table[s]) for s in sys.argv[1:] if s in table]
def write(set, name, imports, text):
    p = Path(f'out/written/Sets/{set}/{name}.lean'); p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text('-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n/- Written by tools/runs.py. -/\n' + ''.join(f'import {m}\n' for m in imports) + text)
def run(set, name, key, program, n):
    full = f'Sets.{set}.Run.{name}'; long = set == 'Fastest256K'; plan = f'Fastest256K.plan{16 << key}'; m = '(' + key * '.tail _ <| ' + '.head _)'
    facts = (f'def {full}.Marking : Prop := _root_.{plan}.marking _root_.Fastest.Z = true\nopen _root_.Fastest in\ndef {full}.Timed : Prop := ∀ M : Readable.Model, '
             f'M.settings = {{ Z with layers := Z.layers.mapIdx (_root_.{plan}.layers[·]!.block ·) }} → @Readable.Model.Long.timed M _root_.{plan} = true\n')
    proofs = (f'theorem {full}.marking : Marking := by have := List.all_eq_true.1 _root_.Fastest256K.marking _ {m}; dsimp only at this; unfold Marking; exact this\n'
              f'theorem {full}.timed : Timed := fun M e => by have := _root_.Fastest256K.timed {m} M; dsimp only at this; exact (this e).1\n')
    write(set, f'Run/{name}Cut', ['Sets.Fastest.Run.Fine', f'Sets.{set}.Inputs'], long * facts +
      f'#cut {full} (Sets.{set}.inputs {key}) "{program}" Sets.Fastest.Run.Fine Sets.Fastest.Run.Stretch{long * f" {full}.Marking {full}.Timed"}\n')
    for i in range(n): write(set, f'Run/{name}Check{i:02}', [full + 'Cut'], f'#prove {full} {i} / {n}\n')
    write(set, f'Run/{name}Gives', ['Sets.Fastest.Stretch'] + long * ['Sets.Fastest256K.Timed'] + [f'{full}Check{i:02}' for i in range(n)],
      long * proofs + f'#conclude {full} Fastest.ok Fastest.stretch{long * f" {full}.marking {full}.timed"}\n')
    return full
if named(SETS): write('Fastest', 'Run/Fine', ['Run.Texts', 'Sets.Fastest.Data'], 'open Fastest\ndef Sets.Fastest.Run.Fine : Prop := Z.ok = true\n'
  'def Sets.Fastest.Run.Stretch : Prop := ∀ M : Readable.Model, M.settings.cos = Z.cos → M.settings.sin = Z.sin → @Readable.Model.stretch M = 2049\n')
for set, (keys, most, own) in named(SETS):
    weights = [run('Fastest', 'Ranges', 0, 'ranges', 23), run('Fastest', 'Link', 0, 'link', 1)]
    twin = [run('Fastest', 'Twin', 0, 'twin', 1), run('Fastest', 'Root', 0, 'root', 1)]
    guard = [run(set if own else 'Fastest', n, 0, p, 1) for n, p in [('Guard', 'guard'), ('GuardLink', 'guard-link')]]
    first = 4 if set == 'Fastest256K' else 0  # the key that reads most
    head = f'open Readable Readable.Kernel\nnamespace Sets.{set}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option linter.defProp false\n'
    for i, n in enumerate(keys):
        all = [run(set, f'Batch{i}', i, 'proof', n)] + weights + guard
        write(set, f'Run/Key{i}', ['Run.Keys'] + [m + 'Gives' for m in all + (set == 'Fastest') * twin], head +
          f'def Run.keyed{i} := keyed_model (x := inputs {i}) (M := {all[0]}.model) (by kern) {" ".join(m + ".gives" for m in all)} ⟨by kern, by kern, by kern, by kern⟩ (by kern)\n'
          f'theorem Run.expands{i} (passes) : ∃ K, Readable.key (inputs {i}) passes = .ok K ∧ K.tested (inputs {i}) {most} ({PLACES}) {str(i == first).lower()} := keyed{i}.tested (by by_kernel) passes\n' + (set == 'Fastest') *
          (f'theorem twinExpands (passes) : ∃ K J, Readable.key (inputs {i}) passes = .ok K ∧ twinKey (inputs {i}) K.weights (2 ^ 32) (inputs {i}).choices = .ok J ∧ (J.small ∧ 18990 ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare :=\n'
          f'  twin_model Run.keyed0 {twin[0]}.gives {twin[1]}.gives ⟨by kern, by kern⟩ ⟨by kern, by kern⟩ (by by_kernel) passes\n') + f'end Sets.{set}\n')
    write(set, 'Expands', [f'Sets.{set}.Run.Key{i}' for i in range(len(keys))], f'open Readable\nnamespace Sets.{set}\ndef most : ℕ := {most}\ndef places : Bool → ℕ × ℕ × ℕ := {PLACES}\n'
      f'theorem expands : ∀ i passes, ∃ K, Readable.key (inputs i) passes = .ok K ∧ K.tested (inputs i) most places (i = {first})\n' + ''.join(f'  | {i} => Run.expands{i}\n' for i in range(len(keys))) + f'end Sets.{set}\n')
# In bf16: the files of checks of each key, and the sets whose programs for weights and safeguard it shares.
FLOATS = {'Bf16Alone': ([61], 'Alone', 'Alone'), 'Bf168KAlone': ([61] * 4, 'Alone', 'Alone'), 'Bf16': ([61], '', ''), 'Bf16Packed': ([61], '', ''),
          'Bf168K': ([61] * 4, '', ''), 'Bf168KPacked': ([61] * 4, '', ''), 'Bf16Classifier': ([61], '', 'Classifier'), 'Bf164KClassifier': ([61] * 3, '', 'Classifier'),
          'Bf1616K128K': ([290] * 4 + [150] * 4, '', '')}
PLACES = 'fun g => bif g then (1044480, 46, 46) else (1044480, 101, 101)'
CLEAR = '⟨by kern, rfl, rfl, rfl⟩'
def floats(set, name, key, program, n):
    full = f'Sets.{set}.Run.{name}'
    if program == 'advice': write(set, f'Run/{name}Cut', ['Run.AdviceChain', f'Sets.{set}.Run.Copies'] if set == 'Bf1616K128K' else ['Run.Advice', f'Sets.{set}.Inputs'], f'#cut_advice {full} (Sets.{set}.inputs {key})\n')
    elif set == 'Bf1616K128K': write(set, f'Run/{name}Cut', ['Run.Chain', f'Sets.{set}.Run.Copies'], f'#cut_chain {full} (Sets.{set}.inputs {key})\n')
    else: write(set, f'Run/{name}Cut', ['Run.Floats', f'Sets.{set}.Inputs'], f'#cut_floats {full} (Sets.{set}.inputs {key}) "{program}"\n')
    for i in range(n): write(set, f'Run/{name}Check{i:02}', [full + 'Cut'], f'#prove {full} {i} / {n}\n')
    write(set, f'Run/{name}Gives', [f'{full}Check{i:02}' for i in range(n)], f'#conclude {full}\n')
    return full
totals = 'Bf1616K128KTotals' in sys.argv; alone = totals and 'Bf1616K128K' not in sys.argv  # The totals are the first four keys.
if totals or 'Bf1616K128K' in sys.argv: write('Bf1616K128K', 'Run/Copies', ['Run.ChainCopies', 'Sets.Bf1616K128K.Inputs'], 'set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 1000000 in\n'
  'run_meta Readable.Kernel.copies [``Sets.Bf1616K128K.inputs]\n')
for set, (keys, model, safeguard) in named(FLOATS) + alone * [('Bf1616K128K', (FLOATS['Bf1616K128K'][0][:4], '', ''))]:
    long = set == 'Bf1616K128K'; most = 52 + long
    head = f'open Readable Readable.Kernel\nnamespace Sets.{set}\n' + long * 'set_option Elab.async false\n' + 'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.defProp false\n'
    once = [floats('Bf16' + model, 'Ranges', 0, 'ranges', 24), floats('Bf16' + model, 'Link', 0, 'link', 1),
            floats('Bf16' + safeguard, 'Guard', 0, 'guard', 1), floats('Bf16' + safeguard, 'GuardLink', 0, 'guard-link', 1)]
    twin = [floats(set, 'Twin', 0, 'twin', 1), floats(set, 'Root', 0, 'root', 1)] if set == 'Bf16' + model else []; two = '⟨by kern, by kern⟩'
    for i, n in enumerate(keys):
        all = [floats(set, f'Batch{i}', i, 'proof', n)] + once; gauge = floats(set, f'Advice{i}', i, 'advice', {290: 151, 150: 97}.get(n, n))
        parts = [f'Hides{i}{j}' for j in range(6 * long)]
        for j, h in enumerate(parts): write(set, 'Run/' + h, ['Run.Hides'] + [m + 'Cut' for m in all], head +
          f'theorem Run.{h} : Passes (batchTest 1044480 {j}) ({", ".join(m + ".program" for m in all)}) := by by_kernel\nend Sets.{set}\n')
        test = f'apart (by by_kernel) 1044480 (by kern) (fun j _ => by interval_cases j; exacts [{", ".join(parts)}])' if long else 'tested (by by_kernel)'
        write(set, f'Run/Key{i}', ['Run.FloatKeys'] + [f'Sets.{set}.Run.{h}' for h in parts] + [m + 'Gives' for m in all + twin + [gauge]], head +
          f'def Run.keyed{i} := keyed_floats (x := inputs {i}) (M := {all[0]}.model{long * ".toBfloat"}) (by kern) {" ".join(m + ".gives" for m in all)} ⟨{two}, {two}, by kern, by kern⟩\n  ({gauge}.gives.{"far" if long else "plain"} {all[0]}.gives {CLEAR})\n'
          f'theorem Run.expands{i} (passes) : ∃ K, Readable.key (inputs {i}) passes = .ok K ∧ K.tested (inputs {i}) {most} ({PLACES}) {str(i == 0).lower()} := keyed{i}.{test} passes\n' + (
          f'theorem twinExpands (passes) : ∃ K J, Readable.key (inputs 0) passes = .ok K ∧ twinKey (inputs 0) K.weights (2 ^ 32) (inputs 0).choices = .ok J ∧ (J.small ∧ 10341 ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare :=\n'
          f'  twin_floats _ Run.keyed0 {twin[0]}.gives {twin[1]}.gives ⟨{two}, {two}⟩ {two} (by by_kernel) passes\n' if twin else '') + f'end Sets.{set}\n')
    if set in sys.argv: write(set, 'Expands', [f'Sets.{set}.Run.Key{i}' for i in range(len(keys))], f'open Readable\nnamespace Sets.{set}\ndef most : ℕ := {most}\ndef places : Bool → ℕ × ℕ × ℕ := {PLACES}\n'
      f'theorem expands : ∀ i passes, ∃ K, Readable.key (inputs i) passes = .ok K ∧ K.tested (inputs i) most places (i = 0)\n' + ''.join(f'  | {i} => Run.expands{i}\n' for i in range(len(keys))) + f'end Sets.{set}\n')
if totals: write('Bf1616K128KTotals', 'Expands', [f'Sets.Bf1616K128K.Run.Key{i}' for i in range(4)], 'open Readable Sets.Bf1616K128K\n'
  'theorem Sets.Bf1616K128KTotals.expands : ∀ i : Fin 4, let x := inputs (i.castLE (by decide)); ∀ passes, ∃ K, Readable.key x passes = .ok K ∧\n'
  f'    K.tested x 53 ({PLACES}) (i = 0)\n' + ''.join(f'  | {i} => Run.expands{i}\n' for i in range(4)))
# The function with all kinds, in bf16.
MIXED_PLACES = 'fun g => bif g then (1044480, 46, 46) else (1044480, 131, 131)'
MIXED = {'HiddenBf16': ([113], 59, 0), 'HiddenBf168K': ([113] * 4, 59, 0)}
for set, (keys, most, first) in named(MIXED):
    once = [floats('HiddenBf16', n, 0, p, k) for n, p, k in [('Ranges', 'ranges', 47), ('Link', 'link', 1), ('Guard', 'guard', 1), ('GuardLink', 'guard-link', 1)]]
    twin = [floats('HiddenBf16', 'Twin', 0, 'twin', 1), floats('HiddenBf16', 'Root', 0, 'root', 1)]
    head = f'open Readable Readable.Kernel\nnamespace Sets.{set}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.defProp false\n'
    for i, n in enumerate(keys):
        all = [floats(set, f'Batch{i}', i, 'proof', n)] + once; gauge = floats(set, f'Advice{i}', i, 'advice', n); own = set == 'HiddenBf16'
        write(set, f'Run/Key{i}', ['Run.Mixed'] + [m + 'Gives' for m in all + own * twin + [gauge]], head +
          f'def Run.keyed{i} := keyed_mixed (x := inputs {i}) (M := {all[0]}.model) (by kern) {" ".join(m + ".gives" for m in all)}\n'
          f'  ⟨⟨by kern, by kern⟩, ⟨by kern, by kern⟩, ⟨by kern, by kern⟩, by kern, by kern⟩ ({gauge}.gives.mixed {all[0]}.gives {CLEAR})\n'
          f'theorem Run.expands{i} (passes) : ∃ K, Readable.key (inputs {i}) passes = .ok K ∧ K.tested (inputs {i}) {most} ({MIXED_PLACES}) {str(i == first).lower()} := keyed{i}.tested (by by_kernel) passes\n' + own *
          ('theorem twinExpands (passes) : ∃ K J, Readable.key (inputs 0) passes = .ok K ∧ twinKey (inputs 0) K.weights (2 ^ 32) (inputs 0).choices = .ok J ∧ (J.small ∧ 7973 ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare :=\n'
          f'  Run.keyed0.twin {twin[0]}.gives {twin[1]}.gives ⟨by kern, by kern⟩ (by by_kernel) passes\n') + f'end Sets.{set}\n')
    write(set, 'Expands', [f'Sets.{set}.Run.Key{i}' for i in range(len(keys))], f'open Readable\nnamespace Sets.{set}\ndef most : ℕ := {most}\ndef places : Bool → ℕ × ℕ × ℕ := {MIXED_PLACES}\n'
      f'theorem expands : ∀ i passes, ∃ K, Readable.key (inputs i) passes = .ok K ∧ K.tested (inputs i) most places (i = {first})\n' + ''.join(f'  | {i} => Run.expands{i}\n' for i in range(len(keys))) + f'end Sets.{set}\n')
subprocess.run([sys.executable, '-I', 'tools/class_runs.py', *sys.argv[1:]], check=True)
