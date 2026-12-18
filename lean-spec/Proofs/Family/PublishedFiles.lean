-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Attached
import Sets.Bf1616K128K.Attached
import Sets.Bf16Alone.Attached
import Sets.Bf16Classifier.Attached
import Sets.Fastest.Attached
import Sets.FastestClassifier.Attached
import Sets.FastestQuiet.Attached
import Sets.Hidden.Attached
import Sets.Hidden128K.Attached
import Sets.Hidden8K.Attached
import Sets.HiddenBf16.Attached
import Proofs.Stated.Published
import Proofs.Tools.Source

/-! The data files of the published classes, name by name. -/

open Statements Sets in
theorem Statements.Published.filed (n : Published) : (∃ code ∈ printText n.claim.definition, fileDigest ("spec 3 whole\n" ++ code) = n.digest) ∧ ∃ files, Spec.HasFiles ⟨n.claim.definition, n.claim.contents, []⟩ files := by
  have k {s c f A d} (e : attachFiles s f = some ⟨s, c, []⟩) (w : s.text.toOption = some A) (h : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = d) {s' c' d'} (is : (s', c', d') = (s, c, d)) :
      (∃ code ∈ printText s', fileDigest ("spec 3 whole\n" ++ code) = d') ∧ ∃ f, Spec.HasFiles ⟨s', c', []⟩ f := by
    cases is; exact ⟨⟨A, w, (Proofs.Tools.digest_eq _).trans h⟩, _, (Proofs.Tools.attach_ok e).1.2.2.2⟩
  exact match n with
  | fastest => k Fastest.attached Sets.Fastest.whole Fastest.digest rfl
  | fastestPacked => k Fastest.attached Sets.Fastest.whole Fastest.digest rfl
  | fastestQuiet => k FastestQuiet.attached Sets.FastestQuiet.whole FastestQuiet.digest rfl
  | fastestClassifier => k FastestClassifier.attached Sets.FastestClassifier.whole FastestClassifier.digest rfl
  | fastest8K => k Fastest.attached Sets.Fastest.whole Fastest.digest rfl
  | fastest8KPacked => k Fastest.attached Sets.Fastest.whole Fastest.digest rfl
  | fastest8KClassifier => k FastestClassifier.attached Sets.FastestClassifier.whole FastestClassifier.digest rfl
  | fastest256K => k Fastest.attached Sets.Fastest.whole Fastest.digest rfl
  | bf16 => k Bf16.attached Sets.Bf16.whole Bf16.digest rfl
  | bf16Packed => k Bf16.attached Sets.Bf16.whole Bf16.digest rfl
  | bf16Classifier => k Bf16Classifier.attached Sets.Bf16Classifier.whole Bf16Classifier.digest rfl
  | bf168K => k Bf16.attached Sets.Bf16.whole Bf16.digest rfl
  | bf168KPacked => k Bf16.attached Sets.Bf16.whole Bf16.digest rfl
  | bf164KClassifier => k Bf16Classifier.attached Sets.Bf16Classifier.whole Bf16Classifier.digest rfl
  | bf1616K128KTotals => k Bf1616K128K.attached Sets.Bf1616K128K.whole Bf1616K128K.digest rfl
  | bf1616K128K => k Bf1616K128K.attached Sets.Bf1616K128K.whole Bf1616K128K.digest rfl
  | bf16Alone => k Bf16Alone.attached Sets.Bf16Alone.whole Bf16Alone.digest rfl
  | bf168KAlone => k Bf16Alone.attached Sets.Bf16Alone.whole Bf16Alone.digest rfl
  | hiddenBf16 => k HiddenBf16.attached Sets.HiddenBf16.whole HiddenBf16.digest rfl
  | hiddenBf168K => k HiddenBf16.attached Sets.HiddenBf16.whole HiddenBf16.digest rfl
  | hidden => k Hidden.attached Sets.Hidden.whole Hidden.digest rfl
  | hidden8K => k Hidden8K.attached Sets.Hidden8K.whole Hidden8K.digest rfl
  | hidden128K => k Hidden128K.attached Sets.Hidden128K.whole Hidden128K.digest rfl
theorem Bridged.publishedContentsAreOfFiles : delta% Statements.Stated.publishedContentsAreOfFiles := fun n =>
  let ⟨⟨code, m, a⟩, f, h⟩ := n.filed; have k := Proved.canonicalTextFixesSpec.1
  ⟨⟨code, m, fun _ m' => Option.some.inj ((k _ _ m').symm.trans (k _ _ m)), a⟩, ⟨f, h.1⟩, h.2.1 _ (.inl rfl), h.2.2⟩
