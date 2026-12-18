-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.DeriveSound
import Proofs.Extra.CallsFiles
import Proofs.Extra.CallsStore
import Proofs.Goals.ExtraCalls

/-! A result that is stored with a spec is that of public parameters. -/

open scoped Classical Proofs.Conditions
open Statements KL.Entry Proofs.Picked Proofs.Front Proofs.Core Proofs.Calls

/-- A spec with a decoding rule isn't a judge's. -/
theorem Proofs.Calls.not_judging {s : KL.Dsl.Spec} (h : s.inner.decoding.score.isSome) : s.judging = none := by
  unfold KL.Dsl.Spec.judging; split; swap; · rfl
  rename_i block e
  unfold KL.Dsl.Constraints.judge; split; swap; · rfl
  rename_i a x items judges
  obtain ⟨n, v⟩ := a
  have read : KL.Dsl.Judge.read v ≠ none := fun k => by simp [KL.Dsl.Constraints.judges, items, k] at judges
  simp [KL.Dsl.Spec.decoding, KL.Dsl.Spec.ofKind, KL.Dsl.Spec.inner, e, KL.Dsl.Constraints.inner, items, read] at h

theorem Proofs.Calls.attached_contents {text files s} (own : Statements.attachFiles text files = some s) : s.contents = KL.Dsl.readFiles files := by
  unfold Statements.attachFiles at own
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 own
  cases e; rfl

attribute [local irreducible] keep keepNamed keptSealedAll sealingAll sealableAll KL.Hash.blake KL.Dsl.Inputs.ties Statements.attachFiles in
theorem Proofs.Calls.stores (pp : SeparatedParameters flashProveChecker flashProveTranslator) (files : KL.Dsl.Files) (text : String) (build : ℕ)
    (own : pp.spec ∈ (Statements.parseTexts files.texts).bind (Statements.attachFiles · files.data)) {fields} (par : KL.Dsl.readProtocol text = .ok fields)
    (is : pp.parameters.value = .node "protocol" fields) (data : pp.description.data = files.data) (i) : let S := flashProveCachingVerifier build
    ∃ first cached, first ∈ S.cacheDescription pp.description i files text ∧ cached ∈ S.cacheKeys pp.description i first := by
  obtain ⟨_, -, ⟨-, tie, -⟩, each, -⟩ := check_gives pp.passes
  obtain ⟨a, u, b, v⟩ := Store.both (each (.ofNat _ i)).1 (fun a m => by simpa only [descriptionCacheSize, Option.mem_def.1 m, Option.elim_some] using (each (.ofNat _ i)).2.2) (Versions.digits build)
  obtain ⟨key, m, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 (of_decide_eq_true tie).2.2 (.ofNat _ i) (List.mem_finRange _))
  obtain ⟨tokens, k⟩ := of_decide_eq_true k
  obtain ⟨t, e, k⟩ := (Option.any_eq_true ..).1 k
  obtain ⟨spec, parses, own⟩ := Option.bind_eq_some_iff.1 own
  obtain rfl : spec = pp.spec.toSpec := (attached own).symm
  have all : KL.Dsl.inputsOf files text = ((pp.parameters.value.field "keys").items.map (⟨pp.spec.toSpec, pp.parameters.value, ·, pp.description.data, none⟩)) := by
    have : KL.Dsl.readSpec files = .ok pp.spec.toSpec := by
      unfold Statements.parseTexts at parses; unfold KL.Dsl.readSpec; revert parses; cases KL.Dsl.readWritten files.texts <;> rintro ⟨⟩; rfl
    rw [KL.Dsl.inputsOf, KL.Dsl.readTied, this, par, is, data]; rfl
  generalize r : pp.description.raw (.ofNat _ i) = raw at *
  obtain ⟨x, tied⟩ : ∃ x, KL.Dsl.tiedKey raw.pin raw.texts t files text = some x := by
    unfold KL.Dsl.tiedKey; unfold KL.Main.pinned at k ⊢
    split at k; swap; · cases k
    rw [if_pos ‹_›]; dsimp only at k ⊢
    generalize KL.Main.papers raw.texts = y at k ⊢
    rcases y with _ | ⟨T, _ | _⟩; cases k; cases k
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, all ▸ List.mem_map_of_mem m, k⟩)
  have same : (KL.Dsl.inputsOf files text).all (·.tokens = raw.tokens) := by
    rw [all]; exact List.all_eq_true.2 (List.forall_mem_map.2 fun _ _ => decide_eq_true tokens.symm)
  have forth : a.toList.toByteArray = a := Quick.Run.L_inj (by rw [Quick.Run.L_toByteArray, Proofs.Surface.toList_eq])
  rw [e] at u
  refine ⟨a.toList, b.toList, ?_, ?_⟩ <;> simp only [flashProveCachingVerifier, cachingCalls, r, e, same, Option.filter_some, if_true, Option.bind_some, keepSpecified, tied, u, forth, v, Option.map_some, Option.mem_def]

attribute [local irreducible] noteOf KL.Hash.blake keep sealingAll keepSpecified keepNamed sealableAll KL.Dsl.readSpec verifyFile KL.Dsl.Inputs.ties Statements.attachFiles in
theorem Proved.cachingImpliesValidity : delta% Statements.Goal.cachingImpliesValidity := by
  intro files text build S Parameters source Read Writes
  refine ⟨fun found d i first stored small ⟨a, b⟩ => ?_, fun pp ⟨own, fields, par, is⟩ data i => stores pp files text build own par is data i⟩
  obtain ⟨s, found⟩ := Option.isSome_iff_exists.1 found
  obtain ⟨spec, parses, own⟩ := Option.bind_eq_some_iff.1 found
  obtain rfl : spec = s.toSpec := (attached own).symm
  let raw := d.raw (.ofNat _ i)
  have seals : sealingAll .. = _ := out_mem b
  obtain ⟨t, e, k⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 (out_mem a)).1
  obtain ⟨e, tokens⟩ := Option.filter_eq_some_iff.1 e
  obtain ⟨⟨x, tie⟩, keeps⟩ := keepSpecified_eq k
  replace keeps := (keepNamed_eq keeps).1; rw [← e] at keeps
  let v := toString build
  replace seals : sealingAll v (KL.Hash.blake false first.toByteArray) first.toByteArray raw.indexCommitments = some stored.toByteArray := seals
  have kept : stored.toByteArray ∈ raw.cached v := Option.bind_eq_some_iff.2 ⟨_, keeps, seals⟩
  obtain ⟨F, read, formed⟩ := setup_of_stored kept
  obtain ⟨ties, given, reads, par, is, data, bare⟩ := KL.Final.tiedKey_ties F (e ▸ read.1) tie
  have same : x.spec = s.toSpec := by
    unfold Statements.parseTexts at parses; unfold KL.Dsl.readSpec at reads; rw [reads] at parses; exact Option.some.inj parses
  have plain : s.judging = none := not_judging (same ▸ ties.scores.1.1.2)
  have more : readsPlainly s := by
    have k := ties.plain
    rw [same, x.contents_eq bare, data, ← attached_contents own] at k; exact k
  have pinned : x ∈ KL.Dsl.inputsOf files text ∧ KL.Main.pinned false (fun T laid => x.ties T (KL.Bridge.laidBy laid) t) raw.pin raw.texts := by
    change KL.Dsl.tiedKey raw.pin raw.texts t files text = some x at tie
    unfold KL.Dsl.tiedKey at tie; unfold KL.Main.pinned at tie ⊢
    split at tie; swap; · cases tie
    rw [if_pos ‹_›]; dsimp only at tie ⊢
    generalize KL.Main.papers raw.texts = y at tie ⊢
    rcases y with _ | ⟨T, _ | _⟩; cases tie; cases tie
    exact ⟨List.mem_of_find?_eq_some tie, by simpa using List.find?_some tie⟩
  have named : F.functions.length = 1 := one_of_tied (e ▸ read.1) tie
  obtain ⟨P, one⟩ := List.length_eq_one_iff.1 named
  let d' : VerifierDescription := ⟨v, 0, fun _ => raw, files.data⟩
  have parsed : d'.parsed = some fun _ => F.toPublicFiles := parsed_of fun _ => read
  have passes : checkVerifierDescription s ⟨x.parameters⟩ d' := by
    show Option.any _ d'.parsed = true; rw [parsed, Option.any_some]
    refine decide_eq_true ⟨⟨List.all_eq_true.2 fun _ _ => ?_, rfl⟩, decide_eq_true ⟨⟨?_, more⟩, plain, List.all_eq_true.2 fun _ _ => List.any_eq_true.2 ⟨x.key, ties.whole.2, ?_⟩⟩, ?_, List.all_eq_true.2 fun _ _ => ?_⟩
    · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true named, Option.isSome_of_mem kept⟩, decide_eq_true ?_⟩
      unfold descriptionCacheSize; dsimp only [d', raw, v]; rw [keeps]; exact List.size_toByteArray.trans_lt small
    · exact (Option.any_eq_true ..).2 ⟨s, own, decide_eq_true rfl⟩
    · unfold tiesKey; dsimp only [d']; rw [KL.Final.shut_cond, ← same, ← data, ← bare]
      exact decide_eq_true ⟨(of_decide_eq_true (List.all_eq_true.1 tokens x pinned.1)).symm, (Option.any_eq_true ..).2 ⟨t, e, pinned.2⟩⟩
    · rw [readAlike, parsed]; exact List.all_eq_true.2 fun _ _ => decide_eq_true rfl
    · obtain ⟨_, -, h⟩ := (Option.any_eq_true ..).1 ties.headed
      exact (KL.Derive.headed h).2
  exact ⟨⟨⟨s, _, d', passes⟩, publishedSeparators d'⟩, ⟨found, given, par, is⟩, by show (shapesOf d').variants = 1; rw [shapesOf, parsed]; rfl, ⟨a, b⟩, fun _ => rfl⟩

attribute [local irreducible] noteOf KL.Hash.blake keep sealingAll keepSpecified keepNamed sealableAll KL.Dsl.readSpec verifyFile keptSealedAll KL.Dsl.Inputs.ties Statements.attachFiles in
theorem Proved.variantPassesAlone : delta% Statements.Goal.variantPassesAlone := by
  intro pp i
  refine ⟨?_, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨V, c, -⟩ := reads pp
  obtain ⟨i, lt⟩ := i
  obtain ⟨⟨spec, par, ⟨version, last, raw, data⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  have all := parsed_of (files := ⟨version, V.last, raw, data⟩) (F := fun j => (V.variant j).toPublicFiles) read
  obtain ⟨F, e, k⟩ := (Option.any_eq_true ..).1 passes
  obtain rfl := Option.some.inj (e.symm.trans all)
  have p := of_decide_eq_true k
  let j : Fin (V.last + 1) := .ofNat _ i
  let d' : VerifierDescription := ⟨version, 0, fun _ => raw j, data⟩
  have parsed : d'.parsed = some fun _ => (V.variant j).toPublicFiles := parsed_of fun _ => read j
  have passes : checkVerifierDescription spec par d' := by
    show Option.any _ d'.parsed = true; rw [parsed, Option.any_some]
    have q := of_decide_eq_true p.2.1
    refine decide_eq_true ⟨⟨List.all_eq_true.2 fun _ _ => List.all_eq_true.1 p.1.1 j (List.mem_finRange j), rfl⟩,
      decide_eq_true ⟨q.1, q.2.1, List.all_eq_true.2 fun _ _ => List.all_eq_true.1 q.2.2 j (List.mem_finRange j)⟩, ?_, List.all_eq_true.2 fun _ _ => List.all_eq_true.1 p.2.2.2 j (List.mem_finRange j)⟩
    rw [readAlike, parsed]; exact List.all_eq_true.2 fun _ _ => decide_eq_true rfl
  refine ⟨⟨⟨spec, par, d', passes⟩, labels⟩, rfl, rfl, ?_, ?_⟩
  · show (shapesOf d').variants = 1; rw [shapesOf, parsed]; rfl
  · show (shapesOf d').shape 0 = (shapesOf ⟨version, V.last, raw, data⟩).shape i; rw [shapesOf, shapesOf, parsed, all]; rfl
