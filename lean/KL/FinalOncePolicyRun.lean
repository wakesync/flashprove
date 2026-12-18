-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOncePolicyRun.lean: steps from the programs to the game of KL/FinalOnceText under BLAKE2b. -/
import KL.FinalOnceText
import KL.FinalOnceJudgeRun
import KL.FinalPolicy
namespace KL.Final.Once
open KL.Klv KL.Hash KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
noncomputable section
namespace Proof
theorem heads {T : Papers} {M round total R k sealed log c c' f later x} (h : prepared T true round total = some R) (s : (keptOf T R).sealedAll (L sealed) = some k) (yes : Entry.sealsPass (keptOf T R) sealed) (found : k.heads log c c' f later false = some x) :
    let S := T.guarded M; let t g := S.stampAt S.ownLength g (L sealed); let frames g := bif g then T.guard.indexFrame else T.model.indexFrame; let string := (drawString T.index.pieces).evaluate (hashBy true)
    (∀ g, Check.at (hashBy true) (S.takeOnce frames g (t g)) = some ()) ∧
    (Check.at (hashBy true) (Paths.Once.whole (S.model.scheme.dress S.model.schemeLayout).salted ⟨"link", S.model.scheme.rounds S.model.schemeLayout true⟩ (S.onceKey false (t false)) string c (L f.weights) (later.1.map L) (L f.names))).isSome ∧
    (Check.at (hashBy true) (Paths.Once.whole (S.indexScheme.dress S.guardLayout).salted ⟨"link2", S.indexScheme.rounds S.guardLayout true⟩ (S.onceKey true (t true)) string c' (L f.guardWeights) (later.2.map L) (L f.guardNames))).isSome := by
  intro S t frames string
  have taken := all_taken (M := M) (inp := T.terms.inputs T.own) T.describe [] T.spans T.room h s yes
  simp only [Guarded.takePacked, Check.at_bind, Option.bind_eq_some_iff] at taken
  obtain ⟨_, -, _, one, two⟩ := taken
  refine ⟨Bool.rec one two, ?_⟩
  obtain ⟨-, -, stamps⟩ := stamps_eq (M := M) (inp := T.terms.inputs T.own) T.describe [] T.spans T.room h s
  obtain ⟨-, k₁, s₁, -, ⟨u, u'⟩, su, ⟨v, v'⟩, sv, rfl⟩ := all_some s
  obtain ⟨q, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := M) h
  obtain ⟨m, g⟩ := heads_eq (M := M) (inp := T.terms.inputs T.own) log true h c c' f later
  simp only [Kept.heads, told_eq, Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
  obtain ⟨_, a, _, b, -⟩ := found
  replace m := (half_heads (T := T) (h := T.model) (I := {}) (A := R.model false) (link := R.model true) (h' := u) (B := u') (stamp := (keptOf T R).stamp false (L sealed)) log (guard := false) (string := string) (S₀ := S.stack false) (Q := S.stackAt false)
    (show Fits _ S.model _ _ from fits.2.1) (by exact rfl) (A false false) (A false true) su ⟨rfl, rfl, rfl⟩ (stamps false).2 c f.weights later.1 f.names m ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans a
  replace g := (half_heads (T := T) (h := T.guard) (I := T.index) (A := R.guard false) (link := R.guard true) (h' := v) (B := v') (stamp := (keptOf T R).stamp true (L sealed)) log (guard := true) (string := string) (S₀ := S.stack true) (Q := S.stackAt true)
    (show Fits _ (S.at _).safe _ _ from fits.2.2.2 true) (by exact rfl) (A true false) (A true true) sv ⟨rfl, rfl, rfl⟩ (stamps true).2 c' f.guardWeights later.2 f.guardNames g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans b
  rw [← (stamps false).1] at m; rw [← (stamps true).1] at g
  exact ⟨Option.isSome_of_mem ((Check.at_bind ..).trans m), Option.isSome_of_mem ((Check.at_bind ..).trans g)⟩
attribute [local irreducible] keepOn Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept Kept.sealed Kept.sealedAll Entry.sealsPass in
theorem holdPasses {pin texts certificates oneTimeNames batchNames statement build kept mark sealed out} (keeps : Entry.Judge.keep pin texts certificates oneTimeNames batchNames statement build = some kept)
    (seals : Entry.sealingAll mark (blake false kept) kept sealed = some out) {given log c c' shared links mark' held} (holds : held ∈ Entry.holding given log c c' shared links mark' (blake false out) out) {J : Judge} (read) :
    let T := J.schedules; let P : PickedJudge := ⟨J, texts, read, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩
    Check.at (hashBy true) (P.holdUnder (c, c') (P.kernel.stampAt P.kernel.ownLength · (L sealed)) (shared.files c' .empty, Links.files links)) = some () := by
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.1 keeps
  obtain ⟨-, T', r, e⟩ := (pinned_eq ..).resolve_left (h.trans_ne nofun)
  cases read.1.symm.trans r
  replace h := e.symm.trans h; dsimp only at h; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold keepOn at h; simp only [Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨R, ready, back, e⟩ := h; rw [e] at back
  obtain ⟨-, _, x, k, s, second, yes, -⟩ := Entry.sealingAll_some seals; cases back.symm.trans x
  replace holds := (Option.filter_eq_some_iff.1 holds).1
  simp only [hold, Entry.opening, Klv.opened, second, if_true, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_some] at holds
  obtain ⟨_, ⟨-, rfl⟩, y, m, -⟩ := holds
  replace m : k.heads log c c' shared links false = some y := by
    rw [← m]; by_cases p : k.papers.lists.isEmpty ∧ links = (none, none); swap; · simp only [decide_eq_false p]
    rw [decide_eq_true p, p.2]; simp only [Kept.heads, if_true, Bool.false_eq_true, if_false, Cards.Packed.unlinked (q := Klv.once _ log _ _ _) fun _ k => if_neg k]
  intro T P
  obtain ⟨t, a, b⟩ := heads (M := J.settings.meaning J.schedules J.layout fun _ => True) (before_ok ready).1 s yes m
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a; obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
  simp only [PickedJudge.holdUnder, Check.at_bind, Check.at_liftM, Option.bind_some]
  erw [t false, Option.bind_some, t true, Option.bind_some, a, Option.bind_some, b]; rfl
end Proof
attribute [local irreducible] keepOn Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept Kept.sealed Kept.sealedAll Entry.sealsPass in
/-- What klv seal takes reads no list of places in its index. -/
theorem sealed_isUnlisted {pin texts certificates oneTimeNames batchNames statement tokens build kept sealed out} (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept)
    (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {files : PublicFiles} (read : files.Read pin texts statement tokens) : files.Unlisted := by
  obtain ⟨path, read', -, R, ready, kept', -⟩ := Final.Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (kept'.symm.trans a)
  have fit := Proof.batch_fits s
  have u := PublicFiles.Unlisted.of_fit ready fit
  have e : files.schedules = path.schedules := (Prod.mk.inj (Except.ok.inj (read.read.1.symm.trans read'.read.1))).1
  unfold PublicFiles.Unlisted at u ⊢
  rw [show files.kernel.defined = Pair.defined files.schedules.pair from rfl, e]; exact u
end
end KL.Final.Once
