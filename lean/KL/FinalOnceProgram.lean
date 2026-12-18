-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceProgram.lean: under all keys, rooms on some slots, the rule over files that are brought, and binding for a judge's files. -/
import KL.FinalPolicy
import KL.FinalOnceMore
import KL.FinalOnceAnyMet
import KL.FinalOnceJudgeAny
import KL.OnceJudge
namespace KL.Final
open KL.Klv KL.Main KL.Hash KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
section
open Final.Proof
noncomputable def Once.Proof.resealed (p : PickedJudge) : DeterministicOracleAlgorithm PickedJudge := do
  let J := p.judge; let T := J.schedules; let keyed ← keying T J.statement (Tie.indexDigest T); let frames := (← onceFraming T false, ← onceFraming T true)
  pure ⟨J, p.texts, p.read, ← modelFraming T J.layout J.modelPart, ← guardFraming T J.layout J.part, ← firstUnder p.texts (T.framed frames) 0 128, ← firstUnder p.texts (T.framed frames) 1 128,
    ← firstUnder p.texts { T with states := keyed.1, indexFrame := keyed.2 } 2 64, keyed.1, keyed.2, some frames⟩
theorem Once.Proof.resealed_passes (p : BringsJudge) (hash) : let x := (resealed p.1).evaluate hash; x.FormedOnce ∧ x.judge = p.1.judge ∧ x.onceTie.evaluate hash = true := by
  generalize h : (resealed p.1).evaluate hash = x; simp only [resealed, evaluate_bind, evaluate_pure] at h
  have head g (has : x.kernel.hasIndex g) : (x.onceFrame g).head? = some (bif g then 49 else 48) := by
    rw [← framing_head (T := p.1.judge.schedules) (hash := hash) (by subst h; cases g <;> exact has)]; subst h; cases g <;> rfl
  refine ⟨⟨?_, ?_, fun a e => ?_, fun g a e => ?_⟩, by subst h; exact ⟨rfl, passes (passesBy rfl rfl rfl rfl rfl rfl) (Bool.rec rfl rfl)⟩⟩
  · subst h; have f := p.2.1; exact ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩
  · subst h; exact ⟨fun g => by have := p.2.2.1.1 g; cases g <;> exact this, p.2.2.1.2⟩
  · have := (head _ (a false)).symm.trans (e ▸ head _ (a true)); cases this
  · have := head g a; rw [e] at this; subst h
    simp only [keying, evaluate_bind, evaluate_pure] at this; split at this <;> cases g <;> cases this
end
open Final.Proof in
/-- **Binding for a judge under the tie for all keys, with the files named last**; and an honest committer can play, since some bytes, found by hashing, keep the form and pass the tie. -/
theorem Once.anyJudge_bind : let error queries := 4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250
    (BindsAtTied PickedJudge.onceTie PickedJudge.commit PickedJudge.weights error ∧ BindsAtTied PickedJudge.onceTie PickedJudge.commitSafeguard PickedJudge.safeguard error) ∧
    ∀ picked : BringsJudge, ∃ sealing : DeterministicOracleAlgorithm PickedJudge, ∀ hash, let sealed := sealing.evaluate hash; sealed.FormedOnce ∧ sealed.judge = picked.1.judge ∧ sealed.onceTie.evaluate hash = true := by
  have yes (p : PickedJudge) : p.kernel.passes ∧ p.kernel.calls ≤ 2 ^ 48 := roster.2 (.inr p)
  have sizes (p : PickedJudge) : let S := p.kernel; 41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
    intro S; have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (yes p).2
    have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces; omega
  have brief (p : PickedJudge) : Few p.onceTie 200 Any := have k := p.judge.listed.2.1; few_le (Tie.onceTie_few ((chair (.inr p)).1.taken.2.1 2 (by decide)) (tied_few k :) fun g => by have := Tie.brief_of (tied_once k g); cases g <;> exact this) (by decide)
  refine ⟨⟨bindsBy PickedJudge.schedules (fun p => p.judge.layout) (fun p => some p.judge.part) (fun p => some p.judge.modelPart) PickedJudge.onceTie brief false (fun _ _ _ => Tie.onceUnder) (·.protocols.model) _ (fun _ => id) _ (fun p => opened (p.kernel.model.decodes (Guarded.sides (yes p).1).1) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.kernel.model.sizes (Guarded.sides (yes p).1).1).1) rfl (Nat.zero_le _) ..) (sizes p).1,
    bindsBy PickedJudge.schedules (fun p => p.judge.layout) (fun p => some p.judge.part) (fun p => some p.judge.modelPart) PickedJudge.onceTie brief true (fun _ _ _ => Tie.onceUnder) (·.safeguardPart) _ (fun _ => id) _ (fun p => opened (Guarded.index_decodes (yes p).1) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.kernel.safe.sizes (Guarded.sides (yes p).1).2).1) rfl (Nat.zero_le _) ..) (sizes p).2⟩, fun p => ?_⟩
  exact ⟨Proof.resealed p.1, Proof.resealed_passes p⟩
/-- **The whole statement is the key's**, for a judge too. -/
theorem Once.anyJudge_oneText (one other : PickedJudge) (hash) (tied : one.onceTie.evaluate hash = true ∧ other.onceTie.evaluate hash = true) (same : one.states = other.states) :
    let value (text : String) := (Compiler.hash (tagged 9 text.toUTF8.toList)).evaluate hash; value one.judge.statement = value other.judge.statement := by
  simp only [PickedJudge.onceTie, Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true] at tied; exact Option.some.inj (Tie.stated tied.1.1 tied.2.1 same)
/-- With its own bytes a judge that klv keeps, and whose steps have the form, is among these files, and its tie holds under BLAKE2b. -/
theorem Once.anyJudge_atTheProgram (judge : Judge) {texts} (read : papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout ∧ Entry.hashed texts judge.schedules ∧ judge.schedules.lists = [])
    (formed : judge.FormedOnce) : ∃ picked : BringsJudge, picked.1.judge = judge ∧ picked.1.texts = texts ∧ picked.1.onceTie.evaluate blake2b = true := by
  let T := judge.schedules; have f := formed.1
  have k := Judge.Proof.naming judge
  have deep : (Tie.deepTie texts T judge.layout judge.part judge.statement judge.modelPart).evaluate blake2b = true := Tie.tie_blake (T := T) (by simpa [Entry.hashed] using read.2.2.1) (Judge.Proof.named judge).2.2.2 judge.listed.2.1 nofun k.1 k.2.1 k.2.2 Tie.index_blake
  exact ⟨⟨⟨judge, texts, read, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩, ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩, ⟨fun g => by have := formed.2.1.1 g; cases g <;> exact this, formed.2.1.2⟩, formed.2.2⟩,
    rfl, rfl, Tie.onceTie_blake deep judge.listed.2.1⟩
end KL.Final
