-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceBare.lean: statement 18 for the verifier under keys for batch and one-time files. After KL/FinalKeyedBare, proofs copied. -/
import KL.FinalOnce
import KL.FinalKeyedBare
import KL.OnceBare
noncomputable section
namespace KL.Final.Once.Proof
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open Keyed.Proof (Seat Brought toldAt weightsAt Right idly bareAt counted_le plainly_ruled kept bareAt_le)
open scoped ENNReal NNRat Classical
variable {J : Type} {f : J → Setup} {round total : ℚ≥0}
attribute [local irreducible] PublicFiles.outer
theorem bareSummed {s q n a : ℕ} (few : a ≤ 2 ^ 49) : s * up (max round (1 / 2 ^ 128)) + n * (4 * up (1 / 2 ^ 128) + up (total + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256)) + setupError + collisionErrorAt (10 + 1) (q + n * a) ≤ bareAt round total s q n := by
  have le : (4 / 2 ^ 128 + (total + 3 / 2 ^ 140) + 3 / 2 ^ 256 : ℚ≥0) ≤ total + 65 / 2 ^ 132 := by rw [← NNRat.cast_le (K := ℚ)]; push_cast; linarith [show (4 / 2 ^ 128 + 3 / 2 ^ 140 + 3 / 2 ^ 256 : ℚ) ≤ 65 / 2 ^ 132 by norm_num]
  rw [bareAt]
  gcongr _ + _ * ?_ + _ + ?_
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) (up_mono le)
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_num
section
variable (kin : Kin f) (count : ∀ j, (f j).kernel.toPair.Counted round total)
include kin count
theorem bareRoster : ∃ wide front fronts, (∀ j, front = (f j).schedules.describe.length) ∧ AnyFiles.Roster (fun q => (Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) q).marked)
    (up (max round (1 / 2 ^ 128))) (up (total + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace front fronts) fun _ _ _ => True := by
  obtain ⟨wide, k⟩ := kin.alike; obtain ⟨fronts, K⟩ := kin.seats
  let front := ⨆ j, (f j).schedules.describe.length
  have e j : front = (f j).schedules.describe.length := by have : Nonempty J := ⟨j⟩; exact (iSup_congr (kin.front · j)).trans ciSup_const
  exact ⟨wide, front, fronts, e, Guarded.underAll_bare (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (fun m => kin.formed m.1) K
    (fun m => by rw [e m.1, (Final.Proof.at_seats _ m.2).1]; simp) k kin.one (fun m => toldAt _ m.2) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num) (fun m => idly (count m.1)) (le_max_right ..) fun m => (Final.Proof.checked (f m.1).accepted).1⟩
theorem bareSeen {A : Type} (guard : A → J → Commitment) : ∃ wide front fronts, let M := Guarded.underAll (fun m : Seat f => (f m.1).kernel) (·.2) wide front (fun m => (f m.1).indexFrame) fun m => (f m.1).onceFrame
    AnyFiles.Roster (fun q => (M q).marked) (up (max round (1 / 2 ^ 128))) (up (total + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace front fronts) (fun _ _ _ => True) ∧ (∀ q c files links, Few ((M q).batch c files links) asked Any ∧ ∀ σ, Few (((M q).at σ).batch c files links) asked Any) ∧
    ∀ h (π : Brought f), let m := M (seat f π)
      (∀ c p o, ((marked f guard).check c p o π).evaluate h = (Check.at h (m.client c.1 p o π.2.2.2)).isSome) ∧ ∀ c y slot, ((marked f guard).read c ((marked f guard).shared π) y).evaluate h slot =
        some (⟨π.1, π.2.1.1⟩, if π.2.2.2.1.safeguardCommitment = guard c.2 π.1 then some ((Check.at h (m.opened (c.1, guard c.2 π.1) π.2.2.2 y)).getD []) else none, slot) := by
  obtain ⟨wide, front, fronts, e, R⟩ := bareRoster kin count
  refine ⟨wide, front, fronts, R, fun q _ _ _ => ⟨(brief kin q).few .., fun σ => ((brief kin q).at σ).few ..⟩, fun h π => ?_⟩
  obtain rfl := e π.1
  refine ⟨fun c p o => (evaluate_bind ..).trans (congrArg _ (.trans (Check.at_bind ..) (.symm ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ π)))))), fun c y slot => (congrFun (evaluate_bind ..) slot).trans ?_⟩
  rw [AnyFiles.Member.opened, Check.at_bind, ← AnyFiles.Member.batch_client]
  exact congrArg (fun x : Option _ => some (_, ite _ (some (x.getD [])) none, slot)) ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ ((marked f guard).shared π)).symm))
variable {A : Type} (guard : A → J → Commitment) (aim : A → Commitment) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)
include few
theorem bareWatched : VerdictsSoundAdaptiveCounting (marked f guard) variants (weightsAt f) (fun c log => some (c, fun j => (f j).safeguardExtractor (aim c) log))
      (fun w g p o r => guard g.1 r.1.1 = aim g.1 → Right w g.2 p o r) MovesState (bareAt round total) := by
  obtain ⟨wide, front, fronts, R, brief, k⟩ := bareSeen kin count guard
  refine counted_le (R.countedSlots (low := up (1 / 2 ^ 128)) ⟨up_mono (le_max_right ..), fun q σ s => ?_⟩ Final.Proof.rare few (brief · · · · |>.1) (fields := 1) (fun _ => le_rfl) (F := Brought f) (A := A) (fun c π => (c.1, guard c.2 π.1)) (fun c => (c.1, aim c.2)) (seat f) (·.2.2.2)
    (fun π r slot => ((⟨π.1, π.2.1.1⟩ : Seat f), r, slot)) (fun h c p o π => (k h π).1 c p o) (fun h c π y slot => (k h π).2 c y slot) fun c log π p o r slot k => ⟨_, rfl, _, rfl, fun z => ?_⟩) fun _ _ _ => bareSummed (by norm_num)
  · have v := (Final.Proof.checked (f q.1.1.1).accepted).1; have le := (Pair.bounded_round v.count.1).1
    cases s; exacts [fun a h => (v.samples.1 a h).trans le, fun a h => (v.samples.2 _ rfl a h).trans le]
  obtain ⟨w, a, b, k⟩ := k (congrArg _ z)
  refine ⟨w, a, (Final.Proof.relation_iff _ w π.2.1.1 p o).1 b, fun u m => ?_⟩
  obtain ⟨s, d, k⟩ := k u m
  exact ⟨s, d, fun x y => (Final.Proof.right_iff ..).1 (k x y)⟩
end
variable {variants : List Token → List (List Token)}
/-- From the marked bit check on one pair of commitments to a check and a bit check that are the setups' own. -/
theorem bareSpread (t : Hash → Hash) {check read ε} (via : ∀ h, (∀ c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((marked f fun c _ => c).check c p o π).evaluate (t h)) ∧
      ∀ c π y, DeterministicOracleAlgorithm.evaluate h (read c π y) = ((marked f fun c _ => c).read c π y).evaluate (t h))
    (k : VerdictsSoundAdaptiveCounting { marked f fun c _ => c with check, read } variants (weightsAt f) (fun c log => some (c, fun j => (f j).safeguardExtractor c log)) (fun w g p o r => g.1 = g.1 → Right w g.2 p o r) MovesState ε) :
    (∀ (B : ArgumentSystem) (pick : B.Proof → Brought f), (∀ h c p o π, (B.verify c p o π).evaluate h = (Check.at (t h) ((f _).outer.check false c p o (pick π).2)).isSome) →
      ∀ found claim, (∀ c log j p o, ∀ w ∈ (f j).extractor c log, (f j).ValidOutput w p o → ∃ v, found c log = some v ∧ claim v p o) → SoundAdaptiveCounting B found claim variants MovesState ε) ∧
    ∀ (B : BitCheck) (pick : B.ClientFiles → Brought f) (told : B.Evidence → List Bytes) (keep : J → List (ℕ × ℕ) → Bool) (back : Seat f → ℕ → B.Reading), (∀ h c π, let own := (f _).outer.bitCheck false
        (∀ p o, (B.check c p o π).evaluate h = (own.check c p o (pick π).2).evaluate (t h)) ∧ B.slot π = number (((pick π).2.2.2.1.client.drop 1).take 4) ∧ ∀ y, (B.read c (B.shared π) y).evaluate h =
          fun slot => (((Check.at (t h) ((f _).outer.readSome c (((f _).sealing.bitCheck false).shared (pick π).2) (told y))).filter (keep (pick π).1)).bind (·.lookup slot)).map (back ⟨_, (pick π).2.1.1⟩)) →
      ∀ {W G : Type} (d : _ → _ → Option W) (d' : _ → _ → Option G) right, (∀ c c' log (m : Seat f) p o x, ∀ w ∈ (f m.1).extractor c log, ∀ s ∈ (f m.1).safeguardExtractor c' log, (f m.1).ValidOutput w p o → (f m.1).IsVerdict w s p o x →
        ∃ v ∈ d c log, ∃ t ∈ d' c' log, right v t p o (back m x)) → VerdictsSoundAdaptiveCounting B variants d d' right MovesState ε := by
  refine ⟨fun B pick same found claim gives => Among.countedReplies k (A := B) id (pick ·, []) (fun h c p o π => (same h c p o π).trans (((via h).1 (c, c) p o (pick π)).trans (evaluate_bind ..)).symm)
    (fun h c x y slot => congrArg Option.isSome (congrFun (((via h).2 c x y).trans (evaluate_bind ..)) slot))
    (by rintro _ _ _ _ _ _ ⟨⟩ _ ⟨⟩ r; obtain ⟨v, a, b, -⟩ := r rfl; exact gives _ _ _ _ _ v a b), fun B pick told keep back same _ _ d d' right gives => ?_⟩
  refine Among.countedFollows k (A := B) (fun c x => (let π := pick x.1; ⟨π.1, π.2.1, π.2.2.1, { π.2.2.2.1 with safeguardCommitment := c.2 }, π.2.2.2.2⟩, told x.2)) (fun c π => (pick π).2.2.2.1.safeguardCommitment = c.2)
    (fun r => ((r.2.1.filter (keep r.1.1)).bind (·.lookup r.2.2)).map (back r.1)) (fun h c π y => ⟨fun p o => ?_, ?_, ?_⟩) ?_
  · refine ((same h c π).1 p o).trans ((evaluate_bind ..).trans ?_)
    by_cases e : (pick π).2.2.2.1.safeguardCommitment = c.2; swap; · exact (decide_eq_false fun z => e z.2).trans (by rw [decide_eq_false e]; rfl)
    rw [decide_eq_true e, Bool.true_and]; dsimp only; rw [← e]
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm (((via h).1 ..).trans ((evaluate_bind ..).trans rfl)))
  · exact (same h c π).2.1
  · refine ((same h c π).2.2 y).trans (funext fun slot => .symm ((congrArg (Option.bind · _) (congrFun (((via h).2 ..).trans (evaluate_bind ..)) slot)).trans ?_))
    rw [← blind _ _ (((f _).sealing.bitCheck false).shared (pick π).2) _ c.2]
    have (r : Option (List (ℕ × ℕ))) (k) : ((some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
      cases r; swap; · rfl
      simp only [Option.getD_none, Option.filter]; split <;> rfl
    simp only [evaluate_pure, Paths.Outer.bitCheck, Paths.Sealing.bitCheck, if_true, Option.bind_some, marked, this]; rfl
  · rintro c c' log p o r u m _ ⟨⟩ _ ⟨⟩ k
    obtain ⟨v, a, b, k⟩ := k rfl
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨l, n, y⟩ := Option.bind_eq_some_iff.1 n
    obtain ⟨s, i, k⟩ := k l (Option.filter_eq_some_iff.1 n).1
    exact gives _ _ _ _ _ _ _ v a s i b (k x (mem_of_lookup y))
end KL.Final.Once.Proof
