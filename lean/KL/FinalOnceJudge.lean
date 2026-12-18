-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceJudge.lean: statement 3 for a judge under keys for the batch and for the one-time files. After KL/FinalKeyedJudge. -/
import KL.OnceJudge
import KL.FinalOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
theorem Once.Proof.alone_kin {S : Guarded p128} (frame frames) (G : S.FormedOnce) (two : (∀ b, S.hasIndex b) → frames false ≠ frames true) (off : ∀ b, S.hasIndex b → frames b ≠ frame) :
    Guarded.OnceKin (fun _ : S.Mode => S) (fun _ => frame) (fun _ => frames) fun b => (S.stack b).bound.length := by
  refine ⟨fun _ => G, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ b b' u v e => ?_, fun _ _ => off⟩
  obtain rfl | ne := eq_or_ne b b'; · exact ⟨rfl, rfl⟩
  refine absurd ?_ (two fun g => by cases g <;> cases b <;> cases b' <;> first | exact u | exact v | exact (ne rfl).elim)
  cases b <;> cases b' <;> first | exact e | exact e.symm | exact (ne rfl).elim
attribute [local irreducible] Guarded.outer in
open Keyed.Proof (errorAt) in
theorem Once.Proof.readings (every : Bool) {S : Guarded p128} (c : S.Vouched (1 / 2 ^ 128) perCheck) (calls : S.calls ≤ 2 ^ 48) (F : S.Formed) (apart : Function.Injective S.describe) {front} (long : ∀ m, front ≤ (S.describe m).length) (frame frames) (G : S.FormedOnce)
    (two : (∀ b, S.hasIndex b) → frames false ≠ frames true) (off : ∀ b, S.hasIndex b → frames b ≠ frame)
    (told : ∀ m σ, Final.Proof.Fine σ → ∀ G, let A := S.at (S.index.pieces.map (σ · |>.bytes)); ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := G } (A.batchData m) 0) (U proof)
    {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach { (S.outer frames front frame U proof).bitCheck false with read := bif every then ((S.outer frames front frame U proof).bitCheck false).read else ((S.outer frames front frame U proof).bitCheckSome false).read } variants (S.weightsOf U proof) (S.bareOf U proof) (fun w s p o r => S.IsRight r.1 w.1 s.1 p o r.2) fun q n => errorAt perCheck q n + setupError := by
  let X := S.outer frames front frame U proof; let M := Guarded.underAll (fun _ : S.Mode => S) id S.inputs front (fun _ => frame) fun _ => frames
  have K := alone_kin frame frames G two off
  have R : AnyFiles.Roster M .. := Guarded.underAll_roster U proof (fun _ => c) (fun _ => F) K long ⟨fun m => ⟨c.distance.2.2.1 m, fun _ _ _ => id⟩, fun _ _ _ _ _ _ _ _ _ => id, fun i _ σ b _ _ _ _ _ _ => Guarded.itself _ i σ b,
    fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun i j σ _ _ _ _ e _ _ => by cases apart e; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, fun _ _ _ => id, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩⟩
    (fun _ _ _ => ⟨rfl, fun _ => F.rows_alike ..⟩) told (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  let who (π : X.Proof) : (S.Mode × Guarded.Seals) × Tag × Bytes := ((π.1.1, (S.unpacked π.2.1).1), π.1.2, (S.unpacked π.2.1).2)
  have brief q : (M q).Brief (2 ^ 48) (47 + 2 ^ 45) (2 ^ 47) := let ⟨a, b, l, k⟩ := Guarded.underAll_brief (fun _ => c) (fun _ => F) K q; ⟨a, b, l, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.trans calls⟩
  have k := (R.someSlots Final.Proof.rare few (fun q _ _ _ => (brief q).few ..) (fields := 1) (fun _ => le_rfl)
    (F := X.Proof) (A := Commitment) (fun c _ => c) id who (·.2.2) (fun π r slot => (π.1.1, r, slot)) (shared := id) (check := fun c p o π => do pure (← ((M (who π)).client c.1 p o π.2.2).run).isSome)
    (read := fun c π y => do let r ← ((M (who π)).opened c π.2.2 y).run; pure fun slot => some (π.1.1, if π.2.2.1.safeguardCommitment = c.2 then some (r.getD []) else none, slot))
    (e := S.weightsOf U proof) (e' := fun c log => some (S.bareOf U proof c log)) (IsRight := fun w g p o r => ∀ l ∈ r.2.1, ∃ s ∈ g, ∀ x, (r.2.2, x) ∈ l → S.IsRight r.1 w.1 s.1 p o x)
    (fun _ _ _ _ _ => evaluate_bind ..) (fun _ _ _ _ slot => congrFun (evaluate_bind ..) slot) fun c log π p o r slot k => let ⟨w, a, _, b⟩ := k rfl; ⟨w, a, _, rfl, b⟩).fromOne fun q n _ => summed (by norm_num)
  have batch h c (π : X.Proof) x y : Check.at h ((M (who π)).batch c { π.2.2.1 with safeguardCommitment := x } π.2.2.2) = Check.at h (X.batch c (π.1, π.2.1, { π.2.2.1 with client := y }, π.2.2.2)) :=
    (Guarded.underAll_batch U proof (fun _ => F) K ..).trans (congrArg _ (by simp only [X, Paths.Outer.batch, Paths.Outer.front, Paths.resolve, bind_assoc, pure_bind]; rfl))
  refine Among.follows k (A := { X.bitCheck false with read := bif every then (X.bitCheck false).read else (X.bitCheckSome false).read }) (fun c x => ((x.1.1, x.1.2.1, { x.1.2.2.1 with safeguardCommitment := c.2 }, x.1.2.2.2), x.2)) (fun c π => π.2.2.1.safeguardCommitment = c.2)
    (fun r => ((r.2.1.filter fun l => !every || (l.map Prod.fst).Perm (List.range S.slots)).bind (·.lookup r.2.2)).map (Prod.mk r.1)) (fun h c π y => ⟨fun p o => (evaluate_bind ..).trans ?_, rfl, funext fun slot => ?_⟩) ?_
  · by_cases e : π.2.2.1.safeguardCommitment = c.2; swap; · exact (decide_eq_false fun z => e z.2).trans (by rw [decide_eq_false e]; rfl)
    rw [decide_eq_true e, Bool.true_and]; dsimp only; rw [← e]
    exact (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).trans (.symm ((evaluate_bind ..).trans (congrArg Option.isSome ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (batch _ _ _ _ _)).trans (Check.at_bind ..).symm)))))
  · refine .symm ((congrArg (Option.bind · _) (congrFun (evaluate_bind ..) slot)).trans ?_)
    have (r : Option (List (ℕ × ℕ))) (k) : ((some (r.getD [])).filter k).bind (·.lookup slot) = (r.filter k).bind (·.lookup slot) := by
      cases r; swap; · rfl
      simp only [Option.getD_none, Option.filter]; split <;> rfl
    simp only [evaluate_pure, id, if_true, Option.bind_some, this]
    have e := congrArg (Option.filter fun l => !every || (l.map Prod.fst).Perm (List.range S.slots)) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (batch h c π c.2 [])).trans (Check.at_bind (x := X.batch c (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2)) (f := fun b => guard (y.length ≤ S.slots) >>= fun _ => y.mapM (((S.taggedModes front U proof).at π.1).slotRead b)) ..).symm))
    cases every <;> refine .symm ((congrFun (evaluate_bind ..) slot).trans (congrArg (Option.map _ <| Option.bind · _) (e.trans ?_).symm))
    exacts [(Keyed.Proof.all_kept _).symm, (whole X h c (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) y).symm]
  · rintro c c' log p o r u m w a _ ⟨⟩ k
    obtain ⟨x, n, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨l, n, y⟩ := Option.bind_eq_some_iff.1 n
    obtain ⟨s, i, k⟩ := k l (Option.filter_eq_some_iff.1 n).1
    exact ⟨w, a, s, i, k x (mem_of_lookup y)⟩
namespace Judge
variable (judge : Judge)
/-- The same, where the bit check opens some slots only. -/
def onceBitCheckSome : BitCheck := (judge.outer.bitCheckSome false).underRule endRule
theorem Proof.onceMany (every : Bool) (formed : judge.FormedOnce) (variants : List Token → List (List Token)) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (BitCheck.underRule endRule { judge.outer.bitCheck false with read := bif every then (judge.outer.bitCheck false).read else (judge.outer.bitCheckSome false).read }) variants judge.extractor judge.safeguardExtractor judge.IsReading keyedErrorForMany := by
  obtain ⟨c, calls, -⟩ := Says.Judging.checked judge.accepted; obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 judge.accepted
  let M := judge.settings.meaning judge.schedules judge.layout fun _ => True
  have k := Once.Proof.readings every (S := judge.schedules.guarded M) (front := judge.schedules.describe.length) c calls ⟨formed.1.1, formed.1.2, formed.1.3, formed.1.4, formed.1.5, formed.1.6, formed.1.7, formed.1.8⟩ (fun _ _ _ => rfl) (fun _ => le_rfl) judge.schedules.indexFrame judge.onceFrame ⟨fun | false => formed.2.1.1 false | true => formed.2.1.1 true, formed.2.1.2⟩ formed.2.2.1 formed.2.2.2 (fun m σ ⟨h, good, k⟩ G => ?_) judge.kernel.bareKinds id few
  · exact Says.reads_imp ((Final.Proof.ruled k).fromOne fun _ _ _ => Keyed.Proof.wider) fun w s p o r => Proof.right judge w s p o r
  refine List.forall_mem_append.2 ⟨Guarded.fed (S := { judge.schedules.guarded M with Format := G }) c.passes (fun m => ⟨fun _ => grants_ok _ (Proof.granting judge) rfl _ _ (blank_plain _ _), (c.granted m).2⟩) _ m, fun f q => ?_⟩
  rw [List.map_congr_left fun x q => k x ((Guarded.pieces_ok c.passes).2.2 x q), ← evaluate_mapM]
  exact Listed.far_ok { M with Format := G } (before_ok yes).2.2.2.1 judge.listed.1 good f q _
/-- **And where only some slots are opened**, at the same errors. -/
theorem onceVerdictsOfSomeSlots (formed : judge.FormedOnce) : VerdictsSound judge.onceBitCheckSome judge.extractor judge.safeguardExtractor judge.IsReading keyedError ∧ ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) →
    VerdictsSoundAdaptiveAtEach judge.onceBitCheckSome variants judge.extractor judge.safeguardExtractor judge.IsReading keyedErrorForMany :=
  ⟨Final.Proof.oneReading (Proof.onceMany judge false formed _ (by simp)), Proof.onceMany judge false formed⟩
end Judge
end KL.Final
