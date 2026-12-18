-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceTextOwn.lean: all readings in one game, under all keys, where verdicts and judges' bits are read off the reports of some slots. -/
import KL.FinalOnceText
import KL.PolicySome
namespace KL.Final.Once
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
variable (judges : ℕ)
/-- As bitCheckOfTheText, with files for some slots only. -/
def bitCheckOfOwnReports : BitCheck (ToldAhead judges) :=
  { bitCheckOfTheText judges with
    read told
      | .inl (.inl shared), (evidence : List Bytes) => do pure (Option.map (fun r => .inl (.inl ⟨r.1.1, r.2⟩)) ∘ (← bitCheckOfSomeSlots.read (told.1, told.2.safeguard) shared evidence))
      | .inl (.inr (j, ⟨picked, shared⟩)), (evidence : List Bytes) => do
        let tied ← picked.1.onceTie
        let readings : ℕ → Option (Unit × ℕ) ← ((picked.1.outer.bitCheckSome false).underRule endRule).read (told.2.judge j) shared evidence
        pure fun slot => some (.inl (.inr (j, picked.1, if shared.2.2.1.safeguardCommitment = (told.2.judge j).2 then some (if tied then readings slot else none) else none)))
      | .inr which, _ => pure fun _ => some (.inr which) }
namespace Brought
open Final.Proof Counted AnyFiles Guarded
open Keyed.Brought (more tagF tagV)
set_option maxHeartbeats 1600000 in
theorem eachOwnReading (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (bitCheckOfOwnReports judges) variants (fun c log => some (c, log)) (fun told _ => some told) (fun x told => TrueOfEach (x.1, told) x.2) (Keyed.errorForTheText judges) := by
  have R := roster either_placed programs_eq; let U := bitCheckOfOwnReports judges
  let seated (x : BringsJudge) (t : Guarded.Seals) : Seat (Stool ⊕ BringsJudge) := ((.inr x, t), default, [])
  let H x t := let M := member either programs' (seated x t); holdBy (M.onceKey false) (M.onceKey true) M.pieces M.model M.guard M.link M.link'
  have all := R.besideSome (J := Empty) nofun leafy rare few (brief either_placed programs_eq) (fields := 43) narrowed
    (gate ·.1.1) (gate_few ·.1.1) gate_opens (t := 2 * judges) (F := bitCheckOfAnyFiles.ClientFiles ⊕ Fin judges × Σ picked : BringsJudge, picked.1.outer.Proof)
    (fun a : ToldAhead judges => a.safeguard :: (List.ofFn (a.judge · |>.1) ++ List.ofFn (a.judge · |>.2))) (fun _ => by simp; omega) (fun c => Sum.elim (fun _ => (c.1, c.2.safeguard)) (c.2.judge ·.1))
    (by rintro _ (_ | _) <;> simp) (X := (Fin judges × BringsJudge) × Guarded.Seals × ProofFiles × LinkFiles) (fun a x => liftM x.1.2.1.onceTie >>= fun ok : Bool => if ok then H x.1.2 x.2.1 (a.judge x.1.1) x.2.2 else failure)
    (Sum.elim (fun π => seat programs' (.inl ⟨π.1, π.2.1.1⟩) π.2.1.2 π.2.2.1) fun π => seat programs' (.inr π.2.1) π.2.2.1.2 π.2.2.2.1) (Sum.elim (·.2.2.2) (·.2.2.2.2)) (Read := U.Reading)
    (Sum.elim (fun π r => .inl (.inl ⟨π.1.1, r.map (·.map (π.2.1.1, ·))⟩)) fun π r => .inl (.inr (π.1, π.2.1.1, r.map (·.map ((), ·))))) (fun x => .inr (x.1.1, x.1.2.1)) (shared := U.shared) (slot := U.slot)
    (check := fun c p o => Sum.elim (Sum.elim (fun π => do pure ((← tie π.1) && (← (π.1.1.files.outer.check false c.1 p o π.2).run).isSome)) fun π => do pure ((← π.2.1.1.onceTie) && (← (π.2.1.1.outer.check false (c.2.judge π.1).1 p o π.2.2).run).isSome))
      fun x => do pure ((← x.1.2.1.onceTie) && (← (x.1.2.1.holdUnder (c.2.judge x.1.1) x.2.1 x.2.2).run).isSome))
    (read := fun c => Sum.elim (Sum.elim (fun s e => do let t ← tie s.1; let r ← (s.1.1.files.outer.bitCheckSome false).read (c.1, c.2.safeguard) s.2 e; pure fun slot => some (.inl (.inl ⟨s.1.1, if s.2.2.2.1.safeguardCommitment = c.2.safeguard then some (if t then r slot else none) else none⟩)))
      fun s e => do let t ← s.2.1.1.onceTie; let r ← (s.2.1.1.outer.bitCheckSome false).read (c.2.judge s.1) s.2.2 e; pure fun slot => some (.inl (.inr (s.1, s.2.1.1, if s.2.2.2.2.1.safeguardCommitment = (c.2.judge s.1).2 then some (if t then r slot else none) else none))))
      fun k _ => pure fun _ => some (.inr k))
    (e := fun c log => some (c, log)) (e' := fun told _ => some told) (IsRight := fun x told => TrueOfEach (x.1, told) x.2) (fun π => by cases π <;> rfl) (fun h c p o π => ?_) (fun h c π e slot => ?_)
    (fun h c x => ⟨fun _ _ => ?_, fun _ _ => rfl⟩) (fun c log π p o r w a b k => ⟨_, rfl, _, rfl, ?_⟩) fun a x => ?_
  · refine (offRule (A := U) all fun h k => ⟨fun _ _ _ π => ?_, fun _ π _ => ?_⟩).fromOne fun q n _ => by rw [Fintype.card_empty]; exact summedUp (by norm_num)
    all_goals rcases π with (_ | _) | _ <;> simp only [U, PickedJudge.onceHold, bitCheckOfOwnReports, bitCheckOfSomeSlots, PublicFiles.onceBitCheckSome, bitCheckOfTheText, bitCheckWithJudge, bitCheckOfAnyFiles, PublicFiles.onceBitCheck, PickedJudge.onceBitCheck, PublicFiles.onceVerify, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k, Sum.elim_inl, Sum.elim_inr] <;>
      first | exact congrArg (_ && ·) ((evaluate_bind ..).trans (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl)))) | rfl
  · obtain π | π := π <;> simp only [gate_inl, gate_inr, Sum.elim_inl, Sum.elim_inr, evaluate_bind, evaluate_pure]
    · cases t : (tie π.1).evaluate h; · simp only [Bool.false_and]
      rw [(checked either_placed programs_eq π.1.1.files.kernel.bareKinds id (.inl ⟨π.1, π.2.1.1⟩) π.2.1.2 π.2.2.1 π.2.2.2.1 π.2.2.2.2 (lengths t) h).1]; rfl
    · cases t : π.2.1.1.onceTie.evaluate h; · simp only [Bool.false_and]
      rw [(checked either_placed programs_eq π.2.1.1.kernel.bareKinds id (.inr π.2.1) π.2.2.1.2 π.2.2.2.1 π.2.2.2.2.1 π.2.2.2.2.2 (lengths t) h).1]; rfl
  · obtain π | π := π <;> simp only [gate_inl, gate_inr, shared_eq, U, bitCheckOfOwnReports, bitCheckOfTheText, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, evaluate_bind, evaluate_pure, apply_ite (Option.map _), Option.map_some]
    · simp only [show (bitCheckOfAnyFiles.shared π).1 = π.1 from rfl]
      cases t : (tie π.1).evaluate h; · simp only [Bool.false_eq_true, if_false]; rfl
      rw [(checked either_placed programs_eq π.1.1.files.kernel.bareKinds id (.inl ⟨π.1, π.2.1.1⟩) π.2.1.2 π.2.2.1 π.2.2.2.1 π.2.2.2.2 (lengths t) h).2.2]
      simp only [Paths.Outer.bitCheckSome, evaluate_bind, evaluate_pure]; rfl
    · cases t : π.2.1.1.onceTie.evaluate h; · simp only [Bool.false_eq_true, if_false]; rfl
      rw [(checked either_placed programs_eq π.2.1.1.kernel.bareKinds id (.inr π.2.1) π.2.2.1.2 π.2.2.2.1 π.2.2.2.2.1 π.2.2.2.2.2 (lengths t) h).2.2]
      simp only [Paths.Outer.bitCheckSome, evaluate_bind, evaluate_pure]; rfl
  · dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [(AnyFiles.gated ..).1, evaluate_bind, evaluate_bind, evaluate_pure]
    cases t : x.1.2.1.onceTie.evaluate h; · rfl
    exact congrArg Option.isSome (holdAt x.1.2 x.2.1 _ (lengths t) h _ _)
  · obtain π | π := π <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at w a b k
    · refine ⟨w, (found (x := π.1.1)).1 b.1 ((extractedL ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1).1 a), (extractedL (c := default) (log := []) ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1).2.2 b.2, fun _ q => ?_⟩
      obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨t, s, b, k⟩ := k v z
      exact ⟨s, (found (x := π.1.1)).2 t ((extractedL ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1).2.1 b), fun _ q => let ⟨v, z, e⟩ := Option.map_eq_some_iff.1 q; e ▸ (right_iff ..).1 (k v z)⟩
    refine ⟨w, (if_pos (Tie.onceUnder (g := false) (Keyed.Brought.told b.1))).trans ((extractedR π.2.1 π.2.2.1.2 π.2.2.2.1).1 a), fun _ q => ?_⟩
    obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨t, s, b, k⟩ := k v z
    exact ⟨s, (if_pos (Tie.onceUnder (g := true) (Keyed.Brought.told t))).trans ((extractedR π.2.1 π.2.2.1.2 π.2.2.2.1).2 b), fun _ q => let ⟨v, z, e⟩ := Option.map_eq_some_iff.1 q; e ▸ Judge.Proof.right π.2.1.1.judge w s p o ((), v) (k v z)⟩
  obtain ⟨⟨j, x⟩, f⟩ := x; dsimp only [Sum.elim_inl, Sum.elim_inr]
  · generalize e : List.cons _ _ = l
    have k := R.held (J := Empty) nofun (leafy (seated x f.1)) (gate := x.1.onceTie) (gate_few (.inr x)) (gate_opens (seated x f.1)) (holding x _ _) (c := a.judge j) (told := l) (by simp [← e]) f.2 (hold_few ..)
    exact k.imp _ fun _ ⟨⟨s, t⟩, s', t'⟩ _ _ _ => ⟨_, rfl, _, rfl, (congrArg Option.isSome (if_pos (Tie.onceUnder (g := false) (Keyed.Brought.told s)))).trans (Option.isSome_of_mem ((extractedAt x f.1 (default, [])).1 (Option.some_get t).symm)), (congrArg Option.isSome (if_pos (Tie.onceUnder (g := true) (Keyed.Brought.told s')))).trans (Option.isSome_of_mem ((extractedAt x f.1 (default, [])).2 (Option.some_get t').symm))⟩
end Brought
/-- **All readings are true**, under all keys, up to errorForTheText, where verdicts and judges' bits are read off the reports of some slots. No policy is stated here (KL/FinalWholeSpec). -/
theorem soundnessOfThePolicyWithOwnReports (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    HoldsOfAllAnswers (bitCheckOfOwnReports judges) variants (fun told log answers => PolicyHolds told log (unsealed answers)) (Keyed.errorForTheText judges) := fun a b n S c d p q => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (Brought.eachOwnReading judges variants few a b n S c d p q)
  show eventProbability ((c.withQueryLog.bind fun a => ((p a.1.2).interact _).bind fun r => .done (a.1.1, a.2, r)).run h) _ ≤ eventProbability ((c.withQueryLog.bind fun a => ((p a.1.2).interact _).bind fun r => .done (some (a.1.1.1, a.2), some a.1.1.2, r)).run h) _
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ManyProofsKit.ep_bind_le fun a => ?_
  rw [ep_map, ep_map]
  refine MeasureTheory.measure_mono fun r no => by_contra fun y => no (Final.Proof.policyHolds fun p o x ⟨_, _, _, _, _, i, j, k⟩ => by_contra fun z => ?_)
  obtain ⟨⟨⟨_, _, π, _⟩, _, _⟩, i, ⟨⟩⟩ := List.mem_map.1 i
  refine y ⟨_, _, _, _, _, _, _, i, j, x, ?_, by rintro ⟨_, ⟨⟩, _, ⟨⟩, t⟩; exact z t⟩
  rcases π with (_ | _) | ⟨⟨_, _⟩, _⟩ <;> exact k
end
end KL.Final.Once
