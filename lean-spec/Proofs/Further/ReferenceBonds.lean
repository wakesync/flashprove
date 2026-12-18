-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualBonds
import Proofs.Further.ReferenceAmong

/-! Bonds of several commitments to one root, in one game. -/

namespace KL.Final.Once.Bonds
open KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Final.Proof AnyFiles Guarded
open scoped ENNReal Classical
set_option maxRecDepth 20000
noncomputable section
variable {g : Bool} {m : ℕ}

/-- The root is told first, and each proof names one of the further commitments. -/
@[reducible] def indexed (B : BitCheck) (m : ℕ) : BitCheck (Fin m → Commitment) where
  ClientFiles := Fin m × B.ClientFiles
  Shared := Fin m × B.Shared
  Evidence := B.Evidence
  Reading := Fin m × B.Reading
  shared π := (π.1, B.shared π.2)
  slot π := B.slot π.2
  check c p o π := B.check (c.2 π.1, c.1) p o π.2
  read c s e := do let r ← B.read (c.2 s.1, c.1) s.2 e; pure fun slot => (r slot).map (s.1, ·)

theorem indexed_answer (B : BitCheck) (v h C M) (i : Fin m) (z : List Token × List Token × B.ClientFiles × B.Evidence) : ((indexed B m).answer v (M, C) (z.1, z.2.1, (i, z.2.2.1), z.2.2.2)).evaluate h =
    (((B.answer v (C i, M) z).evaluate h).1, fun slot => (((B.answer v (C i, M) z).evaluate h).2 slot).map (i, ·)) := by
  obtain ⟨p, o, π, e⟩ := z
  simp only [evaluate_answer, evaluate_bind, evaluate_pure]

abbrev sited (g : Bool) (m : ℕ) := indexed (joined g) m

def sitedError (m q n : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + n * (73 / 2 ^ 125) + setupError + collisionErrorAt (52 + (m - 7)) (q + n * 2 ^ 49) + 1 / 2 ^ 250

theorem sitedSummed {q n a : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * ((193 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt (10 + 42 + (m - 7)) (q + n * a) + 1 / 2 ^ 250 ≤ sitedError m q n := by
  rw [sitedError]
  gcongr ?_ + _ * ?_ + _ + ?_ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (b := up (193 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256))) (by simp [up, div_eq_mul_inv]) ((up_mono (b := 73 / 2 ^ 125) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  · unfold collisionErrorAt; gcongr

theorem sitedBonds : VerdictsSoundAdaptiveAtEach (sited g m) ([·]) (fun c l => some (c, l)) (fun c _ => some c)
    (fun x c' _ _ r => ∀ u ∈ r.2.2, u.isSome → Final.Proof.Shown r.2.1 (c' r.1) x.1 x.2) (sitedError m) := by
  let A (b : Bonded g) := Paths.bitCheckOnce (b.kernel.relinked b.plan.setup.kernel.bareKinds id ()) (b.kernel.takeOnce (fun _ => b.own.indexFrame) g) fun stamp => let key := b.kernel.onceKey g stamp; bif g then (none, key) else (key, none)
  have all := roster.amongKeys rare (variants := ([·])) (n := 1) (t := m - 7) (fun _ => le_rfl) brief Tie.spelled_few (·.1.1.tieOnce) (tests := 193)
    (fun q => Counted.step (tie_few _) (fun _ _ => Counted.step (Tie.onceTest_few (briefOf _)) (fun _ _ => Counted.done trivial) le_rfl) (by omega)) (fun q _ _ x y k => have o := opens x y; ⟨(knows _ o.1.1 o.1.2).1 k, fun _ _ => o.2⟩)
    (F := (sited g m).ClientFiles) (A := Fin m → Commitment) List.ofFn (fun _ => by rw [List.length_ofFn]; omega) (fun c π => (c.2 π.1, c.1)) (fun c π => ⟨.tail _ (List.mem_ofFn.2 ⟨_, rfl⟩), .head _⟩)
    (fun π => (π.2.1, fun _ => π.2.2.2)) (·.2.2.1) (fun π r => ((π.1, π.2.1.1, r) : (sited g m).Reading)) (shared := (sited g m).shared)
    (check := fun c p o π => do pure ((← π.2.1.1.tieOnce) && (← (A π.2.1.1).check (c.2 π.1, π.2.2.1.1.safeguardCommitment) p o π.2.2)))
    (read := fun c s e => do let t ← s.2.1.1.tieOnce; let r ← (A s.2.1.1).read (c.2 s.1, c.1) s.2.2 e; pure fun slot => some (s.1, s.2.1.1, if s.2.2.1.1.safeguardCommitment = c.1 then some (if t then r slot else none) else none))
    (e := fun c l => some (c, l)) (e' := fun c _ => some c) (IsRight := fun x c' _ _ r => ∀ u ∈ r.2.2, u.isSome → Final.Proof.Shown r.2.1 (c' r.1) x.1 x.2) (fun h c p o ⟨i, π⟩ => ?_) (fun h c ⟨i, π⟩ y slot => ?_)
    fun ⟨c', cs⟩ log ⟨i, ⟨b, _⟩, _⟩ _ _ r w a t k => ⟨_, rfl, _, rfl, fun u m z => ?_⟩
  · replace all := offRule (A := sited g m) all fun h k => by
      simp only [Bonded.bitCheckOnce, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k]; exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    exact fun q q' n _ _ a _ b => (all q q' n _ _ a _ b).trans (sitedSummed (by norm_num))
  · simp only [evaluate_bind, evaluate_pure]
    cases t : π.1.1.tieOnce.evaluate h; · exact (Bool.false_and _).trans (Bool.false_and _).symm
    simp only [A, Paths.bitCheckOnce, evaluate_bind, evaluate_pure, and_true, Bool.decide_eq_true]
    exact congrArg (true && Option.isSome ·) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (checked π.1 π.2.2 t ..).symm).trans (Check.at_bind ..).symm))
  · simp only [evaluate_bind, evaluate_pure]
    refine congrArg (fun x => some ((i, π.1.1, x) : (sited g m).Reading)) (ite_congr rfl (fun _ => congrArg some (ite_congr rfl (fun t => ?_) fun _ => rfl)) fun _ => rfl)
    simp only [A, Paths.bitCheckOnce, AnyFiles.Member.unveil, evaluate_bind, evaluate_pure]
    exact congrArg (Option.bind · _) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) ((checked π.1 π.2.2 t ..).symm.trans (congrArg _ (AnyFiles.Member.batch_client ..)))).trans (Check.at_bind ..).symm))
  dsimp only at a t k ⊢
  generalize cs i = c at a t k ⊢
  have less {f d} : AnyFiles.Told Tie.spelled b.tieOnce f d log → AnyFiles.Told Tie.spelled b.tie f d log := fun ⟨h, L, H, a, s, e, x, y, f⟩ => ⟨h, L, H, a, s, e, (opens x y).1.1, (opens x y).1.2, f⟩
  replace t := less t.1
  obtain ⟨t', s, a', right⟩ := k u m; obtain ⟨v, z⟩ := Option.isSome_iff_exists.1 z; replace t' := less t'
  have root {d} (t : AnyFiles.Told Tie.spelled b.tie b.frame d log) : Tie.Beneath b.frame b.layout d log ∧ ∀ x ∈ b.said, Tie.Spells log (Tie.statedIn b.frame) (tagged 9 x.toUTF8.toList) :=
    let ⟨_, _, y, k, k'⟩ := Tie.beneath t; have := knows b y.1 y.2; ⟨k _ (this.1 none).2.2.2.1, fun x m => k' _ (this.2.2 x m)⟩
  have own {d} : AnyFiles.Told Tie.spelled b.tie (Tie.halfAt b.plan.files.schedules g).frame d log → Tie.Under b.plan.files.schedules b.plan.files.layout b.plan.part g d log :=
    fun ⟨h, L, H, a, s, e, x, y, f⟩ => (Tie.under ⟨h, L, H, a, s, e, (knows b x y).2.1.1, (knows b x y).2.1.2, f⟩).plain
  have rows := reads b.schedules (b.root.meaning b.plan.setup.schedules g) b.plan.setup.kernel.bareKinds id
  obtain ⟨x, mx, ex⟩ := rows.1 c log w a; obtain ⟨y, my, ey⟩ := rows.2 c' log s a'
  refine ⟨by cases g; exacts [⟨root t', own t⟩, ⟨root t, own t'⟩], x, mx, y, my, ?_⟩
  rw [← rows_clip mx, ← ex, ← clip_clip, ← ey]; have := right v z; cases g <;> exact this
end
end KL.Final.Once.Bonds
