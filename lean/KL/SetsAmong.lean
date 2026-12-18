-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetsAmong.lean: the prover names one of several verifiers, and the errors add up. After KL/BondGame. -/
import KL.BondGame
noncomputable section
namespace KL.Among
open FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit
open scoped ENNReal Classical
variable {ι : Type}
def move {P : ι → Type} (some : ∀ j, P j) (j) (x : Σ i, P i) : P j := if h : x.1 = j then h ▸ x.2 else some j
theorem move_self {P : ι → Type} (some : ∀ j, P j) (x : Σ i, P i) : move some x.1 x = x.2 := dif_pos rfl
theorem binds {A B : ArgumentSystem} (w : B.Weights → A.Weights) (r : B.CommitmentRandomness → A.CommitmentRandomness) (same : ∀ x y, B.commit x y = A.commit (w x) (r y)) {e e' ε}
    (found : ∀ c log x, e c log = some (w x) → e' c log = some x) (k : BindsWith A e ε) : BindsWith B e' ε := fun m n St a ha b hb => by
  refine (Bond.prob_sum (ι := Unit) (a.withQueryLog.bind fun x => (b x.1.2).bind fun y => .done (x, y)) (fun h z => (e' z.1.1.1 z.1.2, z.1.1.1, z.2.1, (B.commit z.2.1 z.2.2).evaluate h))
    (fun _ h z => (e z.1.1.1 z.1.2, z.1.1.1, w z.2.1, (B.commit z.2.1 z.2.2).evaluate h)) (fun h => ?_) (fun j h => ?_) fun h z bad => ⟨(), by exact bad.imp_right (mt (found _ _ _))⟩).trans
    ((Finset.sum_le_sum fun j _ => k m n St a ha (fun x => (b x).bind fun y => .done (w y.1, r y.2)) fun x => queryBound_map _ _ _ (hb x)).trans_eq (Fintype.sum_unique _))
  all_goals simp only [same, bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
variable [Fintype ι] {ε : ι → ℕ → ℝ≥0∞}
theorem sound {A : ι → ArgumentSystem} {B : ArgumentSystem} (kit : B.Proof → ι) (pass : ∀ j, B.Proof → (A j).Proof) (same : ∀ c p o π, B.verify c p o π = (A (kit π)).verify c p o (pass _ π))
    {e : ∀ j, Commitment → QueryLog → Option (A j).Weights} {claim : ∀ j, (A j).Weights → _ → _ → Prop} {e'} {claim' : B.Weights → _ → _ → Prop}
    (lifts : ∀ j c log w p o, e j c log = some w → claim j w p o → ∃ v, e' c log = some v ∧ claim' v p o) (each : ∀ j, SoundForWith (A j) (e j) (claim j) (ε j)) : SoundForWith B e' claim' fun q => ∑ j, ε j q := fun m n St a ha b hb => by
  refine (Bond.prob_sum (a.withQueryLog.bind fun x => (b x.1.2).bind fun y => .done (x, y)) (fun h z => (e' z.1.1.1 z.1.2, z.2.1, z.2.2.1, (B.verify z.1.1.1 z.2.1 z.2.2.1 z.2.2.2).evaluate h))
    (fun j h z => (e j z.1.1.1 z.1.2, z.2.1, z.2.2.1, ((A j).verify z.1.1.1 z.2.1 z.2.2.1 (pass j z.2.2.2)).evaluate h)) (fun h => ?_) (fun j h => ?_) fun h z bad => ⟨kit z.2.2.2, ?_⟩).trans
    (Finset.sum_le_sum fun j _ => each j m n St a ha (fun x => (b x).bind fun y => .done (y.1, y.2.1, pass j y.2.2)) fun x => queryBound_map _ _ _ (hb x))
  iterate 2 simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
  exact ⟨same .. ▸ bad.1, fun ⟨_, u, v⟩ => bad.2 (lifts _ _ _ _ _ _ u v)⟩
omit [Fintype ι] in
/-- Bond.among, with a second commitment for each bit check. -/
@[reducible] def bitCheck (A : ι → BitCheck) : BitCheck (ι → Commitment) where
  ClientFiles := Σ i, (A i).ClientFiles
  Shared := Σ i, (A i).Shared
  Evidence := ∀ i, (A i).Evidence
  Reading := Σ i, (A i).Reading
  shared x := ⟨x.1, (A x.1).shared x.2⟩
  slot x := (A x.1).slot x.2
  check c prompt output x := (A x.1).check (c.1, c.2 x.1) prompt output x.2
  read c x evidence := ((A x.1).read (c.1, c.2 x.1) x.2 (evidence x.1)).bind fun v => .done fun slot => (v slot).map (⟨x.1, ·⟩)
variable {A : ι → BitCheck} {W S : ι → Type} {W' S' : Type} {e : ∀ j, Commitment → QueryLog → Option (W j)} {f : ∀ j, Commitment → QueryLog → Option (S j)} {e' : Commitment → QueryLog → Option W'} {f' : (ι → Commitment) → QueryLog → Option S'}
  {Right : ∀ j, W j → S j → List Token → List Token → (A j).Reading → Prop} {Right' : W' → S' → List Token → List Token → (bitCheck A).Reading → Prop}
theorem verdicts (any : ∀ j, (A j).ClientFiles) (lifts : ∀ j c c' log w s p o r, e j c log = some w → f j (c' j) log = some s → Right j w s p o r → ∃ v ∈ e' c log, ∃ t ∈ f' c' log, Right' v t p o ⟨j, r⟩)
    (each : ∀ j, VerdictsSound (A j) (e j) (f j) (Right j) (ε j)) : VerdictsSound (bitCheck A) e' f' Right' fun q => ∑ j, ε j q := fun m n St a ha b hb => by
  refine (Bond.prob_sum (a.withQueryLog.bind fun x => (b x.1.2).bind fun y => .done (x, y)) (fun h z => (e' z.1.1.1.1 z.1.2, f' z.1.1.1.2 z.1.2, z.2.1, z.2.2.1, ((bitCheck A).check z.1.1.1 z.2.1 z.2.2.1 z.2.2.2.1).evaluate h,
      ((bitCheck A).read z.1.1.1 ((bitCheck A).shared z.2.2.2.1) z.2.2.2.2).evaluate h ((bitCheck A).slot z.2.2.2.1))) (fun j h z => let x := move any j z.2.2.2.1; let c := (z.1.1.1.1, z.1.1.1.2 j)
      (e j c.1 z.1.2, f j c.2 z.1.2, z.2.1, z.2.2.1, ((A j).check c z.2.1 z.2.2.1 x).evaluate h, ((A j).read c ((A j).shared x) (z.2.2.2.2 j)).evaluate h ((A j).slot x))) (fun h => ?_) (fun j h => ?_) fun h z bad => ⟨z.2.2.2.1.1, ?_⟩).trans
    (Finset.sum_le_sum fun j _ => each j m n St (a.bind fun x => .done ((x.1.1, x.1.2 j), x.2)) (queryBound_map _ _ _ ha) (fun x => (b x).bind fun y => .done (y.1, y.2.1, move any j y.2.2.1, y.2.2.2 j)) fun x => queryBound_map _ _ _ (hb x))
  iterate 2 simp only [log_map, bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
  obtain ⟨yes, v, rd, wrong⟩ := bad
  simp only [move_self, through_evaluate_bind] at rd ⊢
  obtain ⟨u, rd', rfl⟩ := Option.map_eq_some_iff.1 (show Option.map _ _ = _ from rd)
  exact ⟨yes, u, rd', fun ⟨_, x, _, y, r⟩ => wrong (lifts _ _ _ _ _ _ _ _ _ x y r)⟩
end KL.Among
