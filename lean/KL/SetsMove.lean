-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetsMove.lean: soundness for many proofs passes from one bit check to a check, to another bit check, and to a sum. After KL/ModesKit and KL/FinalJudgeAny (twice). -/
import KL.SetsAmong
import KL.AnyFiles
noncomputable section
namespace KL.Among
open FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit
open scoped ENNReal Classical
variable {ι : Type}
variable {C W S : Type} {B : BitCheck C} {variants} {e : Commitment → QueryLog → Option W} {e' : C → QueryLog → Option S} {Right} {δ : ℕ → ℕ → ℝ≥0∞} (sound : VerdictsSoundAdaptiveAtEach B variants e e' Right δ)
def party {P Q R : Type} (f : P → Q) : AdaptiveProverEach P → AdaptiveParty (List Token × List Token × Q) (List (List Token × Bool) × R)
  | .stop => .stop
  | .query x next => .query x fun d => party f (next d)
  | .sample b next => .sample b fun d => party f (next d)
  | .send p o π next => .send (p, o, f π) fun seen => party f (next (seen.1.map (·.2)))
theorem party_bound {P Q R : Type} (f : P → Q) : ∀ (a : AdaptiveProverEach P) q n, a.Bound q n → (party (R := R) f a).Bound q n
  | .stop, q, _, _ => by cases q <;> trivial
  | .query _ _, 0, _, h => h.elim
  | .query _ next, q + 1, n, h => fun d => party_bound f (next d) q n (h d)
  | .sample _ next, q, n, h => by cases q <;> exact fun d => party_bound f (next d) _ n (h d)
  | .send .., q, 0, h => by cases q <;> exact h.elim
  | .send _ _ _ next, q, n + 1, h => by cases q <;> exact fun _ => party_bound f (next _) _ n (h _)
include sound
/-- A bit check that reads something at every slot gives the soundness of its check. -/
theorem replies {A : ArgumentSystem} (told : Commitment → C) (f : A.Proof → B.ClientFiles × B.Evidence) (same : ∀ h c p o π, (A.verify c p o π).evaluate h = (B.check (c, told c) p o (f π).1).evaluate h)
    (reads : ∀ h c x y slot, ((B.read c x y).evaluate h slot).isSome) {found : Commitment → QueryLog → Option A.Weights} {claim : A.Weights → _ → _ → Prop}
    (gives : ∀ c log p o r, ∀ w ∈ e c log, ∀ s ∈ e' (told c) log, Right w s p o r → ∃ v, found c log = some v ∧ claim v p o) : SoundAdaptiveAtEachWith A found claim variants δ := fun m n k St a ha b hb => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound m n k St (a.bind fun x => .done ((x.1, told x.1), x.2)) (queryBound_map _ _ _ ha) (fun s => party f (b s)) fun s => party_bound f _ _ _ (hb s))
  have each c o π : ∀ l : List (List Token), (A.verifyEach c (l.map (·, o, π))).run h = PMF.pure (l.map fun p => (p, o, (B.check (c, told c) p o (f π).1).evaluate h)) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, ArgumentSystem.verifyEach, bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ih, same, ManyProofsKit.run_done]
  have all c (P : AdaptiveProverEach A.Proof) : (A.interactEach variants c P).run h = (((party f P).interact (B.answer variants (c, told c))).run h).map (·.flatMap fun x => x.2.1.map fun y => (y.1, x.1.2.1, y.2)) ∧
      ∀ l ∈ (((party f P).interact (B.answer variants (c, told c))).run h).support, ∀ x ∈ l, ∀ slot, (x.2.2 slot).isSome := by
    induction P with
    | «stop» => exact ⟨Eq.symm ((PMF.pure_map ..).trans rfl), fun l m => by cases (PMF.mem_support_pure_iff ..).1 m; nofun⟩
    | query x n ih => exact ih _
    | sample b n ih => exact ⟨(congrArg (PMF.bind _) (funext (ih · |>.1))).trans (PMF.map_bind ..).symm, fun l m => let ⟨d, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (ih d).2 l m⟩
    | send p o π n ih =>
      simp only [ArgumentSystem.interactEach, party, AdaptiveParty.interact, ManyProofsKit.run_bind, run_step, each, PMF.pure_bind, evaluate_answer, List.map_map, Function.comp_def, (ih _).1, PMF.bind_map, PMF.map_bind, ManyProofsKit.run_done, PMF.pure_map,
        List.flatMap_cons, List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self]
      refine ⟨trivial, fun l m => ?_⟩
      obtain ⟨l, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 m
      exact List.forall_mem_cons.2 ⟨reads h _ _ _, (ih _).2 l u⟩
  simp only [log_map, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind, (all _ _).1, PMF.bind_map]
  refine ep_bind_le fun x => ?_
  simp only [eventProbability, PMF.toOuterMeasure_bind_apply, Function.comp_def]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases u : l ∈ (((party f (b x.1.2)).interact (B.answer variants (x.1.1, told x.1.1))).run h).support; swap; · rw [(PMF.apply_eq_zero_iff ..).2 u, zero_mul, zero_mul]
  refine mul_le_mul_right (ep_pure_le ?_) _
  rintro ⟨p, o, m, no⟩
  obtain ⟨y, my, m⟩ := List.mem_flatMap.1 m; obtain ⟨⟨_, _⟩, mz, ⟨⟩⟩ := List.mem_map.1 m
  obtain ⟨r, rd⟩ := Option.isSome_iff_exists.1 ((all _ _).2 l u y my (B.slot y.1.2.2.1))
  exact ⟨_, _, _, _, _, _, _, my, mz, r, rd, fun ⟨w, i, s, j, k⟩ => no (gives _ _ _ _ _ w i s j k)⟩
/-- A bit check whose answers follow from those of another. -/
theorem follows {A : BitCheck C} (f : Commitment × C → A.ClientFiles × A.Evidence → B.ClientFiles × B.Evidence) (test : Commitment × C → A.ClientFiles → Bool) (back : B.Reading → Option A.Reading)
    (same : ∀ h c π y, (∀ p o, (A.check c p o π).evaluate h = (test c π && (B.check c p o (f c (π, y)).1).evaluate h)) ∧ A.slot π = B.slot (f c (π, y)).1 ∧
      (A.read c (A.shared π) y).evaluate h = fun slot => ((B.read c (B.shared (f c (π, y)).1) (f c (π, y)).2).evaluate h slot).bind back)
    {V T : Type} {d : Commitment → QueryLog → Option V} {d' : C → QueryLog → Option T} {Right' : V → T → _ → _ → A.Reading → Prop}
    (gives : ∀ c c' log p o r, ∀ u ∈ back r, ∀ w ∈ e c log, ∀ s ∈ e' c' log, Right w s p o r → ∃ v ∈ d c log, ∃ t ∈ d' c' log, Right' v t p o u) : VerdictsSoundAdaptiveAtEach A variants d d' Right' δ := fun m n k St a ha b hb => by
  let F c (x : List Token × List Token × A.ClientFiles × A.Evidence) := (x.1, x.2.1, f c x.2.2)
  let G c (x : List Token × List Token × A.ClientFiles × A.Evidence) (r : List (List Token × Bool) × (ℕ → Option B.Reading)) := (r.1.map fun y => (y.1, test c x.2.2.1 && y.2), fun slot => (r.2 slot).bind back)
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound m n k _ (a.bind fun x => .done (x.1, x)) (queryBound_map _ _ _ ha) (fun s => (b s.2).map (F s.1) (G s.1)) fun s => (hb s.2).map _ _)
  have one c x : (A.answer variants c x).evaluate h = G c x ((B.answer variants c (F c x)).evaluate h) := by simp only [evaluate_answer, F, G, (same h c _ x.2.2.2).1, (same h c _ _).2.2, List.map_map, Function.comp_def]
  simp only [log_map, bind, pure]
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind, ManyProofsKit.run_bind, PMF.bind_bind]
  refine ep_bind_le fun x => ?_
  rw [ManyProofsKit.run_done, PMF.pure_bind, ep_map, ep_map]
  refine AdaptiveParty.interact_move _ _ h _ _ (one _) _ _ _ ?_
  rintro l ⟨p, o, π, y, _, _, v, m, yes, u, rd, no⟩
  obtain ⟨_, i, z⟩ := List.mem_map.1 m; obtain ⟨rfl, z⟩ := Prod.mk.inj z; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((one ..).symm.trans z)
  obtain ⟨⟨_, _⟩, j, z⟩ := List.mem_map.1 yes; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; cases (Bool.and_eq_true_iff.1 z').2
  obtain ⟨r, rd, t⟩ := Option.bind_eq_some_iff.1 rd
  exact ⟨_, _, _, _, _, _, _, List.mem_map_of_mem i, j, r, (same h _ π y).2.1 ▸ rd, fun ⟨w, i, s, j, k⟩ => no (gives _ _ _ _ _ r u t w i s j k)⟩
/-- The same for a bit check with no second commitment, which reads one thing at all slots. -/
theorem names {A : BitCheck Unit} (told : Commitment → C) (f : A.ClientFiles × A.Evidence → B.ClientFiles × B.Evidence) (back : B.Reading → A.Reading)
    (same : ∀ h c π y, (∀ p o, (A.check c p o π).evaluate h = (B.check (c.1, told c.1) p o (f (π, y)).1).evaluate h) ∧
      (A.read c (A.shared π) y).evaluate h = fun _ => ((B.read (c.1, told c.1) (B.shared (f (π, y)).1) (f (π, y)).2).evaluate h (B.slot (f (π, y)).1)).map back)
    {V : Type} {d : Commitment → QueryLog → Option V} {Right' : V → Unit → _ → _ → A.Reading → Prop}
    (gives : ∀ c log p o r, ∀ w ∈ e c log, ∀ s ∈ e' (told c) log, Right w s p o r → ∃ v ∈ d c log, Right' v () p o (back r)) : VerdictsSoundAdaptiveAtEach A variants d (fun _ _ => some ()) Right' δ := fun m n k St a ha b hb => by
  let F (x : List Token × List Token × A.ClientFiles × A.Evidence) := (x.1, x.2.1, f x.2.2)
  let G (x : List Token × List Token × A.ClientFiles × A.Evidence) (r : List (List Token × Bool) × (ℕ → Option B.Reading)) := (r.1, fun _ : ℕ => (r.2 (B.slot (f x.2.2).1)).map back)
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound m n k _ (a.bind fun x => .done ((x.1.1, told x.1.1), x.2)) (queryBound_map _ _ _ ha) (fun s => (b s).map F G) fun s => (hb s).map _ _)
  have one c x : (A.answer variants c x).evaluate h = G x ((B.answer variants (c.1, told c.1) (F x)).evaluate h) := by simp only [evaluate_answer, F, G, (same h c _ x.2.2.2).1, (same h c _ _).2]
  simp only [log_map, bind, pure]
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind, ManyProofsKit.run_bind, PMF.bind_bind]
  refine ep_bind_le fun x => ?_
  rw [ManyProofsKit.run_done, PMF.pure_bind, ep_map, ep_map]
  refine AdaptiveParty.interact_move _ _ h _ _ (one _) _ _ _ ?_
  rintro l ⟨p, o, π, y, _, _, v, m, yes, u, rd, no⟩
  obtain ⟨_, i, z⟩ := List.mem_map.1 m; obtain ⟨rfl, z⟩ := Prod.mk.inj z; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((one ..).symm.trans z)
  obtain ⟨r, rd', rfl⟩ := Option.map_eq_some_iff.1 rd
  exact ⟨_, _, _, _, _, _, _, List.mem_map_of_mem i, yes, r, rd', fun ⟨w, i, s, j, k⟩ => let ⟨v, a, b⟩ := gives _ _ _ _ _ w i s j k; no ⟨v, a, _, rfl, b⟩⟩
omit sound
theorem sides [Fintype ι] (side : B.Reading → ι) {At : ι → _} (s : ∀ i, VerdictsSoundAdaptiveAtEach B variants e e' (At i) δ) (own : ∀ w g p o r, At (side r) w g p o r → Right w g p o r) :
    VerdictsSoundAdaptiveAtEach B variants e e' Right (Fintype.card ι * δ · ·) := fun a b n St c d p q => by
  refine (Bond.prob_sum _ (fun _ => id) (fun _ _ => id) (fun _ => (PMF.map_id _).symm) (fun _ _ => (PMF.map_id _).symm) ?_).trans ((Finset.sum_le_sum fun i _ => s i a b n St c d p q).trans_eq (by simp))
  rintro - ⟨_, _, _⟩ ⟨u, v, w, x, y, z, t, i, j, r, k, no⟩
  exact ⟨side r, u, v, w, x, y, z, t, i, j, r, k, fun ⟨w, m, g, m', f⟩ => no ⟨w, m, g, m', own _ _ _ _ _ f⟩⟩
end KL.Among
