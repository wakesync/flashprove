-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's tables for long requests exist. -/
import Chain.Opened
import Floats.HonestRun
noncomputable section
open scoped Classical
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain
variable [Setting] [Unclassed] [M : Far] {Q : Readable.Seating.V} {b : Branch} {met held}
theorem Begins.fills {kept S r n steps late marks σ} (B : Begins kept S r n steps late b met held marks)
    (one : b.Format (Bfloat.weightsIn (σ wts))) {a} (some : Rolled Q (σ 14) a)
    (s : ServesIf held b (Bfloat.weightsIn (σ wts)) (guardIn (σ guardWts)) (Rolled Q (σ 14))) :
    ∃ θ, Fills Q (kept, steps ++ late, S) σ θ := by
  obtain ⟨θ', e⟩ := Shelves.exists_hold B.stock.1 fun q => Bfloat.stocked (σ wts) (σ guardWts) (q.2, q.1)
  have hold : kept.Hold _ _ (bitsOnly θ') := fun q m => by rw [← e q m]; rfl
  obtain ⟨_, k⟩ := B.realizes hold tame_up (fun _ _ => rfl) one
  obtain ⟨Θ, tame, off, filled, meets, short, ⟨implied, tabled⟩, told⟩ := k.honest _ _ some s
  have same : pairing (steps ++ late) = pairing steps := by rw [pairing, filterMap_append]; exact append_right_eq_self.2 B.pairs.1
  have R := B.ready hold; have each := (B.staged 0 True).each; have P := R.plated
  rw [← same] at off
  set numbers := (pairing (steps ++ late)).map (·.2.1.number); set plans := plansOf (steps ++ late)
  have rules : ∀ x ∈ plans, ∀ y ∈ x.closing, y.toGrid.card = Model.card ∧ y.rules = [] := forall_mem_map.2 fun x c y u =>
    let ⟨_, _, z⟩ := (each x c).1; (z.staged.closing y u).imp_right And.left
  have neat y (m : y ∈ closings plans) := let ⟨x, c, u⟩ := mem_flatMap.1 m
    Ruled.V.Full.neat ⟨filled y m, (meets x c).closing y u⟩ (P.tables y m).1 ((rules x c y u).1 ▸ (R.ready 0 []).cards) tame
  let θ i := if i ∈ numbers ++ ids (closings plans) then tabsP Θ i else bitsOnly θ' i
  have table {y} (m : y ∈ closings plans) : θ y.id = tabsP Θ y.id := if_pos (mem_append_right _ (mem_map_of_mem m))
  replace hold : kept.Hold _ _ θ := fun q m => (if_neg fun u => (mem_append.1 u).elim (fun u => (R.low _ u).2 (mem_map_of_mem m))
    fun u => let ⟨y, c, e⟩ := mem_map.1 u; (Nat.lt_succ_of_le (Ring.le_largest (mem_append_left _ (mem_map_of_mem m)))).not_ge
      (e ▸ (P.tables y c).2.1)).trans (hold q m)
  have is : up S.named θ = Θ := funext fun i => by
    by_cases m : i ∈ numbers ++ ids (closings plans); swap; · exact (up_congr (if_neg m)).trans (off i m).symm
    refine (up_congr (if_pos m)).trans ((mem_append.1 m).elim (fun u => ?_) fun m =>
      let ⟨y, c, e⟩ := mem_map.1 m; e ▸ up_down ((R.ready 0 []).off (P.tables y c).2.1) (neat y c).2)
    obtain ⟨q, c, rfl⟩ := mem_map.1 u; have z := implied q (same ▸ c)
    exact (up_sums (R.unnamed u) (funext fun l => by rw [tabsP, z, Dya.into_lift])).trans z.symm
  obtain ⟨_, k⟩ := B.realizes hold tame (fun _ _ => is ▸ rfl) one
  replace R := (B.ready hold).ready θ []
  have one := R.one one; have whole := R.whole; rw [show Bill.θ _ = θ from funext fun _ => ite_self _] at one whole
  have bounded := k.bounded fun x m => have c : x ∈ plans := map_subset _ (subset_append_right ..) m
    { meets x c with closing y u η i := ((meets x c).closing y u η i).move (rules x c y u).2 fun _ _ => rfl
                     sites y u η i := ((meets x c).sites y u η i).imp_right (.imp_right fun _ => nofun) }
  refine ⟨θ, hold, by rwa [is, Implied, same], ⟨fun i l e => ?_, fun y m => neat_congr (neat y m).1 (table m), is ▸ meets, one.2, one.1,
    is ▸ short, whole⟩, by rw [is, pairsAt, same]; exact ⟨bounded.1, bounded.2, tabled⟩, fun o m a s => ?_⟩
  · simp only [θ]; split; · exact (tame i l e).imp (fun e => by simp [tabsP, e]) fun e => by simp [tabsP, e]
    unfold bitsOnly; split; exacts [.inl rfl, .inr (by simp_all)]
  obtain ⟨_, c, u⟩ := mem_flatMap.1 m; obtain ⟨x, d, rfl⟩ := mem_map.1 c; obtain ⟨⟨_, _, z⟩, F⟩ := each x d
  refine ((said_toP (F.said o u)).2 (told a s o m)).congr (SayableBy.toP (F.said o u)) (forall_mem_map.2 fun p v j k => ?_)
  obtain k | k := mem_append.1 (z.staged.due _ (mem_flatMap.2 ⟨o, u, mem_map_of_mem v⟩) (toP_tensorReads ▸ k))
  exacts [is ▸ whole j k, let ⟨y, c, _, e⟩ := ((B.ready hold).ready 0 _).hashed z.staged k; e ▸ (table c).symm]
end Readable.Direct.Dy
