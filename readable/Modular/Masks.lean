-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights of the masks, and what a message's share reads of the coins. -/
import Modular.Cube
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Sumcheck
open KL Finset Function
variable [Setting] [Judge] (g : Degrees)

/-- What entry i of a message adds at the coin x, once the coefficient of X has been solved for. -/
def sentAt (x : F) (i : ℕ) : F := x ^ exponent i - (if i = 0 then 2 else 1) * x
/-- The claim after all rounds, from the first claim and the messages. -/
def claimed (ρ : ℕ → F) (first : F) (h : ℕ → ℕ → F) : F := first * ∏ a ∈ range g.rounds, ρ a +
  ∑ a ∈ range g.rounds, ∑ i ∈ range (g.at' a), sentAt (ρ a) i * h a i * ∏ b ∈ Ico (a + 1) g.rounds, ρ b
theorem shareF_congr {b n ρ ρ'} (h : ∀ a, a + 1 < b → ρ a = ρ' a) : shareF g b n ρ = shareF g b n ρ' := by
  have (a) (le : a ≤ b - 1) : productsF ρ a = productsF ρ' a ∧ powersF g ρ a = powersF g ρ' a := by
    induction a with
    | zero => exact ⟨rfl, rfl⟩
    | succ a ih => simp only [productsF, powersF, ih (by omega), h a (by omega), and_self]
  simp only [shareF, this _ le_rfl]
theorem gives_ranking : Gives (Degrees.ranking.V g) fun w => ∀ j < g.masks, ∀ t < g.masks, w [j, t] = rankF g j t := by
  refine (gives_mapM (l := blocks g) fun _ _ => gives_define).bind fun turned h => gives_define.mono fun w e j hj t ht => ?_
  refine (congrArg (·.entry [j, t]) e).trans ((held_two _ hj ht).trans (congrArg (_ + List.sum ·) ?_))
  change List.map _ ((blocks g).zip turned) = _
  clear e; generalize blocks g = l at h
  induction h with
  | nil => rfl
  | cons e _ ih =>
    refine congrArg₂ _ (congrArg _ (sum_congr rfl fun m a => sum_congr rfl fun i b => congrArg _ ?_)) ih
    exact (congrArg (·.entry [m, i]) e).trans (held_two _ (mem_range.1 a) (mem_range.1 b))

variable {r : List CoinV}
theorem pointOf_at {a} (h : a < r.length) : pointOf r a = r[a].val 0 := by simp [pointOf, h]
theorem productOf_drop (a) : productOf.V (r.drop a) = ∏ b ∈ Ico a r.length, pointOf r b := by
  rw [productOf.V, ← List.ofFn_getElem (xs := r.drop a), List.map_ofFn, List.prod_ofFn, prod_Ico_eq_prod_range, ← List.length_drop, prod_range]
  exact prod_congr rfl fun i _ => by rw [pointOf_at (by have := i.2; simp at this; omega)]; simp
theorem productOf_eq : productOf.V r = ∏ b ∈ range r.length, pointOf r b := by simpa using productOf_drop (r := r) 0
theorem sum_zipIdx (f : CoinV × ℕ → F) (f' : ℕ → F) (h : ∀ a (h : a < r.length), f (r[a], a) = f' a) :
    (r.zipIdx.map f).sum = ∑ a ∈ range r.length, f' a := by
  rw [← List.ofFn_getElem (xs := r.zipIdx), List.map_ofFn, List.sum_ofFn, ← List.length_zipIdx (l := r) (i := 0), sum_range]
  exact sum_congr rfl fun i _ => by simpa using h i (by simpa using i.2)
theorem sum_exponents {d} (pos : 0 < d) (f : ℕ → F) : ((0 :: List.range' 2 (d - 1)).map f).sum = ∑ i ∈ range d, f (exponent i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  rw [sum_range_succ', add_comm _ (f _), List.map_cons, List.sum_cons, List.range'_eq_map_range, List.map_map]
  refine congrArg₂ _ rfl ((List.sum_toFinset _ List.nodup_range).symm.trans ?_)
  simp [exponent, add_comm 2, List.toFinset_range]
theorem tables {m} (le : m ≤ r.length) : (r.take m).zipIdx.foldl (fun (s : List ArrV × List (List ArrV)) x =>
      (s.1.concat (nextProducts (x.1.val 0) x.2 s.1.getLast!), s.2 ++ [nextPowers g (x.1.val 0) x.2 s.2.getLast!]))
      ([default], [(bands g).map fun _ => default]) =
    ((List.range (m + 1)).map (productsF (pointOf r)), (List.range (m + 1)).map (powersF g (pointOf r))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.take_succ_eq_append_getElem le, List.zipIdx_append, List.foldl_append, ih (by omega)]
    simp [List.range_succ, productsF, powersF, pointOf_at le, min_eq_left (Nat.le_of_succ_le le)]
theorem gives_weights (h : r.length = g.rounds) (pos : ∀ a < g.rounds, 0 < g.at' a) : Gives (Degrees.weights.V g r) fun w => ∀ j < g.masks,
    w [j] = claimed g (pointOf r) (shareF g 0 0 0 j) fun a i => shareF g (a + 1) (exponent i) (pointOf r) j := by
  unfold Degrees.weights.V
  refine (gives_constants _).bind fun up hu => (gives_constants _).bind fun down hd => ?_
  refine Gives.bind_eq ((gives_forIn (fun x _ s => ?_) _).mono fun _ e => e.trans (r.dropLast_eq_take ▸ tables g (Nat.sub_le ..))) ?_
  · refine gives_define.bind fun y e => Gives.bind_eq (v := nextPowers g (x.1.val 0) x.2 s.2.getLast!) (gives_mapM_eq fun q _ => gives_ite
      (fun c => gives_pure (if_pos c).symm) fun c => gives_define.bind fun z e => gives_pure (e.trans (if_neg c).symm)) (gives_pure ?_)
    exact congrArg (fun y => ForInStep.yield (s.1.concat y, _)) e
  extract_lets products powers share
  have hs (b n) (le : b ≤ r.length) : Gives (share b n) (·.toArrV = ArrV.held ⟨[g.masks], onFirst fun j => onNone (shareF g b n (pointOf r) j)⟩) := by
    have lt : b - 1 < r.length - 1 + 1 := by omega
    have e : products[b - 1]! = productsF (pointOf r) (b - 1) ∧ powers[b - 1]! = powersF g (pointOf r) (b - 1) := by simp [products, powers, lt]
    simp only [share, e, hu, hd]
    exact (gives_mapM_eq (g := bandTerm g b) fun q _ => (gives_constants _).bind fun ones e => gives_pure (by rw [e]; rfl)).bind_eq gives_define
  refine (hs 0 0 (Nat.zero_le _)).bind fun whole hw => (gives_flatMapM fun x m => gives_mapM_eq fun n _ =>
    (hs _ n (by have := List.snd_lt_of_mem_zipIdx m; omega)).bind fun u e => gives_pure (congrArg (fun (u : ArrV) j => _ * u [j] * _) e)).bind_eq (gives_define.mono fun w e j hj => ?_)
  refine (congrArg (·.entry [j]) e).trans ((held_one _ hj).trans ?_)
  rw [hw, held_one _ hj, claimed, ← h, productOf_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg₂ _ rfl (sum_zipIdx _ _ fun a lt => ?_)
  rw [comp_apply, List.map_map, sum_exponents (pos a (h ▸ lt))]
  refine sum_congr rfl fun i _ => ?_
  simp only [comp_apply, held_one _ hj, productOf_drop, sentAt, pointOf_at lt]
  by_cases z : i = 0 <;> simp [exponent, z]
end Readable.Direct.Mod.Sumcheck
