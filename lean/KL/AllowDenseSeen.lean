-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseSeen.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowLive
import KL.AllowDenseBack
import KL.MenuLean
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Allow.DenseEq
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle NeuronsInRange innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Dense (LayerInRange HeadFits AttentionFits NeuronsFit LengthsFit)
theorem onBits_at (x : ℤ) (cs : List ℤ) : ∀ first, (cs.mapIdx fun i a => a * Conditions.bitOf x (first + i)).sum = Spec.weigh (Spec.bit x) first cs := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro f; rw [List.mapIdx_cons, List.sum_cons, Spec.weigh, ← ih (f + 1)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]; rfl
theorem onBits_eq (x : ℤ) (cs) : Conditions.onBits cs x = Spec.weigh (Spec.bit x) 0 cs := by
  rw [← onBits_at]; simp [Conditions.onBits]
theorem zip_at (b : ℕ → ℤ) (cs : List ℤ) : ∀ (l : List ℤ) first, (∀ k, l.getD k 0 = b (first + k)) → (List.zipWith (· * ·) cs l).sum = Spec.weigh b first cs := by
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro l f h
    rcases l with _ | ⟨x, l⟩
    · have z : ∀ (cs : List ℤ) f, (∀ k, b (f + k) = 0) → Spec.weigh b f cs = 0 := by
        intro cs; induction cs with
        | nil => intros; rfl
        | cons c cs ih => intro f h; rw [Spec.weigh, ih (f + 1) fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (k + 1)]; simpa using .inr (h 0)
      rw [z _ f fun k => by simpa using (h k).symm]; simp
    · rw [List.zipWith_cons_cons, List.sum_cons, Spec.weigh, ih l (f + 1) fun k => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (k + 1)]
      have := h 0; simp at this; rw [this]
abbrev cells (c : Ints.Cells) := c
theorem cells_eq (c : Ints.Cells) (x : ℤ) : Conditions.cellsValue c x = c.step x * c.factor x := by
  have hc : ((c.unit x).elim 0 (fun u => (u.1 : ℤ))) = (c.code x : ℤ) := by unfold Ints.Cells.code; cases c.unit x <;> rfl
  unfold Conditions.cellsValue Ints.Cells.step Ints.Cells.factor Ints.Cells.stepAt Ints.Cells.factorAt
  simp only [onBits_eq, cells]
  change Spec.weigh (Spec.bit ((c.unit x).elim 0 (fun u => (u.1 : ℤ)))) 0 c.coarse * (c.one + Spec.weigh (Spec.bit (c.gap x / 2 ^ (c.cell - 6))) 0 c.low + (List.zipWith (· * ·) c.high ((List.range c.size).map (Conditions.bitOf ((c.unit x).elim 0 (fun u => (u.1 : ℤ)))) ++ (if x = 0 then 1 else 0) :: c.gates.map fun g => (g.1 + Spec.weigh (Spec.bit (c.gap x / 2 ^ (c.cell - 6))) 0 g.2) / 2)).sum) = _
  rw [hc]
  refine congrArg _ (congrArg _ (zip_at _ _ _ _ fun k => ?_))
  rw [Nat.zero_add]
  unfold Ints.Cells.upper
  show (List.append _ _).getD k 0 = _
  by_cases a : k < c.size
  · rw [if_pos a]; show (_ ++ _ : List ℤ).getD k 0 = _
    rw [List.getD_append _ _ _ _ (by simpa using a)]
    rw [List.getD_eq_getElem _ _ (by simpa using a)]; simp; rfl
  · rw [if_neg a]; show (_ ++ _ : List ℤ).getD k 0 = _
    rw [List.getD_append_right _ _ _ _ (by simpa using a)]
    simp only [List.length_map, List.length_range]
    by_cases b : k = c.size
    · subst b; simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = c.size + 1 + j := ⟨k - (c.size + 1), by omega⟩
      rw [if_neg b, show c.size + 1 + j - c.size = j + 1 by omega, show c.size + 1 + j - (c.size + 1) = j by omega, List.getD_cons_succ]
      by_cases d : j < c.gates.length
      · rw [List.getD_eq_getElem _ _ (by simpa using d), List.getD_eq_getElem _ _ d]; simp
      · rw [List.getD_eq_default _ _ (by simpa using d), List.getD_eq_default _ _ (by omega)]; rfl
theorem spare_is [Reach] (c : Cells) (six : 6 ≤ c.cell) : IsSpare c (512 * 2 ^ Reach.more * c.most) ((Llama.soft c 0).weight 0) := ⟨fun a b => by
  obtain ⟨n, hn, pos⟩ : ∃ n : ℤ, 512 * 2 ^ Reach.more = n ∧ 0 ≤ n := ⟨_, rfl, by positivity⟩
  rw [hn]
  have fold (l : List ℤ) : ∀ z, a + n * l.foldl max z < b ↔ a + n * z < b ∧ ∀ v ∈ l, a + n * v < b := by
    induction l with
    | nil => simp
    | cons x l ih => intro z; rw [List.foldl_cons, ih, List.forall_mem_cons, ← and_assoc, mul_max_of_nonneg _ _ pos]; exact and_congr_left' (by omega)
  have p : 2 ^ c.cell = 2 ^ (c.cell - 6) * 64 := by rw [show 64 = 2 ^ 6 from rfl, ← pow_add, Nat.sub_add_cancel six]
  have key (u) (hu : u < c.units.length) (r) (hr : r < 2 ^ c.cell) : (Conditions.cellsValue c) (2 ^ c.cell * u + r + 1 : ℕ) = c.stepAt c.units[u].1 * c.factorAt c.units[u].1 ((r / 2 ^ (c.cell - 6) : ℕ) + 64 * c.units[u].2) 0 := by
    have x : ((2 ^ c.cell * u + r + 1 : ℕ) : ℤ) - 1 = (2 ^ c.cell * u + r : ℕ) := by push_cast; ring
    have un : c.unit (2 ^ c.cell * u + r + 1 : ℕ) = some c.units[u] := by
      rw [Cells.unit, x, show (2 : ℤ) ^ c.cell = (2 ^ c.cell : ℕ) by simp, ← Int.natCast_div, Int.toNat_natCast, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr]; exact List.getElem?_eq_getElem hu
    refine (cells_eq c _).trans ?_
    simp only [Cells.step, Cells.factor, Cells.code, Cells.gap, un, Option.elim_some, x, Nat.cast_eq_zero, Nat.add_one_ne_zero, if_false]
    congr 2; norm_cast
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, p, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  rw [Cells.most, fold]; simp only [Cells.weights, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]
  change (∀ x ≤ 2 ^ c.cell * c.units.length, _) ↔ _
  have z : (Conditions.cellsValue c) (0 : ℕ) = c.step 0 * c.factor 0 := cells_eq c 0
  constructor
  · refine fun h => ⟨z ▸ h 0 (Nat.zero_le _), fun x m j hj => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem m
    have hr : 2 ^ (c.cell - 6) * j < 2 ^ c.cell := p ▸ Nat.mul_lt_mul_of_pos_left hj (by positivity)
    have := h (2 ^ c.cell * u + 2 ^ (c.cell - 6) * j + 1) (by nlinarith only [hr, Nat.mul_le_mul_left (2 ^ c.cell) (Nat.succ_le_of_lt hu), Nat.mul_succ (2 ^ c.cell) u])
    rwa [key u hu _ hr, Nat.mul_div_cancel_left _ (by positivity)] at this
  · rintro ⟨h0, h⟩ (_ | x) le; · rwa [z]
    have hu : x / 2 ^ c.cell < c.units.length := Nat.div_lt_of_lt_mul le
    have hr : x % 2 ^ c.cell < 2 ^ c.cell := Nat.mod_lt _ (by positivity)
    have := key _ hu _ hr; rw [Nat.div_add_mod] at this; rw [this]
    exact h _ (List.getElem_mem hu) _ (Nat.div_lt_of_lt_mul (p ▸ hr)), cells_eq c 0⟩
theorem count_le (m n) : Conditions.live m n ≤ n := Nat.count_le _
theorem ev_move {b n n'} : ∀ {a : List ℕ} {P Q : List ℕ → Prop}, (∀ u : List ℕ, u.length = a.length → ((∀ g < n, Everywhere b fun v => P (u ++ g :: v)) ↔ ∀ g < n', Everywhere b fun v => Q (u ++ g :: v))) →
    (Everywhere (a ++ n :: b) P ↔ Everywhere (a ++ n' :: b) Q)
  | [], _, _, h => by simpa only [List.nil_append, ev_cons] using h [] rfl
  | x :: a, _, _, h => by simp only [List.cons_append, ev_cons]; exact forall₂_congr fun y _ => ev_move fun u k => h (y :: u) (congrArg (· + 1) k)
theorem modify_at (u : List ℕ) (g v) (f : ℕ → ℕ) : (u ++ g :: v).modify u.length f = u ++ f g :: v := by induction u <;> simp [*]
variable [Menu.Depth] (D : Llama.Dial)
abbrev K := Menu.intsParts D
theorem split_iff (i : ℕ) (k : String) : (K D).split ⟨.weight, i, k⟩ = decide (k = "mask/dense*") := by
  simp [Menu.Parts.split, Menu.intsParts, Menu.Family.placing]
theorem seen_plain (W : Tensors) (i : ℕ) (k : String) (h : (K D).weights.lookup k = none ∧ k ≠ "mask/dense*") : (K D).seen W i k = W i k := by
  funext l
  show (K D).see (ofWeights W) ⟨.weight, i, k⟩ l = _
  unfold Menu.Parts.see
  rw [split_iff]; simp only [h.2, decide_false, Bool.false_eq_true, if_false]
  rw [show (K D).spot ⟨.weight, i, k⟩ = none from h.1]
  rfl
theorem seen_spot (W : Tensors) (i : ℕ) (k : String) (j t : ℕ) (h : (K D).weights.lookup k = some (j, t)) (n : k ≠ "mask/dense*") (l : List ℕ) (m : l.getD j 0 ≤ t) :
    (K D).seen W i k l = W i k (l.modify j (if t = 255 then Spec.placed (((K D).parts i).live W) (((K D).groups i).live W) else id)) := by
  show (K D).see (ofWeights W) ⟨.weight, i, k⟩ l = _
  unfold Menu.Parts.see
  rw [split_iff]; simp only [n, decide_false, Bool.false_eq_true, if_false]
  rw [show (K D).spot ⟨.weight, i, k⟩ = some (j, t) from h]
  simp only [m, if_true]; rfl
theorem seen_past (W : Tensors) (i : ℕ) (k : String) (j t : ℕ) (h : (K D).weights.lookup k = some (j, t)) (n : k ≠ "mask/dense*") (l : List ℕ) (m : ¬l.getD j 0 ≤ t) :
    (K D).seen W i k l = 0 := by
  show (K D).see (ofWeights W) ⟨.weight, i, k⟩ l = _
  unfold Menu.Parts.see
  rw [split_iff]; simp only [n, decide_false, Bool.false_eq_true, if_false]
  rw [show (K D).spot ⟨.weight, i, k⟩ = some (j, t) from h]
  simp only [m, if_false]
theorem seen_mask (W : Tensors) (i j : ℕ) : (K D).seen W i "mask/dense*" [j] = if j < ((K D).parts i).live W * ((K D).groups i).live W then 1 else 0 := by
  show (K D).see (ofWeights W) ⟨.weight, i, "mask/dense*"⟩ [j] = _
  unfold Menu.Parts.see
  rw [split_iff]; rfl
theorem parts_is (W : Tensors) (i : ℕ) : ((K D).parts i).live W = Conditions.live (W i "mask/dense*") 4 := by rw [Conditions.live_eq_old]; rfl
theorem groups_is (W : Tensors) (i : ℕ) : ((K D).groups i).live W = Conditions.live (W i "mask/dense_groups*") 64 := by rw [Conditions.live_eq_old]; rfl
theorem dense_live (W : Tensors) (i : ℕ) : (Sized.denseMask i).live ((K D).seen W) = Conditions.live (W i "mask/dense*") 4 * Conditions.live (W i "mask/dense_groups*") 64 := by
  show #{j ∈ range 256 | (K D).seen W i "mask/dense*" [j] = 1} = _
  have h : Conditions.live (W i "mask/dense*") 4 * Conditions.live (W i "mask/dense_groups*") 64 ≤ 256 := Nat.mul_le_mul (count_le _ _) (count_le _ _)
  rw [← parts_is D, ← groups_is D] at h ⊢
  simp only [seen_mask]
  rw [show ({j ∈ range 256 | (if j < ((K D).parts i).live W * ((K D).groups i).live W then (1 : ℤ) else 0) = 1} : Finset ℕ) = range (((K D).parts i).live W * ((K D).groups i).live W) from ?_, card_range]
  ext j; simp only [mem_filter, mem_range]; constructor
  · rintro ⟨-, b⟩; by_contra c; rw [if_neg c] at b; exact absurd b (by decide)
  · intro b; exact ⟨by omega, if_pos b⟩
theorem group_live (W : Tensors) : Sized.groupMask.live ((K D).seen W) = Conditions.live (W 0 "mask/routed0*") 64 := by
  rw [Conditions.live_eq_old]
  show #{j ∈ range 128 | (K D).seen W 0 "mask/routed0*" [j] = 1} = #{j ∈ range 64 | W 0 "mask/routed0*" [j] = 1}
  congr 1
variable (W : Tensors) (i : ℕ)
def spots : List (String × ℕ × ℕ) := ("mask/routed0*", 0, 63) :: Menu.grouped "" 0 255 ["counts"] ++ Menu.grouped "routed_" 1 63 ["counts"]
def π : ℕ → ℕ := placed (Conditions.live (W i "mask/dense*") 4) (Conditions.live (W i "mask/dense_groups*") 64)
theorem plain (k) (h : spots.lookup k = none ∧ k ≠ "mask/dense*") : (K D).seen W i k = W i k := seen_plain D W i k h
theorem at_own (k) (u : List ℕ) (g v) (h : spots.lookup k = some (u.length, 255) ∧ k ≠ "mask/dense*") (hg : g < 256) : (K D).seen W i k (u ++ g :: v) = W i k (u ++ π W i g :: v) := by
  rw [seen_spot D W i k _ _ h.1 h.2 _ (by simp; omega), modify_at, parts_is, groups_is]; rfl
theorem at_routed (k) (u : List ℕ) (g v) (h : spots.lookup k = some (u.length, 63) ∧ k ≠ "mask/dense*") : (K D).seen W i k (u ++ g :: v) = if g < 64 then W i k (u ++ g :: v) else 0 := by
  split_ifs with c
  · rw [seen_spot D W i k _ _ h.1 h.2 _ (by simp; omega), modify_at]; rfl
  · exact seen_past D W i k _ _ h.1 h.2 _ (by simp; omega)
def π_ok (j) (h : j < 256) := placed_ok _ (Nat.lt_succ_of_le (count_le (W i "mask/dense*") 4)) _ (Nat.lt_succ_of_le (count_le (W i "mask/dense_groups*") 64)) j h
theorem ev_own (a : List ℕ) {b k} {lo hi : ℤ} (h : spots.lookup k = some (a.length, 255) ∧ k ≠ "mask/dense*") :
    Everywhere (a ++ 256 :: b) (fun l => lo ≤ (K D).seen W i k l ∧ (K D).seen W i k l < hi) ↔ Everywhere (a ++ 256 :: b) fun l => lo ≤ W i k l ∧ W i k l < hi := ev_move fun u e => by
  constructor <;> intro H g hg
  · have p := π_ok W i g hg
    simpa only [at_own D W i k u _ _ (e ▸ h) p.1.2, π, p.2.1.2] using H _ p.1.2
  · simp only [at_own D W i k u _ _ (e ▸ h) hg]; exact H _ (π_ok W i g hg).1.1
theorem ev_routed (a : List ℕ) {b k} {lo hi : ℤ} (h : spots.lookup k = some (a.length, 63) ∧ k ≠ "mask/dense*") (z : lo ≤ 0 ∧ 0 < hi) :
    Everywhere (a ++ 128 :: b) (fun l => lo ≤ (K D).seen W i k l ∧ (K D).seen W i k l < hi) ↔ Everywhere (a ++ 64 :: b) fun l => lo ≤ W i k l ∧ W i k l < hi := ev_move fun u e => by
  simp only [at_routed D W i k u _ _ (e ▸ h)]
  refine ⟨fun H g hg => by simpa only [hg, if_true] using H g (by omega), fun H g _ => ?_⟩
  by_cases c : g < 64 <;> simp only [c, if_true, if_false]; exacts [H g c, fun _ _ => z]
theorem own_seen : NeuronsInRange ((K D).seen W i) "" [] 256 ↔ NeuronsInRange (W i) "" [] 256 :=
  and_congr (forall₂_congr fun k m => ev_own D W i [] (by revert k; decide)) <| and_congr (ev_own D W i [8192] (by decide)) <| and_congr (ev_own D W i [] (by decide)) <|
    and_congr (ev_own D W i [] (by decide)) (forall₂_congr fun k m => ev_own D W i [] (by revert k; decide))
theorem routed_seen : NeuronsInRange ((K D).seen W i) "routed_" [512] 128 ↔ NeuronsInRange (W i) "routed_" [512] 64 :=
  and_congr (forall₂_congr fun k m => ev_routed D W i [512] (by revert k; decide) (by norm_num)) <| and_congr (ev_routed D W i [512, 8192] (by decide) (by norm_num)) <| and_congr (ev_routed D W i [] (by decide) (by norm_num)) <|
    and_congr (ev_routed D W i [] (by decide) (by norm_num)) (forall₂_congr fun k m => ev_routed D W i [] (by revert k; decide) (by simp))
theorem group_congr {w w' : Layer} {half g g'} (h : ∀ k ∈ ["silu", "gates", "half_silu", "grain", "farthest", "curve", "times"], ∀ v, w ("words/" ++ half ++ k) (g :: v) = w' ("words/" ++ half ++ k) (g' :: v)) :
    (SmallCoefficients w half g ↔ SmallCoefficients w' half g') ∧ (ActivationFits w half g ↔ ActivationFits w' half g') := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨a, b, c, d, e, f, k, -⟩ := h
  simp only [SmallCoefficients, ActivationFits, a, b, c, d, e, f, k, and_self]
theorem allows_iff [Reach] (n C) : Own n C ((K D).seen W) ↔ Conditions.Dense.Allows n C Reach.long W := by
  have single (i) (x : String × ℕ) (m : x ∈ Sized.singles 1) : IsSingle ((K D).seen W i) x.1 x.2 ↔ IsSingle (W i) x.1 x.2 := by
    have k : ∀ k ∈ ["words/" ++ x.1, "ints/" ++ x.1, "ints/" ++ (x.1 ++ "/low"), "ints/" ++ (x.1 ++ "/high")], spots.lookup k = none ∧ k ≠ "mask/dense*" := by revert x; decide +kernel
    simp only [List.forall_mem_cons] at k
    simp only [IsSingle, plain D W i _ k.1, plain D W i _ k.2.1, plain D W i _ k.2.2.1, plain D W i _ k.2.2.2.1]
  refine and_congr (and_congr (forall₂_congr fun i _ => forall₂_congr fun x m => single i x (List.mem_append_left _ m)) (and_congr (forall₂_congr fun i _ =>
    and_congr (and_congr (forall₂_congr fun x m => single _ x (List.mem_append_right _ m)) ?_) (and_congr (own_seen ..) (routed_seen ..))) ?_)) (and_congr ?_ (forall₂_congr fun i _ => ?_))
  iterate 3 simp (disch := decide) only [Start, NormTakes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, String.reduceAppend, plain]
  generalize i + 1 = i
  rw [plain D W i _ (by decide), dense_live, group_live]; refine imp_congr_right fun _ => ?_; dsimp only
  unfold Conditions.ownGroups; set P := Conditions.live (W i "mask/dense*") 4; set G := Conditions.live (W i "mask/dense_groups*") 64
  have le : P * G ≤ 256 := Nat.mul_le_mul (count_le _ _) (count_le _ _)
  have lt {g} (m : g ∈ range (P * G)) : g < 256 := (mem_range.1 m).trans_le le
  have lt' {g} (m : g ∈ range (Conditions.live (W 0 "mask/routed0*") 64)) : g < 64 := (mem_range.1 m).trans_le (count_le _ _)
  have im : ({g ∈ range 256 | g / 64 < P ∧ g % 64 < G} : Finset ℕ) = (range (P * G)).image (π W i) := by
    ext g; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨a, b⟩; have p := π_ok W i g (mem_range.1 a)
      exact ⟨_, mem_range.2 ((π_ok W i _ p.1.2).2.2.2 (by rw [p.2.1.2]; exact b)), p.2.1.2⟩
    · rintro ⟨j, a, rfl⟩; have p := π_ok W i j (lt a); exact ⟨mem_range.2 p.1.1, p.2.2.1 (mem_range.1 a)⟩
  have inj : Set.InjOn (π W i) (range (P * G) : Finset ℕ) := fun a x b y e => (π_ok W i a (lt x)).2.1.1.symm.trans ((congrArg _ e).trans (π_ok W i b (lt y)).2.1.1)
  rw [im]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp (disch := decide) only [AttentionFits, HeadFits, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, String.reduceAppend, plain]
  · simp only [NeuronsFit, forall_mem_image, plain D W _ "mask/d0*" (by decide), plain D W _ "words/inner_cap" (by decide), plain D W _ "model/half_root" (by decide), plain D W _ "mask/ints/experts" (by decide), plain D W _ "live/experts" (by decide)]
    refine and_congr_right' (and_congr (forall₂_congr fun g m => ?_) (forall₂_congr fun g m => ?_))
    · have c := group_congr (half := "") fun k p v => at_own D W i _ [] g v (by revert k; decide) (lt m)
      refine and_congr c.1 (and_congr c.2 (forall₂_congr fun k p => ?_))
      have a v : (K D).seen W i ("" ++ k) (g :: v) = W i ("" ++ k) (π W i g :: v) := at_own D W i _ [] g v (by revert k; decide) (lt m)
      simp only [innerOver, List.cons_append, a]
    · have c := group_congr (half := "routed_") (g' := g) fun k p v => (at_routed D W i _ [] g v (by revert k; decide)).trans (if_pos (lt' m))
      refine and_congr c.1 (imp_congr_right fun _ => and_congr c.2 (forall₃_congr fun e _ _ => forall₂_congr fun k p => ?_))
      have a v : (K D).seen W i ("routed_" ++ k) (e :: g :: v) = W i ("routed_" ++ k) (e :: g :: v) := (at_routed D W i _ [e] g v (by rw [List.length_singleton]; revert k; decide)).trans (if_pos (lt' m))
      simp only [innerOver, List.cons_append, a]
  · have a (f : ℤ → ℤ) : ∑ g ∈ range (P * G), (K D).seen W i "words/counts" [g] * f ((K D).seen W i "words/curve" [g]) = ∑ g ∈ (range (P * G)).image (π W i), W i "words/counts" [g] * f (W i "words/curve" [g]) := by
      rw [sum_image inj]; exact sum_congr rfl fun g m => congrArg₂ (· * f ·) (at_own D W i _ [] g [] (by decide) (lt m)) (at_own D W i _ [] g [] (by decide) (lt m))
    have b (f : ℤ → ℤ) : ∑ g ∈ range (Conditions.live (W 0 "mask/routed0*") 64), (K D).seen W i "words/routed_counts" [g] * f ((K D).seen W i "words/routed_curve" [g]) =
        ∑ g ∈ range (Conditions.live (W 0 "mask/routed0*") 64), W i "words/routed_counts" [g] * f (W i "words/routed_curve" [g]) :=
      sum_congr rfl fun g m => congrArg₂ (· * f ·) ((at_routed D W i _ [] g [] (by decide)).trans (if_pos (lt' m))) ((at_routed D W i _ [] g [] (by decide)).trans (if_pos (lt' m)))
    simp only [LengthsFit, NormTakes]
    rw [a fun _ => 1, b fun _ => 1, a (· * productBound + 2 ^ 22), b (· * productBound + 2 ^ 22)]
    simp (disch := decide) only [plain]
end Allow.DenseEq
