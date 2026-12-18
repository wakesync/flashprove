-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowClassMasks.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondClass
import KL.MenuTidy
open KL KL.Spec Finset Function
open Conditions (IsMask AllowsEnds)
namespace Allow.ClassFormat
open Menu
variable {W : World} {m : Mask} {n : ℕ}
abbrev Gives (w : Tensors) (m : Mask) (n : ℕ) : Prop := IsMask w m.layer m.key (m.axis.top + 1) m.grain n
theorem gives (ok : m.ok) (small : ∀ n l, 2 * |W n l| < prime) (h : ∀ a ∈ bitRule m.on :: m.rules, ∀ e, Ok e → prime ∣ a.val W e) : Gives W.weights m (m.live W.weights) := by
  have R := (Mask.runs ok small h).1
  obtain ⟨g, n, hn⟩ := of_decide_eq_true ok
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (m.axis.top.succ_pos.trans_eq hn)
  have top : m.coarse.top + 1 = n := by rw [Mask.coarse, hn, Nat.mul_div_cancel_left _ g]; exact Nat.sub_add_cancel n0
  simp only [Mask.rules, List.forall_mem_cons] at h
  refine ⟨(card_filter_le ..).trans_eq (card_range _), R.1, fun j hj => ⟨R.2 j (by omega), Eq.trans ?_ (R.2 j (by omega))⟩⟩
  have := (h.2.1 _ ((ok_zero.update (v := m.coarse) (i := j / m.grain) (by have := Nat.div_lt_of_lt_mul (hj.trans_eq hn); omega)).update (v := m.fine) (Nat.le_sub_one_of_lt (Nat.mod_lt j g)))).neg_right
  show W ⟨.weight, m.layer, m.key⟩ [j / m.grain] = W m.name [j]
  exact eq_of_small (by simpa [Mask.raw, Mask.coarse, Mask.fine, Nat.sub_add_cancel g, Nat.div_add_mod] using this) (small ..) (by rw [show W m.name [j] = _ from R.2 j (by omega)]; split_ifs <;> simp)
theorem of_gives (ok : m.ok) (h : Gives W.weights m n) : (∀ e, Ok e → m.on.val W e = (if e m.axis < n then 1 else 0) ∧ ∀ a ∈ m.rules, a.val W e = 0) ∧
    (∀ e, (m.raw (.num 0)).val W e = if 0 < n then 1 else 0) ∧ ∀ e, m.entries.val W e = n := by
  obtain ⟨g, N, hN⟩ := of_decide_eq_true ok
  obtain ⟨le, ⟨k, rfl⟩, h⟩ := h
  have N0 : 0 < N := Nat.pos_of_mul_pos_left (m.axis.top.succ_pos.trans_eq hN)
  have top : m.coarse.top + 1 = N := by rw [Mask.coarse, hN, Nat.mul_div_cancel_left _ g]; exact Nat.sub_add_cancel N0
  have kN : k ≤ N := Nat.le_of_mul_le_mul_left (le.trans_eq hN) g
  have raw (j) (hj : j < N) : W ⟨.weight, m.layer, m.key⟩ [j] = if j < k then 1 else 0 := by
    have := (h (m.grain * j) (hN ▸ Nat.mul_lt_mul_of_pos_left hj g)).2
    simpa only [Nat.mul_div_cancel_left _ g, Nat.mul_lt_mul_left g, World.weights] using this
  refine ⟨fun e he => ⟨by simpa [Mask.on, Mask.name, World.weights] using (h _ (Nat.lt_succ_of_le (he m.axis))).1, ?_⟩, fun e => by simp [Mask.raw, raw 0 N0, g], fun e => ?_⟩
  · have c : e m.coarse < N := by have := he m.coarse; omega
    have f : e m.fine < m.grain := by have : e m.fine ≤ m.grain - 1 := he m.fine; omega
    simp only [Mask.rules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    · have x := h (m.grain * e m.coarse + e m.fine) (by rw [hN]; nlinarith)
      rw [Nat.mul_add_div g, Nat.div_eq_of_lt f, add_zero] at x
      have t : m.fine.top + 1 = m.grain := Nat.sub_add_cancel g
      simp [Mask.raw, t, sub_eq_zero]; exact x.1.trans x.2.symm
    · simp only [Ex.val_mul, Ex.val_sum, top]
      have d : m.before ≠ m.coarse := by simp [Mask.before, Mask.coarse]
      simp [Mask.raw, d, add_comm 1]
      intro b; rw [raw _ b, raw _ (by omega)]; split_ifs <;> omega
    · simp [Mask.raw, raw _ c, raw 0 N0]; split_ifs <;> omega
  · simp only [Mask.entries, Mask.raw, Ex.val_mul, Ex.val_num, Ex.val_sum, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, update_self, top]
    rw [sum_congr rfl fun j hj => raw j (mem_range.1 hj), sum_boole, card_run kN fun _ _ => .rfl, Nat.cast_mul]
theorem Gives.live {w : Tensors} (h : Gives w m n) : m.live w = n := card_run h.1 fun j hj => by rw [show w m.layer m.name.key [j] = _ from (h.2.2 j hj).1]; simp
theorem Gives.runs {w : Tensors} (h : Gives w m n) : m.Runs w := ⟨h.live ▸ h.2.1, fun j hj => h.live ▸ (h.2.2 j (Nat.lt_succ_of_le hj)).1⟩
/-- The first n entries are ones. -/
def leading (n : ℕ) : List ℕ → ℤ | [j] => if j < n then 1 else 0 | _ => 0
theorem gives_run {w : Tensors} (g : 0 < m.grain) (le : n ≤ m.axis.top + 1) (d : m.grain ∣ n) (a : w m.layer (m.key ++ "*") = leading n) (b : w m.layer m.key = leading (n / m.grain)) : Gives w m n := by
  obtain ⟨k, rfl⟩ := d; refine ⟨le, ⟨k, rfl⟩, fun j _ => ⟨by rw [a]; rfl, ?_⟩⟩
  rw [b, leading, Nat.mul_div_cancel_left _ g]; simp only [Nat.div_lt_iff_lt_mul g, mul_comm]
variable [Depth]
/-- A family's masks and switches: it has d layers, or is off. -/
structure Lit (F : Family) (w : Tensors) (yes : Prop) (d : ℕ) : Prop where
  masks : ∀ i ≤ layers, ∀ m ∈ F.masks i, ∃ n, Gives w m n
  lit : ∀ i ≤ layers, yes ∧ i ≤ d → F.on i w (F.lead i) = 1
  dark : ∀ i ≤ layers, ¬(yes ∧ i ≤ d) → F.on i w (F.lead i) = 0
  parts : ∀ i < layers, ∀ q ∈ F.parts, F.on (i + 1) w q.1 = (q.2.map (F.on (i + 1) w)).sum ∧ ∀ k ∈ q.2, F.on (i + 1) w k = 0 ∨ F.on (i + 1) w k = 1
  needs : ∀ i < layers, ∀ q ∈ F.needs (i + 1), F.on (i + 1) w q.1 = 1 → 0 < q.2.live w
/-- **The common rules in plain words**: the family F with d layers and n channels. -/
structure Common (fs : List Family) (w : Tensors) (F : Family) (d n : ℕ) : Prop where
  mem : F ∈ fs
  set : ∀ G ∈ fs, Lit G w (G.name = F.name) d
  deep : 0 < d ∧ d ≤ layers ∧ ∀ i < layers, w (i + 1) skips [0] = if i < d then 0 else 1
  width : 0 < n ∧ Gives w Menu.wide n
  bytes : Gives w Menu.bytes F.head.length
  ends : AllowsEnds w tokens F.head.length n (F.squares.val (ofWeights w) fun _ => 0)
/-- What the way back takes of the families. -/
structure Plain (fs : List Family) : Prop where
  ok : Menu.ok fs
  flat : Depth.plus = false
  names : (fs.map (·.name)).Nodup
  kinds : ∀ F ∈ fs, ∀ k ∈ F.parts.map (·.1) ++ (List.range layers).flatMap fun i => (F.needs (i + 1)).map (·.1), k ∈ F.whole :: F.parts.flatMap (·.2)
  squares : ∀ F ∈ fs, F.squares.free = [] ∧ ∀ w, Menu.wide.Runs w → 0 ≤ F.squares.val (ofWeights w) fun _ => 0
end Allow.ClassFormat
