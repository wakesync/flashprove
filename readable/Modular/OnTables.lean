-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms on row values and masks leave a late claim as claims on tables. -/
import Modular.Matrix
import Modular.SameWeights
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset
variable [Setting] {ν : Tabs F → Meanings} {s s' s'' : State} {v v' : Rider} {z : SecretV} {t : Table.V} {α β : Type}
local notation "c" => Setting.parameters.cards
/-- The claim has lost v. -/
def Pays (ν : Tabs F → Meanings) (s s' : State) (v : Rider) : Prop := ∃ δ, Gains s s' δ ∧ ∀ θ, δ (ν θ) = -v θ
theorem Pays.trans : Pays ν s s' v → Pays ν s' s'' v' → Pays ν s s'' fun θ => v θ + v' θ :=
  fun ⟨_, a, b⟩ ⟨_, d, e⟩ => ⟨_, a.trans d, fun θ => by simp [b, e, add_comm]⟩
theorem Pays.fine (h : Pays ν s s' v) : s'.Fine := h.choose_spec.1.fine
theorem read_congr {u u' : ℕ → ℕ → F} (h : ∀ a < t.A, ∀ l < 32, u a l = u' a l) (θ) : t.slab.read c u θ = t.slab.read c u' θ :=
  congrArg (KL.clip _) (funext fun _ => sum_congr rfl fun a m => sum_congr rfl fun l k => congrArg (· * _)
      (h a (mem_range.1 m) l (mem_range.1 k)))
theorem onPlaces_eq (A p q) : ∃ b, onPlaces.V A p q = pure b ∧ b.Residue ∧ b.shape = [A, 32] ∧ ∀ a < A, ∀ l < 32,
    p a * q l = b [a, l] :=
  ⟨_, rfl, residue_define _, rfl, fun _ a _ l => (if_pos (.cons (Nat.le_pred_of_lt a) (.cons (Nat.le_pred_of_lt l) .nil))).symm⟩
/-- The masks are sums of row values. -/
theorem masks_read (h : Masking t) (W : ℕ → F) (θ) : ∑ card ∈ range c, ∑ j ∈ range t.J1, ∑ slot ∈ range 4, ∑ plane ∈ range 11,
    W (4 * (t.J1 * card + j) + slot) * 2 ^ (32 * plane) * t.slab.read c (fun _ l => 1 * 2 ^ l) θ [card, j, 0, 11 * slot + plane] =
    ∑ i ∈ range (c * t.J1 * 4), W i * masksOn t θ [i] := by
  rw [sum_digits, sum_digits]
  refine sum_congr rfl fun card a => sum_congr rfl fun j b => sum_congr rfl fun slot d => ?_
  rw [mem_range] at a b d
  have := KL.Lot.pair_lt a b
  rw [masksOn, if_pos (.cons (by rw [mul_comm t.J1]; omega) .nil), mul_sum]
  refine sum_congr rfl fun plane e => ?_
  rw [mem_range] at e
  rw [Slab.read, KL.clip, if_pos (by simp [Table.V.slab, KL.In, h.2.2]; omega)]
  simp [Table.V.slab, Slab.entry, h.1, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, Nat.zero_lt_of_lt b, b, d, mul_sum,
      pow_add, mul_assoc]
variable [Judge] (fine : s.Fine)
include fine
theorem wp_weighs {shape} (boxed : ∀ θ l, ¬InBox l shape → ν θ z.key l = 0) : wp (V.weightsOn z shape 1) s fun W s' =>
    W.shape = shape ∧ Pays ν s s' fun θ => overAll shape fun l => W.residue l * ν θ z.key l :=
  wp_mono (wp_weightsOn fine) fun W _ ⟨a, g, _, e⟩ => ⟨a, _, g, fun θ => congrArg _ <| by
    refine (congrArg _ (funext fun l => ?_)).trans ((e (ν θ z.key)).trans (overAll_congr fun l m => ?_))
    · split; exacts [pow_one _, (pow_one _).trans (boxed θ l ‹_›)]
    · subst a; exact congrArg (· * _) (if_pos (List.forall₂_map_right_iff.2 (m.imp fun _ _ => Nat.le_sub_one_of_lt))).symm⟩
theorem wp_mapPays {l : List α} {f : α → V β} {P : β → Prop} (v : β → Rider) (h : ∀ a ∈ l, ∀ s : State, s.Fine →
    wp (f a) s fun b s' => P b ∧ Pays ν s s' (v b)) :
    wp (l.mapM f) s fun bs s' => (∀ b ∈ bs, P b) ∧ Pays ν s s' fun θ => (bs.map (v · θ)).sum := by
  induction l generalizing s with
  | nil => exact wp_pure ⟨nofun, _, .refl fine, by simp⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    exact wp_bind (wp_mono (h a (.head _) s fine) fun _ _ p => wp_bind (wp_mono (ih p.2.fine fun a m => h a (.tail _ m))
        fun _ _ q =>
      wp_pure ⟨List.forall_mem_cons.2 ⟨p.1, q.1⟩, p.2.trans q.2⟩))
theorem wp_onValues {b : LeafV} (res : b.Residue ∧ b.shape = [t.A, 32]) (m : ∀ θ, ν θ z.key = t.slab.read c (b [·, ·]) θ) :
    wp (weightsOnValues.V t z) s fun y s' => (b.Residue ∧ y.2.Residue ∧ b.shape = [y.1.A, 32] ∧ y.2.shape = [c, y.1.J1, y.1.J2,
        Table.rows.V y.1]) ∧
      Pays ν s s' fun θ => overAll y.2.shape fun i => y.2 i * y.1.slab.read c (b [·, ·]) θ i := by
  refine wp_bind (wp_pure (wp_bind (wp_require fun pos => wp_bind (wp_mono (wp_weighs (ν := ν) fine fun θ l out => ?_)
      fun W _ ⟨e, p⟩ =>
    wp_bind (wp_pure (wp_pure ⟨⟨res.1, residue_define _, res.2, e⟩, by simp only [m, ← e] at p; exact p⟩))))))
  rw [m]; refine if_neg ?_
  rintro (_ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, ⟨⟩⟩⟩⟩⟩)
  simp [Table.V.slab] at *; omega
theorem wp_claimsOn {d : Descent.V} (g : d.Fine) (m : ∀ q ∈ d.readings, ∀ θ, ν θ q.1.key = q.2 θ) :
    wp (claimsOn.V d.shared.reverse) s fun T s' => OnTables T ∧ Pays ν s s' (onTables T) := by
  refine wp_mapPays fine _ fun ⟨x, i⟩ k s fine => ?_
  obtain ⟨b, e, res, shape, val⟩ := onPlaces_eq x.1.table.A (TermOf.vector.V x.2.1 x.1.along · false)
      (TermOf.vector.V x.2.2.1 x.1.lanes · false)
  refine wp_bind (e ▸ wp_pure (wp_bind (wp_mono ?_ fun _ _ => wp_pure)))
  dsimp only; refine wp_mapPays fine _ fun y j s fine => ?_
  obtain ⟨n, at'⟩ := List.mem_filter.1 j; obtain ⟨y, u, rfl⟩ := List.mem_map.1 n
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (show _[i]? = some x from List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 k).1)
  obtain rfl : List.findIdx .. = i := of_decide_eq_true at'
  obtain ⟨A, p, q⟩ := of_decide_eq_true (List.findIdx_getElem (w := lt))
  have gx := g.shared _ (List.mem_reverse.1 (List.getElem_mem lt)); rw [List.mem_reverse] at u; have gy := g.shared y u
  exact wp_onValues fine ⟨res, A ▸ shape⟩ fun θ => (m _ (List.mem_map_of_mem u) θ).trans (read_congr (fun a i l j => by
    rw [← val a (A ▸ i) l j, vector_same gy.1 gx.1 p, vector_same gy.2 gx.2 q]) θ)
end Readable.Direct.Mod
