-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The committed rows as the tensors that a batch with all kinds declares. -/
import Mixed.Booking
import Dyadic.Weights
noncomputable section
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec Readable.Model Model List _root_.Readable.Bfloat Dya
variable [Setting] [M : Readable.Mixed] {r : Relation.V} {n : ℕ} {filed : List ((List Shape × Kept) × ℕ)}
    {θ : Tabs F} {w g : Direct.Values}
@[reducible] def books : Booked :=
  ⟨fun a b c => (a, b, c) ∈ guardBooking, fun a b c => ∃ k, (a, k, c) ∈ Readable.Mixed.booking ∧ b = { k with kind := .long }⟩
attribute [local instance] books
/-- The state behind the declarations of these oracles, each with its number. -/
structure Filed (filed : List ((List Shape × Kept) × ℕ)) (r₀ r : Relation.V) (n : ℕ) : Prop where
  (plain : r = { r₀ with weights := r.weights }) (nodup : (r.weights.map (·.name)).Nodup)
  ids : (filed.map (·.2)).Nodup ∧ ∀ q ∈ filed, q.1 ∈ Readable.Mixed.stock ∧ q.2 < n
  each : ∀ a ∈ r.weights, ∃ q ∈ filed, ∃ j : ℕ, ∃ y ∈ q.1.1[j]?, Stocked q.2 (y, j) a
  every : ∀ q ∈ filed, ∀ j : ℕ, ∀ y ∈ q.1.1[j]?, ∃ a ∈ r.weights, Stocked q.2 (y, j) a
namespace Filed
theorem start (e : r.weights = []) : Filed [] r r n := ⟨rfl, by simp [e], by simp, by simp [e], nofun⟩
variable {r₀} (h : Filed filed r₀ r n)
include h
theorem later {m} (le : n ≤ m) : Filed filed r₀ r m :=
  { h with ids := h.ids.imp_right fun a q u => (a q u).imp_right (·.trans_le le) }
theorem declare {q width} (m : q ∈ Readable.Mixed.stock) :
    Gives (declare.V q.1 width r) n fun y => Filed (filed ++ [(q, y.1)]) r₀ y.2 := by
  refine (gives_declare (Readable.Mixed.bare_stock q m) h.nodup).mono ?_
  rintro ⟨o, _⟩ k le ⟨i, d, ws, f, rfl⟩
  refine ⟨by rw [h.plain], d, ⟨?_, forall_mem_append.2 ⟨(h.later le).ids.2, forall_mem_singleton.2 ⟨m, i.2⟩⟩⟩,
    forall_mem_append.2 ⟨fun a x => (h.each a x).imp fun _ => .imp_left (mem_append_left _), fun a x => ⟨_, mem_concat_self, ?_⟩⟩,
    forall_mem_append.2 ⟨fun u x j y v => (h.every u x j y v).imp fun _ => .imp_left (mem_append_left _),
      forall_mem_singleton.2 fun j y v => ?_⟩⟩
  · exact map_append ▸ nodup_append.2 ⟨h.ids.1,
      by simp, forall_mem_map.2 fun a x => by have := (h.ids.2 a x).2; simp at i ⊢; omega⟩
  · obtain ⟨k, lt, rfl⟩ := getElem_of_mem x; have z := f.length_eq; have := (forall₂_iff_get.1 f).2 k (by omega) lt
    exact ⟨k, q.1[k]'(by simpa [← z] using lt), by simp, by simpa using this⟩
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 v; have z : j < ws.length := by simpa [← f.length_eq] using lt
    exact ⟨ws[j], mem_append_right _ (getElem_mem z), by simpa using (forall₂_iff_get.1 f).2 j (by simpa using lt) z⟩
theorem reads : ∀ a ∈ r.weights, ∀ i ∈ a.reads, i ∈ filed.map (·.2) := fun a m i k => by
  obtain ⟨_, p, _, _, _, s⟩ := h.each a m; exact mem_singleton.1 (s.reads ▸ k) ▸ mem_map_of_mem p
theorem low : ∀ a ∈ r.weights, ∀ i ∈ a.reads, i < n := fun a m i k =>
    let ⟨q, u, e⟩ := mem_map.1 (h.reads a m i k); e ▸ (h.ids.2 q u).2
variable (fit : Readable.Mixed.Fit ∧ guardFits)
  (named : ∀ q ∈ Readable.Mixed.booking, (q.1, q.2.1, q.2.2.map Readable.volume ++ [4]) ∈ Bfloat.weightNames Readable.Mixed.kinds Readable.Mixed.more)
include fit named
theorem shaped : Shaped r := fun a m => by
  obtain ⟨q, p, j, y, u, s⟩ := h.each a m; have k {n gs} := Readable.Mixed.stocked_reads fit named (n := n) (gs := gs) (h.ids.2 q p).1 u 0 0
  exact ⟨s.good, fun _ _ b => s.axes.trans (b.elim (fun b => (k.2 (s.name ▸ b :)).1) fun ⟨_, b, _⟩ => (k.1 (s.name ▸ b :)).1)⟩
/-- **The declared weights are the function's.** -/
theorem holding (z : Stocks filed θ w g) {a k gs η} (m : a ∈ r.weights) (i : InRange η) :
    ((a.name, k, gs) ∈ Readable.Mixed.booking →
      (a : Tensor.V).rat θ η = Bf16.numbers (Readable.Mixed.weightsIn w) k.layer k.key (gs.map (index · η))) ∧
    ((a.name, k, gs) ∈ guardBooking →
      k.kind = .guard ∧ (a : Tensor.V).val θ η = guardIn g k.layer k.key (gs.map (index · η))) := by
  obtain ⟨q, p, j, y, u, s⟩ := h.each a m; obtain ⟨line, kind⟩ := s.kind
  have v : (a : Tensor.V).val θ η = θ q.2 [j, index (y.rows ++ y.columns) η] := by
    rw [val_atom, atom_val_eq, kind, ← s.axes, ← flat_map']; rfl
  rw [Tensor.V.rat, v, z q p j (List.getElem?_eq_some_iff.1 u).1, s.name]
  refine (Readable.Mixed.stocked_reads fit named (n := k) (gs := gs) (h.ids.2 q p).1 u w g).imp (fun c b => ?_) fun c b => ?_
  · obtain ⟨e, f, t⟩ := c b
    rw [exactOf, if_pos f, e, Bf16.numbers, Finset.sum_congr rfl fun l x => congrArg _ (t η i l (Finset.mem_range.1 x))]
    simp [lift, div_eq_mul_inv, map_ofNat]
  · obtain ⟨e, f, d, t⟩ := c b; exact ⟨d, by rw [exactOf, if_neg (f ▸ one_ne_zero), e, t η i]; rfl⟩
end Filed
end Readable.Direct.Dy.Mixed
