-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers in the commitments of a batch in bf16. -/
import Mixed.Small
import Mixed.Weights
import Floats.Stocked
noncomputable section
namespace Readable.Direct
open Finset _root_.Readable.Bfloat
variable [Setting]
variable [M : Mixed] {filed r₀ r n} (h : Dy.Mixed.Filed filed r₀ r n) {named : List Dy.Atom.V}
  (all : ∀ x, x ∈ weightsOf named ↔ x ∈ weightsOf r.weights ∧ x.2.2 = 0)
  {θ : Tabs F} {w g : Values} (z : ∀ q ∈ filed, θ q.2 = Bfloat.stocked w g q.1)
include h
theorem _root_.Readable.Mixed.filed_named {o j bits} :
    (o, j, bits) ∈ weightsOf r.weights ↔ ∃ q ∈ filed, q.2 = o ∧ ∃ y ∈ q.1.1[j]?, y.bits = bits := by
  refine ⟨fun ⟨a, m, _, _, k, e⟩ => ?_, fun ⟨q, m, e, y, u, v⟩ => ?_⟩
  · obtain ⟨q, p, _, y, u, s⟩ := h.each a m; obtain ⟨_, k'⟩ := s.kind; cases k.symm.trans k'
    exact ⟨q, p, rfl, y, u, s.bits.symm.trans e⟩
  · obtain ⟨a, p, s⟩ := h.every q m j y u; obtain ⟨_, k⟩ := s.kind; exact ⟨a, p, _, _, e ▸ k, s.bits.trans v⟩
theorem _root_.Readable.Mixed.filed_float {q y} {j : ℕ} (m : q ∈ filed) (u : y ∈ q.1.1[j]?) : (q.2, j, 0) ∈ weightsOf r.weights ↔ q.1.2.stack = 0 :=
  (Mixed.filed_named h).trans ⟨fun ⟨_, a, e, _, b, d⟩ => List.inj_on_of_nodup_map h.ids.1 a m e ▸ (Mixed.bits_iff (h.ids.2 _ a).1 b).1 d,
    fun e => ⟨q, m, rfl, y, u, (Mixed.bits_iff (h.ids.2 q m).1 u).2 e⟩⟩
include all z
theorem _root_.Readable.Mixed.filed_stocks : Dy.Stocks filed (up named θ) w g := fun q m j lt n => by
  simp [up, exactly, bitsOnly, Dy.exactOf, all, Mixed.filed_float h m (List.getElem?_eq_getElem lt), z q m, mul_comm]
theorem _root_.Readable.Mixed.filed_limbed (fit : Mixed.Fit ∧ guardFits) {X : KL.Bf16.Whole} (frame : X.Z = M.frame) (mix : M.frame.mix = [] ∧ M.cards = 8)
    (lines : X.ends.lines = volume Model.embeddingLines) (F : (M.sizes.laid M.frame).Format X (Mixed.weightsIn w)) : Limbed named θ := by
  rintro ⟨o, j, bits⟩ m n
  obtain ⟨m, rfl : bits = 0⟩ := (all _).1 m; obtain ⟨q, p, rfl, y, u, -⟩ := (Mixed.filed_named h).1 m
  exact (if_pos rfl).mpr fun l => z q p ▸ Mixed.stocked_small frame lines mix fit F (h.ids.2 q p).1 ((Mixed.filed_float h p u).1 m) u n
end Readable.Direct
