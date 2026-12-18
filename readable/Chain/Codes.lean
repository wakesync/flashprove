-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A region's planes are those of its layer. -/
import Chain.Region
import Chain.Spots
import Dyadic.Decodes
import Direct.Stages
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec KL.Far Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain
open Bf16 (Frame State.among)
variable [M : Readable.Far]
variable [Setting] [Booked] [Lengthy] {i : ℕ} {x : Both} {r : Dy.Chain.Region.V}
theorem Chain.Region.V.Is.in (h : r.Is i x) (F : Framed) (f : r.toP.Fine) : (r.toP.bits (tabsP x.θ)).In x.W i := fun e o => by
  obtain ⟨η, m⟩ := (Dict.valid ((M.frame.source, [source]) :: channelDict M.frame.head Bfloat.heads)).place o
  have row : (pairAt i e).row = index tokens η := by
    show _ = index [card, slot, span, Model.pos] η
    simp only [index, m.one batch.card card, m.one batch.slot slot, m.one batch.span span, m.one Spec.pos Model.pos]
    simp [pairAt, Nemotron.row, Far.Seats.rows, slot, span, Model.pos, axis, Outline.slots, Outline.spans]; ring
  have c : 2 * e Bf16.pair + e Bf16.side = index coordinates η := by
    rw [coordinates, index_append, m.get (v := Bf16.pair) (A := pairs) (by simp), index_one, m.one Bf16.side side]; rfl
  have a : (pairAt i e).head = index Bfloat.heads η := m.get (by simp)
  have k {y : Dya} {z : ℤ} (u : y = z) : Dya.into Direct.F y = z := u ▸ map_intCast ..
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := bits_at F f (tabsP x.θ) m.range
  rw [← row, ← a, m.one M.frame.source source, m.one batch.card card] at *; rw [← c] at b1 b2
  exact ⟨fun p u => ⟨b1 ▸ k (h.q.2 η e (m.mono (by amid)) p (u.trans_eq f.q.2.2.symm)),
      b2 ▸ k (h.k.2 η e (m.mono (by amid)) p (u.trans_eq f.k.2.2.symm))⟩,
    fun p u => b3 ▸ k (h.rows.2 η e (m.mono (by amid)) p (u.trans_eq f.rows.2.2.symm)),
    b4.trans ((tensorVal_toP _ h.picked.1 _).trans (k ((h.picked.2 η e (m.mono (by amid))).trans (congrArg _ val_picked)))),
    b5.trans ((tensorVal_toP _ h.far.1 _).trans (k (h.far.2 η e (m.mono (by amid)))))⟩
end Readable.Direct.Dy
