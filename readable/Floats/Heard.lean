-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What readers are told over the prime is what the outputs say. -/
import Dyadic.SharingTold
import Dyadic.Twins.Schedule
import Direct.BatchShort
noncomputable section
namespace Readable.Direct
open KL Readable.Model Finset
def _root_.Readable.Bfloat.names [M : Bfloat] : Axes := if M.packed then [Model.card, span] else [Model.card]
def Relays [Setting] [Bfloat] (Q : Seating.V) (G : Dy.Model.Output.V → Prop)
    (T : Dy.Model.Output.V → Tabs Dya → (String → Dy.Values) → Prop) : Prop :=
  ∀ x own, G x → Output.fits.V Q x.toP own → Sendable Q x.toP ∧ ∀ Θ a, x.toP.Told Q (Dy.tabsP Θ) a ↔ T x Θ fun k l => .lift (a k l)
namespace Dy
variable [Setting] [M : Bfloat] {Q : Readable.Seating.V} {x : Model.Output.V} {names : Axes}
theorem heard {G G' T T'} (h : Hears Q G T) (good : ∀ x : Model.Output.V, G' x → G x.toP)
    (same : ∀ x : Model.Output.V, G' x → ∀ Θ a, T x.toP (tabsP Θ) a ↔ T' x Θ fun k l => .lift (a k l)) : Relays Q G' T' :=
  fun x own g fits => (h _ own (good x g) fits).imp_right fun k Θ a => (k ..).trans (same x g Θ a)
theorem Model.Output.V.Good.toP (h : x.Good names) : x.toP.Good names :=
  { h with parts := List.forall_mem_map.2 fun p m => (h.parts p m).imp_left (·.toP) }
theorem heard_alone : Relays Readable.alone.V (·.Good [Model.card]) (·.True [Model.card]) :=
    heard whole_alone.hears (fun _ => (·.toP)) fun x g Θ a => by
  refine List.forall_mem_map.trans (forall₄_congr fun p m η _ => Eq.to_iff (congrArg (· = 0)
      ((congrArg (sumOn _ · η) (funext fun ξ => ?_)).trans (map_sumOn ..).symm)))
  simp only [Prod.map, id, funext (tensorVal_toP Θ (g.parts p m).1), map_mul, map_sub, Dya.into_lift]
  split; exacts [by rw [map_sumOn]; rfl, rfl]
theorem heard_shared {L Y} (h : Direct.Spanned (batch.first L) Y) : Relays (Readable.Sharing.seating.V Y) (·.Rowed) (·.Shared L) :=
  heard h.hears (fun _ => .imp_left (·.toP)) fun x g Θ a => by
    refine List.forall_mem_map.trans (forall₄_congr fun p m η _ => Eq.to_iff (congrArg (· = 0)
      ((congrArg (sumOn _ · η) (funext fun ξ => ?_)).trans (map_sumOn ..).symm)))
    simp only [Prod.map, id, tensorVal_toP _ (g.1.parts p m).1, map_mul, map_sub, map_sum, Dya.into_lift, Model.Output.V.begins]
    split <;> simp only [map_sumOn, map_mul, id, Model.Output.V.reads, Model.Output.V.begins, Dya.into_lift] <;> rfl
variable {p : Readable.Seating.V → Prop}
theorem makes_alone (flat : M.packed = false) (h : p Readable.alone.V) :
    Makes Readable.Bfloat.seating.V fun Q => Q.Like Bfloat.names position toOne ∧ p Q := by
  unfold Readable.Bfloat.seating.V Bfloat.names; rw [flat]; exact .pure ⟨⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩, h⟩
theorem makes_shared [S : Short] {L} (packed : M.packed) (l : SpansListed L)
    (h : ∀ Y, Direct.Spanned (batch.first L) Y → p (Readable.Sharing.seating.V Y)) :
    Makes Readable.Bfloat.seating.V fun Q => Q.Like Bfloat.names position toSpans ∧ p Q := by
  unfold Readable.Bfloat.seating.V Bfloat.names; rw [packed]
  have map {β} {a : Readable.Atom.V} {k : _ → V β} {q} (h : ∀ y, Makes (k y) q) : Makes (Readable.Atom.numbered.V a >>= k) q :=
    Makes.bind (Q := ⊤) (fun _ => Readable.gives_numbered.mono fun _ _ _ _ => trivial) fun y _ => h y
  have row {a s j} (x : a < M.cards) (z : s < M.slots) (k : j < M.spans) : let r := M.slots * M.spans * a + (M.spans * s + j)
      r < Readable.volume spans ∧ Readable.flat.V spans [a, s, j] = r ∧ (Setting.layout false).getD r 0 = batch.first L a s j := by
    have lt : M.slots * M.spans * a + (M.spans * s + j) < M.cards * (M.slots * (M.spans * 1)) := by
      nlinarith [Nat.mul_le_mul_left (M.slots * M.spans) x, Nat.mul_le_mul_left M.spans z]
    obtain ⟨u, v, w⟩ := slot_digits (a := a) z k
    exact ⟨lt, by show M.spans * (M.slots * (M.cards * 0 + a) + s) + j = _; ring, by rw [l _ lt, u, v, w]⟩
  refine Makes.bind (Q := Direct.Spanned (batch.first L)) ((Readable.makes_given_pick (l := Setting.layout false)).bind fun y k => ?_)
    fun Y y => .pure ⟨⟨rfl, rfl, rfl, ?_⟩, h Y y⟩
  · iterate 4 refine Makes.bind (.pure (Q := ⊤) trivial) fun _ _ => ?_
    exact map fun _ => map fun _ => .pure ⟨S.spans, rfl, fun _ _ _ => Spec.Batch.first_le, fun _ a _ b _ c _ d =>
      let ⟨u, v, w⟩ := row a b c; v ▸ w ▸ k _ (v ▸ u) _ d⟩
  rintro t s lt _ (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩); funext told
  refine if_congr .rfl (sum_congr rfl fun i m => congrArg (· * _) ((y.listed _ a _ lt _ (mem_range.1 m) _ b).trans ?_)) rfl
  rw [← (row a lt (mem_range.1 m)).2.2]; rfl
end Readable.Direct.Dy
