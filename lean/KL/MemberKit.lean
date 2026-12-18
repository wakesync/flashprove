-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberKit.lean: two runs that no constraint tells apart. -/
import KL.EvalCore

namespace KL.Eval
open Finset

/-! **Equivalent runs.** A run (`Run`) _takes_ a nonempty text of its tokens whose length is at most its context.
With $d$ channels, the activations $x$ on a text at a layer give the _functional_ $p \mapsto \sum_{c < d} x_c\, p_c$ on rational sequences.
Two runs are _equivalent_ if they have the same number of tokens, context, $\text{level\_bits}$ and unused tokens, and the following agree on each text that the first takes: the logits of all tokens, the functionals at each layer $i \in \mathbb{N}$, the functionals at the two depths, and the saturation bits. -/
def Run.Takes (R : Run) (l : List ℕ) : Prop :=
  0 < l.length ∧ l.length ≤ R.context ∧ ∀ x ∈ l, x < R.vocab
def Run.functional (R : Run) (l : List ℕ) (tap : ℕ) (p : ℕ → ℚ) : ℚ :=
  ∑ c ∈ range R.d_model, R.activation l tap c * p c
structure Run.Equivalent (R R' : Run) : Prop where
  sizes : R.vocab = R'.vocab ∧ R.context = R'.context ∧
    R.level_bits = R'.level_bits
  unused : ∀ v < R.vocab, R.unused v = R'.unused v
  logits : ∀ l, R.Takes l → ∀ v < R.vocab, R.logits l v = R'.logits l v
  taps : ∀ l, R.Takes l → ∀ i, R.functional l i = R'.functional l i
  last : ∀ l, R.Takes l →
    R.functional l R.depth = R'.functional l R'.depth
  saturated : ∀ l, R.Takes l → R.saturated l = R'.saturated l

/-! **Lemmas.** -/
abbrev Run.Alike := @Run.Equivalent
abbrev Run.level := @Run.functional
namespace Run.Equivalent
variable {R R' R'' : Run}
theorem takes (h : R.Equivalent R') {l} : R.Takes l ↔ R'.Takes l := by simp only [Takes, h.sizes]
theorem refl (R : Run) : R.Equivalent R := ⟨⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem symm (h : R.Equivalent R') : R'.Equivalent R := ⟨⟨h.sizes.1.symm, h.sizes.2.1.symm, h.sizes.2.2.symm⟩, fun v k => (h.unused v (h.sizes.1 ▸ k)).symm, fun l t v k => (h.logits l (h.takes.2 t) v (h.sizes.1 ▸ k)).symm,
  fun l t i => (h.taps l (h.takes.2 t) i).symm, fun l t => (h.last l (h.takes.2 t)).symm, fun l t => (h.saturated l (h.takes.2 t)).symm⟩
theorem trans (h : R.Equivalent R') (k : R'.Equivalent R'') : R.Equivalent R'' := ⟨⟨h.sizes.1.trans k.sizes.1, h.sizes.2.1.trans k.sizes.2.1, h.sizes.2.2.trans k.sizes.2.2⟩, fun v m => (h.unused v m).trans (k.unused v (h.sizes.1 ▸ m)),
  fun l t v m => (h.logits l t v m).trans (k.logits l (h.takes.1 t) v (h.sizes.1 ▸ m)), fun l t i => (h.taps l t i).trans (k.taps l (h.takes.1 t) i),
  fun l t => (h.last l t).trans (k.last l (h.takes.1 t)), fun l t => (h.saturated l t).trans (k.saturated l (h.takes.1 t))⟩
end Run.Equivalent
variable {S : Scheme} {N N' : Network S} {L : ℕ}
theorem Network.tap_late {l i} (h : N.layers.length ≤ i) : N.tap L l i = N.tap L l N.layers.length := by
  simp only [Network.tap, Network.streams, List.take_of_length_le h, List.take_length, List.getElem?_eq_none h, List.getElem?_eq_none le_rfl]
/-- For networks the last tap follows from the others. -/
theorem Network.last_of_taps {l} (h : ∀ i, (N.run L).functional l i = (N'.run L).functional l i) : (N.run L).functional l (N.run L).depth = (N'.run L).functional l (N'.run L).depth := by
  have := h (max N.layers.length N'.layers.length)
  simp only [Run.functional, Network.run, funext_iff] at this ⊢
  rwa [tap_late (le_max_left ..), tap_late (le_max_right ..)] at this
/-- **Block by block**, where N' has further blocks at the end of layers and further layers, which keep the stream. A relates streams, I inputs, B blocks. -/
theorem Network.alike (A : S.Stream → S.Stream → Prop) (I : S.Input → S.Input → Prop) (B : S.Block → S.Block → Prop) (Idle Last : S.Block → Prop)
    (sizes : S.vocab N.ends = S.vocab N'.ends ∧ S.context N.ends = S.context N'.ends) (unused : ∀ v < S.vocab N.ends, S.unused N.ends v = S.unused N'.ends v)
    (layers : ∃ own more, N'.layers = own ++ more ∧ List.Forall₂ (fun x y => x ≠ [] ∧ ∃ a b, y = a ++ b ∧ List.Forall₂ B x a ∧ ∀ z ∈ b, Idle z) N.layers own ∧ ∀ y ∈ more, (∃ z ∈ y.head?, Last z) ∧ ∀ z ∈ y, Idle z)
    (embed : ∀ l : Vec ℕ, (∀ t < l.size, l t < S.vocab N.ends) → ∀ t < l.size, A (S.embed N.ends l t) (S.embed N'.ends l t))
    (block : ∀ x y, B x y → ∀ s s' : Vec S.Stream, s.size = s'.size → s.size ≤ S.context N.ends → (∀ t < s.size, A (s t) (s' t)) → ∀ t < s.size,
      let u := S.apply N.ends x (S.norm N.ends x s) t; let v := S.apply N'.ends y (S.norm N'.ends y s') t; I (S.norm N.ends x s t) (S.norm N'.ends y s' t) ∧ A u.1 v.1 ∧ u.2 = v.2)
    (idle : ∀ y, Idle y → ∀ s s' : Vec S.Stream, s.size = s'.size → s.size ≤ S.context N.ends → (∀ t < s.size, A (s t) (s' t)) → ∀ t < s.size, let v := S.apply N'.ends y (S.norm N'.ends y s') t; A (s t) v.1 ∧ v.2 = false)
    (last : ∀ s s' : Vec S.Stream, s.size = s'.size → (∀ t < s.size, A (s t) (s' t)) → ∀ t < s.size, let u := S.finalNorm N.ends (L ≤ N.layers.length) s t; let v := S.finalNorm N'.ends (L ≤ N'.layers.length) s' t
      (I u.1 v.1 ∧ u.2 = v.2 ∧ ∀ k < S.vocab N.ends, S.logits N.ends u.1 k = S.logits N'.ends v.1 k) ∧ ∀ y, Last y → I u.1 (S.norm N'.ends y s' t))
    (probe : ∀ x y, I x y → ∀ p : ℕ → ℚ, ∑ c ∈ range (S.d_model N.ends), S.activation x c * p c = ∑ c ∈ range (S.d_model N'.ends), S.activation y c * p c) : (N.run L).Equivalent (N'.run L) := by
  obtain ⟨own, more, e, two, rest⟩ := layers
  have key (l : List ℕ) (T : (N.run L).Takes l) (i) : I (N.tap L l i).1 (N'.tap L l i).1 ∧ (N'.layers.length ≤ i → (N.tap L l i).2 = (N'.tap L l i).2 ∧ ∀ k < S.vocab N.ends, S.logits N.ends (N.tap L l i).1 k = S.logits N'.ends (N'.tap L l i).1 k) := by
    let R (s s' : Vec (S.Stream × Bool)) := (s.size = l.length ∧ s'.size = l.length) ∧ ∀ t < l.length, A (s t).1 (s' t).1 ∧ (s t).2 = (s' t).2
    have rows {s s'} (r : R s s') : let a := vec s.size fun t => (s t).1; let b := vec s'.size fun t => (s' t).1; a.size = b.size ∧ a.size ≤ S.context N.ends ∧ (∀ t < a.size, A (a t) (b t)) ∧ a.size = l.length :=
      ⟨r.1.1.trans r.1.2.symm, r.1.1.trans_le T.2.1, fun t h => (r.2 t (r.1.1 ▸ h)).1, r.1.1⟩
    have still (b : List S.Block) (h : ∀ z ∈ b, Idle z) : ∀ s s', R s s' → R s (b.foldl N'.step s') := by
      induction b with
      | nil => exact fun _ _ => id
      | cons z b ih =>
        refine fun s s' r => ih (fun y m => h y (.tail _ m)) _ _ ⟨r.1, fun t k => ?_⟩
        have := idle z (h z (.head _)) _ _ (rows r).1 (rows r).2.1 (rows r).2.2.1 t (r.1.1 ▸ k)
        exact ⟨this.1, by simp only [Network.step, vec_get, this.2, Bool.or_false, (r.2 t k).2]⟩
    have both {x a : List S.Block} (h : List.Forall₂ B x a) : ∀ s s', R s s' → R (x.foldl N.step s) (a.foldl N'.step s') := by
      induction h with
      | nil => exact fun _ _ => id
      | cons h _ ih =>
        refine fun s s' r => ih _ _ ⟨r.1, fun t k => ?_⟩
        have := block _ _ h _ _ (rows r).1 (rows r).2.1 (rows r).2.2.1 t (r.1.1 ▸ k)
        exact ⟨this.2.1, by simp only [Network.step, vec_get, this.2.2, (r.2 t k).2]⟩
    have all {xs ys} (h : List.Forall₂ (fun x y => x ≠ [] ∧ ∃ a b, y = a ++ b ∧ List.Forall₂ B x a ∧ ∀ z ∈ b, Idle z) xs ys) : ∀ s s', R s s' → R (xs.flatten.foldl N.step s) (ys.flatten.foldl N'.step s') := by
      induction h with
      | nil => exact fun _ _ => id
      | cons h _ ih => obtain ⟨-, a, b, rfl, p, q⟩ := h; intro s s' r; simp only [List.flatten_cons, List.foldl_append]; exact ih _ _ (still b q _ _ (both p _ _ r))
    have r : R (N.streams l i) (N'.streams l i) := by
      simp only [Network.streams, e, List.take_append, List.flatten_append, List.foldl_append]
      refine still _ (fun z m => ?_) _ _ (all (List.forall₂_take i two) _ _ ⟨⟨rfl, rfl⟩, fun t k => ⟨embed _ (fun u m => ?_) t k, rfl⟩⟩)
      · obtain ⟨y, a, b⟩ := List.mem_flatten.1 m; exact (rest y (List.mem_of_mem_take a)).2 z b
      · replace m : u < l.length := m; exact T.2.2 _ (by simp [m])
    have lt : l.length - 1 < (N.streams l i).size := by have := T.1; have := r.1.1; omega
    have fin := last _ _ (rows r).1 (rows r).2.2.1 _ lt; have len := two.length_eq
    unfold Network.tap; dsimp only
    by_cases c : i < N.layers.length
    · obtain ⟨ne, a, b, u, p, -⟩ := (List.forall₂_iff_get.1 two).2 i c (len ▸ c)
      simp only [List.get_eq_getElem] at ne u p
      rw [e, List.getElem?_append_left (len ▸ c), List.getElem?_eq_getElem c, List.getElem?_eq_getElem (len ▸ c), u]
      generalize N.layers[i] = x at *; cases p; · exact absurd rfl ne
      rename_i h _; exact ⟨(block _ _ h _ _ (rows r).1 (rows r).2.1 (rows r).2.2.1 _ lt).1, fun k => by simp at k; omega⟩
    rw [List.getElem?_eq_none (not_lt.1 c)]
    by_cases d : i < N'.layers.length
    · obtain ⟨z, m, h⟩ := (rest N'.layers[i] (by simp only [e]; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _)).1
      rw [List.getElem?_eq_getElem d, Option.bind_some, m]; exact ⟨fin.2 z h, (absurd · d.not_ge)⟩
    rw [List.getElem?_eq_none (not_lt.1 d)]
    exact ⟨fin.1.1, fun _ => ⟨by simp only [Option.bind_none, fin.1.2.1, (r.2 _ (r.1.1 ▸ lt)).2], fin.1.2.2⟩⟩
  have le : N.layers.length ≤ N'.layers.length := by rw [e, List.length_append, two.length_eq]; omega
  have taps l T i : (N.run L).functional l i = (N'.run L).functional l i := funext (probe _ _ (key l T i).1)
  exact ⟨⟨sizes.1, sizes.2, rfl⟩, unused, fun l T v m => by have := ((key l T _).2 le_rfl).2 v m; rwa [tap_late le] at this, taps, fun l T => last_of_taps (taps l T), fun l T => by have := ((key l T _).2 le_rfl).1; rwa [tap_late le] at this⟩
end KL.Eval
