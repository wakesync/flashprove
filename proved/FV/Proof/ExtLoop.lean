-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Arrays of E as functions, and the loops that the bulk routines are made of, as in FieldLoop.lean. -/
import FV.Proof.Ext
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset
open KL (Ef)
namespace FV.Ext

/-- Entry i of an array (the .val of a slice or a vector), and 0 past its end. -/
def es (l : List ext.E) (i : ℕ) : Ef := (l.getD i default).val

/-- The right side is KL's Late.val of the array. -/
theorem es_eq (l : List ext.E) (i) : es l i = (l.map ext.E.val).toArray.getD i 0 := by
  rw [es, ← List.getD_map l default ext.E.val]; simp
theorem es_of_some {l : List ext.E} {i x} (h : l[i]? = some x) : x.val = es l i := by simp [es, h]
theorem es_past {l : List ext.E} {i} (h : l.length ≤ i) : es l i = 0 := by simp [es, h]
theorem es_set {l : List ext.E} {i} (h : i < l.length) (x k) : es (l.set i x) k = if k = i then x.val else es l k := by
  simp only [es, List.getD_eq_getElem?_getD, List.getElem?_set, h, eq_comm (a := k)]; split <;> simp
theorem es_part (l : List ext.E) (o) {n i} (h : i < n) : es ((l.drop o).take n) i = es l (o + i) := by simp [es, h]

/-- The array has just the entries g 0, ..., g (n - 1). -/
structure Lists (l : List ext.E) (n : ℕ) (g : ℕ → Ef) : Prop where
  length : l.length = n
  entry : ∀ i < n, es l i = g i

theorem Lists.congr {l n f g} (h : Lists l n f) (e : ∀ i < n, f i = g i) : Lists l n g := ⟨h.length, fun i hi => (h.entry i hi).trans (e i hi)⟩
theorem Lists.push {l n g} {x : ext.E} (h : Lists l n g) (e : x.val = g n) : Lists (l ++ [x]) (n + 1) g := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, Nat.forall_lt_succ_right.2 ⟨fun i hi => ?_, by simpa [es] using e⟩⟩
  rw [← h i hi, es, es, List.getD_append _ _ _ _ hi]

/-- new is old with g 0, ..., g (n - 1) from place o on. -/
structure Wrote (old new : List ext.E) (o n : ℕ) (g : ℕ → Ef) : Prop where
  length : new.length = old.length
  room : o + n ≤ old.length
  entry : ∀ i < n, es new (o + i) = g i
  other : ∀ k, k < o ∨ o + n ≤ k → es new k = es old k

namespace Wrote
variable {a b c : List ext.E} {o n m : ℕ} {f g : ℕ → Ef}

theorem eq (h : Wrote a b o n g) (k) : es b k = if o ≤ k ∧ k < o + n then g (k - o) else es a k := by
  split
  · rw [← h.entry _ (by omega)]; congr 1; omega
  · exact h.other k (by omega)

theorem congr (h : Wrote a b o n f) (e : ∀ i < n, f i = g i) : Wrote a b o n g :=
  ⟨h.length, h.room, fun i hi => (h.entry i hi).trans (e i hi), h.other⟩

theorem nothing (h : o ≤ a.length) : Wrote a a o 0 g := ⟨rfl, h, nofun, fun _ _ => rfl⟩

/-- One run after another. -/
theorem append (h : Wrote a b o n g) (k : Wrote b c (o + n) m f) (e : ∀ i < m, f i = g (n + i)) : Wrote a c o (n + m) g := by
  refine ⟨k.length.trans h.length, by have := k.room; have := h.length; omega, fun i hi => ?_, fun j hj => ?_⟩
  · by_cases c : i < n
    · rw [k.other _ (by omega), h.entry i c]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      rw [← Nat.add_assoc, k.entry j (by omega), e j (by omega)]
  · rw [k.other j (by omega), h.other j (by omega)]

/-- One more entry. -/
theorem succ (h : Wrote a b o n g) {x : ext.E} (room : o + n < b.length) (e : x.val = g n) : Wrote a (b.set (o + n) x) o (n + 1) g :=
  h.append (f := fun _ => x.val) ⟨List.length_set, room, fun i hi => by rw [es_set room, if_pos (by omega)], fun k hk => by rw [es_set room, if_neg (by omega)]⟩
    fun i hi => by rw [e, show i = 0 by omega]; rfl
end Wrote

/-! ## Places -/

theorem max_lt : Usize.max < UScalar.size .Usize := by
  simp only [Usize.max, Usize.numBits, UScalar.size]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
theorem wrapping_add {x y : Usize} (h : x.val + y.val ≤ Usize.max) : (core.num.Usize.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (h.trans_lt max_lt)
theorem wrapping_mul {x y : Usize} (h : x.val * y.val ≤ Usize.max) : (core.num.Usize.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.Usize.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (h.trans_lt max_lt)
theorem le_max (x : Usize) : x.val ≤ Usize.max := by scalar_tac

@[step] theorem zeros_spec (n : Usize) : ext_loop.zeros n ⦃ r => r.val.length = n.val ∧ ∀ i, es r.val i = 0 ⦄ok := by
  unfold ext_loop.zeros
  ob zero_spec => x h
  refine ospec_mono (oo (alloc.vec.from_elem_spec _ x n rfl)) fun r e => ⟨e.2, fun i => ?_⟩
  simp only [es, e.1, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp [h]

/-! ## Loops -/

variable {T : Type} {f : T} {n : Usize} {g : ℕ → Ef}

theorem sum_of_spec {I : core.ops.function.Fn T Usize ext.E} (hf : ∀ i : Usize, i.val < n.val → I.call f i ⦃ r => r.val = g i.val ⦄ok) :
    ext_loop.sum_of I n f ⦃ r => r.val = ∑ i ∈ range n.val, g i ⦄ok := by
  unfold ext_loop.sum_of
  ob zero_spec => t h
  refine for_inv (fun k (t : ext.E) => t.val = ∑ i ∈ range k, g i) h fun i t _ le ht => ?_
  unfold ext_loop.sum_of_loop.body; for_next hi
  · ob hf i hi => x hx; ob add_spec _ _ => r e; oend
    exact ⟨hi, ‹_›, rfl, by rw [e, ht, hx, sum_range_succ]⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem update_spec {I : core.ops.function.Fn T (Usize × ext.E) ext.E} {out : Slice ext.E} {o : Usize}
    (hf : ∀ (i : Usize) (x : ext.E), i.val < n.val → x.val = es out.val (o.val + i.val) → I.call f (i, x) ⦃ r => r.val = g i.val ⦄ok) :
    ext_loop.update I out o n f ⦃ r => Wrote out.val r.val o.val n.val g ⦄ok := by
  unfold ext_loop.update
  step as ⟨e, he⟩; step as ⟨room⟩
  have room : o.val + n.val ≤ out.val.length := by scalar_tac
  refine for_inv (fun k s => Wrote out.val s.val o.val k g) (.nothing (by omega)) fun i s _ le w => ?_
  unfold ext_loop.update_loop.body; for_next hi
  · simp only [lift, bind_tc_ok]
    have p := wrapping_add (x := o) (y := i) (by have := le_max e; omega)
    ob o_sidx _ _ => x hx
    ob hf i x hi (by rw [es_of_some hx, p, w.other _ (by omega)]) => y hy
    ob o_supdate _ _ _ => r ⟨lt, hr⟩; oend
    rw [p] at lt hr
    exact ⟨hi, ‹_›, rfl, hr ▸ w.succ lt hy⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

end FV.Ext
