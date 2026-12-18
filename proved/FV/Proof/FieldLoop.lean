-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Arrays of the prime field as functions, and the loops that the bulk routines are made of. -/
import FV.Proof.Field
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset
namespace FV.Field

/-- Entry i of an array (the .val of a slice or a vector), and 0 past its end. -/
def zs (l : List field.F) (i : ℕ) : Z := z (l.getD i 0#u128)

/-- Entry i of an array of bytes or other unsigned numbers, and 0 past its end. -/
def nats {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : ℕ := (l[i]?.map UScalar.val).getD 0
/-- Bit k of some bytes. -/
def bitAt (bytes : ℕ → ℕ) (k : ℕ) : ℕ := bytes (k / 8) / 2 ^ (k % 8) % 2

theorem cast_nats (l : List field.F) (i) : (nats l i : Z) = zs l i := by
  rw [nats, zs, List.getD_eq_getElem?_getD]; cases l[i]? <;> rfl
theorem nats_of_some {ty} {l : List (UScalar ty)} {i x} (h : l[i]? = some x) : x.val = nats l i := by simp [nats, h]
theorem some_of_part {α : Type} {l : List α} {o n i x} (h : ((l.drop o).take n)[i]? = some x) : l[o + i]? = some x := by
  rw [List.getElem?_take] at h; split at h <;> simp_all
theorem zs_of_some {l : List field.F} {i x} (h : l[i]? = some x) : z x = zs l i := by simp [zs, h]
theorem zs_past {l : List field.F} {i} (h : l.length ≤ i) : zs l i = 0 := by simp [zs, h]
theorem zs_set {l : List field.F} {i} (h : i < l.length) (x k) : zs (l.set i x) k = if k = i then z x else zs l k := by
  simp only [zs, List.getD_eq_getElem?_getD, List.getElem?_set, h, eq_comm (a := k)]; split <;> simp
@[simp] theorem zs_zeros (n i) : zs (List.replicate n 0#u128) i = 0 := by
  simp only [zs, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp

/-- Entry i of a view. -/
def _root_.fv.field_loop.View.z (a : field_loop.View) (i : ℕ) : Z := zs a.data.val (a.first.val + a.stride.val * i)

/-- Its word, for sums in which no modulus comes in. -/
def _root_.fv.field_loop.View.word (a : field_loop.View) (i : ℕ) : ℕ := nats a.data.val (a.first.val + a.stride.val * i)
/-- new is old with g 0, ..., g (n - 1) from place o on. -/
structure Wrote (old new : List field.F) (o n : ℕ) (g : ℕ → Z) : Prop where
  length : new.length = old.length
  room : o + n ≤ old.length
  entry : ∀ i < n, zs new (o + i) = g i
  other : ∀ k, k < o ∨ o + n ≤ k → zs new k = zs old k

namespace Wrote
variable {a b c : List field.F} {o n m : ℕ} {f g : ℕ → Z}

theorem eq (h : Wrote a b o n g) (k) : zs b k = if o ≤ k ∧ k < o + n then g (k - o) else zs a k := by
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
theorem succ (h : Wrote a b o n g) {x} (room : o + n < b.length) (e : z x = g n) : Wrote a (b.set (o + n) x) o (n + 1) g :=
  h.append (f := fun _ => z x) ⟨List.length_set, room, fun i hi => by rw [zs_set room, if_pos (by omega)], fun k hk => by rw [zs_set room, if_neg (by omega)]⟩
    fun i hi => by rw [e, show i = 0 by omega]; rfl
end Wrote

/-- new is old with g k added at each place k. -/
structure Added (old new : List field.F) (g : ℕ → Z) : Prop where
  length : new.length = old.length
  entry : ∀ k, zs new k = zs old k + g k

/-- What place k gets if g i goes to place o + d i, for each i < n. -/
def spread (o d n : ℕ) (g : ℕ → Z) (k : ℕ) : Z := ∑ i ∈ range n, if o + d * i = k then g i else 0

section
variable {a b c : List field.F} {o d n : ℕ} {f g t : ℕ → Z}

theorem spread_at (hd : 0 < d) {i} (hi : i < n) : spread o d n g (o + d * i) = g i := by simp [spread, hd.ne', hi]
theorem spread_other {k} (h : ∀ i < n, o + d * i ≠ k) : spread o d n g k = 0 := sum_eq_zero fun i hi => if_neg (h i (mem_range.1 hi))
theorem spread_zero (k) : spread o 0 n g k = if o = k then ∑ i ∈ range n, g i else 0 := by simp [spread]
theorem spread_add (e : ∀ i < n, f i + g i = t i) (k) : spread o d n f k + spread o d n g k = spread o d n t k := by
  rw [spread, spread, ← sum_add_distrib]; exact sum_congr rfl fun i hi => by split <;> simp [e i (mem_range.1 hi)]

theorem Added.nothing (h : ∀ k, g k = 0) : Added a a g := ⟨rfl, fun k => by rw [h, add_zero]⟩
theorem Added.congr (h : Added a b f) (e : ∀ k, f k = g k) : Added a b g := funext e ▸ h
theorem Added.trans (h : Added a b f) (k : Added b c g) (e : ∀ j, f j + g j = t j) : Added a c t :=
  ⟨k.length.trans h.length, fun j => by rw [k.entry, h.entry, add_assoc, e]⟩
theorem Added.set {i x y v} (h : a[i]? = some x) (e : z y = z x + v) : Added a (a.set i y) fun k => if i = k then v else 0 :=
  ⟨List.length_set, fun k => by
    rw [zs_set (List.getElem?_eq_some_iff.1 h).1, e, zs_of_some h]; by_cases c : i = k <;> simp [c, Ne.symm]⟩
/-- For a step of 1. -/
theorem Added.wrote (h : Added a b (spread o 1 n g)) (room : o + n ≤ a.length) : Wrote a b o n fun i => zs a (o + i) + g i :=
  ⟨h.length, room, fun i hi => by rw [h.entry, ← spread_at (o := o) (g := g) one_pos hi, one_mul],
    fun k hk => by rw [h.entry, spread_other (by omega), add_zero]⟩
end

/-! ## The bits of a table's upper half -/

theorem bit_top {k i : ℕ} (h : i < 2 ^ k) : (2 ^ k + i) / 2 ^ k % 2 = 1 := by
  rw [Nat.add_div_left _ (Nat.two_pow_pos k), Nat.div_eq_of_lt h]

theorem bit_under {k b i : ℕ} (h : b < k) : (2 ^ k + i) / 2 ^ b % 2 = i / 2 ^ b % 2 := by
  rw [← Nat.toNat_testBit, Nat.testBit_two_pow_add_gt h, Nat.toNat_testBit]

/-! ## Views -/

theorem max_lt : Usize.max < UScalar.size .Usize := by
  simp only [Usize.max, Usize.numBits, UScalar.size]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
theorem wadd {x y : Usize} (h : x.val + y.val ≤ Usize.max) : (core.num.Usize.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (h.trans_lt max_lt)
theorem wmul {x y : Usize} (h : x.val * y.val ≤ Usize.max) : (core.num.Usize.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.Usize.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (h.trans_lt max_lt)
theorem le_max (x : Usize) : x.val ≤ Usize.max := by scalar_tac

theorem min_spec (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ok :=
  ospec_mono (oo (core.cmp.Ord.min.trait_default_Usize.spec x y)) fun r h => by simp [h]

/-- What check_places has seen. -/
def Places (first stride : Usize) (n : ℕ) : Prop := first.val + stride.val * n ≤ Usize.max
@[step] theorem check_places_spec (first stride n : Usize) : field_loop.check_places first stride n ⦃ _ => Places first stride n.val ⦄ok := by
  unfold field_loop.check_places; ob (o_mul _ _) => x hx; ob (o_add _ _) => y hy
  exact fun _ _ => by rw [Places, ← hx, ← hy]; exact le_max y

theorem place_spec {first stride i : Usize} (h : Places first stride i.val) :
    field_loop.place first stride i ⦃ r => r.val = first.val + stride.val * i.val ⦄ok := by
  unfold Places at h
  unfold field_loop.place; simp only [lift, bind_tc_ok]; oend
  have m := wmul (x := stride) (y := i) (by omega)
  rw [wadd (by omega), m]

theorem Places.place {first stride i : Usize} {n} (h : Places first stride n) (hi : i.val < n) :
    field_loop.place first stride i ⦃ r => r.val = first.val + stride.val * i.val ⦄ok :=
  place_spec (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _) h)

@[step] theorem view_spec (data first stride) : field_loop.view data first stride ⦃ r => r = ⟨data, first, stride⟩ ⦄ok := (ospec_ok _).2 rfl

@[step] theorem entry_spec (a : field_loop.View) (i : Usize) : a.entry i ⦃ r => r.val = a.word i.val ∧ z r = a.z i.val ⦄ok := by
  unfold field_loop.View.entry; ob (o_mul _ _) => x hx; ob (o_add _ _) => k hk
  refine ospec_mono (o_sidx _ _) fun r e => ?_
  rw [hk, hx] at e; exact ⟨nats_of_some e, zs_of_some e⟩

/-! ## Loops -/

variable {T : Type} {f : T} {n : Usize}

theorem update_spec {I : core.ops.function.Fn T (Usize × field.F) field.F} {g : ℕ → Z} {out : Slice field.F} {o : Usize}
    (hf : ∀ (i : Usize) x, i.val < n.val → z x = zs out.val (o.val + i.val) → I.call f (i, x) ⦃ r => z r = g i.val ⦄ok) :
    field_loop.update I out o n f ⦃ r => Wrote out.val r.val o.val n.val g ⦄ok := by
  unfold field_loop.update
  step as ⟨e, he⟩; step as ⟨room⟩
  have room : o.val + n.val ≤ out.val.length := by scalar_tac
  refine for_inv (fun k s => Wrote out.val s.val o.val k g) (.nothing (by omega)) ?_
  rintro i s - le w
  unfold field_loop.update_loop.body; for_next hi
  · simp only [lift, bind_tc_ok]
    have p := wadd (x := o) (y := i) (by have := le_max e; omega)
    ob (o_sidx _ _) => x hx
    ob (hf i x hi (by rw [zs_of_some hx, p, w.other _ (by omega)])) => y hy
    ob (o_supdate _ _ _) => r ⟨lt, hr⟩; oend
    rw [p] at lt hr
    exact ⟨hi, ‹_›, rfl, hr ▸ w.succ lt hy⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem accumulate_spec {I : core.ops.function.Fn T (Usize × field.F) field.F} {g : ℕ → Z} {out : Slice field.F} {o d : Usize}
    (hf : ∀ (i : Usize) x, i.val < n.val → I.call f (i, x) ⦃ r => z r = z x + g i.val ⦄ok) :
    field_loop.accumulate I out o d n f ⦃ r => Added out.val r.val (spread o.val d.val n.val g) ⦄ok := by
  unfold field_loop.accumulate; ob (check_places_spec _ _ _) => _ fits
  refine for_inv (fun k s => Added out.val s.val (spread o.val d.val k g)) (.nothing fun _ => sum_range_zero _) ?_
  rintro i s - le w
  unfold field_loop.accumulate_loop.body; for_next hi
  · ob (fits.place hi) => k hk; ob (o_sidx _ _) => x hx; ob (hf i x hi) => y hy; ob (o_supdate _ _ _) => r ⟨-, hr⟩; oend
    refine ⟨hi, ‹_›, rfl, hr ▸ w.trans (.set hx hy) fun j => ?_⟩
    rw [spread, spread, sum_range_succ, hk]
  · oend; rwa [show n.val = i.val by scalar_tac]

open Lean Meta Elab Tactic in
/-- Unfolds the call of a closure in the goal. -/
elab "closure" : tactic => do
  liftMetaTactic1 fun goal => do
    let t ← whnfR (← instantiateMVars (← goal.getType))
    let call := t.appFn!.appArg!
    let f ← whnfCore (.proj ``core.ops.function.Fn 1 (← whnfR (call.getArg! 3)))
    let body ← unfoldDefinition (mkAppN f (call.getAppArgs.extract 4))
    goal.change (mkApp2 t.appFn!.appFn! body t.appArg!)
  evalTactic (← `(tactic| try simp only [uncurry_apply_pair, lift, bind_tc_ok]))

end FV.Field
