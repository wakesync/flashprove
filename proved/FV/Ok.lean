-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the one-sided triple of ThirdParty/Triple.lean, many of them specs of Aeneas's library, made one-sided. Most follow an earlier proof of this project. Parts adapted from Aeneas (no copyright line; by Son Ho, Jonathan Protzenko, Aymeric Fromherz, Sidney Congard; Apache-2.0), modified by Anthropic, December 2026. -/
import FV.ThirdParty.Triple
open Aeneas Aeneas.Std Result WP
set_option autoImplicit false

namespace Tie

universe u

/-! ## Arithmetic, reads and pushes that ended well -/

@[step] theorem o_add {ty : UScalarTy} (x y : UScalar ty) : (x + y) ⦃ z => z.val = x.val + y.val ⦄ok := by
  intro z h
  have q := UScalar.add_equiv x y
  rw [h, Result.match.ok] at q
  dsimp only at q
  omega

@[step] theorem o_sub {ty : UScalarTy} (x y : UScalar ty) : (x - y) ⦃ z => y.val ≤ x.val ∧ z.val = x.val - y.val ⦄ok := by
  intro z h
  have q := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at q
  dsimp only at q
  omega

@[step] theorem o_mul {ty : UScalarTy} (x y : UScalar ty) : (x * y) ⦃ z => z.val = x.val * y.val ⦄ok := by
  intro z h
  have q := UScalar.mul_equiv x y
  have h' : x.mul y = ok z := h
  rw [h', Result.match.ok] at q
  dsimp only at q
  exact q.2.1

@[step] theorem o_push {α : Type u} (v : alloc.vec.Vec α) (x : α) : v.push x ⦃ v1 => v1.val = v.val ++ [x] ⦄ok := by
  intro v' h
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h
    subst e
    simp
  · exact absurd h fail_not_ok

@[step] theorem o_sidx {α : Type u} (s : Slice α) (i : Usize) : Slice.index_usize s i ⦃ x => s.val[i.val]? = some x ⦄ok := by
  intro x h
  by_cases c : i.val < s.val.length
  · have r := spec_ospec _ _ _ (Slice.index_usize_spec s i c) x h
    rw [List.getElem?_eq_getElem c]
    exact congrArg some (by simpa using r.symm)
  · exfalso
    unfold Slice.index_usize at h
    have hn : s.val[i.val]? = none := List.getElem?_eq_none (by omega)
    rw [Slice.getElem?_Usize_eq, hn] at h
    exact absurd h fail_not_ok

theorem o_bind_inv0 {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := o_bind_inv h
/-- A total row as a one-sided one. -/
theorem oo {α : Type u} {x : Result α} {p : α → Prop} (h : spec x p) : ospec x p := spec_ospec _ _ _ h
/-- A total row whose premise follows from the call's ok. -/
theorem oo_of {α : Type u} {x : Result α} {p : α → Prop} {c : Prop} (hc : ∀ y, x = ok y → c) (h : c → spec x p) : ospec x p := fun y e => oo (h (hc y e)) y e
/-- Any call, with its equation kept. -/
theorem o_any {α : Type u} (x : Result α) : ospec x fun y => x = ok y := fun _ e => e

@[step] theorem o_div {ty : UScalarTy} (x y : UScalar ty) : (x / y) ⦃ z => y.val ≠ 0 ∧ z.val = x.val / y.val ⦄ok := by
  intro z h
  by_cases c : y.val = 0
  · exfalso
    have h' : UScalar.div x y = ok z := h
    unfold UScalar.div at h'
    have hy : y.bv = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa using c
    simp [hy] at h'
  · obtain ⟨w, e, p⟩ := UScalar.div_spec x c
    rw [h] at e
    exact ⟨c, Result.ok_injective e ▸ p⟩
@[step] theorem o_rem {ty : UScalarTy} (x y : UScalar ty) : (x % y) ⦃ z => y.val ≠ 0 ∧ z.val = x.val % y.val ⦄ok := by
  intro z h
  by_cases c : y.val = 0
  · exfalso
    have h' : UScalar.rem x y = ok z := h
    unfold UScalar.rem at h'
    simp [c] at h'
  · exact ⟨c, by simpa using oo (UScalar.rem_spec x c) z h⟩
@[step] theorem o_shl {ty tys : UScalarTy} (x : UScalar ty) (y : UScalar tys) : (x <<< y) ⦃ z => y.val < ty.numBits ∧ z.val = (x.val <<< y.val) % 2 ^ ty.numBits ⦄ok := by
  intro z h
  have c : y.val < ty.numBits := by
    by_contra c
    have h' : UScalar.shiftLeft x y.val = ok z := h
    unfold UScalar.shiftLeft at h'
    rw [if_neg c] at h'; exact absurd h' fail_not_ok
  exact ⟨c, by simpa [UScalar.size] using (oo (UScalar.ShiftLeft_spec x y _ c rfl) z h).1⟩
@[step] theorem o_shr {ty tys : UScalarTy} (x : UScalar ty) (y : UScalar tys) : (x >>> y) ⦃ z => y.val < ty.numBits ∧ z.val = x.val >>> y.val ⦄ok := by
  intro z h
  have c : y.val < ty.numBits := by
    by_contra c
    have h' : UScalar.shiftRight x y.val = ok z := h
    unfold UScalar.shiftRight at h'
    rw [if_neg c] at h'; exact absurd h' fail_not_ok
  exact ⟨c, (oo (UScalar.ShiftRight_spec x y c) z h).1⟩
@[step] theorem o_srange {α : Type} (s : Slice α) (r : core.ops.range.Range Usize) :
    core.slice.index.SliceIndexRangeUsizeSlice.index r s ⦃ t => r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length ∧ t.val = (s.val.drop r.start.val).take (r.end.val - r.start.val) ⦄ok := by
  intro t h
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at h
  split at h
  · rename_i c
    have e := Result.ok_injective h
    subst e
    exact ⟨c.1, c.2, by simp [List.slice]⟩
  · exact absurd h fail_not_ok
@[step] theorem o_srange' {α : Type} (s : Slice α) (r : core.ops.range.Range Usize) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s r ⦃ t => r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length ∧ t.val = (s.val.drop r.start.val).take (r.end.val - r.start.val) ⦄ok :=
  o_srange s r
@[step] theorem o_vrange {α : Type} (s : alloc.vec.Vec α) (r : core.ops.range.Range Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) s r ⦃ t => r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length ∧ t.val = (s.val.drop r.start.val).take (r.end.val - r.start.val) ⦄ok :=
  o_srange s.slice r
@[step] theorem o_aidx {α : Type u} {n : Usize} (s : Array α n) (i : Usize) : Array.index_usize s i ⦃ x => s.val[i.val]? = some x ⦄ok := by
  intro x h
  unfold Array.index_usize at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i y e
    rw [← Result.ok_injective h]; simpa using e
/-! ## Reads of vectors -/

@[step] theorem o_vidx {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => v.val[i.val]? = some x ⦄ok :=
  o_sidx v.slice i

@[step] theorem o_vidxm {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x back => v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ok := by
  intro p h
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨o', bk⟩, e1, e2⟩ := o_bind_inv0 h
  have e1' : Slice.index_mut_usize v.slice i = ok (o', bk) := e1
  unfold Slice.index_mut_usize at e1'
  obtain ⟨x', e3, e4⟩ := o_bind_inv0 e1'
  have e5 := Result.ok_injective e4
  have e6 : (o', fun y => ({ slice := bk y } : alloc.vec.Vec α)) = p := Result.ok_injective e2
  injection e5 with e7 e8
  subst e6 e7 e8
  refine ⟨o_sidx v.slice i _ e3, fun y => ?_⟩
  exact Slice.set_val_eq v.slice i y

/-- The same two in the form that simp and dsimp turn them into. -/
@[step] theorem o_vidxu {α : Type} (v : alloc.vec.Vec α) (i : Usize) : v.index_usize i ⦃ x => v.val[i.val]? = some x ⦄ok := by
  intro x h
  by_cases c : i.val < v.val.length
  · have r := spec_ospec _ _ _ (alloc.vec.Vec.index_usize_spec v i c) x h
    rw [List.getElem?_eq_getElem c]
    exact congrArg some (by simpa using r.symm)
  · exfalso
    unfold alloc.vec.Vec.index_usize at h
    have hn : v[i.val]? = none := by
      simp
      omega
    simp only [hn] at h
    exact absurd h fail_not_ok

@[step] theorem o_vidxmu {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    v.index_mut_usize i ⦃ x back => v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ok := by
  intro p h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x', e3, e4⟩ := o_bind_inv0 h
  have e5 := Result.ok_injective e4
  subst e5
  refine ⟨o_vidxu v i _ e3, fun y => ?_⟩
  simp

@[simp] theorem o_deref {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
@[simp] theorem o_wcap {α : Type} (n : Usize) : (alloc.vec.Vec.with_capacity α n).val = [] := rfl

/-! ## Loop rules without a measure, assertions and writes -/

variable {α β σ : Type}

/-- «for i in a..b» that changes the variables s: I i s holds when turn i begins. -/
theorem for_inv {body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β)}
    {Q : β → Prop} {a b : Usize} {s : σ} (I : Nat → σ → Prop) (h0 : I a.val s)
    (hb : ∀ (i : Usize) s, a.val ≤ i.val → i.val ≤ max a.val b.val → I i.val s → body (⟨i, b⟩, s) ⦃ r => match r with
      | .cont (t, s') => i.val < b.val ∧ t.start.val = i.val + 1 ∧ t.end = b ∧ I (i.val + 1) s'
      | .done y => Q y ⦄ok) : loop body (⟨a, b⟩, s) ⦃ Q ⦄ok := by
  refine loop_inv (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ max a.val b.val ∧ I x.1.start.val x.2)
    ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _, h0⟩ ?_
  rintro ⟨⟨i, e⟩, s⟩ ⟨rfl, h1, h2, h3⟩
  refine ospec_mono (hb i s h1 h2 h3) ?_
  rintro (⟨t, s'⟩ | y) h
  · obtain ⟨k1, k2, k3, k4⟩ := h
    dsimp only at *
    exact ⟨k3, by omega, by omega, k2 ▸ k4⟩
  · exact h

/-- «for i in a..b» that only asserts. -/
theorem for_inv0 {body : core.ops.range.Range Usize → Result (ControlFlow (core.ops.range.Range Usize) β)}
    {Q : β → Prop} {a b : Usize} (I : Nat → Prop) (h0 : I a.val)
    (hb : ∀ i : Usize, a.val ≤ i.val → i.val ≤ max a.val b.val → I i.val → body ⟨i, b⟩ ⦃ r => match r with
      | .cont t => i.val < b.val ∧ t.start.val = i.val + 1 ∧ t.end = b ∧ I (i.val + 1)
      | .done y => Q y ⦄ok) : loop body ⟨a, b⟩ ⦃ Q ⦄ok := by
  refine loop_inv (fun x => x.end = b ∧ a.val ≤ x.start.val ∧ x.start.val ≤ max a.val b.val ∧ I x.start.val)
    ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _, h0⟩ ?_
  rintro ⟨i, e⟩ ⟨rfl, h1, h2, h3⟩
  refine ospec_mono (hb i h1 h2 h3) ?_
  rintro (t | y) h
  · obtain ⟨k1, k2, k3, k4⟩ := h
    dsimp only at *
    exact ⟨k3, by omega, by omega, k2 ▸ k4⟩
  · exact h

theorem o_next {i b : Usize} {k : Option Usize × core.ops.range.Range Usize → Result β} {Q : β → Prop}
    (turn : i.val < b.val → ∀ j : Usize, j.val = i.val + 1 → k (some i, ⟨j, b⟩) ⦃ Q ⦄ok)
    (exit : b.val ≤ i.val → k (none, ⟨i, b⟩) ⦃ Q ⦄ok) :
    (core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, b⟩ >>= k) ⦃ Q ⦄ok := by
  refine ospec_bind (oo (core.iter.range.IteratorRange.next_Usize_spec ⟨i, b⟩)) ?_
  rintro ⟨o, j, e⟩ ⟨h, he⟩
  dsimp only at h he
  subst he
  split at h
  · exact h.1 ▸ turn ‹_› j h.2
  · exact h.1 ▸ h.2 ▸ exit (by omega)

/-- At the head of a for loop's body: the goal of a turn (h : i < b), then the goal of the exit (h : b ≤ i). -/
macro "for_next " h:ident : tactic =>
  `(tactic| (refine o_next (fun $h _ _ => ?_) (fun $h => ?_) <;> simp only [uncurry_apply_pair]))

/-- After assert!(b), b holds. -/
@[step] theorem o_assert (b : Prop) [Decidable b] : massert b ⦃ _ => b ⦄ok := by
  unfold massert; split <;> simp [*]

@[step] theorem o_unwrap (x : Option α) : core.option.Option.unwrap x ⦃ v => x = some v ⦄ok := by
  cases x <;> simp [core.option.Option.unwrap]

@[step] theorem o_supdate (v : Slice α) (i : Usize) (x : α) :
    v.update i x ⦃ w => i.val < v.val.length ∧ w.val = v.val.set i.val x ⦄ok := by
  unfold Slice.update; split
  · simp
  · rename_i h; simp [(List.getElem?_eq_some_iff.1 h).1]

@[step] theorem o_aupdate {n : Usize} (v : Array α n) (i : Usize) (x : α) :
    v.update i x ⦃ w => i.val < n.val ∧ w.val = v.val.set i.val x ⦄ok := by
  unfold Array.update; split
  · simp
  · rename_i y h
    have h' : v.val[i.val]? = some y := by simpa using h
    simpa using (List.getElem?_eq_some_iff.1 h').1

@[step] theorem o_sidxm (v : Slice α) (i : Usize) :
    v.index_mut_usize i ⦃ x back => v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ok := by
  unfold Slice.index_mut_usize
  exact ospec_bind (o_sidx v i) fun x h => (ospec_ok _).2 ⟨h, fun y => by simp⟩

@[step] theorem o_aidxm {n : Usize} (v : Array α n) (i : Usize) :
    v.index_mut_usize i ⦃ x back => v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ok := by
  unfold Array.index_mut_usize
  exact ospec_bind (o_aidx v i) fun x h => (ospec_ok _).2 ⟨h, fun y => by simp⟩

@[step] theorem o_copy (c : core.marker.Copy α) (s t : Slice α) :
    core.slice.Slice.copy_from_slice c s t ⦃ r => s.val.length = t.val.length ∧ r = t ⦄ok := by
  unfold core.slice.Slice.copy_from_slice; split
  · rename_i h; simpa using congrArg UScalar.val h
  · simp

/-- One call by hand: «ob lemma => x h». -/
macro "ob " t:term " => " x:rcasesPat h:rcasesPat : tactic =>
  `(tactic| (refine ospec_bind $t ?_; rintro $x $h; try simp only [uncurry_apply_pair]))
/-- The closing «ok v». -/
macro "oend" : tactic => `(tactic| refine (ospec_ok _).2 ?_)

end Tie
