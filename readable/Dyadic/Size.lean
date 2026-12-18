-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sizes of exact tensors, and the luck of the drawn prime. -/
import Dyadic.ToP
import Direct.Logic
import Protocol.Floats.Field
import KL.ExactLaw
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List
section
variable {s t n k : ℕ} {x y : Dya} {α : Type}
/-- A sum of n numbers of size s. -/
def Many (n s : ℕ) (x : Dya) : Prop := ∃ m : ℤ, x * 2 ^ s = m ∧ |m| ≤ n * 2 ^ (2 * s)
theorem Many.add : Many n s x → Many k s y → Many (n + k) s (x + y) := fun ⟨a, e, u⟩ ⟨b, f, v⟩ =>
  ⟨a + b, by rw [add_mul, e, f, Int.cast_add], (abs_add_le ..).trans (by push_cast; linarith)⟩
theorem Many.modest (h : Many n s x) (le : n ≤ 2 ^ k) : Modest (k + s) x := let ⟨a, e, u⟩ := h
  ⟨a * 2 ^ k, by push_cast [← e]; ring, by
    rw [abs_mul, abs_pow, abs_two, show 2 * (k + s) = k + 2 * s + k by ring, pow_add, pow_add]
    gcongr; exact u.trans (by gcongr; exact_mod_cast le)⟩
theorem Many.range {f : ℕ → Dya} (h : ∀ i < n, Many k s (f i)) : Many (n * k) s (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih => rw [Finset.sum_range_succ, Nat.succ_mul]; exact (ih fun i m => h i (by omega)).add (h n (by omega))
namespace Modest
theorem many (h : Modest s x) : Many 1 s x := by simpa only [Many, Nat.cast_one, one_mul, Modest] using h
theorem mono (h : Modest s x) (le : s ≤ t) : Modest t x := Nat.sub_add_cancel le ▸ h.many.modest Nat.one_le_two_pow
theorem zero : Modest s 0 := ⟨0, by simp⟩
theorem one : Modest s 1 := Int.cast_one (R := Dya) ▸ int (by simpa using one_le_pow₀ one_le_two)
theorem neg : Modest s x → Modest s (-x) := fun ⟨a, e, u⟩ => ⟨-a, by simp [e], by simpa⟩
theorem add (h : Modest s x) (g : Modest s y) : Modest (1 + s) (x + y) := (h.many.add g.many).modest le_rfl
theorem sub (h : Modest s x) (g : Modest s y) : Modest (1 + s) (x - y) := sub_eq_add_neg x y ▸ h.add g.neg
theorem mul : Modest s x → Modest t y → Modest (s + t) (x * y) := fun ⟨a, e, u⟩ ⟨b, f, v⟩ =>
  ⟨a * b, by push_cast [← e, ← f]; ring, by rw [abs_mul, mul_add, pow_add]; gcongr⟩
theorem range {f : ℕ → Dya} (h : ∀ i < n, Modest s (f i)) : Modest (n.size + s) (∑ i ∈ Finset.range n, f i) :=
  (Many.range fun i m => (h i m).many).modest (by simpa using n.lt_size_self.le)
theorem total {l : List α} {f : α → Dya} (h : ∀ a ∈ l, Modest s (f a)) : Modest (l.length.size + s) (l.map f).sum := by
  refine Many.modest ?_ (Nat.lt_size_self _).le
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih => rw [map_cons, sum_cons, add_comm]; exact (ih fun b m => h b (.tail _ m)).add (h a (.head _)).many
theorem prod {l : List α} {f : α → Dya} {g : α → ℕ} (h : ∀ a ∈ l, Modest (g a) (f a)) : Modest (l.map g).sum (l.map f).prod := by
  induction l with
  | nil => exact one
  | cons a l ih => exact (h a (.head _)).mul (ih fun b m => h b (.tail _ m))
theorem sumOn {l : Axes} {f η} (r : InRange η) (h : ∀ ξ, InRange ξ → Modest s (f ξ)) (le : volume l ≤ n) :
    Modest (n.size + s) (sumOn l f η) := by
  refine Many.modest ?_ (le.trans n.lt_size_self.le); clear le
  induction l generalizing η with
  | nil => exact (h η r).many
  | cons v l ih => exact volume_cons ▸ Many.range fun i m => ih (r.update m)
/-- An integer in units of 2 ^ -k. -/
theorem scaled {m : ℤ} (h : |m| ≤ 2 ^ (s + k)) (le : k ≤ s) : Modest s (m * oneHalf ^ k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨m * 2 ^ j, by push_cast; rw [pow_add, ← mul_assoc, mul_assoc _ _ (2 ^ k), Halved.half_pow, mul_one], ?_⟩
  rw [abs_mul, abs_pow, abs_two, show 2 * (k + j) = k + j + k + j by ring, pow_add _ _ j]; gcongr
theorem cast {c : ℚ} (h : Dyad c) : Modest (numberSize c) c := by
  rw [Halved.cast_eq, if_pos h]
  refine scaled ?_ (le_max_of_le_right (Nat.lt_size.2 (Nat.log2_self_le c.den_nz)).le)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right two_pos (le_add_right (le_max_left ..)))
theorem least (z : Direct.F) : |z.valMinAbs| ≤ 2 ^ 127 := by
  have := signed_le z.valMinAbs; rwa [← least_signed, ZMod.coe_valMinAbs] at this
theorem lift (z : Direct.F) : Modest 127 (.lift z) := int (least z)
/-- Four limbs. -/
theorem limbs (z : ℕ → Direct.F) : Modest 190 ((∑ l ∈ Finset.range 4, 2 ^ (64 * l) * Dya.lift (z l)) * oneHalf ^ 133) := by
  have := scaled (s := 190) (k := 133) (m := ∑ l ∈ Finset.range 4, 2 ^ (64 * l) * (z l).valMinAbs) (by
    have := fun l => abs_le.1 (least (z l))
    have := this 0; have := ‹∀ _, _› 1; have := ‹∀ _, _› 2; have := ‹∀ _, _› 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_le]; omega) (by decide)
  simpa only [Dya.lift, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using this
end Modest
theorem le_largest' {l : List ℕ} (m : n ∈ l) : n ≤ largest l := by
  suffices ∀ k, (n ∈ l ∨ n ≤ k) → n ≤ l.foldl max k from this 0 (.inl m)
  clear m; induction l with
  | nil => simp
  | cons a l ih => exact fun k h => ih _ (by grind)
end
variable [Setting] {ω : World}
twinD sizeOfSum
def Atom.size.V : ℕ → Atom.V → ℕ
  | 0, _ => 2 ^ 16
  | fuel + 1, a => match a.kind with
    | .form t f => 191 + t.table.width.size + largest ((f.const :: f.coefs.map (·.2)).map numberSize)
    | .weight .. => 190 | .known _ => 127 + a.bits | .map .. | .link .. => 0 | .varying .. => 2 ^ 16
    | .named _ | .pending => sizeOfSum.V (V fuel) a.parts
@[denD] theorem den_atomSize {n} : den ω (Atom.size n) (Atom.size.V n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ n ih =>
    intro ω' le a b g; replace ih := Sem.mono le ih
    have k := den_atom_kind g
    rw [Atom.size, Atom.size.V]; generalize Atom.size n = x, a.kind = u, b.kind = v at ih k ⊢
    cases k <;> dsimp only <;> show den _ _ _ <;> twinD
twinD Tensor.size
@[den] theorem den_sizeP {u : Exactly Tensor} {x} (h : Direct.den ω u x) : Direct.den ω u.get.size (Tensor.size.V x) := den_app Tensor.size.den h
@[den] theorem den_atomSizeP {u : Exactly Atom} {x n} (h : Direct.den ω u x) : Direct.den ω (u.get.size n) (Atom.size.V n x) :=
  den_app den_atomSize h
variable {θ : Tabs Dya} {η : Place}
theorem modest_sum {g : Atom.V → ℕ} {ts : List TermV} {A} (G : ∀ t ∈ ts, t.Good) (lt : sizeOfSum.V g ts < 2 ^ 16) (r : InRange η)
    (h : ∀ a : Atom.V, a.Good → g a < 2 ^ 16 → ∀ is, Forall₂ (· < ·) is (sizes a.axes) → Modest (g a) (a.val θ is)) :
    Modest (sizeOfSum.V g ts) (sumVal θ A ts η) := by
  rw [sumVal_eq]; unfold sizeOfSum.V at *
  refine .total fun t m => ?_
  generalize e : map _ ts = l at lt ⊢
  have le : numberSize t.coef + (volume (TermOf.vars.V t)).size + (t.factors.map (g ·.1)).sum ≤ largest l :=
    le_largest' (e ▸ mem_map.2 ⟨t, m, rfl⟩)
  simp only [val_eq, prodVal_eq]
  refine (Modest.sumOn (n := volume (TermOf.vars.V t)) r (fun ξ p => (Modest.cast (G t m).coef).mul
    (.prod (l := t.factors) (g := (g ·.1)) fun f u => h _ ((G t m).atoms f u) ?_ _ ?_)) ?_).mono (by omega)
  · exact (single_le_sum (fun _ _ => Nat.zero_le _) _ (mem_map_of_mem (f := fun x : FactorV => g x.1) u)).trans_lt
      (((Nat.le_add_left ..).trans le).trans_lt (by omega))
  · rw [← ((G t m).vars f u).1, sizes, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
    exact fun v b => p v ((G t m).pos v (mem_varsV.2 ⟨f, u, b⟩)).1
  · exact (filter_sublist.map _).prod_le_prod' (forall_mem_map.2 fun v b => ((G t m).pos v b).1)
variable (small : ∀ i l, Modest 190 (θ i l))
include small
theorem modest_atom {n} (a : Atom.V) (G : a.Good) (lt : Atom.size.V n a < 2 ^ 16) (is) (box : Forall₂ (· < ·) is (sizes a.axes)) :
    Modest (Atom.size.V n a) (a.val θ is) := by
  induction n generalizing a is with
  | zero => exact absurd lt (lt_irrefl _)
  | succ n ih =>
    have k := G.fine.kind
    have named (e : (∃ x, a.kind = .named x) ∨ a.kind = .pending ∨ a.parts ≠ []) (lt : sizeOfSum.V (Atom.size.V n) a.parts < 2 ^ 16) :
        Modest (sizeOfSum.V (Atom.size.V n) a.parts) (a.val θ is) := by
      obtain ⟨η, r, rfl⟩ := exists_place G.fine.nodup box
      exact named_val G e r ▸ modest_sum (Atom.V.good_iff.1 G).2 lt r ih
    rw [Atom.size.V] at lt ⊢; rw [atom_val_eq] at named ⊢
    generalize a.kind = u at *
    cases u with
    | form t f =>
      dsimp only [Kind.V.val]
      have le c (m : c ∈ f.const :: f.coefs.map (·.2)) := le_largest' (mem_map_of_mem (f := numberSize) m)
      generalize largest _ = b at le
      refine (((Modest.cast k.2.2.1).mono ((le _ (.head _)).trans (le_add_left (Nat.le_add_right ..)))).add
        (.range fun p _ => .mul ?_ (small ..))).mono (by omega)
      have := k.2.2.2 p; unfold Form.coef at *
      cases e : f.coefs.lookup p <;> rw [e] at this; · simpa using Modest.zero
      obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 e
      exact (Modest.cast this).mono (le _ (by simp [e]))
    | varying => exact absurd lt (lt_irrefl _)
    | weight => exact small ..
    | named => exact named (.inl ⟨_, rfl⟩) lt
    | known => exact k.2 is box
    | pending => exact named (.inr (.inl rfl)) lt
    | map | link => dsimp only [Kind.V.val]; (try replace k := k.1); exact (k is is box box rfl).1.elim (·.symm ▸ .zero) (·.symm ▸ .one)
/-- **The bound.** -/
theorem modest_tensor {a : Tensor.V} (G : ∀ t ∈ a.terms, t.Good) (lt : Tensor.size.V a < 2 ^ 16) (r : InRange η) :
    Modest (Tensor.size.V a) (a.val θ η) := modest_sum G lt r (modest_atom small)
end Dy
open KL
twin drawPrime
variable [Setting] {size : ℕ} {s : State} {Q : LeafV → State → Prop}
theorem wp_drawPrime_all [Judge] (h : size < 2 ^ 16 → ∀ (q : LeafV) u o x, q.shape = [1] → q.how = some .prime →
    q.entry = Made.prime.val Setting.ground.gen x → oddPart (q [0]) = primeOf x → Q q (s.at u o)) : wp (drawPrime.V size) s Q :=
  wp_bind (wp_require fun lt => wp_bind (wp_pure (wp_bind (wp_work fun u o => wp_bind (wp_strings_all fun x _ => wp_made fun q a b c _ =>
    h (of_decide_eq_true lt) q u o x a c b (b ▸ prime_val _ x))))))
/-- **The prime** leaves a number other than 0. -/
theorem wp_drawPrime {J : Type} (x : J → Dya) (small : size < 2 ^ 16 → ∀ j, Dy.Modest size (x j))
    (h : size < 2 ^ 16 → ∀ (q : LeafV) u o, q.shape = [1] → (∃ x, q.entry = Made.prime.val Setting.ground.gen x) → largePrime (oddPart (q [0])) →
      (∀ φ : Dya →+* ZMod (oddPart (q [0])), (∀ j, φ (x j) = 0) → ∀ j, x j = 0) → Q q (s.at u o)) : wp (drawPrime.V size) s Q := by
  refine wp_bind (wp_require fun lt => wp_bind (wp_pure (wp_bind (wp_work fun u o => ?_))))
  replace lt := of_decide_eq_true lt
  obtain ⟨m, ne, le, key⟩ : ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ 2 ^ (2 * size) ∧
      ∀ n (φ : Dya →+* ZMod n), ¬(n : ℤ) ∣ m → (∀ j, φ (x j) = 0) → ∀ j, x j = 0 := by
    by_cases all : ∀ j, x j = 0; · exact ⟨1, one_ne_zero, by simpa using one_le_pow₀ one_le_two, fun _ _ _ _ => all⟩
    obtain ⟨j, ne⟩ := not_forall.1 all; obtain ⟨m, e, le⟩ := small lt j
    refine ⟨m, by rintro rfl; simp [ne] at e, le, fun n φ no z => (no ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ?_)).elim⟩
    simpa [z j] using (congrArg φ e).symm
  refine wp_bind (wp_strings (fun y => ¬(¬(primeOf y).Prime ∨ (primeOf y : ℤ) ∣ m)) (fun _ => ?_) fun y E => wp_made fun q a b c _ => ?_)
  · simp only [not_not]
    exact prime_law 0 le_rfl ne (by zify; exact le.trans_lt (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self _)))
  have e : oddPart (q [0]) = primeOf y := b ▸ prime_val _ y
  have := primeOf_range y
  exact h lt q u o a ⟨_, b⟩ (e ▸ ⟨not_not.1 (not_or.1 E).1, by omega⟩) fun φ => key _ φ (e ▸ (not_or.1 E).2)
end Readable.Direct
