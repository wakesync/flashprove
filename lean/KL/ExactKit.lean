-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactKit.lean: one sum read in the rationals and in another field. -/
import KL.BinOpen
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function
section
variable {F F' : Type} [CommRing F] [CommRing F'] {R : F → F' → Prop} {e : Env}
structure Tied (R : F → F' → Prop) : Prop where
  int : ∀ n : ℤ, R n n
  add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)
  mul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d)
variable (h : Tied R)
include h
theorem Tied.zero : R 0 0 := by simpa using h.int 0
theorem Tied.one : R 1 1 := by simpa using h.int 1
theorem Tied.pow {a b} (g : R a b) : ∀ n : ℕ, R (a ^ n) (b ^ n)
  | 0 => by simpa using h.one
  | n + 1 => by simpa only [pow_succ] using h.mul (Tied.pow g n) g
theorem Tied.range {f : ℕ → F} {g : ℕ → F'} (x : ∀ i, R (f i) (g i)) : ∀ n, R (∑ i ∈ range n, f i) (∑ i ∈ range n, g i)
  | 0 => h.zero
  | n + 1 => by simpa only [sum_range_succ] using h.add (Tied.range x n) (x n)
theorem Tied.over {f g} (x : ∀ e, R (f e) (g e)) : ∀ vs e, R (sumOver vs f e) (sumOver vs g e)
  | [], e => x e
  | _ :: vs, _ => h.range (fun _ => Tied.over x vs _) _
theorem Tied.terms {σ σ' ρ ρ'} (hσ : ∀ i l, R (σ i l) (σ' i l)) (hρ : ∀ k i, R (ρ k i) (ρ' k i)) : ∀ ts, R (sumT σ e ts ρ) (sumT σ' e ts ρ')
  | [] => h.zero
  | t :: ts => by
    refine h.add (h.mul (h.int _) (h.over (fun e => ?_) _ _)) (Tied.terms hσ hρ ts)
    induction t.fs with
    | nil => exact h.one
    | cons f fs ih =>
      refine h.mul ?_ ih
      beta_reduce
      cases f.1 <;> simp only [Head.val]
      exacts [hσ _ _, h.pow (hσ _ _) _, hρ _ _, h.pow (hρ _ _) _,
        by split; exacts [hρ _ _, by simpa [sub_eq_add_neg] using h.add h.one (h.mul (h.int (-1)) (hρ _ _))], by split; exacts [h.one, h.zero]]
end
variable {F : Type} [CommRing F]
theorem tied_whole {F' : Type} [CommRing F'] : Tied fun (a : F) (b : F') => ∃ n : ℤ, a = n ∧ b = n :=
  ⟨fun n => ⟨n, rfl, rfl⟩, fun ⟨n, a, b⟩ ⟨m, c, d⟩ => ⟨n + m, by simp [*]⟩, fun ⟨n, a, b⟩ ⟨m, c, d⟩ => ⟨n * m, by simp [*]⟩⟩
def Dyadic (a : ℚ) (b : F) : Prop := ∃ (n : ℤ) (k : ℕ), a * 2 ^ k = n ∧ b * 2 ^ k = n
theorem tied_dyadic : Tied (Dyadic (F := F)) := ⟨fun n => ⟨n, 0, by simp⟩,
  fun ⟨n, k, a, b⟩ ⟨m, j, c, d⟩ => ⟨n * 2 ^ j + m * 2 ^ k, k + j, by push_cast; rw [← a, ← c]; ring, by push_cast; rw [← b, ← d]; ring⟩,
  fun ⟨n, k, a, b⟩ ⟨m, j, c, d⟩ => ⟨n * m, k + j, by push_cast; rw [← a, ← c]; ring, by push_cast; rw [← b, ← d]; ring⟩⟩
theorem Dyadic.at {half : F} (two : half * 2 = 1) {a : ℚ} {b : F} {s : ℕ} {m : ℤ} (h : Dyadic a b) (e : a * 2 ^ s = m) : b * 2 ^ s = m := by
  obtain ⟨n, k, x, y⟩ := h
  have : n * 2 ^ s = m * 2 ^ k := by rw [← Int.cast_inj (α := ℚ)]; push_cast; rw [← x, ← e]; ring
  have := congrArg (Int.cast : ℤ → F) this
  push_cast at this
  exact ((IsUnit.of_mul_eq_one_right _ two).pow k).mul_right_cancel (by rw [← this, ← y]; ring)
theorem on_plain {τ : Leaves F} {now} {c : Claim} (h : c.pending = []) (h' : names c.terms = []) : c.On τ now ↔ ∀ e, Ok e → sumT τ e c.terms 0 = 0 := by
  rw [show c.On τ now ↔ c.Holds τ 0 0 from ⟨Claim.holds_coins (by simp [h']), Claim.holds_coins (by simp [h'])⟩, Claim.holds_closed (by simp [h']), h]; rfl
theorem half_two {n : ℕ} (h : n % 2 = 1) : ((n / 2 + 1 : ℕ) : ZMod n) * 2 = 1 := by
  rw [← Nat.cast_two (R := ZMod n), ← Nat.cast_mul, show (n / 2 + 1) * 2 = n + 1 by omega]; simp
variable {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {bounds : Bounds} {e : Env}
theorem oddPart_odd (a : ZMod p) : oddPart a % 2 = 1 ∧ oddPart a < 2 ^ 126 := by unfold oddPart; omega
theorem ints_int (half : F) (id l) : ints σ half (8 * id) l = (σ id l).valMinAbs := by simp [ints]
theorem ints_ints (half : F) : ints σ half ∘ (8 * ·) = fun i l => ((σ i l).valMinAbs : F) := funext₂ (ints_int half)
theorem least_cast {n : ℤ} (h : -2 ^ 126 ≤ n) (h' : n ≤ 2 ^ 126) : (n : ZMod p).valMinAbs = n := by
  have := Big.low (p := p); exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
theorem dyadic_terms {half : F} (two : half * 2 = 1) (ts : List Term) : Dyadic (sumT (ints σ 2⁻¹) e ts 0) (sumT (ints σ half) e ts 0) :=
  tied_dyadic.terms (fun i l => by
    unfold ints; split
    exacts [by simpa using tied_dyadic.int (oddPart _), tied_dyadic.mul (tied_dyadic.int _) (tied_dyadic.pow ⟨1, 1, by simp [two]⟩ _), ⟨2, 0, by simp⟩, ⟨1, 1, by simp [two]⟩, tied_dyadic.int _]) (fun _ _ => tied_dyadic.zero) ts
theorem late_down {c : Claim} {now} (h : c.pending = []) (h' : names c.terms = []) (H : c.Late σ none now) : ∀ q, c.Late σ q now
  | none => H
  | some q => (on_plain h h').2 fun e he => by
    have two := half_two (oddPart_odd (σ q [0])).1
    simpa only [pow_zero, mul_one, Int.cast_zero, residues] using (dyadic_terms two c.terms).at two (s := 0) (m := 0) (by simpa using (on_plain h h').1 H e he)
theorem long_val (half : F) (ρ id as n g) : (longAt id as n g).1.val (ints σ half) ρ ((longAt id as n g).2.map (Aff.val e)) = limbed (σ id) (as.map (Aff.val e)) n * half ^ g := by
  have : (as ++ [num n, num g]).map (Aff.val e) = as.map (Aff.val e) ++ [n] ++ [g] := by simp
  simp only [longAt, Head.val, ints, view_at id (show 2 < 8 by decide), this, List.dropLast_concat, List.getLastD_concat]
theorem least_le (a : ZMod p) : |a.valMinAbs| ≤ 2 ^ 127 := by
  have := Big.high (p := p); have := @ZMod.natAbs_valMinAbs_le p ⟨Big.prime.ne_zero⟩ a; rw [Int.abs_eq_natAbs]; omega
theorem limbed_le (a : List ℕ → ZMod p) (l) : ∀ n, |limbed a l n| ≤ 2 ^ (127 + 64 * n)
  | 0 => by simp [limbed]
  | n + 1 => by
    have := limbed_le a l n
    unfold limbed at *
    rw [sum_range_succ]
    refine (abs_add_le _ _).trans ((add_le_add this (show _ ≤ (2 : ℤ) ^ (127 + 64 * n) from ?_)).trans ?_)
    · rw [abs_mul, pow_add, abs_of_pos (a := 2 ^ (64 * n)) (by positivity)]; exact mul_le_mul_of_nonneg_right (least_le _) (by positivity)
    · rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ one_le_two (by omega)
def Sized (σ : Leaves (ZMod p)) (sizes : Bounds) : Prop := ∀ b ∈ sizes, ∀ l, In l b.2.1.dropLast → b.2.2.Has (limbed (σ b.1) l (b.2.1.getLastD 0) : ℚ)
theorem of_lookup {β : Type} {l : List (ℕ × β)} {i} {f : β → Bool} {P : Span → Prop} {s} {g : β → Span} (a : P s) (b : ∀ x, (i, x) ∈ l → f x → P (g x)) : P (((l.lookup i).filter f).elim s g) := by
  cases h : (l.lookup i).filter f; · exact a
  obtain ⟨h, y⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  exact b _ (by simp) y
variable {sizes : Bounds} (hb : bounds.Hold σ) (hs : Sized σ sizes) {ρ : Coins ℚ}
include hb hs
theorem reach_factor {f : Factor} {s} (h : reach bounds sizes f = some s) (he : Ok e) : s.Has (f.1.val (ints σ 2⁻¹) ρ (f.2.map (Aff.val e)) * 2 ^ halvings f) := by
  unfold reach at h; split at h
  · split at h
    · cases h; rename_i i args g
      have := oddPart_odd (σ (i / 8) (args.map (Aff.val e)))
      exact ⟨oddPart (σ (i / 8) (args.map (Aff.val e))), by dsimp only; omega, Int.le_sub_one_of_lt (by exact_mod_cast this.2), by simp [Head.val, ints, g, halvings]⟩
    split at h
    · cases h; rename_i h0
      simp only [Head.val, ints, h0, halvings, OfNat.zero_ne_ofNat, if_false, pow_zero, mul_one]
      refine of_lookup (P := (·.Has _)) ⟨_, (abs_le.1 (least_le _)).1, (abs_le.1 (least_le _)).2, rfl⟩ fun b m y => ?_
      obtain ⟨h2, lo, hi⟩ := of_decide_eq_true y
      obtain ⟨n, x, y, g⟩ := hb _ m _ (inShape_val h2 he)
      exact ⟨n, x, y, by rw [g, least_cast (lo.trans x) (y.trans hi)]⟩
    obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    generalize halvings _ = k at g ⊢
    rw [congrArg (fun f : Factor => f.1.val (ints σ 2⁻¹) ρ (f.2.map (Aff.val e))) g, long_val, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
    refine of_lookup (P := (·.Has _)) ⟨_, (abs_le.1 (limbed_le ..)).1, (abs_le.1 (limbed_le ..)).2, rfl⟩ fun b m y => ?_
    obtain ⟨h2, h3⟩ := of_decide_eq_true y
    exact h3 ▸ hs _ m _ (inShape_val h2 he)
  · cases h; simp only [Head.val]; split_ifs
    exacts [⟨1, by simp [halvings]⟩, ⟨0, by simp⟩]
  · cases h; rename_i a _
    exact ⟨2 ^ a.val e, one_le_pow₀ one_le_two, pow_le_pow_right₀ one_le_two (a.val_le he), by simp [Head.val, ints, halvings]⟩
  · cases h; rename_i a _
    refine ⟨2 ^ (a.most - a.val e), one_le_pow₀ one_le_two, pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left (Nat.le_add_right _ _) _), ?_⟩
    simp [Head.val, ints, halvings, pow_sub₀ (2 : ℚ) two_ne_zero (a.val_le he), mul_comm]
  · cases h
theorem reach_term {t : Term} {s shift} (h : t.reach bounds sizes shift = some s) (he : Ok e) : s.Has (t.val (ints σ 2⁻¹) ρ e * 2 ^ shift) := by
  obtain ⟨ss, h', h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨le, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h2
  have : ∀ e, Ok e → (ss.foldr Span.mul (1, 1)).Has (2 ^ t.halves * prodF (ints σ 2⁻¹) ρ t.fs e) := fun e he => by
    have := mapM_some h'
    clear h h' h2 le
    unfold Term.halves
    generalize t.fs = fs at this
    induction this with
    | nil => exact ⟨1, by simp⟩
    | cons h _ ih => convert (reach_factor hb hs (ρ := ρ) h he).mul ih using 1; rfl; rw [prodF_cons, List.map_cons, List.sum_cons]; ring
  have := Span.Has.mul (s := (_, _)) ⟨t.coef * 2 ^ (shift - t.halves), le_rfl, le_rfl, rfl⟩ (has_roaming _ this (fun x => by
    unfold Term.roaming at x; split at x; swap; · exact absurd rfl x
    rename_i e1 _
    rw [e1] at h'
    obtain _ | ⟨⟨⟩, -⟩ := mapM_some h'
    exact ⟨0, by simp [Span.mul], by simp [Span.mul], by simp⟩) he)
  rw [sumOver_mul] at this
  convert this using 1
  · simp only [Span.mul, mul_assoc]
  · rw [Term.val, ← Nat.sub_add_cancel le, Nat.add_sub_cancel]; push_cast; ring
theorem spanOf_has {ts shift s} (h : spanOf bounds sizes shift ts = some s) (he : Ok e) : s.Has (sumT (ints σ 2⁻¹) e ts ρ * 2 ^ shift) := by
  obtain ⟨ss, h', rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
  have := mapM_some h'
  clear h h'
  induction this with
  | nil => exact ⟨0, by simp⟩
  | cons h _ ih => simpa [add_mul] using (reach_term hb hs h he).add ih
theorem spanned_int {ts shift lo hi} (h : spanned bounds sizes shift ts lo hi) (he : Ok e) : ∃ n : ℤ, lo ≤ n ∧ n < hi ∧ sumT (ints σ 2⁻¹) e ts ρ * 2 ^ shift = n := by
  simp only [spanned, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨s, h, a, b⟩ := h
  obtain ⟨n, x, y, g⟩ := spanOf_has hb hs (ρ := ρ) h he
  exact ⟨n, a.trans x, y.trans_lt b, g⟩
omit hs in
theorem sized_of {defs : List Let} (h : ∀ d ∈ defs, d.claim.Late σ none 0) {s : Bounds} (hs : Sized σ s := by exact List.forall_mem_nil _) : Sized σ (sizesOf bounds defs s) := by
  unfold sizesOf
  induction defs generalizing s with
  | nil => exact hs
  | cons d defs ih =>
    refine ih (fun x m => h x (.tail _ m)) ?_
    dsimp only; split; swap; · exact hs
    refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => ?_, hs⟩
    simp only [List.dropLast_concat, List.getLastD_concat]
    refine all_env ‹_› fun e he => ?_
    have := spanOf_has hb hs (ρ := 0) (Option.mem_toList.1 m) he
    rwa [← holds_equal.1 (h d (.head _)) e he 0 nofun, long_val, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one, map_val_var] at this
omit hb hs in
theorem spanned_plain {ts shift lo hi} (h : spanned bounds sizes shift ts lo hi) : names ts = [] := by
  obtain ⟨s, h, -⟩ := (Option.any_eq_true _ _).1 h
  exact (Option.ite_none_right_eq_some.1 h).1
end KL.RulesKit
