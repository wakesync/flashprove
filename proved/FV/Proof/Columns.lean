-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- columns.rs adds up products exactly. Cf. Plonky3 (its crate gives no copyright line; Apache-2.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.Field
open Aeneas Aeneas.Std Result Tie fv FV.Field
namespace FV.Columns

/-- At most k words have the sum s. -/
def Lane (k : ℕ) (all up : U64) (s : ℕ) : Prop := all.val = s % 2 ^ 64 ∧ up.val ≤ k * 2 ^ 32 ∧ 2 ^ 32 * up.val ≤ s ∧ s ≤ 2 ^ 32 * up.val + k * 2 ^ 32
def Piled (k : ℕ) (t : columns.Pile) (x : ℕ) : Prop := ∃ s s', Lane k t.all.a t.up.a s ∧ Lane k t.all.b t.up.b s' ∧ s + 2 ^ 64 * s' = x
/-- At most k products have the sum x. -/
def Holds (k : ℕ) (t : columns.Columns) (x : ℕ) : Prop := ∃ a b c d e, Piled (2 * k) t.c0 a ∧ Piled (2 * k) t.c1 b ∧ Piled (2 * k) t.c2 c ∧ Piled (2 * k) t.c3 d ∧
  Piled (2 * k) t.c4 e ∧ a + 2 ^ 32 * b + 2 ^ 64 * c + 2 ^ 96 * d + 2 ^ 128 * e = x

variable {k x : ℕ}
theorem Lane.more {all up} : Lane k all up x → Lane (k + 1) all up x := by rintro ⟨a, b, c, d⟩; refine ⟨a, b.trans ?_, c, d.trans ?_⟩ <;> rw [add_one_mul] <;> omega
theorem Piled.more {t} : Piled k t x → Piled (k + 1) t x := fun ⟨s, s', a, b, e⟩ => ⟨s, s', a.more, b.more, e⟩
theorem Holds.more {t} : Holds k t x → Holds (k + 1) t x := fun ⟨_, _, _, _, _, a, b, c, d, e, f⟩ =>
  ⟨_, _, _, _, _, a.more.more, b.more.more, c.more.more, d.more.more, e.more.more, f⟩

theorem empty_spec : columns.empty ⦃ t => Holds 0 t 0 ⦄ok := by
  have : Piled 0 ⟨⟨0#u64, 0#u64⟩, ⟨0#u64, 0#u64⟩⟩ 0 := ⟨0, 0, by simp [Lane], by simp [Lane], rfl⟩
  simp only [columns.empty, simd.pair, bind_tc_ok]; oend; exact ⟨_, _, _, _, _, this, this, this, this, this, rfl⟩

theorem pair_of_spec (a : U128) : simd.pair_of a ⦃ p => p.a.val + 2 ^ 64 * p.b.val = a.val ⦄ok := by
  simp only [simd.pair_of, lift, bind_tc_ok]; ob (o_shr _ _) => i ⟨-, (h : _ = _ >>> 64)⟩; oend
  have := lt128 a; simp only [c64]; omega

def half (x : U64) (i : ℕ) : ℕ := if i % 2 = 0 then x.val % 2 ^ 32 else x.val / 2 ^ 32
theorem half_spec (x i) : simd.half x i ⦃ r => r.val = half x i.val ⦄ok := by
  unfold simd.half half; ob (o_rem _ _) => j ⟨-, (h : _ = _ % 2)⟩; split
  · rw [if_pos (by scalar_tac)]; exact ospec_mono (o_rem _ _) fun _ e => e.2
  · rw [if_neg (by scalar_tac)]; exact ospec_mono (o_div _ _) fun _ e => e.2

/-- A product and its place in a pile. -/
theorem put_spec {t} (h : Piled k t x) (room : k < 2 ^ 30) (I J a b) {α : Type} {f : columns.Pile → Result α} {Q : α → Prop}
    (next : ∀ r, Piled (k + 1) r (x + (half a.a I.val + 2 ^ 64 * half a.b I.val) * half (if J.val < 2 then b.a else b.b) J.val) → f r ⦃ y => Q y ⦄ok) :
    (do let p ← simd.cross I J a b; let r ← columns.put t p; f r) ⦃ y => Q y ⦄ok := by
  obtain ⟨s, s', l, l', rfl⟩ := h
  have one {all up p u : U64} {s} (l : Lane k all up s) (hu : u.val = p.val / 4294967296) :
      Lane (k + 1) (core.num.U64.wrapping_add all p) (core.num.U64.wrapping_add up u) (s + p.val) := by
    have := lt64 p; simp only [Lane, wa64] at l ⊢; omega
  simp only [simd.cross, columns.put, simd.add2, simd.upper2, lift, bind_tc_ok, bind_assoc, ← apply_ite ok]
  ob (half_spec _ _) => c hc; ob (half_spec _ _) => d hd; ob (o_mul _ _) => p hp; ob (half_spec _ _) => e he; ob (o_mul _ _) => q hq
  ob (o_div _ _) => u ⟨-, hu⟩; ob (o_div _ _) => v ⟨-, hv⟩
  refine next _ ⟨_, _, one l hu, one l' hv, ?_⟩
  erw [hp, hq, ← hc, ← hd, ← he]; ring

variable {t : columns.Columns} (h : Holds k t x) (room : k < 2 ^ 28)
include h room

theorem add_product_spec (a b : U128) : columns.add_product t a b ⦃ r => Holds (k + 1) r (x + a.val * b.val) ⦄ok := by
  obtain ⟨_, _, _, _, _, h0, h1, h2, h3, h4, rfl⟩ := h
  unfold columns.add_product
  ob (pair_of_spec _) => p hp; ob (pair_of_spec _) => q hq
  refine put_spec h0 (by omega) _ _ _ _ fun _ h0 => put_spec h1 (by omega) _ _ _ _ fun _ h1 => put_spec h1 (by omega) _ _ _ _ fun _ h1 =>
    put_spec h2 (by omega) _ _ _ _ fun _ h2 => put_spec h2 (by omega) _ _ _ _ fun _ h2 => put_spec h3 (by omega) _ _ _ _ fun _ h3 =>
    put_spec h3 (by omega) _ _ _ _ fun _ h3 => put_spec h4 (by omega) _ _ _ _ fun _ h4 => (ospec_ok _).2 ⟨_, _, _, _, _, h0.more, h1, h2, h3, h4.more, ?_⟩
  have parts (w : U64) : w.val = half w 0 + 2 ^ 32 * half w 1 := (Nat.mod_add_div ..).symm
  rw [← hp, ← hq, parts p.a, parts p.b, parts q.a, parts q.b]
  simp only [UScalar.ofNatCore_val_eq, Nat.reduceLT, ↓reduceIte, show ∀ w, half w 2 = half w 0 from fun _ => rfl, show ∀ w, half w 3 = half w 1 from fun _ => rfl]
  ring

omit h room in
theorem both_spec (p : simd.P) : simd.both p ⦃ r => r.index_usize 0#usize = ok p.a ∧ r.index_usize 1#usize = ok p.b ⦄ok := (ospec_ok _).2 ⟨rfl, rfl⟩

omit h in
theorem digits_spec {t} (h : Piled (2 * k) t x) {below : simd.P} (a : below.a.val ≤ 2 ^ 61) (b : below.b.val ≤ 2 ^ 61) : columns.digits t below ⦃ r =>
    r.1.val + 2 ^ 64 * r.2.val + 2 ^ 32 * (t.up.a.val + 2 ^ 64 * t.up.b.val) = x + below.a.val + 2 ^ 64 * below.b.val ∧
      r.1.val ≤ 2 ^ 62 ∧ r.2.val ≤ 2 ^ 62 ∧ t.up.a.val ≤ 2 ^ 61 ∧ t.up.b.val ≤ 2 ^ 61 ⦄ok := by
  obtain ⟨s, s', l, l', rfl⟩ := h
  have one {all up u c : U64} {s} (l : Lane (2 * k) all up s) (hu : u.val = up.val <<< 32 % 2 ^ 64) (hc : c.val ≤ 2 ^ 61) :
      let r := core.num.U64.wrapping_add (core.num.U64.wrapping_sub all u) c; r.val + 2 ^ 32 * up.val = s + c.val ∧ r.val ≤ 2 ^ 62 ∧ up.val ≤ 2 ^ 61 := by
    have : (core.num.U64.wrapping_sub all u).val = (all.val + (2 ^ 64 - u.val)) % 2 ^ 64 := all.bv.toNat_sub' (y := u.bv)
    simp only [Lane, wa64, Nat.shiftLeft_eq] at l hu ⊢; omega
  simp only [columns.digits, simd.lower2, simd.add2, lift, bind_tc_ok, bind_assoc]
  ob (o_shl _ _) => u ⟨-, hu⟩; ob (o_shl _ _) => v ⟨-, hv⟩; ob (both_spec _) => r ⟨e, e'⟩
  simp only [e, e', bind_tc_ok]; oend
  have := one l hu a; have := one l' hv b; dsimp only at *; omega

omit h room in
theorem word_spec {a b c d k : U64} (h : a.val ≤ 2 ^ 62 ∧ b.val ≤ 2 ^ 62 ∧ c.val ≤ 2 ^ 62 ∧ d.val ≤ 2 ^ 62 ∧ k.val ≤ 2 ^ 32) : columns.word a b c d k ⦃ r =>
    r.1.val + 2 ^ 64 * r.2.val = a.val + b.val + k.val + 2 ^ 32 * (c.val + d.val) ∧ r.2.val ≤ 2 ^ 32 ⦄ok := by
  simp only [columns.word, lift, bind_tc_ok]
  ob (o_div _ _) => v ⟨-, hv⟩; ob (o_rem _ _) => p ⟨-, hp⟩; ob (o_rem _ _) => q ⟨-, hq⟩; ob (o_mul _ _) => e he; ob (o_add _ _) => f hf; ob (o_div _ _) => g ⟨-, hg⟩; oend
  simp only [show columns.HALF.val = 2 ^ 32 by unfold columns.HALF; rfl, wa64] at hv hp hq he hg ⊢; omega

theorem number_spec : columns.number t ⦃ r => r.1.val + 2 ^ 128 * (r.2.1.val + 2 ^ 128 * r.2.2.val) = x ⦄ok := by
  obtain ⟨_, _, _, _, _, h0, h1, h2, h3, h4, rfl⟩ := h
  have zero : (0#u64).val = 0 := rfl
  simp only [columns.number, simd.pair, bind_tc_ok]
  ob (digits_spec room h0 (by simp) (by simp)) => ⟨d0, e2⟩ h0; ob (digits_spec room h1 (by omega) (by omega)) => ⟨d1, e3⟩ h1
  ob (digits_spec room h2 (by omega) (by omega)) => ⟨d2, e4⟩ h2; ob (digits_spec room h3 (by omega) (by omega)) => ⟨d3, e5⟩ h3
  ob (digits_spec room h4 (by omega) (by omega)) => ⟨d4, e6⟩ h4; ob (both_spec _) => r ⟨e, e'⟩
  simp only [e, e', bind_tc_ok]; dsimp only at *
  ob (word_spec (by omega)) => ⟨w0, k0⟩ g0; dsimp only at g0; ob (word_spec (by omega)) => ⟨w1, k1⟩ g1; dsimp only at g1
  ob (word_spec (by omega)) => ⟨w2, k2⟩ g2; dsimp only at g2; ob (word_spec (by omega)) => ⟨w3, k3⟩ g3; dsimp only at g3
  ob (join_spec _ _) => u hu; ob (join_spec _ _) => v hv; oend; dsimp only
  rw [hu, hv]; rw [zero] at *; zify at *
  linear_combination g0.1 + 2 ^ 64 * g1.1 + 2 ^ 128 * g2.1 + 2 ^ 192 * g3.1 + h0.1 + 2 ^ 32 * h1.1 + 2 ^ 64 * h2.1 + 2 ^ 96 * h3.1 + 2 ^ 128 * h4.1
end FV.Columns
