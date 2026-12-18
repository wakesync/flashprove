-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Expressions read as dyadic numbers, in any ring with a half (KL.ints). -/
import Dyadic.Ring
import Direct.Settled
import Protocol.Tensor
import KL.ExactKit
noncomputable section
namespace Readable.Direct
open KL
instance : Halved F where
  oneHalf := 2⁻¹
  half_two := inv_mul_cancel₀ two_unit
  cast_eq c := by
    split
    · obtain ⟨k, e⟩ := ‹_›; rw [Rat.cast_def, e, Nat.log2_two_pow, div_eq_mul_inv, Nat.cast_pow, ← inv_pow]; rfl
    · rw [fraction_cast, Int.cast_natCast, Rat.num_div_den]
theorem Dyad.ne {c : ℚ} (h : Dyad c) : (c.den : F) ≠ 0 := let ⟨_, e⟩ := h; by simp [e, two_unit]
theorem least_signed (z : ℤ) : (z : F).valMinAbs = signed z := (ZMod.valMinAbs_spec _ _).2
  ⟨by simp [signed, ZMod.intCast_mod], by simp only [signed, prime, HashCore.F128.p128, Set.mem_Ioc]; omega⟩
theorem signed_le (z : ℤ) : |signed z| ≤ 2 ^ 127 := by simp only [signed, prime, HashCore.F128.p128, abs_le]; omega
theorem signed_of {z : ℤ} (h : |z| ≤ 2 ^ 126) : signed z = z := by simp only [signed, prime, HashCore.F128.p128, abs_le] at *; omega
@[simp] theorem signed_signed (z : ℤ) : signed (signed z) = signed z := by simp only [signed, prime, HashCore.F128.p128]; omega
@[simp] theorem least_one : (1 : F).valMinAbs = 1 := least_signed 1
def whole (i : ℕ) : ℕ := if i < 2 ^ 40 ∨ i % 8 = 0 then 8 * i else i - 2 ^ 40
abbrev isMask (i : ℕ) : Prop := 2 ^ 40 ≤ i ∧ i % 8 = 7
theorem whole_itself [Setting] {i} (h : Itself i) : whole i = 8 * i ∧ ¬isMask i := by have := h.range; exact ⟨if_pos (by omega), by omega⟩
variable [Setting] {R S : Type} [CommRing R] [Halved R] [CommRing S] [Halved S] {late late' : Prop} {ω : World} {a : Ex}
variable (R late) in
/-- Unless it is late, an expression has no coins and can also be read over the prime. -/
def overZ : Reading R where
  T τ i := if isMask i then if classed then ints τ oneHalf (8 * wordsNumber) else 0 else ints τ oneHalf (whole i)
  C τ _ := coinsAt (ints τ oneHalf)
  H seen f := (late ∨ overP.H seen f ∧ ∀ k ∈ f.1.names, k = noCoin) ∧ ((∃ i, isMask i ∧ f.1 = .leaf i) ∨
    (∀ i ∈ f.1.ids, ¬isMask i) ∧ ∀ j ∈ under (f.1.ids.map whole ++ f.1.names.map (·.2)), seen (.leaf j))
  mono h := .imp (.imp_right (.imp_left (overP.mono h))) (.imp_right (.imp_right fun g j m => h _ nofun (g j m)))
  tie := ⟨.inr ⟨overP.tie, nofun⟩, .inr ⟨nofun, nofun⟩⟩
omit [Setting] in
theorem map_ints (φ : R →+* S) (τ : Leaves F) (i l) : φ (ints τ oneHalf i l) = ints τ oneHalf i l := by
  unfold ints; split <;> simp [map_ofNat]
theorem Reads.map {R S} [CommRing R] [CommRing S] {I : Reading R} {J : Reading S} (φ : R →+* S) {x} (h : Reads I ω a x)
    (fit : ∀ seen f, I.H seen f → J.H seen f ∧ ∀ τ ρ, (∀ i ∈ f.1.ids, J.T τ i = φ ∘ I.T τ i) ∧ ∀ k ∈ f.1.names, J.C τ ρ k = φ ∘ I.C τ ρ k) :
    Reads J ω a (φ x) := fun j m => by
  obtain ⟨⟨u, v⟩, w⟩ := h j m
  refine ⟨⟨u, fun t c => ⟨fun f d => (fit _ _ ((v t c).1 f d)).1, (v t c).2⟩⟩, fun z c => w z c ▸ ?_⟩
  rw [sumT_congr (σ' := fun i => φ ∘ I.T z.τ i) (ρ' := fun k => φ ∘ I.C z.τ z.ρ k) (e' := z.e) _
    (fun i d => let ⟨t, p, f, q, r⟩ := mem_ids.1 d; ((fit _ _ ((v t p).1 f q)).2 _ z.ρ).1 i r)
    (fun i d => let ⟨t, p, f, q, r⟩ := mem_names.1 d; ((fit _ _ ((v t p).1 f q)).2 ..).2 i r) fun _ _ _ _ => rfl]
  exact RulesKit.Tied.terms (R := fun x y => y = φ x) ⟨by simp, by simp +contextual, by simp +contextual⟩ (fun _ _ => rfl) (fun _ _ => rfl) _
theorem Reads.into (φ : R →+* S) {x} (h : Reads (overZ R late) ω a x) (le : late → late') : Reads (overZ S late') ω a (φ x) :=
  h.map φ fun _ _ g => ⟨⟨g.1.imp_left le, g.2⟩, fun τ _ => ⟨fun i _ => funext fun l => by
    simp only [overZ, Function.comp]; split_ifs <;> simp [map_ints], fun _ _ => funext fun _ => (map_ints ..).symm⟩⟩
theorem Reads.toP (φ : R →+* F) {x} (h : Reads (overZ R False) ω a x) : Reads overP ω a (φ x) :=
  (h.into φ id).map (RingHom.id F) fun _ f g => have g := g.1.resolve_left id; ⟨g.1, fun τ _ => ⟨fun i m => by
    by_cases c : Itself i
    · exact (if_pos c).trans (.symm ((if_neg (whole_itself c).2).trans (funext fun _ => by simp [(whole_itself c).1, RulesKit.ints_int])))
    have : 2 ^ 40 ≤ i ∧ i % 8 ≠ 0 := by
      obtain ⟨_, rfl⟩ | ⟨j, a, b, e⟩ | ⟨u, -⟩ := g.1
      · cases List.mem_singleton.1 m; decide
      · cases List.mem_singleton.1 (e ▸ m :); omega
      · have := ((u i m).resolve_left (c ·.1)).2; omega
    exact (if_neg c).trans (if_congr (by omega) (if_congr .rfl (funext fun _ => by simp [RulesKit.ints_int]) rfl) (by rw [whole, if_neg (by omega)]; rfl)), fun k m => by rw [g.2 k m]; funext; simp [overP, overZ, coinsAt, noCoin, ints]; rfl⟩⟩
theorem reads_mask {is l} (g : den ω is l) : Reads (overZ R late) ω (.factor (.leaf (2 ^ 40 + 7)) is) (wordsV l).valMinAbs :=
  have u : isMask (2 ^ 40 + 7) := by omega
  .factor ⟨.inr ⟨.inr (.inl ⟨_, u.1, u.2, rfl⟩), nofun⟩, .inl ⟨_, u, rfl⟩⟩ g fun z m => by
    simp only [Head.val, overZ, wordsV]; rw [if_pos u]; split; swap; · simp
    rw [RulesKit.ints_int, (ω.base z m).1 _ (Setting.worded (by simpa [classed] using ‹classed = true›))]
end Readable.Direct
