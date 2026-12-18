-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdKit.lean: the views of G and of the logarithms, guards of bits, and elements that aren't 0. -/
import KL.ExactRules
import KL.Bytes
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function Chain
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {e : Env} {bounds : Bounds}
theorem viewG_int (id l) : viewG σ (8 * id) l = (σ id l).valMinAbs := by simp [viewG]
theorem viewG_pair (id l) : viewG σ (8 * id + 2) l = pairOf (σ id) l := by simp only [viewG, view_at id (show 2 < 8 by decide)]
theorem viewG_bit (id i l) : viewG σ (8 * id + 3) (i :: l) = if (σ id l).val.testBit i then 1 else 0 := by simp only [viewG, view_at id (show 3 < 8 by decide)]; rfl
theorem viewG_T (l) : viewG σ 5 l = Gf.T := rfl
theorem viewL_int (id l) : viewL σ (8 * id) l = (σ id l).valMinAbs := by simp [viewL]
theorem viewL_halves (id l) : viewL σ (8 * id + 1) l = (σ id (l ++ [0])).valMinAbs + 2 ^ 64 * (σ id (l ++ [1])).valMinAbs := by simp only [viewL, view_at id (show 1 < 8 by decide)]
theorem viewL_log (id l) : viewL σ (8 * id + 3) l = (pairOf (σ id) l).log := by simp only [viewL, view_at id (show 3 < 8 by decide)]
theorem viewL_index (x : ℕ) : viewL σ 7 [x] = x := rfl
theorem viewL_two (l) : viewL σ 5 l = 2 := rfl
theorem inG_holds {c n} : (inG c n).Holds G σ ↔ c.On (viewG σ) n := ⟨fun h => h nofun, fun h _ => h⟩
theorem inL_holds {c n} : (inL c n).Holds G σ ↔ c.On (viewL σ) n := ⟨fun h => h nofun, fun h _ => h⟩
theorem on_zero {F : Type} [CommRing F] {τ : Leaves F} {ts} : Claim.On τ 0 ⟨[], ts⟩ ↔ ∀ e, Ok e → ∀ r, sumT τ e ts r = 0 := ⟨fun h e he r => h e he r nofun, fun h e he r _ => h e he r⟩
theorem on_equal {F : Type} [CommRing F] {τ : Leaves F} {f : Factor} {ts} : Claim.On τ 0 (equal f ts) ↔ ∀ e, Ok e → ∀ r, f.1.val τ r (f.2.map (Aff.val e)) = sumT τ e ts r :=
  holds_equal.trans ⟨fun h e he r => h e he r nofun, fun h e he r _ => h e he r⟩
theorem third_ring (σ : Leaves (ZMod p)) : ∀ log : Bool, ∃ (F : Type) (_ : Field F) (τ : Leaves F), (∀ i l, τ (8 * i) l = (σ i l).valMinAbs) ∧ ∀ (c : Claim) n, c.Third σ log n ↔ c.On τ n
  | false => ⟨Gf, inferInstance, _, viewG_int, fun _ _ => .rfl⟩
  | true => ⟨ZMod ell, inferInstance, _, viewL_int, fun _ _ => .rfl⟩
theorem pair_store {shape l : List ℕ} (h : In l shape) (a : List ℕ → Gf) : pairOf (p := p) (storeG (shape ++ [1]) a) l = a l := by
  have := Big.low (p := p); have := (a l).toNat_lt
  have at' (j) (hj : j ≤ 1) : (storeG (p := p) (shape ++ [1]) a (l ++ [j])).val = (a l).toNat / 2 ^ (64 * j) % 2 ^ 64 := by
    rw [storeG, clip, if_pos (List.rel_append h (.cons hj .nil)), List.dropLast_concat, List.getLastD_concat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [pairOf, at' 0 (by omega), at' 1 le_rfl, Gf.ofWords]
  exact (congrArg Gf.ofNat (by omega)).trans (Gf.ofNat_toNat _)

/-- All the guard's bits are 1. -/
def lit (σ : Leaves (ZMod p)) (fs : List Factor) (e : Env) : Prop := prodF σ 0 fs e = 1
instance (fs) : Decidable (lit σ fs e) := by unfold lit; infer_instance
theorem lit_nil : lit σ [] e := rfl
theorem lit_env {fs e'} (h : ∀ v ∈ varsOf fs, e v = e' v) : lit σ fs e ↔ lit σ fs e' := by unfold lit; rw [prodF_env fs h]
theorem allBits_append {fs gs} : allBits bounds (fs ++ gs) ↔ allBits bounds fs ∧ allBits bounds gs := by simp only [allBits, decide_eq_true_eq, List.forall_mem_append]
theorem allBits_cons {f fs} : allBits bounds (f :: fs) ↔ allBits bounds [f] ∧ allBits bounds fs := allBits_append (fs := [f])
theorem lit_val (hb : bounds.Hold σ) (he : Ok e) : ∀ {fs}, allBits bounds fs → (∀ ρ, prodF σ ρ fs e = if lit σ fs e then 1 else 0) ∧
    ∀ (F : Type) [CommRing F] (τ : Leaves F), (∀ i l, τ (8 * i) l = (σ i l).valMinAbs) → ∀ r, prodF τ r (eight fs) e = if lit σ fs e then 1 else 0
  | [], _ => by simp [lit, eight]
  | f :: fs, h => by
    obtain ⟨a, b⟩ := allBits_cons.1 h
    obtain ⟨one, all⟩ := lit_val hb he b
    obtain ⟨s, hs, lo, hi⟩ : ∃ s, factorSpan bounds f = some s ∧ 0 ≤ s.1 ∧ s.2 ≤ 1 := by simpa [allBits, Option.any_eq_true] using a
    obtain ⟨n, x, y, z⟩ := has_factor (ρ := 0) hb hs he
    have key : (∀ ρ, f.1.val σ ρ (f.2.map (Aff.val e)) = n) ∧ ∀ (F : Type) [CommRing F] (τ : Leaves F), (∀ i l, τ (8 * i) l = (σ i l).valMinAbs) → ∀ r, (f.1.reid (8 * ·)).val τ r (f.2.map (Aff.val e)) = n := by
      obtain ⟨hd, as⟩ := f
      cases hd <;> simp only [factorSpan, reduceCtorEq] at hs
      · exact ⟨fun _ => z, fun F _ τ hτ r => by rw [Head.reid, Head.val_leaf, hτ, show σ _ _ = _ from z, least_cast (by omega) (by omega)]⟩
      · refine ⟨fun _ => z, fun F _ τ hτ r => ?_⟩
        simp only [Head.reid, Head.val] at z ⊢
        have : n = 0 ∨ n = 1 := by omega
        clear * - z this
        rcases this with rfl | rfl <;> split_ifs at z ⊢ <;> simp_all
    have : n = 0 ∨ n = 1 := by omega
    have iff : lit σ (f :: fs) e ↔ n = 1 ∧ lit σ fs e := by
      rw [lit, prodF_cons, key.1, one]; rcases this with rfl | rfl <;> simp
    refine ⟨fun ρ => ?_, fun F _ τ hτ r => ?_⟩
    · rw [prodF_cons, key.1, one, if_congr iff rfl rfl]; rcases this with rfl | rfl <;> simp
    · rw [eight, List.map_cons, prodF_cons, key.2 F τ hτ, ← eight, all F τ hτ, if_congr iff rfl rfl]; rcases this with rfl | rfl <;> simp
theorem litG (hb : bounds.Hold σ) (he : Ok e) {fs} (h : allBits bounds fs) (r) : prodF (viewG σ) r (eight fs) e = if lit σ fs e then 1 else 0 := (lit_val hb he h).2 _ _ viewG_int r
theorem litL (hb : bounds.Hold σ) (he : Ok e) {fs} (h : allBits bounds fs) (r) : prodF (viewL σ) r (eight fs) e = if lit σ fs e then 1 else 0 := (lit_val hb he h).2 _ _ viewL_int r
theorem lit_append (hb : bounds.Hold σ) (he : Ok e) {fs gs} (h : allBits bounds fs) (h' : allBits bounds gs) : lit σ (fs ++ gs) e ↔ lit σ fs e ∧ lit σ gs e := by
  rw [lit, prodF_append, (lit_val hb he h).1, (lit_val hb he h').1]; split_ifs <;> simp [*]
theorem pow_ell_iff {a : Gf} : a ^ ell = 1 ↔ a ≠ 0 := ⟨fun h z => by rw [z, zero_pow (by decide)] at h; exact zero_ne_one h, Gf.pow_ell⟩
theorem alive_iff (hb : bounds.Hold σ) {under Y as} (h : allBits bounds under) : (alive under Y as).Holds G σ ↔ ∀ e, Ok e → lit σ under e → pairOf (σ Y) (as.map (Aff.val e)) ≠ 0 := by
  rw [alive, inG_holds, on_zero]
  refine forall₂_congr fun e he => ?_
  simp -implicitDefEqProofs only [sumT_cons, sumT_nil, Term.val_flat, prodF_append, litG hb he h, prodF_cons, prodF_nil, List.map_cons, val_num, Head.val_power, viewG_pair, forall_const]
  split_ifs with a <;> simp [a, add_neg_eq_zero, pow_ell_iff]
theorem alive_all {Y as} : (alive [] Y as).Holds G σ ↔ ∀ e, Ok e → pairOf (σ Y) (as.map (Aff.val e)) ≠ 0 := by
  simp only [alive_iff (bounds := []) (under := []) nofun rfl, lit_nil, forall_const]
theorem logOf_val {f : Factor} {l} (h : logOf f = some l) (r r') : prodF (viewL σ) r l e = (f.1.val (viewG σ) r' (f.2.map (Aff.val e))).log := by
  have two {i : ℕ} (h : i % 8 = 2) : ∃ j, i = 8 * j + 2 := ⟨i / 8, by omega⟩
  have five {i : ℕ} (h : i % 8 = 5) (l) : viewG σ i l = Gf.T := by simp only [viewG, h]
  unfold logOf at h; split at h <;> (try split_ifs at h with a b) <;> cases h
  · obtain ⟨j, rfl⟩ := two a; simp [viewL_log, viewG_pair, add_assoc]
  · simp [five b, Gf.log_T]
  · obtain ⟨j, rfl⟩ := two a; simp [viewL_log, viewG_pair, add_assoc, viewL_index, Gf.log_pow]
  · simp [five b, Gf.log_T, viewL_index, Gf.log_pow]
theorem logs_val {under c} (r r') : ∀ {fs ts}, logs under c fs = some ts → prodF (viewG σ) r' fs e ≠ 0 → sumT (viewL σ) e ts r = c * prodF (viewL σ) r (eight under) e * (prodF (viewG σ) r' fs e).log := by
  intro fs ts h
  have := mapM_some h
  clear h
  induction this with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [prodF_cons, mul_ne_zero_iff]
    rintro ⟨x, y⟩
    rw [sumT_cons, ih y, Gf.log_mul x y, Term.val_flat, prodF_append, logOf_val a r r']; ring
theorem lives_ne {live under c} (alive : ∀ d ∈ aliveAll live, d.Holds G σ) (he : Ok e) (r) {fs ts} (h : logs under c fs = some ts) (l : lives live fs) : prodF (viewG σ) r fs e ≠ 0 := by
  refine List.prod_ne_zero fun z => ?_
  obtain ⟨f, m, z⟩ := List.mem_map.1 z
  obtain ⟨_, a⟩ := mapM_each h f m
  obtain ⟨_, a, -⟩ := Option.map_eq_some_iff.1 a
  have key (i as) (hi : i % 8 = 2 ∨ i % 8 = 5) (x : i % 8 = 5 ∨ (live.lookup (i / 8)).any fun vs => vs.Nodup ∧ inShape as (tops vs)) : viewG σ i (as.map (Aff.val e)) ≠ 0 := by
    by_cases five : i % 8 = 5
    · simp only [viewG, five]; decide
    obtain ⟨vs, u, v⟩ := (Option.any_eq_true _ _).1 (x.resolve_left five)
    obtain ⟨nd, inside⟩ := of_decide_eq_true v
    rw [show i = 8 * (i / 8) + 2 by omega, viewG_pair]
    exact all_env nd (P := fun l => pairOf (σ (i / 8)) l ≠ 0) (fun e he => by simpa using alive_all.1 (alive _ (List.mem_map_of_mem (mem_of_lookup u))) e he) _ (inShape_val inside he)
  have := of_decide_eq_true l f m
  unfold logOf at a; split at a
  · exact key _ _ (by split_ifs at a <;> simp_all) (by simpa [Head.ids] using this) z
  · exact pow_ne_zero _ (key _ _ (by split_ifs at a <;> simp_all) (by simpa [Head.ids] using this)) z
  · cases a
end KL.RulesKit
