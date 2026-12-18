-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactLaw.lean: the errors of the drawn prime and of late coins. -/
import KL.ExactKit
import KL.PrimeLaw
import KL.Draws
set_option linter.unusedSectionVars false
namespace KL
open Finset Function RulesKit
open scoped ENNReal NNRat
variable {counts : List ℕ}
/-- A false claim stays false, if the coins make few polynomials vanish. -/
theorem settle_core {F : Type} [Field F] {now : ℕ} {c : Claim} {τ : Leaves F} {τ' : Raw → Leaves F} (no : ¬ c.On τ now) (top : ℕ → ℕ) {err : ℝ≥0∞}
    (fits : ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now → (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < top k.2)
    (old : ∀ raw, ∀ i ∈ ids c.terms ++ ((names c.terms).filter (·.1 < now)).map (·.2), τ' raw i = τ i)
    (law : ∀ n (at' : Fin n → ℕ × ℕ), Injective at' → (∀ a, (now, (at' a).1) ∈ names c.terms ∧ (at' a).2 < top (at' a).1) → ∀ P : MvPolynomial (Fin n) F, P ≠ 0 →
      P.totalDegree ≤ c.deg now → Pr counts (fun raw => MvPolynomial.eval (fun a => τ' raw (at' a).1 [(at' a).2]) P = 0) ≤ err) :
    Pr counts (fun raw => c.On (τ' raw) (now + 1)) ≤ err := by
  classical
  simp only [Claim.On, Claim.Holds, not_forall] at no
  obtain ⟨e, he, r, hr, hne⟩ := no
  let room (j : ℕ) := if (now, j) ∈ names c.terms then top j else 0
  let S : Finset (ℕ × ℕ) := (names c.terms).toFinset.biUnion fun k => {k.2} ×ˢ range (room k.2)
  have named {j i} (h : i < room j) : (now, j) ∈ names c.terms ∧ i < top j := by
    dsimp only [room] at h; split at h; exacts [⟨‹_›, h⟩, absurd h (Nat.not_lt_zero _)]
  have mem {j i} : (j, i) ∈ S ↔ i < room j := ⟨fun h => by simp [S] at h; exact h.2, fun h => mem_biUnion.2 ⟨_, List.mem_toFinset.2 (named h).1, by simpa using h⟩⟩
  let at' (n : Fin #S) := (S.equivFin.symm n).1
  let R (x : Fin #S → F) : Coins F := fun k i => if h : k.1 = now ∧ (k.2, i) ∈ S then x (S.equivFin ⟨_, h.2⟩) else r k i
  obtain ⟨P, hP, hv⟩ := deg_cube (σ := τ) (e := e) (c.le_deg now) c.pending R fun k i => by
    by_cases h : k.1 = now ∧ (k.2, i) ∈ S
    · simp only [R, dif_pos h, if_pos h.1]; exact .var _
    · simp only [R, dif_neg h]; exact .const _
  have ne : P ≠ 0 := by
    rintro rfl
    refine hne (Eq.trans (congrArg _ (funext fun k => funext fun i => ?_)) ((hv fun n => r (now, (at' n).1) (at' n).2).trans (map_zero _)))
    simp only [R, at']
    split_ifs with h
    · simp [← h.1]
    · rfl
  refine (Pr_mono fun raw H => ?_).trans (law _ at' (fun a b g => S.equivFin.symm.injective (Subtype.ext g)) (fun a => named (mem.1 (S.equivFin.symm a).2)) P ne hP)
  rw [← hv]
  have H := Claim.holds_coins (now' := now + 1) (ρ' := drawAt r now fun j i => τ' raw j [i]) (fun k a b => ⟨b, by
    unfold drawAt; split; · rfl
    have : k.1 < now := by omega
    rw [hr k this]; unfold coinsAt; rw [old raw _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true this⟩)))]⟩)
    ((c.holds_congr fun i a => old raw i (List.mem_append_left _ a)).1 H) e he _ (.refl _ _)
  refine (covered_congr (now := now) room (fun t a f b k d g => ?_) he fun k i hi => ?_).trans H
  · subst g; dsimp only [room]; rw [if_pos (mem_names.2 ⟨t, a, f, b, d⟩)]; exact fits t a f b k d rfl
  · by_cases hk : k.1 = now
    · simp [R, at', drawAt, hk, mem.2 (hi hk)]
    · simp [R, drawAt, hk]
theorem labels_apart {α β : Type} {f : α → Option (ℕ × β)} {l : List α} {qs : List (ℕ × β)} (h : l.mapM f = some qs) (apart : (qs.map (·.1)).Nodup) {a a' q q'} (m : a ∈ l) (m' : a' ∈ l)
    (d : f a = some q) (d' : f a' = some q') (e : q.1 = q'.1) : a = a' := by
  have all := mapM_some h
  obtain ⟨n, hn, x⟩ := List.getElem_of_mem m
  obtain ⟨n', hn', x'⟩ := List.getElem_of_mem m'
  have y := (List.forall₂_iff_get.1 all).2 n hn (all.length_eq ▸ hn)
  have y' := (List.forall₂_iff_get.1 all).2 n' hn' (all.length_eq ▸ hn')
  simp only [List.get_eq_getElem, x, x'] at y y'
  cases y.symm.trans d; cases y'.symm.trans d'
  obtain rfl : n = n' := (List.Nodup.getElem_inj_iff apart (hi := by simpa using all.length_eq ▸ hn) (hj := by simpa using all.length_eq ▸ hn')).1 (by simpa using e)
  exact x.symm.trans x'
variable {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem prime_val (x) : oddPart (Made.prime.val gen x [0]) = primeOf x := by
  have := primeOf_range x; have := Big.low (p := p)
  rw [oddPart, Made.val, clip_inside (show In [0] Made.prime.shape from .cons le_rfl .nil), ZMod.val_natCast, Nat.mod_eq_of_lt (b := p) (by omega)]; omega
variable {made : List (ℕ × ℕ × Made)} {σ₀ : Leaves (ZMod p)} {σ : Raw → Leaves (ZMod p)} (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1))
  (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) {w : ℕ}
include hσ fit
theorem late_bound {q now c qs} (old : ∀ raw, ∀ i ∈ (Luck.late q now c).old, σ raw i = σ₀ i) (labels : (Luck.late q now c).new.mapM (made.lookup ·) = some qs)
    (apart : (qs.map (·.1)).Nodup) (fits : (Luck.late q now c).fits made w) : Pr counts (fun raw => ¬ (Luck.late q now c).Says (σ raw)) ≤ up (c.deg now / 2 ^ 125) := by
  generalize hn : oddPart (σ₀ q [0]) = n
  have same raw := ints_congr ((n / 2 + 1 : ℕ) : ZMod n) fun i a => old raw i (.tail _ a)
  refine (Pr_mono (E' := fun raw => c.On (residues (σ raw) n) (now + 1) ∧ ¬ (largePrime n → c.On (residues σ₀ n) now)) fun raw h => ?_).trans (Pr_unless fun no => ?_)
  · simp only [Luck.Says, Claim.Late, Option.elim, Classical.not_imp] at h
    rw [old _ q (.head _), hn] at h
    exact ⟨h.2.1, fun g => h.2.2 ((Claim.on_congr (same raw)).2 (g h.1))⟩
  obtain ⟨big, no⟩ := Classical.not_imp.1 no
  have := _root_.Fact.mk big.1
  refine settle_core no (lateRoom made) (of_decide_eq_true fits) same fun k at' inj inside P ne deg => ?_
  have key a : ∃ l m, made.lookup ((at' a).1 / 8) = some (l, .late m) ∧ (at' a).1 % 8 = 0 ∧ (at' a).2 < m := by
    have := (inside a).2
    unfold lateRoom at this; split at this <;> (try split at this) <;> (try exact absurd this (Nat.not_lt_zero _))
    exact ⟨_, _, ‹_›, ‹_›, this⟩
  choose l m found zero lt using key
  have mem a : (at' a).1 / 8 ∈ (Luck.late q now c).new := List.mem_map_of_mem (List.mem_dedup.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(inside a).1, decide_eq_true rfl⟩, rfl⟩))
  refine (Pr_mono fun raw h => ?_).trans (law_late_deg big.2 (fun a => (l a, (at' a).2)) (fun a b g => inj (Prod.ext ?_ (congrArg Prod.snd g :)))
    (fun a => (lt a).trans_le (of_decide_eq_true (fit _ _ (found a))).2) ne deg)
  · refine Eq.trans (congrArg (MvPolynomial.eval · P) (funext fun a => ?_)) h
    have := lt a
    simp only [residues, ints, zero a, hσ raw _ _ (found a), Made.val, Made.shape]
    rw [clip_inside (.cons (by omega) .nil), ← Int.cast_natCast (R := ZMod p), least_cast (by omega) (by unfold lateCoin; omega), Int.cast_natCast]; rfl
  · have := labels_apart labels apart (mem a) (mem b) (found a) (found b) (congrArg Prod.fst g :)
    have := zero a; have := zero b; omega
theorem prime_bound {q given defs all L} (old : ∀ raw, ∀ i ∈ (Luck.prime q given defs all L).old, σ raw i = σ₀ i) (fits : (Luck.prime q given defs all L).fits made w) :
    Pr counts (fun raw => ¬ (Luck.prime q given defs all L).Says (σ raw)) ≤ up (errPrime L) := by
  obtain ⟨a, each⟩ := of_decide_eq_true fits
  obtain ⟨⟨lab, m⟩, a, b⟩ := (Option.any_eq_true _ _).1 a
  obtain rfl : m = _ := of_decide_eq_true b
  have held raw : given.Hold (σ raw) ↔ given.Hold σ₀ := forall₂_congr fun b m => by rw [old raw _ (List.mem_append_left _ (List.mem_map_of_mem m))]
  have old raw c (m : c ∈ defs.map Let.claim ++ all) i (a : i ∈ c.reads 0) := old raw i (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, m, a⟩))
  have large raw (yes : ¬¬ (primeOf (raw lab)).Prime) : largePrime (oddPart (σ raw q [0])) := by
    have := primeOf_range (raw lab)
    rw [hσ raw _ _ a, prime_val]; exact ⟨not_not.1 yes, by dsimp only; omega⟩
  by_cases no : given.Hold σ₀ → (∀ d ∈ defs, d.claim.Late σ₀ none 0) → ∀ c ∈ all, c.Late σ₀ none 0
  · refine (Pr_mono fun raw h => .inl fun yes => h ⟨large raw (not_not.2 yes), fun x y _ c m => (Claim.late_congr (q := none) nofun (old raw c (List.mem_append_right _ m))).2 (no ((held raw).1 x)
      (fun d b => (Claim.late_congr (q := none) nofun (old raw _ (List.mem_append_left _ (List.mem_map_of_mem b)))).1 (y d b)) c m)⟩).trans
      ((prime_law lab (of_decide_eq_true (fit _ _ a)) (n := 1) (L := 1) one_ne_zero (by simp)).trans (up_mono (by simp [errPrime])))
  simp only [not_forall] at no
  obtain ⟨given, defined, c, m, no⟩ := no
  obtain ⟨flat, span⟩ := each c m
  have plain := spanned_plain span
  obtain ⟨e, no⟩ := not_forall.1 (mt (on_plain flat plain).2 no)
  obtain ⟨he, no⟩ := Classical.not_imp.1 no
  obtain ⟨n, lo, hi, val⟩ := spanned_int given (sized_of given defined) (ρ := 0) span he
  refine (Pr_mono fun raw h => or_iff_not_imp_left.2 fun yes => ?_).trans (prime_law lab (of_decide_eq_true (fit _ _ a)) (n := n) (fun g => no (by simpa [g] using val)) (by zify; rw [abs_lt]; omega))
  replace h : c.Late (σ raw) (some q) 0 := by_contra fun x => h ⟨large raw yes, fun _ _ y => absurd (y c m) x⟩
  have size := primeOf_range (raw lab)
  simp only [Claim.Late, Option.elim] at h
  rw [hσ raw _ _ a, prime_val] at h
  have h := (on_plain flat plain).1 ((Claim.on_congr (ints_congr _ (old raw c (List.mem_append_right _ m)))).1 h) e he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← (dyadic_terms (half_two size.1) _).at (half_two size.1) val, h, zero_mul]
end KL
