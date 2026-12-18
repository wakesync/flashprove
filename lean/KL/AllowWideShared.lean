-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideShared.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondWide
import KL.AllowWideWorld
/-! The Llama check's lemmas on the definitions that both families share, at the wide family's ranges. -/
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
abbrev Conditions.Wide.NeuronsInRange (w : String → List ℕ → ℤ) (half : String) (front : List ℕ) (groups : ℕ) : Prop :=
  Conditions.NeuronsInRange w half front groups [("loudness", 11), ("peaks", 24)]
namespace Allow.WideShared
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Wide (NeuronsInRange)
variable {U : World} {e : Env} {i : ℕ} {half : String} {g : Var}
/-- A room's value can be spelled by its limbs. -/
def FitAt (U : World) (e : Env) (q : Room) : Prop := 0 ≤ q.a.val U e ∧ q.a.val U e < 128 ^ q.limbs
theorem fit_atMost {key axes a b bits} (h : Ex.val U a e ≤ Ex.val U b e) (k : Ex.val U b e - Ex.val U a e < 128 ^ ((bits + 6) / 7)) : FitAt U e (atMost key axes a b bits) := by
  simp only [FitAt, atMost, Ex.val_sub]; exact ⟨by omega, k⟩
theorem le_of_atMost {key axes a b bits} (h : 0 ≤ (atMost key axes a b bits).a.val U e) : Ex.val U a e ≤ Ex.val U b e := by
  simp only [atMost, Ex.val_sub] at h; omega
def point (s n t : ℕ) : ℤ := let x := cellStart n + if t = 1 ∧ n < 18 then 2 ^ cellWidth n - 1 else 0; if s = 0 then x else -1 - x
def bitsAt (x : ℤ) (k : ℕ) : ℤ :=
  let r := Conditions.takeSteps stages (if x < 0 then -1 - x else x)
  let bits := (List.range 27).map (Conditions.bitOf r.2) ++ 0 :: r.1
  if x < 0 then 1 - bits.getD k 0 else bits.getD k 0
theorem part_eq (c : ℕ → ℤ) (x) : activationPart c x = c 0 + ∑ k ∈ range 42, c (k + 1) * bitsAt x k := by
  unfold activationPart bitsAt stages; generalize Conditions.takeSteps _ _ = r; rfl
theorem bits_point : ∀ s < 2, ∀ n < 19, ∀ t < 2, ∀ k < 42, cellEnd s n t k = bitsAt (point s n t) k := by decide +kernel
def corners : List ℤ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 21, 29, 37, 45, 53, 69, 85]
def sign (s n t : ℕ) : ℤ := ((if s = 0 then 1 else 0) - if s = 1 then 1 else 0) * (if n = 18 then 1 else 0) * if t = 1 then 1 else 0
theorem ends_iff (φ ψ : ℤ → ℤ) (F M : ℤ) : (∀ s < 2, ∀ n < 19, ∀ t < 2, |φ (point s n t) + sign s n t * ψ (point s n t) * F| ≤ M) ↔
    (∀ s ∈ corners, ∀ x ∈ [2 ^ 15 * s, -2 ^ 15 * s], |φ x| ≤ M ∧ |φ (x - 1)| ≤ M) ∧ |φ (85 * 2 ^ 15) + ψ (85 * 2 ^ 15) * F| ≤ M ∧ |φ (-(85 * 2 ^ 15) - 1) - ψ (-(85 * 2 ^ 15) - 1) * F| ≤ M := by
  have A : ∀ σ ∈ corners, ∀ x ∈ [2 ^ 15 * σ, -2 ^ 15 * σ], ∀ y ∈ [x, x - 1], ∃ s < 2, ∃ n < 19, ∃ t < 2, sign s n t = 0 ∧ point s n t = y := by decide +kernel
  have B : ∀ s < 2, ∀ n < 19, ∀ t < 2, (sign s n t = 0 ∧ ∃ σ ∈ corners, ∃ x ∈ [2 ^ 15 * σ, -2 ^ 15 * σ], point s n t = x ∨ point s n t = x - 1) ∨
    (sign s n t = 1 ∧ point s n t = 85 * 2 ^ 15) ∨ sign s n t = -1 ∧ point s n t = -(85 * 2 ^ 15) - 1 := by decide +kernel
  have P : (sign 0 18 1 = 1 ∧ point 0 18 1 = 85 * 2 ^ 15) ∧ sign 1 18 1 = -1 ∧ point 1 18 1 = -(85 * 2 ^ 15) - 1 := by decide +kernel
  constructor
  · intro h
    refine ⟨fun σ a x b => ?_, ?_, ?_⟩
    · have k (y) (m : y ∈ [x, x - 1]) : |φ y| ≤ M := by
        obtain ⟨s, hs, n, hn, t, ht, z, p⟩ := A σ a x b y m
        simpa only [z, p, zero_mul, add_zero] using h s hs n hn t ht
      exact ⟨k _ (.head _), k _ (.tail _ (.head _))⟩
    · simpa only [P, one_mul] using h 0 (by omega) 18 (by omega) 1 (by omega)
    · simpa only [P, neg_mul, one_mul, ← sub_eq_add_neg] using h 1 (by omega) 18 (by omega) 1 (by omega)
  · rintro ⟨a, b, c⟩ s hs n hn t ht
    rcases B s hs n hn t ht with ⟨z, σ, m, x, m', p | p⟩ | ⟨z, p⟩ | ⟨z, p⟩ <;> rw [z, p]
    · simpa only [zero_mul, add_zero] using (a σ m x m').1
    · simpa only [zero_mul, add_zero] using (a σ m x m').2
    · simpa only [one_mul] using b
    · simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using c
theorem val_onGroup (key) : (onGroup i half g key).val U e = U.weights i ("words/" ++ half ++ key) [e g] := by simp [onGroup]
theorem val_coefAt (f) : (coefAt i half g f).val U e = U.weights i ("words/" ++ half ++ "silu") [e g, f, e planeAxis] := by simp [coefAt]
theorem sum_is (p : ℕ) (f : ℕ → ℤ) : ∑ k ∈ range 27, f k * (if p = k + 1 then 1 else 0) = if 1 ≤ p ∧ p ≤ 27 then f (p - 1) else 0 := by
  rcases p with _ | p <;> simp [Nat.lt_succ_iff]
theorem val_low (f) : (lowCoef i half g f).val U e = if 1 ≤ e planeAxis ∧ e planeAxis ≤ 27 then U.weights i ("words/" ++ half ++ "silu") [e g, f, e planeAxis] else 0 := by
  have := sum_is (e planeAxis) fun _ => 1
  simp only [one_mul] at this
  simp only [lowCoef, Ex.val_mul, Ex.val_upTo, val_is, this, val_coefAt, ite_mul, one_mul, zero_mul]
theorem val_powers : (Ex.upTo 27 fun k => pow2 k * is planeAxis (k + 1)).val U e = if 1 ≤ e planeAxis ∧ e planeAxis ≤ 27 then 2 ^ (e planeAxis - 1) else 0 := by
  simp only [Ex.val_mul, Ex.val_upTo, val_is, val_pow2, sum_is]
abbrev partOf (w : Layer) (half : String) (g j : ℕ) := activationPart fun k => w ("words/" ++ half ++ "silu") [g, j, k]
theorem val_ends (hW : Based boundData U) (hg : g.name = 16) (he : Ok e) : (curveEnds i half g).val U e =
    let f := partOf (U.weights i) half (e g); let x := point (e sideAxis) (e cellAxis) (e endAxis)
    f 0 x * f 1 x + f 2 x + sign (e sideAxis) (e cellAxis) (e endAxis) * (f 1 x + U.weights i ("words/" ++ half ++ "half_silu") [e g]) * U.weights i ("words/" ++ half ++ "farthest") [e g] := by
  have form (f) : (Ex.sum planeAxis (datum "curve/ends" [sideAxis, cellAxis, endAxis, planeAxis] * coefAt i half g f)).val U e = partOf (U.weights i) half (e g) f (point (e sideAxis) (e cellAxis) (e endAxis)) := by
    rw [Ex.val_sum, sum_congr rfl fun j m => by rw [Ex.val_mul, hW.datum (vs := [sideAxis, cellAxis, endAxis, planeAxis]) (he.update (Nat.le_of_lt_succ (mem_range.1 m))) (.head _)], partOf, part_eq]
    rw [planeAxis_top, sum_range_succ', add_comm]
    refine congrArg₂ _ (by simp [coefAt, hg]) (sum_congr rfl fun j m => ?_)
    rw [← bits_point _ (Nat.lt_succ_of_le (he sideAxis)) _ (Nat.lt_succ_of_le (he cellAxis)) _ (Nat.lt_succ_of_le (he endAxis)) j (mem_range.1 m)]
    simp [coefAt, hg, mul_comm]
  simp only [curveEnds, Ex.val_sub, Ex.val_add, Ex.val_mul, form, val_onGroup, val_is, sign]
theorem activation_of (hW : Based boundData U) (hg : g.name = 16) (h : ∀ q ∈ halfRooms i half g, ∀ e, Ok e → 0 ≤ q.a.val U e)
    (H : ∀ q ∈ halfRooms i half g, (q.rules i).Hold U) {front n} (r : NeuronsInRange (U.weights i) half front n) (hn : g.top < n)
    (z : ∀ a ∈ curveZeros i half g, ∀ e, Ok e → a.val U e = 0) {k} (hk : k ≤ g.top) : ActivationFits (U.weights i) half k := by
  simp only [halfRooms, curveRooms, curveZeros, List.forall_mem_cons] at h z
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := h; obtain ⟨z1, z2, z3, -⟩ := z
  have E := ok_zero.update hk
  have up := Allow.WideRooms.room_high (H _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp [atMost, hg]) (by simp [atMost]) E (by
    have u (x m) := r.2.2.2.2 x m [k] (.cons (hk.trans_lt hn) .nil)
    have u1 := u ("gates", 7) (by simp); have u2 := u ("grain", 22) (by simp); have u3 := u ("farthest", 27) (by simp)
    dsimp only at u1 u2 u3; values [atMost, val_onGroup]; rw [abs_le]; constructor <;> nlinarith only [u1.1, u1.2, u2.1, u2.2, u3.1, u3.2])
  replace h0 := h0 _ E; replace h3 := And.intro (h3 _ E) up; clear up; replace h6 := h6 _ E; replace z3 := z3 _ E
  values [FitAt, atMost, val_onGroup] at h0 h3 h6 z3
  have ends := (ends_iff (fun x => partOf (U.weights i) half k 0 x * partOf (U.weights i) half k 1 x + partOf (U.weights i) half k 2 x)
      (fun x => partOf (U.weights i) half k 1 x + U.weights i ("words/" ++ half ++ "half_silu") [k]) (U.weights i ("words/" ++ half ++ "farthest") [k]) (U.weights i ("words/" ++ half ++ "curve") [k])).1 fun s hs n hn t ht => by
    have Q := ((E.update (v := sideAxis) (i := s) (by simp; omega)).update (v := cellAxis) (i := n) (by simp; omega)).update (v := endAxis) (i := t) (by simp; omega)
    have a := le_of_atMost (h4 _ Q); have b := le_of_atMost (h5 _ Q)
    simp only [Ex.val_sub, Ex.val_zero, val_ends hW hg Q, val_onGroup] at a b
    simp (disch := simp [hg]) only [update_self, update_other] at a b
    rw [abs_le]; constructor <;> linarith
  refine ⟨⟨by linarith, by dsimp only; omega, by dsimp only [productBound]; omega⟩, fun j hj => ?_, ends.1, ?_, ends.2⟩
  · have P := E.update (v := planeAxis) (i := j + 1) (by simp; omega)
    have a := le_of_atMost (h1 _ P); have b := le_of_atMost (h2 _ P); have c := z1 _ P; have d := z2 _ P
    simp only [Ex.val_sub, Ex.val_zero, val_powers] at a b d
    simp only [Ex.val_mul, val_low, val_onGroup] at a b c d
    simp (disch := simp [hg]) only [update_self, update_other] at a b c d
    simp only [show 1 ≤ j + 1 ∧ j + 1 ≤ 27 by omega, and_self, if_true, Nat.add_sub_cancel] at a b c d
    exact ⟨a, b, c, by dsimp only; linarith⟩
  · simp only [Set.mem_Icc, productBound]; norm_num at h3; constructor <;> linarith [h3.1, h3.2]
theorem activation_to (hW : Based boundData U) (hg : g.name = 16) (he : Ok e) (h : ActivationFits (U.weights i) half (e g)) {front n} (r : NeuronsInRange (U.weights i) half front n) (hn : e g < n) :
    (∀ q ∈ halfRooms i half g, FitAt U e q) ∧ ∀ a ∈ curveZeros i half g, a.val U e = 0 := by
  obtain ⟨⟨a1, a2, a3⟩, low, c, far, c'⟩ := h
  have ends := (ends_iff (fun x => partOf (U.weights i) half (e g) 0 x * partOf (U.weights i) half (e g) 1 x + partOf (U.weights i) half (e g) 2 x)
      (fun x => partOf (U.weights i) half (e g) 1 x + U.weights i ("words/" ++ half ++ "half_silu") [e g]) (U.weights i ("words/" ++ half ++ "farthest") [e g]) (U.weights i ("words/" ++ half ++ "curve") [e g])).2 ⟨c, c'⟩
    _ (Nat.lt_succ_of_le (he sideAxis)) _ (Nat.lt_succ_of_le (he cellAxis)) _ (Nat.lt_succ_of_le (he endAxis))
  clear c c'
  have u (x m) := r.2.2.2.2 x m [e g] (.cons hn .nil)
  have u1 := u ("gates", 7) (by simp); have u2 := u ("grain", 22) (by simp); have u3 := u ("curve", 24) (by simp); clear u
  have u4 := r.2.2.1 [e g, 0, e planeAxis] (.cons hn (.cons (by omega) (.cons (Nat.lt_succ_of_le (he planeAxis)) .nil)))
  simp only [Set.mem_Icc, productBound, abs_le] at a1 a2 a3 far ends u1 u2 u3 u4 low
  simp only [Nat.reduceSub] at u4
  have two (p : e planeAxis ≤ 27) : (2 : ℤ) ^ (e planeAxis - 1) ≤ 2 ^ 26 := pow_le_pow_right₀ (by omega) (by omega)
  simp only [halfRooms, curveRooms, curveZeros, List.forall_mem_cons]
  refine ⟨⟨fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, fit_atMost ?_ ?_, nofun⟩, ?_, ?_, ?_, nofun⟩
  all_goals try simp only [val_powers]
  all_goals simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, Ex.val_zero, val_pow2, val_onGroup, val_low, val_ends hW hg he, Nat.reduceAdd, Nat.reduceDiv]
  all_goals first
    | linarith [ends.1, ends.2, far.1, far.2]
    | (split_ifs with p
       · have l := low (e planeAxis - 1) (by omega); rw [Nat.sub_add_cancel p.1] at l
         linarith [l.1, l.2.1, l.2.2.1, l.2.2.2, two p.2, mul_nonneg l.1 u2.1]
       · simp)
theorem val_silu (hg : g.name = 16) (he : Ok e) : (Sized.siluRoom i half g).a.val U e =
    2 ^ [38, 20, 52].getD (e three) 0 - 43 * ∑ k ∈ range 43, U.weights i ("words/" ++ half ++ "silu") [e g, e three, k] ^ 2 := by
  have : e three ≤ 2 := he three
  simp [Sized.siluRoom, hg, sq]
  interval_cases e three <;> simp
theorem silu_to (hg : g.name = 16) (he : Ok e) (h : SmallCoefficients (U.weights i) half (e g)) : FitAt U e (Sized.siluRoom i half g) := by
  have t : e three ≤ 2 := he three
  have a := h _ (Nat.lt_succ_of_le t)
  have b : 0 ≤ ∑ k ∈ range 43, U.weights i ("words/" ++ half ++ "silu") [e g, e three, k] ^ 2 := by positivity
  have c : (2 : ℤ) ^ [38, 20, 52].getD (e three) 0 ≤ 2 ^ 52 := by interval_cases e three <;> simp
  rw [FitAt, val_silu hg he, show (Sized.siluRoom i half g).limbs = 8 from rfl]; constructor <;> linarith
variable {D : Data}
theorem single_word {w : Layer} {n b} (h : IsSingle w n b) : word w ("words/" ++ n) = w ("words/" ++ n) [0] := by
  rw [word, sum_range_succ', sum_eq_zero fun k m => h.2.1 (k + 1) (by have := mem_range.1 m; simp; omega), zero_add]
theorem told_iff (hW : Based D U) {q : String × ℕ} (hq : q.2 ≤ 96) : (told i q).Hold U ↔ IsSingle (U.weights i) q.1 q.2 := by
  have big : (2 : ℤ) ^ q.2 ≤ 2 ^ 96 := pow_le_pow_right₀ (by omega) hq
  have at0 (e : Env) (he : Ok e) : e ⟨0, 90⟩ = 0 := Nat.le_zero.1 (he _)
  have vr (k e) : (raw i k).val U e = U.weights i ("ints/" ++ k) [0] := rfl
  have wt (k l) : U ⟨.weight, i, k⟩ l = U.weights i k l := rfl
  constructor
  · intro h
    have rest : ∀ k ∈ Icc 1 7, U.weights i ("words/" ++ q.1) [k] = 0 := fun k m => @told_rest .short .plain ⟨.plain⟩ _ _ _ _ _ hW h (mem_Icc.1 m).2 (by have := (mem_Icc.1 m).1; omega)
    have z := (h _ ok_zero).zero; have r := (h _ ok_zero).within
    unfold IsSingle; unfold told at z r; dsimp only at z r ⊢
    split_ifs at z r ⊢ with c <;> simp only [List.forall_mem_cons] at z r <;> values [vr, wt, if_true, one_mul] at z r
    · have := eq_of_small z.1 (hW.small ..) (by rw [abs_le]; omega)
      exact ⟨by omega, rest, this.symm⟩
    · have p : (2 : ℤ) ^ q.2 = 2 ^ 48 * 2 ^ (q.2 - 48) := by rw [← pow_add]; congr 1; omega
      have := eq_of_small z.1 (hW.small ..) (by rw [abs_le]; omega)
      exact ⟨by omega, rest, by omega⟩
  · rintro ⟨a, b, c⟩ e he
    have x : U.weights i ("words/" ++ q.1) [e eight] = (if e eight = 0 then 1 else 0) * U.weights i ("words/" ++ q.1) [0] := by
      split_ifs with k; · rw [k, one_mul]
      rw [zero_mul]; exact b _ (mem_Icc.2 ⟨by omega, he eight⟩)
    unfold told; dsimp only at a c ⊢
    by_cases k : q.2 ≤ 48 <;> simp only [k, if_true, if_false] at c ⊢ <;> refine ⟨List.forall_mem_singleton.2 ?_, nofun, ?_⟩
    · values [vr, c]; rw [x, sub_self]; exact dvd_zero _
    · simp only [List.forall_mem_singleton]; values [wt, at0 e he]; omega
    · values [vr, c.1, c.2, Int.emod_add_mul_ediv]; rw [x, sub_self]; exact dvd_zero _
    · have p : (2 : ℤ) ^ q.2 = 2 ^ 48 * 2 ^ (q.2 - 48) := by rw [← pow_add]; congr 1; omega
      refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩ <;> values [wt, at0 e he] <;> omega
theorem holds_iff {key axes lo hi n} {w : Layer} : Range.Holds ⟨key, axes, lo, hi, n⟩ w ↔ Everywhere (axes.map (·.top + 1)) fun l => lo ≤ w key l ∧ w key l < hi + 1 := by
  simp only [Range.Holds, Everywhere, tops, List.forall₂_map_right_iff, Nat.lt_succ_iff, Int.lt_add_one_iff]
theorem ev_nil {P : List ℕ → Prop} : Everywhere [] P ↔ P [] := by simp [Everywhere]
theorem ev_cons {n s} {P : List ℕ → Prop} : Everywhere (n :: s) P ↔ ∀ x < n, Everywhere s fun l => P (x :: l) :=
  ⟨fun h _ a _ b => h _ (.cons a b), fun h l k => by obtain _ | ⟨a, b⟩ := k; exact h _ a _ b⟩
variable [Z : Shape]
theorem keeps {vs : List Var} {v : Var} (h : ∀ u ∈ vs, u.name ≠ v.name) (e : Env) (x) : vs.map (update e v x) = vs.map e := List.map_congr_left fun u m => update_other (h u m)
def innerG (G : List (List ℤ)) (w : List ℕ → ℤ) (u v : List ℕ) : ℤ := ∑ a ∈ range G.length, ∑ c ∈ range (Z.c + 1), gauged G (fun k => w (u ++ k)) a c * gauged G (fun k => w (v ++ k)) a c
theorem finest_eq : innerOver .finest (Z.c + 1) = innerG gaugeFinest := rfl
theorem fine_eq : innerOver .fine (Z.c + 1) = innerG gaugeFine := rfl
theorem inner_nonneg (G w u) : 0 ≤ innerG G w u u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
/-- The stored line l is γ times the gauged one. -/
def Gauged (U : World) (i : ℕ) (key : String) (G : List (List ℤ)) (γ : ℤ) (l : List ℕ) : Prop :=
  ∀ a < G.length, ∀ c ≤ Z.c, U ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = γ * gauged G (fun k => U.weights i key (l ++ k)) a c
def stored (i : ℕ) (key : String) (n : ℕ) (lines : List Var) : Ex := held i (key ++ "/ints_gauge") (each (lines ++ [gaugeAxis n, Sized.channel]))
def Apart (vs : List Var) : Prop := ∀ u ∈ vs, u.name ≠ 34 ∧ u.name ≠ 6
theorem val_gram {key G γ us vs} (n : 0 < G.length) (hu : Apart us) (hv : Apart vs) (a : Gauged U i key G γ (us.map e)) (b : Gauged U i key G γ (vs.map e)) :
    ((stored i key G.length us * stored i key G.length vs).sums [gaugeAxis G.length, Sized.channel]).val U e = γ ^ 2 * innerG G (U.weights i key) (us.map e) (vs.map e) := by
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, gaugeAxis_top, Nat.sub_add_cancel n, Sized.channel_top, innerG, mul_sum]
  refine sum_congr rfl fun x m => sum_congr rfl fun c m' => ?_
  have k {vs} (h : Apart vs) (a : Gauged U i key G γ (vs.map e)) : (stored i key G.length vs).val U (update (update e (gaugeAxis G.length) x) Sized.channel c) = γ * gauged G (fun k => U.weights i key (vs.map e ++ k)) x c := by
    rw [← a x (mem_range.1 m) c (Nat.le_of_lt_succ (mem_range.1 m')), stored, val_held, vals_each, List.map_append, keeps fun u m => (h u m).2, keeps fun u m => (h u m).1]; simp
  rw [Ex.val_mul, k hu a, k hv b]; ring
def gaugeRule (i : ℕ) (g : Ex) (G : List (List ℤ)) (lines : List Var) (key : String) : Ex := (capped i g "" G lines key).zero.headD 0
def capRoom (i : ℕ) (cap : String) (G : List (List ℤ)) (lines : List Var) (key : String) : Room :=
  ⟨key ++ "/limbs0", lines, 7, wordOf i cap - (stored i key G.length lines * stored i key G.length lines).sums [gaugeAxis G.length, Sized.channel]⟩
theorem gauge_exact {g G lines key} (hW : Based D U) (hG : G = gaugeFinest ∨ G = gaugeFine) (ap : Apart lines) (h : ∀ e, Ok e → prime ∣ (gaugeRule i g G lines key).val U e) (he : Ok e)
    (fg : g.free ⊆ lines) (γ : g.val U e = 0 ∨ g.val U e = 1) {f : Var} (hf : G.length = f.top + 1) (r : Range.Holds ⟨key, lines ++ [f, Sized.channel], -128, 127, 0⟩ (U.weights i)) :
    Gauged U i key G (g.val U e) (lines.map e) := fun a ha c hc => by
  have z := h _ ((he.update (v := gaugeAxis G.length) (i := a) (by simp; omega)).update (v := Sized.channel) hc)
  have k : lines.map (update (update e (gaugeAxis G.length) a) Sized.channel c) = lines.map e := by rw [keeps fun u m => (ap u m).2, keeps fun u m => (ap u m).1]
  have kg : g.val U (update (update e (gaugeAxis G.length) a) Sized.channel c) = g.val U e := g.val_free fun v m => List.map_inj_left.1 k v (fg m)
  have ka : update (update e (gaugeAxis G.length) a) Sized.channel c (gaugeAxis G.length) = a := by simp
  values [gaugeRule, capped, List.headD_cons, k, kg, ka, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, ha, if_true] at z
  refine eq_of_small z (hW.small ..) ?_
  have b (j) (m : j < G.length) := r (lines.map e ++ [j, c]) (by rw [tops, List.map_append]; exact List.rel_append (Ok.tops he lines) (.cons (by omega) (.cons hc .nil)))
  dsimp only at b
  rcases γ with γ | γ <;> rw [γ]; · simp
  rw [one_mul, abs_le]; clear z h r k kg ka
  rcases hG with rfl | rfl
  · have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide); have ha : a < 3 := ha
    interval_cases a <;> simp [gauged, gaugeFinest, sum_range_succ] <;> omega
  · have b0 := b 0 (by decide); have b1 := b 1 (by decide); have ha : a < 2 := ha
    interval_cases a <;> simp [gauged, gaugeFine, sum_range_succ] <;> omega
theorem cap_to {cap G lines key γ} (n : 0 < G.length) (ap : Apart lines) (g : Gauged U i key G γ (lines.map e)) (r : 0 ≤ word (U.weights i) cap ∧ word (U.weights i) cap < 2 ^ 44)
    (h : γ = 0 ∨ γ = 1 ∧ innerG G (U.weights i key) (lines.map e) (lines.map e) ≤ word (U.weights i) cap) : FitAt U e (capRoom i cap G lines key) := by
  have := inner_nonneg G (U.weights i key) (lines.map e)
  simp only [FitAt, capRoom, Ex.val_sub, val_wordOf, val_gram n ap ap g g]
  rcases h with rfl | ⟨rfl, h⟩ <;> constructor <;> linarith [r.1, r.2]
def rootOf (U : World) (i : ℕ) (key : String) (head : List ℕ) (x y : ℕ × ℕ) : ℤ := ∑ j ∈ range 6, 128 ^ j * U ⟨.cell, i, key ++ "/root"⟩ (j :: (head ++ [x.1, x.2, y.1, y.2])) - 2 ^ 40
end Allow.WideShared
