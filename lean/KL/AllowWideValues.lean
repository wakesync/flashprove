-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideValues.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowWideShared
import KL.AllowWideSkeleton
import KL.AllowWideNorms
/-! The values of the wide family's rules, as the plain condition's inequalities (KL/CondWide). -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Allow.WideEq
open KL KL.Spec KL.Ints KL.Broad Finset Function Allow.WideRooms
open KL.Nemotron (each vals_each update_other)
open Llama (pA cA member position)
open Sized (channel dense group told capped model)
open KL.Wide (yA partner apart keysApart)
open Conditions (Everywhere HasBits Unsigned IsSingle innerOver productBound HasRadius ActivationFits SmallCoefficients NormTakes)
open Allow.WideShared (FitAt single_word told_iff holds_iff ev_nil ev_cons innerG Gauged)
attribute [local instance] Llama.Dial.plain
variable [Reach] [Menu.Depth] {U : World} {i : ℕ} {e : Env}
theorem val_model (key) : (model key).val U e = U.weights 0 ("model/" ++ key) [0] := rfl
theorem val_lit (key) : (switch i key).val U e = U.weights i ("mask/wide/" ++ key) [0] := rfl
macro "wv" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| values [atMost, Broad.single, wordAt, onGroup, val_model, val_lit, Ex.val_sum, Ex.sums_cons, Ex.sums_nil, sub_nonneg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, String.reduceAppend,
    update_other, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceAdd, hA_name, hA_top, Wide.yA_name, Wide.yA_top, Wide.partner_name, Wide.partner_top, Llama.pA_name, Llama.pA_top, Llama.cA_name, Llama.cA_top, Llama.member_name, Llama.member_top,
    Sized.channel_name, Sized.channel_top, Sized.dense_name, Sized.dense_top, Sized.group_name, Sized.group_top, expert_name, expert_top, angles_name, angles_top, rank_name, Broad.rank_top, other_name, other_top, sum_const, card_range, nsmul_eq_mul, $l,*] $[$loc]?)
macro "alike" : tactic => `(tactic| ((repeat' with_reducible apply and_congr) <;> first | (with_reducible rfl) | (constructor <;> intro h <;> linarith only [h]) | skip))
def At (U : World) (e : Env) (qs : List Room) : Prop := ∀ q ∈ qs, 0 ≤ q.a.val U e
def Singles (w : Layer) (i : ℕ) : Prop := ∀ q ∈ Broad.singles i, IsSingle w q.1 q.2
scoped macro "wordsOf" S:term "as" wd:ident : tactic => `(tactic| (have $wd q m := single_word ($S q m); simp only [Broad.singles, Nat.add_one_ne_zero, if_false, if_true, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, String.reduceAppend] at $wd:ident))
variable [Z : Shape]
abbrev view (T : Tensors) (i : ℕ) : Conditions.Wide.Layer :=
  ⟨T i, fun k => T i ("mask/wide/" ++ k) [0], Z.c + 1, Z.p + 1, Z.e + 1, Z.r + 1, range (Z.n + 1), T 0 "model/wide" [0], T 0 "model/half_root" [0], fun a => T 0 "words/roots" [a], Reach.long⟩
open Conditions.Wide.Layer (number words)
section
variable (L : Conditions.Wide.Layer)
def Coord (name : String) (h y : ℕ) (x : ℕ × ℕ) : Prop := let own s := L.words (name ++ s); let u := [h, y, x.1, x.2]; let s := L.words name [h, y, x.2]; let T := L.number (name ++ "_target")
  own "_least" u ^ 2 ≤ 2 ^ 16 * own "_together" [h, y, h, y] * own "_weights" u ∧ 1449 * s * own "_most" [h, y] * L.number "root" ≤ 32637 * 2 ^ 41 ∧
  if own "_squared" [h, y] = 1 then L.switch name = 1 ∧ 256 * T ≤ own "_most" [h, y] * own "_least" u ∧ s * T ≤ own "_reach" [h, y] * own "_least" u
  else s ≠ 0 → L.number (name ++ "_factor") ≤ 256 ∧ 256 * L.number "head_sum" ≤ own "_most" [h, y]
def Long (name : String) (h y : ℕ) : Prop := L.words (name ++ "_reach") [h, y] * L.number "root" < 2 ^ 23 * (L.words (name ++ "_length") [h, y] - 10)
noncomputable def matrix (name : String) (h y : ℕ) (f : List ℕ → ℤ) (x z : ℕ × ℕ) : ℤ := (1 - L.words (name ++ "_squared") [h, y]) * L.words name [h, y, x.2] * L.words name [h, y, z.2] *
  (L.number "often" * innerOver .finest L.n (L.w name) [h, y, x.1, x.2] [h, y, z.1, z.2] + f [h, y, x.1, x.2] * f [h, y, z.1, z.2])
def firstOf (name : String) : List ℕ → ℤ := if name = "k" then L.w "first_k" else 0
theorem headFits_iff (name h y f) : L.HeadFits name h y f ↔ (∀ x ∈ range 2 ×ˢ range 64, Coord L name h y x) ∧ HasRadius (matrix L name h y f) (L.words (name ++ "_reach") [h, y]) ∧ Long L name h y := Iff.rfl
end
theorem head_arith {b m x M l r T F σ : ℤ} (hb : 0 ≤ b ∧ b ≤ 1) (hm : m = 0 ∨ m = 1) (hx : 0 ≤ x) (hM : 0 ≤ M) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (b ≤ m ∧ (1 - b) * x * F ≤ x * 256 ∧ (1 - b) * x * σ * 256 ≤ x * M ∧ b * T * 256 ≤ M * l ∧ b * x * T ≤ r * l) ↔ if b = 1 then m = 1 ∧ 256 * T ≤ M * l ∧ x * T ≤ r * l else ¬x = 0 → F ≤ 256 ∧ 256 * σ ≤ M := by
  have := mul_nonneg hx hM; have := mul_nonneg hM hl; have := mul_nonneg hr hl
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · rw [if_neg (by decide)]
    refine ⟨fun h n => have : 0 < x := by omega
      ⟨by nlinarith [h.2.1], by nlinarith [h.2.2.1]⟩, fun h => ?_⟩
    by_cases n : x = 0
    · subst n; exact ⟨by omega, by simp, by simp, by linarith, by linarith⟩
    · have := h n; exact ⟨by omega, by nlinarith [this.1], by nlinarith [this.2], by linarith, by linarith⟩
  · rw [if_pos rfl]; exact ⟨fun h => ⟨by omega, by linarith [h.2.2.2.1], by linarith [h.2.2.2.2]⟩, fun h => ⟨by omega, by linarith, by linarith, by linarith [h.2.1], by linarith [h.2.2]⟩⟩
def miscRooms (i : ℕ) : List Room := (bounds (i + 1)).take 18
def floorRooms (i : ℕ) : List Room := Sized.floors i "words/o" Broad.H (power 0)
def numberRooms (i : ℕ) : List Room := normedKinds.map fun k => atMost (k ++ "/number") [] (Broad.single i ("plain_" ++ k)) (Broad.single i (k ++ "_factor")) 20
def innerRooms (i : ℕ) : List Room := let eps := Broad.single i "inner_eps"; let l := Broad.single i "middle"
  [atMost "inner/least" [] (.num (15360 ^ 2)) eps 93, atMost "inner/longest" [] (l * l + eps + 1) (.num ((2 ^ 53 - 1) ^ 2)) 106]
def outerRooms (i : ℕ) (c : ℤ) (b : ℕ) (l : Ex) : List Room := let eps := Broad.single i "outer_eps"; let L := Broad.single i "longest"
  [atMost "outer/least" [] (.num (c ^ 2)) eps 93, atMost "outer/root" [] L (.num (2 ^ b - 1)) b, atMost "outer/spill" [] (Broad.single i "gain" * L + 1) (.num ((2 ^ 50 - 1) * 2 ^ 32)) 82, atMost "outer/longest" [] (l * l + eps + 1) (L * L) (2 * b)]
def ownPeaks (i : ℕ) := peaks i "" dense (onGroup i "" dense "peaks") (Broad.single i "h_length")
def routedPeaks (i : ℕ) := peaks i "routed_" group (onGroup i "routed_" group "loudness" * onGroup i "routed_" group "peaks") (Broad.single i "loudest")
omit Z in
theorem outerRooms_of {N : Norm} {t c : ℤ} {b l} (n : N.name = "outer") (a : N.target = t) (m : N.m = 40) (r : N.root = b) (s : N.spill = 50) (q : t / 2 ^ 40 = c) : N.rooms i l = outerRooms i c b l := by
  cases N; cases n; cases a; cases m; cases r; cases s; cases q; computes
omit Z in
theorem innerRooms_of {N : Norm} {t : ℤ} (n : N.name = "inner") (a : N.target = t) (m : N.m = 40) (r : N.root = 53) (q : t / 2 ^ 40 = 15360) : N.rooms i (Broad.single i "middle") = innerRooms i := by
  unfold innerRooms; rw [← q]; cases N; cases n; cases a; cases m; cases r; computes
theorem bounds_eq (a : Z.aim = .whole) : bounds (i + 1) = miscRooms i ++ floorRooms (i + 1) ++ numberRooms (i + 1) ++ ["q", "k"].flatMap (headRooms (i + 1)) ++ innerRooms (i + 1) ++ outerRooms (i + 1) 55296 55 (Broad.single (i + 1) "end") ++ ownPeaks (i + 1) := by
  rw [← innerRooms_of (N := Broad.inner) (t := 16888498602639360) rfl (by rw [Allow.ClassEq.Wide.inner_is a]; rfl) rfl rfl (by norm_num), ← outerRooms_of (N := Broad.outer (i + 1)) (t := 60798594969501696) (c := 55296) (b := 55) rfl (by rw [Allow.ClassEq.Wide.outer_is a]; rfl) rfl rfl rfl (by norm_num)]; kinds
theorem start_eq (a : Z.aim = .whole) : bounds 0 = (bounds 0).take 2 ++ outerRooms 0 1 40 (.num (2 ^ 22 + 32896) * model "wide") := by
  rw [← outerRooms_of (N := Broad.outer 0) (t := 1855425871872) (c := 1) (b := 40) rfl (by rw [Allow.ClassEq.Wide.outer_is a]; rfl) rfl rfl rfl (by norm_num), show (2 ^ 22 + 32896 : ℤ) = Menu.most by norm_num [Menu.most]]; computes
theorem share_eq : shareRooms i = (shareRooms i).take 12 ++ routedPeaks i := by computes
theorem outer_at (S : Singles (U.weights i) i) {c b l} : At U e (outerRooms i c b l) ↔ NormTakes (U.weights i) c b 50 (l.val U e) := by
  have wd q m := single_word (S q (List.mem_append_left _ m))
  simp only [List.forall_mem_cons, String.reduceAppend] at wd
  unfold At NormTakes; wv [outerRooms, wd]
  exact ⟨fun h => ⟨h.1, by linarith only [h.2.2.2], by linarith only [h.2.1], by linarith only [h.2.2.1]⟩, fun h => ⟨h.1, by linarith only [h.2.2.1], by linarith only [h.2.2.2], by linarith only [h.2.1]⟩⟩
theorem start_at (S : Singles (U.weights 0) 0) : At U e ((bounds 0).take 2) ↔ let L := view U.weights 0; let l := [e position, e angles, e yA, e cA]
    L.number "outer_floor" ≤ L.number "longest" ∧ L.words "cos" l ^ 2 + L.words "sin" l ^ 2 ≤ L.turn (e angles) ^ 2 := by
  wordsOf S as wd
  unfold At; wv [Broad.bounds, if_true, List.take_succ_cons, List.take_zero, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words]; alike
variable (S : Singles (U.weights (i + 1)) (i + 1))
include S
theorem head_at (z : Z.ok) (he : Ok e) (R : ∀ r ∈ ranges (i + 1), r.Holds (U.weights (i + 1))) {k} (m : k ∈ ["q", "k"]) (lit : (view U.weights (i + 1)).switch k = 0 ∨ (view U.weights (i + 1)).switch k = 1) :
    At U e (headRooms (i + 1) k) ↔ Coord (view U.weights (i + 1)) k (e hA) (e yA) (e pA, e cA) ∧ Long (view U.weights (i + 1)) k (e hA) (e yA) := by
  wordsOf S as wd
  have r x y := R x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, m, y⟩)))) _ (Ok.tops he _)
  unfold At Coord Long
  simp only [headRooms, List.forall_mem_cons, atMost, Ex.val_sub, Ex.val_mul, val_same z he, one_mul]
  rcases List.mem_pair.1 m with rfl | rfl <;> wv [wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, Broad.words] at r lit ⊢ <;>
    obtain ⟨r1, -, -, r4, r5, r6, r7, -⟩ := r <;> rw [← head_arith r5 lit r1.1 r6.1 r4.1 r7.1] <;>
    exact ⟨fun ⟨a, b, c, d, f, g, h, j⟩ => ⟨⟨by linarith only [b], by linarith only [h], a, c, d, f, g⟩, by linarith only [j]⟩, fun ⟨⟨b, h, a, c, d, f, g⟩, j⟩ => ⟨a, by linarith only [b], c, d, f, g, by linarith only [h], by linarith only [j]⟩⟩
theorem misc_at (a : Z.aim = .whole) : At U e (miscRooms i) ↔ let L := view U.weights (i + 1); let N := L.number; let s := (L.h + 13826) ^ 2 + 9770 * L.n; let α := N "heads_root" * N "peak"
    N "outer_floor" ≤ N "longest" ∧ N "cap" * s ≤ (1024 * productBound) ^ 2 ∧ s + 2 ^ 23 ≤ 2 ^ 20 * N "often" ∧ N "cap" * (s + 2 ^ 23) ≤ 2 ^ 20 * N "head_sum" ^ 2 ∧
    N "inner_cap" * ((L.h + 15362) ^ 2 + 225 * L.n + 2 ^ 23) ≤ (1024 * productBound) ^ 2 ∧ ∑ a ∈ range 2, L.words "pick" [a] * L.turn a + N "still" ≤ N "root" ∧ L.words "far" [e (apart Reach.spans), e keysApart] ≤ N "far_most" ∧
    ∑ z ∈ range 2, L.words "join" [e hA, e yA, z] * (L.words "q_length" [e hA, z] * L.words "k_length" [e hA, z]) + N "far_most" ≤ 2 ^ 34 - 256 ∧ L.words "o" [e hA, e yA] + 4236247040 * 2 ^ Conditions.extraBits L.long < 2 ^ (26 + Conditions.extraBits L.long) * N "peak" ∧ N "peak" < 2 ^ 15 ∧
    256 * L.pairs ≤ N "heads_root" ^ 2 ∧ 128 * L.own.card ≤ N "dense_root" ^ 2 ∧ 2 ^ 24 * (221184 + L.ω) + L.ω * N "o_factor" * N "o_line" * α ≤ N "middle" ∧
    N "keep" * N "middle" + L.ω * (L.switch "o" * N "aside" * N "second_o_line" * α + N "down_factor" * N "down_line" * N "h_length" + L.switch "experts" * N "routed_down_line" * (∑ r ∈ range 8, L.words "largest" [r]) * N "loudest") ≤ N "end" ∧
    N "middle" ≤ 140185576636287 ∧ N "end" ≤ 35887507618889599 ∧ 2 ^ 22 ≤ N "head_sum" ∧ N "head_sum" ≤ 8257120 := by
  wordsOf S as wd
  unfold At; wv [miscRooms, Broad.bounds, a, Aim.far, Aim.near, Nat.add_one_ne_zero, if_false, List.take_succ_cons, List.take_zero, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, productBound, Allow.ClassKind.extra_eq, Ints.slack]; alike
omit S in
theorem floor_at : At U e (floorRooms (i + 1)) ↔ let L := view U.weights (i + 1); L.long → 18 * 8192 * KL.Ints.power 0 ≤ L.words "o" [e hA, e yA] := by
  unfold At floorRooms Sized.floors
  generalize power 0 = x
  split <;> rename_i c <;> wv [c, Conditions.Wide.Layer.words, Bool.false_eq_true, true_imp_iff, and_true]
theorem number_at : At U e (numberRooms (i + 1)) ↔ let N := (view U.weights (i + 1)).number; ∀ k ∈ normedKinds, N ("plain_" ++ k) ≤ N (k ++ "_factor") := by
  wordsOf S as wd
  unfold At; wv [numberRooms, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words]
theorem inner_at : At U e (innerRooms (i + 1)) ↔ let N := (view U.weights (i + 1)).number; 15360 ^ 2 ≤ N "inner_eps" ∧ N "middle" ^ 2 + N "inner_eps" < (2 ^ 53 - 1) ^ 2 := by
  wordsOf S as wd
  unfold At; wv [innerRooms, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words]; alike
theorem share_at (aim : Z.aim = .whole) : At U e ((shareRooms (i + 1)).take 12) ↔ let L := view U.weights (i + 1); let N := L.number; let a k r := L.words "rule" [k, r]; let μ r (σ π : ℤ) := a 0 r + a 1 r * σ + a 2 r * π; let r := e rank
    let C σ π := 2 ^ 32 * μ r σ π ≤ L.words "largest" [r] * (a 3 r + (a 4 r + if r < 2 then a 6 r else 0) * π + a 5 r * μ r σ π)
    L.words "bias" [e expert] ≤ 2 ^ 42 ∧ N "lift" ≤ 2 ^ 41 ∧ 2048 * N "by_sigmoid" + L.words "bonus" [e expert] ≤ 16382 ∧ μ r (2 ^ 11) (2 ^ 23) < 2 ^ 24 ∧
    a 3 r + 2 ^ 23 * (L.experts * a 4 r + 8 * a 6 r) + a 5 r * ∑ s ∈ range 8, μ s (2 ^ 11) (2 ^ 23) < 2 ^ 56 ∧ 1 ≤ a 3 r + a 4 r + a 5 r * μ 0 0 (N "flat") ∧
    C 0 0 ∧ C 0 (2 ^ 23) ∧ C (2 ^ 11) 0 ∧ C (2 ^ 11) (2 ^ 23) ∧ (245760 + 2 * L.ω) * L.ω * 32768 ≤ 2 ^ 40 - 256 ∧ (8 : ℤ) ≤ L.experts := by
  wordsOf S as wd
  have two (x : ℤ) : x * ((if e rank = 0 then 1 else 0) + if e rank = 1 then 1 else 0) = if e rank < 2 then x else 0 := by split_ifs <;> omega
  unfold At; wv [shareRooms, aim, Aim.near, corner, Broad.marked, rowOf, two, Int.reducePow, List.take_succ_cons, List.take_zero, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words]; alike
theorem norm_at {k} (m : k ∈ normedKinds) : At U e (normRooms (i + 1) k) ↔ let L := view U.weights (i + 1); let N := L.number
    N (k ++ "_root") ^ 2 ≤ N (k ++ "_eps") ∧ N (k ++ "_target") < (N (k ++ "_factor") + 1) * (N (k ++ "_root") + 1) ∧
    (k = "o" → N "second_o_line" * (N "heads_root" * N "peak") ≤ 547599908735 ∧ (L.ω * N "second_o_line" * (N "heads_root" * N "peak")) ^ 2 + N "o_eps" < 2 ^ 102) ∧
    (k = "down" → 128 * N "dense_root" * N "h_length" ≤ 140185576636287 ∧ (128 * L.ω * N "dense_root" * N "h_length") ^ 2 + N "down_eps" < 2 ^ 102) := by
  wordsOf S as wd
  unfold At; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> wv [normRooms, String.reduceEq, if_true, if_false, true_imp_iff, true_and, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words] <;> alike
theorem lines_at : let L := view U.weights (i + 1); let N := L.number; let c := e channel
    let line name := ∑ h ∈ range L.pairs, ∑ y ∈ range 2, ∑ p ∈ range 2, ∑ k ∈ range 64, L.w name [c, h, y, p, k] ^ 2 ≤ N (name ++ "_line") ^ 2
    (At U e ((blockRooms (i + 1)).take 2) ↔ line "o" ∧ ∑ g ∈ L.own, ∑ j ∈ range 128, (L.w "down" [c, g, j] * L.words "loudness" [g]) ^ 2 ≤ N "down_line" ^ 2) ∧ (At U e [secondLine (i + 1)] ↔ line "second_o") ∧
    (At U e [routedLine (i + 1)] ↔ ∑ g ∈ range L.groups, ∑ j ∈ range 128, L.w "routed_down" [e expert, c, g, j] ^ 2 ≤ N "routed_down_line" ^ 2) := by
  wordsOf S as wd
  unfold At; wv [blockRooms, secondLine, routedLine, lineRoom, List.take_succ_cons, List.take_zero, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, sq, iff_self, and_self]
theorem peaks_at : let L := view U.weights (i + 1)
    (At U e (ownPeaks (i + 1)) ↔ At U e (Sized.siluRoom (i + 1) "" dense :: Sized.halfRooms (i + 1) "" dense) ∧ L.words "curve" [e dense] * productBound < 2 ^ 22 * L.words "peaks" [e dense] ∧ 128 * ∑ g ∈ L.own, L.words "peaks" [g] ^ 2 ≤ L.number "h_length" ^ 2) ∧
    (At U e (routedPeaks (i + 1)) ↔ At U e (Sized.siluRoom (i + 1) "routed_" group :: Sized.halfRooms (i + 1) "routed_" group) ∧ L.words "routed_curve" [e group] * productBound < 2 ^ 22 * L.words "routed_peaks" [e group] ∧
      128 * ∑ g ∈ range L.groups, (L.words "routed_loudness" [g] * L.words "routed_peaks" [g]) ^ 2 ≤ L.number "loudest" ^ 2) := by
  wordsOf S as wd
  constructor <;> refine List.forall_mem_append.trans (and_congr Iff.rfl ?_) <;> wv [wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, sq, productBound] <;> alike
theorem zeros_at : let L := view U.weights (i + 1); ((blockZeros (i + 1)).headD 0).val U e = ∑ a ∈ range 2, L.words "pick" [a] + L.number "still" - 1 ∧
    ((flatZeros (i + 1)).headD 0).val U e = L.number "flat" * (L.number "by_sigmoid" + ∑ x ∈ range L.experts, L.words "bonus" [x]) := by
  wordsOf S as wd
  wv [blockZeros, flatZeros, List.headD_cons, wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, and_self]
abbrev headOf (i : ℕ) (k : String) : Heads := ⟨k, Broad.H, pA, cA, channel, k = "k", 1, 1 - wordAt i (k ++ "_squared") Broad.H⟩
theorem val_rest {k} (m : k ∈ ["q", "k"]) (hW : Based boundData U) (he : Ok e) (g : ∀ p < 2, ∀ c < 64, Gauged U (i + 1) k gaugeFinest 1 [e hA, e yA, p, c]) :
    (Broad.rest (i + 1) (headOf (i + 1) k)).val U e = let L := view U.weights (i + 1); let x := (e pA, e cA); let y := (e pB, e cB); let r := L.words (k ++ "_reach") [e hA, e yA]
      (if x = y then r ^ 2 - 2048 * r else 0) - matrix L k (e hA) (e yA) (firstOf L k) x y -
        ∑ z ∈ range 2 ×ˢ range 64, Allow.WideShared.rootOf U (i + 1) k [e hA, e yA] x z * Allow.WideShared.rootOf U (i + 1) k [e hA, e yA] y z := by
  wordsOf S as wd
  have gram := Allow.WideShared.val_gram (U := U) (i := i + 1) (e := e) (key := k) (G := gaugeFinest) (γ := 1) (us := [hA, yA, pA, cA]) (vs := [hA, yA, pB, cB]) (by decide) (by simp [Allow.WideShared.Apart]) (by simp [Allow.WideShared.Apart])
    (g _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA))) (g _ (Nat.lt_succ_of_le (he pB)) _ (Nat.lt_succ_of_le (he cB)))
  simp only [Allow.WideShared.stored, List.cons_append, List.nil_append, show gaugeFinest.length = 3 from rfl, List.map_cons, List.map_nil] at gram
  have eye := hW.datum (key := "head/eye") (vs := [pA, cA, pB, cB]) he (.tail _ (.head _))
  have roots : (((headOf (i + 1) k).root (i + 1) pA cA pI cI * (headOf (i + 1) k).root (i + 1) pB cB pI cI).sums [pI, cI]).val U e =
      ∑ z ∈ range 2 ×ˢ range 64, Allow.WideShared.rootOf U (i + 1) k [e hA, e yA] (e pA, e cA) z * Allow.WideShared.rootOf U (i + 1) k [e hA, e yA] (e pB, e cB) z := by
    simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    values [Heads.root, Allow.WideShared.rootOf]; simp
  simp only [Broad.rest, Heads.rest, Heads.reach, List.cons_append, List.nil_append, Ex.val_sub, Ex.val_add, Ex.val_mul, gram, eye, roots, matrix, firstOf, Allow.WideShared.finest_eq]
  clear gram roots eye
  rcases List.mem_pair.1 m with rfl | rfl <;> wv [wd, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words] <;> simp <;> split_ifs <;> ring
end Allow.WideEq
