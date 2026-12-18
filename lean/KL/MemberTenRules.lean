-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberTenRules.lean: the range rules under keygen are the format's conditions, matrix by matrix. -/
import KL.MemberTenText
import KL.AllowIntegerFormat
namespace KL.Eval.Int
open Finset Conditions
open Ten (Dims)
open Ten.Allowed (ev_cons ev_nil)
/-- Rows are numbered through the lines. -/
def Spans (lines : List ℕ) (rows : ℕ) (at' : ℕ → List ℕ) : Prop := ∀ P, Everywhere lines P ↔ ∀ r < rows, P (at' r)
theorem pairs {A B} {P : ℕ → ℕ → Prop} : (∀ a < A, ∀ b < B, P a b) ↔ ∀ n < A * B, P (n / B) (n % B) :=
  ⟨fun h n m => h _ (Nat.div_lt_of_lt_mul (mul_comm A B ▸ m)) _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; cases m))), fun h a p b q => by
    have := h (B * a + b) (by nlinarith); rwa [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt q, Nat.mod_eq_of_lt q] at this⟩
def neuronAt (n : ℕ) : List ℕ := [n / 128, n % 128]
def keyAt (n : ℕ) : List ℕ := [n / 128, n % 128 / 64, n % 64]
def queryAt (K n : ℕ) : List ℕ := [n / 128 / K, n / 128 % K, n % 128 / 64, n % 64]
theorem halves {P : ℕ → ℕ → Prop} : (∀ p < 2, ∀ c < 64, P p c) ↔ ∀ e < 128, P (e / 64) (e % 64) := pairs
theorem spans_neurons (G) : Spans [G, 128] (128 * G) neuronAt := fun P => by simp only [ev_cons, ev_nil, pairs, neuronAt, mul_comm]
theorem spans_keys (K) : Spans [K, 2, 64] (128 * K) keyAt := fun P => by
  simp only [ev_cons, ev_nil, keyAt]; rw [forall₂_congr fun _ _ => halves, pairs, mul_comm]; simp only [show ∀ n, n % 128 % 64 = n % 64 by omega]
theorem spans_queries (Q K) : Spans [Q, K, 2, 64] (128 * (Q * K)) (queryAt K) := fun P => by
  have := spans_keys (Q * K) fun l => P (l.headD 0 / K :: l.headD 0 % K :: l.tail)
  simp only [ev_cons, ev_nil] at this ⊢; rw [pairs]; exact this
theorem ev_append {a b P} : Everywhere (a ++ b) P ↔ Everywhere a fun l => Everywhere b fun k => P (l ++ k) :=
  ⟨fun h _ p _ q => h _ (List.rel_append p q), fun h l m => List.take_append_drop a.length l ▸ h _ (List.forall₂_take_append _ _ _ m) _ (List.forall₂_drop_append _ _ _ m)⟩
section
variable [Dims] {K : ByteCode} {w : List ℕ → ℤ} {u v : ℕ → ℤ} {l k lines : List ℕ} {rows : ℕ} {at' : ℕ → List ℕ} {M : Mat ℤ}
theorem ByteCode.same (K : ByteCode) : K.places Dims.width = K.coding.columns ∧ K.gauge = gaugeOf K.coding ∧ (gaugeOf K.coding).1.length = K.outputs := by
  cases K <;> exact ⟨by simp [places, tables, coding, Ten.Coding.columns], rfl, rfl⟩
/-- The line on bytes lies under the index l. -/
def Line (K : ByteCode) (u : ℕ → ℤ) (w : List ℕ → ℤ) (l : List ℕ) : Prop := Upto (K.span Dims.width) u fun n => w (l ++ [n / K.places Dims.width, n % K.places Dims.width])
theorem Line.at (h : Line K u w l) : ∀ j < K.outputs, ∀ c < K.places Dims.width, u (K.places Dims.width * j + c) = w (l ++ [j, c]) := pairs.2 fun n m => by rw [Nat.div_add_mod]; exact h n m
theorem Line.applied (h : Line K u w l) (row) {c} (m : c ∈ range (K.places Dims.width)) : K.applied Dims.width row u c = ∑ j ∈ range K.outputs, row.getD j 0 * w (l ++ [j, c]) :=
  sum_congr rfl fun j n => by rw [h.at j (mem_range.1 n) c (mem_range.1 m)]
theorem Line.inner (h : Line K u w l) (g : Line K v w k) : K.inner Dims.width u v = codedInner K.coding w l k := by
  simp only [codedInner, innerOver, ByteCode.inner, ← K.same.1, K.same.2]; exact sum_congr rfl fun a _ => sum_congr rfl fun c m => by rw [h.applied _ m, g.applied _ m]
theorem Line.straight (h : Line K u w l) (τ) : K.Straight Dims.width τ u ↔ IsStraight K.coding τ fun j c => w (l ++ [j, c]) := by
  simp only [ByteCode.Straight, IsStraight, ← K.same.1, fun row => sum_congr rfl fun c m => congrArg (· ^ 2) (h.applied row (c := c) m)]
  cases K <;> simp only [ByteCode.coding, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true] <;> rfl
theorem cap_eq (N : RMSNorm) (B f s) : CodedLinear.cap ⟨f, B, s⟩ N Dims.width = codedCap N.code.coding N.ten B := by
  simp only [CodedLinear.cap, codedCap, N.code.same, N.code.bits_eq, RMSNorm.ten, Dims.half, Nat.sub_zero, pow_add]
  rw [mul_comm (N.targetNorm : ℤ), Int.mul_ediv_mul_of_pos _ _ (by positivity)]; congr 3
theorem takes_iff {N : RMSNorm} {B τ} (s : Spans lines rows at') (h : ∀ r < rows, Line N.code (M r) w (at' r)) : CodedLinear.Takes ⟨.int 8, B, true⟩ N Dims.width τ rows M ↔ ShortCoded N.code.coding N.ten B τ lines w := by
  simp only [CodedLinear.Takes, ShortCoded, HasBits, ev_append, s _, ev_cons, ev_nil, cap_eq, ← N.code.same.1, N.code.same.2.2, true_imp_iff]
  exact and_congr (forall₂_congr fun r m => by rw [pairs]; exact forall₂_congr fun n z => by rw [h r m n z]; rfl) (forall₂_congr fun r m => by rw [(h r m).inner (h r m), (h r m).straight])
omit [Dims] in
theorem holds_iff {b D} (s : Spans lines rows at') (h : ∀ c < D, ∀ n < rows, M c n = w (c :: at' n)) : (Format.int b).Holds D rows M ↔ HasBits b (D :: lines) w := by
  simp only [HasBits, ev_cons, s _]; exact forall₂_congr fun c m => forall₂_congr fun n z => by rw [h c m n z]; rfl
omit [Dims] in
theorem flat_getD : ∀ {l : List (List ℤ)}, (∀ r ∈ l, r.length = 64) → ∀ h, ∀ c < 64, l.flatten.getD (64 * h + c) 0 = (l.getD h []).getD c 0
  | [], _, _, _, _ => by simp
  | r :: l, a, 0, c, m => by simp [List.getElem?_append_left (a r (.head _) ▸ m)]
  | r :: l, a, h + 1, c, m => by
    have := a r (.head _); rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), this, show 64 * (h + 1) + c - 64 = 64 * h + c by omega, flat_getD (fun x y => a x (.tail _ y)) h c m]; rfl
theorem bound_iff {B : SpectralBound} {n h shift μ} {scale : List (List ℤ)} {first : ℕ → ℤ} {f} (b : B = .none ∨ B = .given B.list ∧ B.list.length = n) (m : h < n) (a : ∀ r ∈ scale, r.length = 64)
    (z : ∀ e < 128, Line K (M (128 * h + e)) w [e / 64, e % 64] ∧ first (128 * h + e) = f [e / 64, e % 64]) :
    (B.Holds h fun x y => (scale.getD h []).getD (x % 64) 0 * (scale.getD h []).getD (y % 64) 0 * (μ * K.inner Dims.width (M (128 * h + x)) (M (128 * h + y)) + first (128 * h + x) * first (128 * h + y))) ↔
    WithinReach K.coding ⟨scale.flatten.toArray, shift, B.list.toArray⟩ μ h w f := by
  obtain rfl | ⟨e, len⟩ := b; · simp [SpectralBound.Holds, WithinReach, SpectralBound.list]
  generalize B.list = l at e len; subst e
  have two (g : ℕ → ℕ → ℤ) : ∑ p ∈ range 2, ∑ c ∈ range 64, g p c = ∑ e ∈ range 128, g (e / 64) (e % 64) := by
    rw [show 128 = 64 + 64 from rfl, sum_range_add, sum_range_succ, sum_range_one]; refine congrArg₂ _ ?_ ?_ <;> exact sum_congr rfl fun x m => have := mem_range.1 m; congrArg₂ g (by omega) (by omega)
  have get (l : List ℤ) (i) : l.toArray.getD i 0 = l.getD i 0 := by simp
  simp only [SpectralBound.Holds, WithinReach, SpectralBound.given.injEq, forall_eq', ev_cons, ev_nil, List.size_toArray, len, show n ≠ 0 by omega, ne_eq, not_false_eq_true, true_imp_iff, List.foldl_toArray', halves, two, get,
    List.getLastD_cons, List.getLastD_nil, fun x => flat_getD a h (x % 64) (Nat.mod_lt _ (by omega)), List.cons.injEq, and_true, show ∀ x y, x / 64 = y / 64 ∧ x % 64 = y % 64 ↔ x = y by omega]
  refine ⟨fun ⟨R, p⟩ => ⟨fun x y => R (64 * x.getD 0 0 + x.getD 1 0) (64 * y.getD 0 0 + y.getD 1 0), fun x c y d => ?_⟩, fun ⟨R, p⟩ => ⟨fun x y => R [x / 64, x % 64] [y / 64, y % 64], fun x c y d => ?_⟩⟩ <;>
    simpa only [(z x c).1.inner (z y d).1, (z x c).2, (z y d).2, List.getD_cons_zero, List.getD_cons_succ, Nat.div_add_mod] using p x c y d

/-! ## Blocks -/
/-- The tensors hold these weights. -/
structure Attention.Seats (A : Attention) (K : ByteCode) (W : AttentionWeights) (w : String → List ℕ → ℤ) : Prop where
  q : ∀ n < 128 * A.heads, Line K (W.q n) (w "q") (queryAt A.kvHeads n)
  k : ∀ n < 128 * A.kvHeads, Line K (W.k n) (w "k") (keyAt n)
  v : ∀ n < 128 * A.kvHeads, Line K (W.v n) (w "v") (keyAt n)
  out : ∀ c < Dims.width, ∀ n < 128 * A.heads, W.out c n = w "o" (c :: queryAt A.kvHeads n)
  first : ∀ n < 128 * A.kvHeads, W.firstK n = w "first_k" (keyAt n) ∧ W.firstV n = w "first_v" (keyAt n)
structure MLP.Seats (M : MLP) (K : ByteCode) (W : MLPWeights) (gate up down : List ℕ → ℤ) : Prop where
  gate : ∀ n < M.hidden, Line K (W.gate n) gate (neuronAt n)
  up : ∀ n < M.hidden, Line K (W.up n) up (neuronAt n)
  down : ∀ c < Dims.width, ∀ n < M.hidden, W.down c n = down (c :: neuronAt n)
theorem Line.both (h : Line K u w l) (g : Line K v w l) : Upto (K.span Dims.width) u v := fun n m => (h n m).trans (g n m).symm
theorem Attention.Seats.agree {A : Attention} {W V w} (h : A.Seats K W w) (g : A.Seats K V w) : A.Agree Dims.width K W V := ⟨fun n m => (h.q n m).both (g.q n m), fun n m => (h.k n m).both (g.k n m), fun n m => (h.v n m).both (g.v n m),
  fun c a n m => (h.out c a n m).trans (g.out c a n m).symm, fun n m => (h.first n m).1.trans (g.first n m).1.symm, fun n m => (h.first n m).2.trans (g.first n m).2.symm⟩
theorem MLP.Seats.agree {M : MLP} {W V a b c} (h : M.Seats K W a b c) (g : M.Seats K V a b c) : M.Agree Dims.width K W V :=
  ⟨fun n m => (h.gate n m).both (g.gate n m), fun n m => (h.up n m).both (g.up n m), fun c a n m => (h.down c a n m).trans (g.down c a n m).symm⟩
end
abbrev Rules.Hold (l : Rules) : Prop := ∀ r ∈ l, r.1
theorem coded_is {C : CodedLinear} {s} (h : (C.rules s).Hold) : C = ⟨.int 8, s, true⟩ := by cases C; simp only [CodedLinear.rules, Rules.Hold, List.forall_mem_cons, decide_eq_true_eq] at h; simp only [h]
theorem MLP.facts {M : MLP} {s} (h : (M.rules s).Hold) : M.gateUp = ⟨.int 8, s, true⟩ ∧ M.down = .int M.down.bits ∧ M.hidden = 128 * M.ten.groups.size ∧ 0 < M.ten.groups.size ∧ (M.ten.groups.getD 0 default).spread = [] := by
  simp only [rules, Rules.Hold, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq, Format.within] at h
  obtain ⟨a, b, c, -, e, f, -⟩ := h
  have n : M.ten.groups.size = M.hidden / 128 := by simp [ten, c.1, e.1]
  refine ⟨coded_is a, f.1, n ▸ b.1, n ▸ b.2.1, ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (n ▸ b.2.1)]; simp [ten, PiecewiseCurve.ten]
variable {S : Ten.Settings}
theorem MLP.takes_iff {M : MLP} {A B W a b c} (h : (M.rules S.sum).Hold) (s : M.Seats A.norm.code W a b c) : M.Takes W A.norm Dims.width ↔ AllowsNeurons S (block A B) M.ten a b c := by
  obtain ⟨p, q, n, -, z⟩ := M.facts h; have y := n ▸ spans_neurons M.ten.groups.size
  rw [Takes, p, q, Int.takes_iff y s.gate, Int.takes_iff y s.up, holds_iff y s.down]
  simp only [AllowsNeurons, z, neuronBounds, show M.ten.own = 0 from rfl, show M.ten.gates = 0 from rfl, show M.ten.column = 0 from rfl]; simp [block, ten]
theorem Attention.takes_iff {A : Attention} {B W w} {N : RMSNorm} (c : S.code = N.code.coding ∧ A.qkv = ⟨.int 8, S.sum, true⟩ ∧ A.firstKv = .int 23 ∧ A.out = .int A.out.bits) (n : A.heads = Dims.queries * Dims.heads ∧ A.kvHeads = Dims.heads)
    (q : (A.qSpectralBound = .none ∨ A.qSpectralBound = .given A.qSpectralBound.list ∧ A.qSpectralBound.list.length = A.heads) ∧ ∀ r ∈ A.qScale, r.length = 64) (k : (A.kSpectralBound = .none ∨ A.kSpectralBound = .given A.kSpectralBound.list ∧ A.kSpectralBound.list.length = A.kvHeads) ∧ ∀ r ∈ A.kScale, r.length = 64)
    (s : A.Seats N.code W w) : A.Takes W N Dims.width ↔ AllowsAttention S N.ten (block A B) w := by
  have y : Spans [Dims.queries, Dims.heads, 2, 64] (128 * A.heads) (queryAt A.kvHeads) := n.1 ▸ n.2 ▸ spans_queries _ _
  have z : Spans [Dims.heads, 2, 64] (128 * A.kvHeads) keyAt := n.2 ▸ spans_keys _
  have e (h e) (m : e < 128) : (128 * h + e) / 128 = h ∧ (128 * h + e) % 128 = e ∧ (128 * h + e) % 64 = e % 64 := by omega
  have a (μ h) (m : h < A.heads) := bound_iff (μ := μ) (shift := A.qShift) (first := 0) (f := 0) (w := (w "q" <| h / Dims.heads :: h % Dims.heads :: ·)) q.1 m q.2 fun x u => ⟨by simpa only [queryAt, e h x u, n.2] using! s.q (128 * h + x) (by omega), rfl⟩
  have b (μ h) (m : h < A.kvHeads) := bound_iff (μ := μ) (shift := A.kShift) (f := (w "first_k" <| h :: ·)) (w := (w "k" <| h :: ·)) k.1 m k.2 fun x u =>
    ⟨by simpa only [keyAt, e h x u] using! s.k (128 * h + x) (by omega), by simpa only [keyAt, e h x u] using (s.first (128 * h + x) (by omega)).1⟩
  unfold Takes; dsimp only
  rw [forall₂_congr (a _), forall₂_congr (b _), c.2.1, c.2.2.1, c.2.2.2, Int.takes_iff y s.q, Int.takes_iff z s.k, Int.takes_iff z s.v, holds_iff y s.out, cap_eq, forall₂_congr fun x u => by rw [(s.first x u).1, (s.first x u).2], n.1]
  simp only [AllowsAttention, HasBits, z _, c.1, show (block A B).v.finer = 0 from rfl, show (block A B).column = 0 from rfl, if_true, ne_eq, not_true_eq_false, false_imp_iff, and_true, Format.Has, IsSigned, IsUnsigned, InBytes, forall₂_and, n.2]
  rw [show ∀ P : ℕ → ℕ → Prop, (∀ x < Dims.heads, ∀ g < Dims.queries, P g x) ↔ _ from fun P => Iff.trans ⟨fun h g a x b => h x b g a, fun h x b g a => h g a x b⟩ pairs]; simp only [Nat.div_add_mod]
  exact ⟨fun ⟨⟨a, b, c⟩, ⟨d, e⟩, f, g, h⟩ => ⟨a, b, c, d, e, ⟨g, f⟩, h⟩, fun ⟨a, b, c, d, e, ⟨g, f⟩, h⟩ => ⟨⟨a, b, c⟩, ⟨d, e⟩, f, g, h⟩⟩
end KL.Eval.Int
