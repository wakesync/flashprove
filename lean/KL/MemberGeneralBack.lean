-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralBack.lean: a laid layer of int_general is read back as it was. -/
import KL.MemberGeneralAid
import KL.MemberGeneralSame
import KL.ReadGeneral
set_option maxRecDepth 20000
namespace KL.Eval.General
open Finset Allow.WideShared Broad
open Spec (Reach)
variable [Z : Shape] {m : ℕ} {A : Attention} {M : TiledMLP} {pick : Bool} {ω η middle aside : ℤ} {a v w : Ints.Layer} {k : String}
omit Z in
theorem words_are {i own} (f : Fit (ones i own a)) (l : Laid (ones i own a) w) : ∀ q ∈ singles i, Ints.word w ("words/" ++ q.1) = (own.lookup q.1).getD (a q.1 []) := fun q u =>
  (single_word (laid_ones a f l q u).1).trans (laid_ones a f l q u).2
abbrev Worded (w : Ints.Layer) (k : String) (on : Bool) (n : ℤ × ℤ × ℤ) : Prop := Broad.lit w k = on.toNat ∧ Ints.word w ("words/plain_" ++ k) = n.1 ∧ Ints.word w ("words/" ++ k ++ "_eps") = n.2.1 ∧ Ints.word w ("words/" ++ k ++ "_target") = n.2.2
omit Z in
theorem out_back {d n S p} : ∀ {N : OutScale}, Worded w k N.on N.nums → On₂ d n N.more.1 S → (∀ e T s q, N = .OutNorm e T s q → q = p) → N.Eqv d n (outScale w k S p)
  | .Scale _, h, _, _ => by rw [outScale, h.1, h.2.1]; exact .scale _
  | .OutNorm .., h, s, e => by rw [outScale, h.1, h.2.2.1, h.2.2.2, ← e _ _ _ _ rfl]; exact .norm _ _ _ s
theorem head_back {N s} (two : 2 ∣ A.heads) (l : Laid (headed A a k N s) w) (h : Worded w k N.on N.nums) : N.Eqv A.heads (headScale w k) ∧ On₂ A.heads 64 s (byHead 64 (w ("words/" ++ k) [·, ·, ·])) := by
  have x := l.in; spread [headed] at x
  refine ⟨?_, fun i u c z => ((x.1 _ (by omega) _ (by omega) c z).trans (by rw [Nat.div_add_mod])).symm⟩
  rw [headScale, h.1, h.2.1, h.2.2.1, h.2.2.2, String.append_assoc, String.append_assoc]; cases N; · exact .scale _
  exact .norm _ _ (fun i u c z => ((x.2.1 _ (by omega) _ (by omega) _ (by omega) _ (by omega)).trans (by rw [Nat.div_add_mod, Nat.div_add_mod]; rfl)).symm)
    fun i u c z => ((x.2.2.1 _ (by omega) _ (by omega) _ (by omega) _ (by omega)).trans (by rw [Nat.div_add_mod, Nat.div_add_mod]; rfl)).symm
omit Z in
theorem tiles_back {room T live scale loud act} (l : Laid (tiling a k room T live scale loud act) w) (h : ∀ g < T, 96 / (1 + timesOf (scale g)) = scale g) (n) :
    On T scale (scales w k n) ∧ On₃ T 3 43 act (acts w k n) ∧ On T loud (w ("words/" ++ (k ++ "loudness")) [·]) := by
  have x := l.in; spread [tiling] at x; simp only [scales, acts, String.append_assoc]
  exact ⟨fun g i => by simp only [x.2.2.1 g i, h g i], fun g i f j c z => (x.1 g i f j c z).symm, fun g i => (x.2.2.2.2.1 g i).symm⟩
theorem byte_lt {n x} (h : x < n * (Z.c + 1)) : x / (Z.c + 1) < n ∧ x % (Z.c + 1) < Z.c + 1 := ⟨Nat.div_lt_of_lt_mul (mul_comm n _ ▸ h), Nat.mod_lt _ Z.c.succ_pos⟩
theorem place_ok {e} (d : 8 ∣ experts) (h : e < experts) : place e < experts ∧ tenant experts (place e) = e := by
  obtain ⟨n, z⟩ := d; simp only [place, tenant, z, Nat.mul_div_cancel_left _ (show 0 < 8 by decide)] at h ⊢
  have p : e / n < 8 := Nat.div_lt_of_lt_mul (by omega); have q := Nat.mod_lt e (show 0 < n by omega)
  have r := Nat.div_add_mod' e n; generalize e / n = x, e % n = y at *
  exact ⟨by omega, by rwa [show (y * 8 + x) % 8 = x by omega, show (y * 8 + x) / 8 = y by omega]⟩
variable (f : Fit (entries (Z.c + 1) m A M pick a)) (l : Laid (entries (Z.c + 1) m A M pick a) w) (lit : ∀ q ∈ switches A M, Broad.lit w q.1 = q.2.toNat)
include f l lit
theorem attention_back [Reach] (rows : m = 32 * Reach.spans) (h : A.InBounds (Z.c + 1) m ω η middle aside) (n : A.heads = heads) (fixed : A.pv_shift = (if m = 1024 then 40 else 43) ∧ A.min_reciprocal = if m = 1024 then 0 else 18) (pos : ∀ R ∈ A.pos, R.Eqv (rope v pick.toNat)) : A.Eqv (Z.c + 1) (attentionOf v w) := by
  obtain ⟨shift, least⟩ := fixed
  obtain ⟨win, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, ⟨-, -, -, -, sec⟩, -, -, carry, -⟩ := h
  obtain ⟨k1, k2⟩ := List.forall_mem_append.1 l; obtain ⟨k2, kk⟩ := List.forall_mem_append.1 (List.forall_mem_append.1 k2).1; obtain ⟨k2, kq⟩ := List.forall_mem_append.1 k2
  have S := words_are (List.forall_mem_append.1 f).1 k1; have x := Laid.in k2; have two : 2 ∣ A.heads := ⟨_, n.trans (mul_comm ..)⟩
  spread [singles, one_ne_zero, numbers, RMSNorm.words, further, switches, List.lookup, String.reduceBEq, Option.getD_some] at S x lit
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := x
  have q := head_back two kq (by simp only [Worded, String.reduceAppend, S, lit, and_self]); have k := head_back two kk (by simp only [Worded, String.reduceAppend, S, lit, and_self])
  have c {key} {W : Cube ℤ} (x : ∀ h < A.heads / 2, ∀ y < 2, ∀ p < 2, ∀ c < 64, ∀ j < 3, ∀ u < Z.c + 1, w key [h, y, p, c, j, u] = W (2 * h + y) (64 * p + c) ((Z.c + 1) * j + u)) : On₃ A.heads 128 (3 * (Z.c + 1)) W (coded3 w key) :=
    fun i _ e _ u z => ((x _ (by omega) _ (by omega) _ (by omega) _ (by omega) _ (byte_lt z).1 _ (byte_lt z).2).trans (by simp only [Nat.div_add_mod])).symm
  have r {key} {W : Mat ℤ} (x : ∀ h < A.heads / 2, ∀ y < 2, ∀ p < 2, ∀ c < 64, w key [h, y, p, c] = W (2 * h + y) (64 * p + c)) : On₂ A.heads 128 W (firstOf w key) :=
    fun i _ e _ => ((x _ (by omega) _ (by omega) _ (by omega) _ (by omega)).trans (by simp only [Nat.div_add_mod])).symm
  have o {key} {W : Mat ℤ} (x : ∀ u < Z.c + 1, ∀ h < A.heads / 2, ∀ y < 2, ∀ p < 2, ∀ c < 64, w key [u, h, y, p, c] = W u (128 * (2 * h + y) + (64 * p + c))) : On₂ (Z.c + 1) (A.heads * 128) W (outOf w key) :=
    fun u z e _ => ((x u z _ (by omega) _ (by omega) _ (by omega) _ (by omega)).trans (by simp only [Nat.div_add_mod])).symm
  have le : A.mask.getD m ≤ m := by revert win; cases A.mask; exacts [fun _ => le_rfl, fun u => (u _ rfl).2.le]
  have far : reach w = A.mask.getD m := Menu.card_run (rows ▸ le) fun j u => by rw [x9 _ (by omega) _ (by omega)]; split <;> omega
  refine ⟨⟨two, fun u => by have := win _ u; omega⟩, ⟨n, ?_, ?_, ?_, ?_⟩, ⟨c x1, c x2, c x3, r x4, r x5, o x6⟩, ⟨q.2, k.2, fun i _ z u => ((x10 _ (by omega) _ (by omega) z u).trans (by rw [Nat.div_add_mod])).symm,
    fun i _ => ((x11 _ (by omega) _ (by omega)).trans (by rw [Nat.div_add_mod])).symm⟩, ⟨q.1, k.1, out_back (by simp only [Worded, String.reduceAppend, S, lit, and_self]) (o x7) fun _ _ _ _ e => ?_⟩, ?_⟩ <;> try simp only [attentionOf]
  · rw [far, ← rows]; revert win; cases A.mask; exacts [fun _ => (if_pos rfl).symm, fun u => (if_neg (u _ rfl).2.ne).symm]
  · rw [shift, rows]; rename Reach => ρ; obtain ⟨_ | _⟩ := ρ <;> rfl
  · rw [least, rows]; rename Reach => ρ; obtain ⟨_ | _⟩ := ρ <;> rfl
  · simp only [normOf, String.reduceAppend, S, Bool.false_eq_true, if_false, ← carry]
  · obtain ⟨_, _, rfl, -⟩ := sec _ _ _ _ e; simp only [S, e]; rfl
  · rw [x8 0 two_pos, x8 1 one_lt_two]; revert pos; cases A.pos <;> cases pick <;> simp
theorem tiled_back (h : M.InBounds (Z.c + 1) ω η middle aside) (n : M.dense_tiles = Z.n + 1 ∧ M.experts = experts ∧ M.expert_tiles = Z.r + 1 ∧ (M.top_k ≠ 0 → M.top_k = Z.k + 1)) (eight : 8 ∣ experts) : M.Eqv (Z.c + 1) (tiledOf w) := by
  obtain ⟨⟨-, few, -, -, -, -, t⟩, _, _, _, _, _, _, _, _, -, -, T, -, -, ⟨-, -, -, sq⟩, -, -, -, -, -, -, g, carry, -⟩ := h
  obtain ⟨k1, k2⟩ := List.forall_mem_append.1 l; obtain ⟨k2, kr⟩ := List.forall_mem_append.1 (List.forall_mem_append.1 k2).2; obtain ⟨k2, kt⟩ := List.forall_mem_append.1 k2
  have S := words_are (List.forall_mem_append.1 f).1 k1; have x := Laid.in k2
  spread [singles, one_ne_zero, numbers, RMSNorm.words, further, switches, List.lookup, String.reduceBEq, Option.getD_some, carry] at S x lit
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, -⟩ := x
  have c {key T y} {u : List ℕ} {W : Mat ℤ} (x : ∀ g < T, ∀ i < 128, ∀ j < 2, ∀ z < Z.c + 1, w key (u ++ [g, i, j, z]) = W (128 * g + i) ((Z.c + 1) * j + z)) : On₂ (T * 128) (2 * (Z.c + 1)) W (into w key u y) :=
    fun i _ u z => ((x _ (by omega) _ (by omega) _ (byte_lt z).1 _ (byte_lt z).2).trans (by simp only [Nat.div_add_mod])).symm
  have o {key T y} {u : List ℕ} {W : Mat ℤ} (x : ∀ z < Z.c + 1, ∀ g < T, ∀ i < 128, w key (u ++ [z, g, i]) = W z (128 * g + i)) : On₂ (Z.c + 1) (T * 128) W (outward w key u y) :=
    fun u z e _ => ((x u z _ (by omega) _ (by omega)).trans (by simp only [Nat.div_add_mod])).symm
  have p e (i : e < M.experts) : place e < M.experts ∧ tenant M.experts (place e) = e := n.2.1 ▸ place_ok eight (n.2.1 ▸ i)
  refine ⟨⟨few, by rw [n.2.1, experts]; split <;> omega⟩, ⟨n.1, n.2.1, n.2.2.1, ?_, ?_, ?_⟩, ⟨c x1, c x2, o x3⟩,
    tiles_back kt (fun g i => let ⟨_, _, u, _⟩ := (T g i).1; (times_of u.2.1.1 u.2.1.2.1 u.2.1.2.2.1).2.2.1) _, tiles_back kr (fun g i => let ⟨_, x, u⟩ := (t g i).2.1; (times_ok x u).2.2) _,
    out_back (by simp only [Worded, String.reduceAppend, S, lit, and_self]) (o x4) fun _ _ _ _ e => (sq _ _ _ _ e).1,
    ⟨?_, ?_, fun e i => ((x9 _ (p e i).1).trans (by rw [(p e i).2])).symm, fun e i => ((x10 _ (p e i).1).trans (by rw [(p e i).2])).symm, fun j i r u => (x11 j i r u).symm⟩, fun u => ?_⟩ <;>
    try simp only [tiledOf, routerOf, normOf, String.reduceAppend, S, lit, if_true, ← carry]
  · by_cases u : M.top_k = 0 <;> simp [u, ← n.2.2.2]
  rw [if_neg u] at x5 x6 x7 x8
  exact ⟨fun e i y z => ((x8 _ (p e i).1 y z).trans (by rw [(p e i).2])).symm, fun e i => c ((p e i).2 ▸ x5 _ (p e i).1 :), fun e i => c ((p e i).2 ▸ x6 _ (p e i).1 :), fun e i => o ((p e i).2 ▸ x7 _ (p e i).1 :)⟩
end KL.Eval.General
