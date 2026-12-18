-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsHalf.lean: an MLP's words and lines in the frame. -/
import KL.MemberIntsItems
import KL.MemberTransformerSame
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Allow.DenseEq
open Ints (Layer)
open Conditions (Everywhere innerOver)
structure Half where
  (M : MLP) (c : ℕ → ℕ → ℕ → ℤ) (curve η γ F : ℕ → ℤ)
variable (Y : Half) (half : String) (G room D : ℕ)
def Half.Ranged : Prop := ∀ g < G, let a := Y.M.gateScale.getD g 0
  IsUnsigned 22 (Y.M.downScale.getD g 0) ∧ Typed (Y.c g) a (Y.curve g) ∧ (IsSigned 22 (Y.η g) ∧ IsUnsigned 22 (Y.γ g) ∧ IsUnsigned 27 (Y.F g)) ∧ Bent (Y.c g) a (Y.curve g) (Y.η g) (Y.γ g) (Y.F g)
def Half.Plain : Prop := Y.M = ⟨128 * G, fixedLinear, Y.M.gateScale, .piecewiseBits fixedSteps (listed G fun g => listed 3 fun j => listed 43 (Y.c g j)), 22, .int 10, Y.M.downScale⟩ ∧ Y.M.gateScale.length = G ∧ Y.M.downScale.length = G
theorem half_of {M : MLP} {curve G} (h : M.Fits curve) (e : M.hidden = 128 * G) : ∃ Y : Half, (Y.M = M ∧ Y.curve = curve) ∧ Y.Plain G ∧ Y.Ranged G := by
  obtain ⟨⟨-, a, b, -⟩, c, k, f⟩ := h; rw [e, Nat.mul_div_cancel_left _ (by decide)] at a b k f
  simp only [activation_iff] at f; choose f₁ f₂ f₃ using f; choose! η γ F f₃ using f₃
  exact ⟨⟨M, c, curve, η, γ, F⟩, ⟨rfl, rfl⟩, ⟨k, a, b⟩, fun g l => ⟨f₁ g l, f₂ g l, f₃ g l⟩⟩
def byGroup (name : String) (s : Bool) (b : ℕ) (f : ℕ → ℤ) : Item := ⟨("words/" ++ half ++ name, [room], s, b), [G], (f <| ·.headD 0)⟩
def halfWords : List Item := let y := byGroup half G room
  [⟨("words/" ++ half ++ "silu", [room, 3, 43], true, 25), [G, 3, 43], fun | [g, j, k] => Y.c g j k | _ => 0⟩, y "half_silu" true 22 Y.η, y "times" false 7 fun g => 96 / Y.M.gateScale.getD g 0 - 1,
    y "counts" false 22 (Y.M.downScale.getD · 0), y "gates" false 7 (Y.M.gateScale.getD · 0), y "grain" false 22 Y.γ, y "farthest" false 27 Y.F, y "curve" false 24 Y.curve]
variable (front : List ℕ) (W : List ℕ → MLPWeights)
def into (name : String) (X : MLPWeights → Mat ℤ) : Item := ⟨(half ++ name, front ++ [room, 128, 2, 8192], true, 8), front ++ [G, 128, 2, D],
  fun u => match u.drop front.length with | [g, n, j, d] => X (W (u.take front.length)) (128 * g + n) (D * j + d) | _ => 0⟩
def halfLines : List Item := [into half G room D front W "gate" (·.gate), into half G room D front W "up" (·.up), ⟨(half ++ "down", front ++ [8192, room, 128], true, 10), front ++ [D, G, 128],
  fun u => match u.drop front.length with | [c, g, n] => (W (u.take front.length)).down c (128 * g + n) | _ => 0⟩]
def Short (W : MLPWeights) (κ : ℤ) : Prop := (Format.int 10).Holds D (128 * G) W.down ∧ ∀ X ∈ [W.gate, W.up], (Format.int 8).Holds (128 * G) (2 * D) X ∧ ∀ n < 128 * G, gaugedInner gaugeOfTwo D (X n) (X n) ≤ κ
variable {Y half G room D front W} {x : Layer} {κ : ℤ} {u : List ℕ}
theorem Half.Plain.short (p : Y.Plain G) {W} (h : Y.M.Short W D κ) : Short G D W κ := by rw [p.1] at h; exact h
theorem short_zero (h : 0 ≤ κ) : Short G D ⟨0, 0, 0⟩ κ := by simp [Short, Format.Holds, Format.Has, IsSigned, gaugedInner, h]
theorem short_none {W} : Short 0 D W κ := by simp [Short, Format.Holds]
theorem divisor {a : ℤ} (h : 0 < a ∧ a ≤ 16 ∧ a ∣ 96) : a * (1 + (96 / a - 1)) = 96 ∧ 96 / (1 + (96 / a - 1)) = a ∧ IsUnsigned 7 (96 / a - 1) := by
  obtain ⟨p, q, r⟩ := h; unfold IsUnsigned; interval_cases a <;> omega
theorem words_ok (r : Y.Ranged G) (le : G ≤ room) : ∀ q ∈ halfWords Y half G room, q.Ok := by
  simp only [halfWords, byGroup, List.forall_mem_cons, Item.Ok, ev_cons, ev_nil, Slot.Has, List.forall₂_cons, le, le_refl, List.Forall₂.nil, and_self, true_and, if_true, Bool.false_eq_true, if_false, List.headD_cons]
  refine ⟨fun g l j a => ((r g l).2.1.1 j a).1, fun g l => (r g l).2.2.1.1, fun g l => ?_, fun g l => (r g l).1, fun g l => ?_, fun g l => (r g l).2.2.1.2.1, fun g l => (r g l).2.2.1.2.2, fun g l => ?_, nofun⟩ <;> have t := (r g l).2.1.2
  exacts [(divisor ⟨t.1, t.2.1, t.2.2.1⟩).2.2, by unfold IsUnsigned; omega, by unfold IsUnsigned maxSum at *; omega]
theorem words_are (h : Holds (halfWords Y half G room) x) (g) : let y name := x ("words/" ++ half ++ name) [g]; let z (v : ℤ) := if g < G then v else 0
    (∀ j < 3, ∀ k < 43, x ("words/" ++ half ++ "silu") [g, j, k] = z (Y.c g j k)) ∧ y "half_silu" = z (Y.η g) ∧ y "times" = z (96 / Y.M.gateScale.getD g 0 - 1) ∧ y "counts" = z (Y.M.downScale.getD g 0) ∧
      y "gates" = z (Y.M.gateScale.getD g 0) ∧ y "grain" = z (Y.γ g) ∧ y "farthest" = z (Y.F g) ∧ y "curve" = z (Y.curve g) := by
  simp only [Holds, halfWords, byGroup, List.forall_mem_cons] at h; simp +contextual only [h, Item.val, List.forall₂_cons, List.Forall₂.nil, and_true, List.headD_cons, implies_true]
section
variable (h : Holds (halfWords Y half G room) x) (r : Y.Ranged G)
include h r
theorem words_small (g) : Conditions.SmallCoefficients x half g := (small_iff (words_are h g).1).2 fun j a => by
  by_cases l : g < G <;> simp only [l, if_true, if_false]; exacts [((r g l).2.1.1 j a).2, by simp]
theorem words_bent {g} (l : g < G) : Conditions.ActivationFits x half g := by
  have v := words_are h g; simp only [l, if_true] at v; have t := (r g l).2.1.2
  refine (bent_iff v.1).2 ?_; simp only [v]; exact ⟨⟨(divisor ⟨t.1, t.2.1, t.2.2.1⟩).1, t.2.1, t.2.2.2.2⟩, (r g l).2.2.2⟩
theorem mlp_eq (p : Y.Plain G) : mlpOf x half G = Y.M := by
  have v g (l : g < G) := by simpa only [l, if_true] using words_are h g
  rw [p.1, mlpOf, listed_eq 0 p.2.1 fun g l => by have t := (r g l).2.1.2; dsimp only; rw [(v g l).2.2.1, (divisor ⟨t.1, t.2.1, t.2.2.1⟩).2.1], listed_eq 0 p.2.2 fun g l => (v g l).2.2.2.1]
  congr 2; exact List.map_congr_left fun g a => List.map_congr_left fun j b => List.map_congr_left fun k c => (v g (List.mem_range.1 a)).1 j (List.mem_range.1 b) k (List.mem_range.1 c)
end
theorem words_sum (h : Holds (halfWords Y half G room) x) {n} (le : G = n ∨ G = 0) (f : ℤ → ℤ) : ∑ g ∈ range n, x ("words/" ++ half ++ "counts") [g] * f (x ("words/" ++ half ++ "curve") [g]) = ∑ g ∈ range G, Y.M.downScale.getD g 0 * f (Y.curve g) := by
  obtain rfl | rfl := le
  exacts [sum_congr rfl fun g m => by simp only [words_are h g, mem_range.1 m, if_true], sum_eq_zero fun g _ => by simp [(words_are h g).2.2.2.1]]
theorem ev_append {a b : List ℕ} {P : List ℕ → List ℕ → Prop} (h : ∀ u, List.Forall₂ (· < ·) u a → Everywhere b (P u)) : Everywhere (a ++ b) fun l => P (l.take a.length) (l.drop a.length) :=
  fun _ k => h _ (List.forall₂_take_append _ _ _ k) _ (List.forall₂_drop_append _ _ _ k)
theorem lines_ok (s : ∀ u, List.Forall₂ (· < ·) u front → Short G D (W u) κ) (le : G ≤ room ∧ D ≤ 8192) : ∀ q ∈ halfLines half G room D front W, q.Ok := by
  have k name X (m : ∀ u, X (W u) ∈ [(W u).gate, (W u).up]) : (into half G room D front W name X).Ok := ⟨List.rel_append (List.forall₂_refl _) (by simp [le]),
    ev_append (P := fun u v => IsSigned 8 (match v with | [g, n, j, d] => X (W u) (128 * g + n) (D * j + d) | _ => 0)) fun u a => by
      simp only [ev_cons, ev_nil]; exact fun g b n c j d e f => ((s u a).2 _ (m u)).1 _ (below c b) _ (mul_comm 2 D ▸ below f d)⟩
  simp only [halfLines, List.forall_mem_cons]
  refine ⟨k _ _ fun _ => .head _, k _ _ fun _ => .tail _ (.head _), ⟨List.rel_append (List.forall₂_refl _) (by simp [le]),
    ev_append (P := fun u v => IsSigned 10 (match v with | [c, g, n] => (W u).down c (128 * g + n) | _ => 0)) fun u a => ?_⟩, nofun⟩
  simp only [ev_cons, ev_nil]; exact fun c b g d n e => (s u a).1 _ b _ (below e d)
variable (h : Holds (halfLines half G room D front W) x) (a : List.Forall₂ (· < ·) u front)
include h a
theorem lines_are {g n} (b : g < G) (c : n < 128) : (∀ j < 2, ∀ d < D, x (half ++ "gate") (u ++ [g] ++ [n] ++ [j, d]) = (W u).gate (128 * g + n) (D * j + d) ∧ x (half ++ "up") (u ++ [g] ++ [n] ++ [j, d]) = (W u).up (128 * g + n) (D * j + d)) ∧
    ∀ d < D, x (half ++ "down") (u ++ [d, g, n]) = (W u).down d (128 * g + n) := by
  simp only [Holds, halfLines, into, List.forall_mem_cons] at h
  simp only [h, Item.val, List.append_assoc, List.cons_append, List.nil_append, ← a.length_eq, List.drop_left, List.take_left]
  exact ⟨fun j e d f => by rw [if_pos (List.rel_append a (by simp [*])), if_pos (List.rel_append a (by simp [*]))]; exact ⟨rfl, rfl⟩, fun d e => if_pos (List.rel_append a (by simp [*]))⟩
theorem lines_short (s : Short G D (W u) κ) {g} (b : g < G) : ∀ name ∈ ["gate", "up"], ∀ n < 128, innerOver .fine D (x (half ++ name)) (u ++ [g] ++ [n]) (u ++ [g] ++ [n]) ≤ κ := by
  refine List.forall_mem_cons.2 ⟨fun n c => ?_, List.forall_mem_singleton.2 fun n c => ?_⟩ <;> have v := (lines_are h a b c).1
  exacts [(inner_eq (K := .fine) fun j e d f => ⟨(v j e d f).1, (v j e d f).1⟩).trans_le ((s.2 _ (.head _)).2 _ (below c b)), (inner_eq (K := .fine) fun j e d f => ⟨(v j e d f).2, (v j e d f).2⟩).trans_le ((s.2 _ (.tail _ (.head _))).2 _ (below c b))]
theorem lines_agree {M : MLP} (e : M.hidden = 128 * G) : M.Agree D .code11x2 (W u) (linesOf D x half u G) := by
  have v n (l : n < M.hidden) := lines_are (g := n / 128) (n := n % 128) h a (by omega) (by omega)
  have s k (l : k < ByteCode.code11x2.span D) : k / D < 2 ∧ k % D < D := by
    replace l : k < 2 * (D / 1) := l; exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ (by omega)⟩
  simp only [Nat.div_add_mod] at v
  refine ⟨fun n l k m => ?_, fun n l k m => ?_, fun c m n l => ((v n l).2 c m).symm⟩ <;> have := (v n l).1 _ (s k m).1 _ (s k m).2 <;> rw [Nat.div_add_mod] at this
  exacts [this.1.symm, this.2.symm]
end KL.Eval.Transformer
