-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralLay.lean: the words and matrices of a layer of int_general, as the family wide has them. -/
import KL.EvalBoundsGeneral
import KL.AllowWideFormat
namespace KL.Eval.General
open Finset Conditions Allow.WideShared
open Ints (Layer)
/-- A tensor with its room, its live sizes and its type. -/
structure Entry where
  (key : String) (room size : List ℕ) (signed : Bool) (bits : ℕ) (f : List ℕ → ℤ)
def Entry.at (q : Entry) (l : List ℕ) : ℤ := if List.Forall₂ (· < ·) l q.size then q.f l else 0
def Entry.Ranged (q : Entry) (x : ℤ) : Prop := if q.signed then IsSigned q.bits x else IsUnsigned q.bits x
def Laid (t : List Entry) (w : Layer) : Prop := ∀ q ∈ t, w q.key = q.at
def Fit (t : List Entry) : Prop := ∀ q ∈ t, Everywhere q.size fun l => q.Ranged (q.f l)
def one (x : String → ℤ) (q : String × ℕ) : List Entry := let e k b y : Entry := ⟨k, [1], [1], false, b, fun _ => y⟩
  e ("words/" ++ q.1) q.2 (x q.1) :: if q.2 ≤ 48 then [e ("ints/" ++ q.1) q.2 (x q.1)] else [e ("ints/" ++ (q.1 ++ "/low")) 48 (x q.1 % 2 ^ 48), e ("ints/" ++ (q.1 ++ "/high")) q.2 (x q.1 / 2 ^ 48)]
def ones (i : ℕ) (own : List (String × ℤ)) (a : Layer) : List Entry := (Broad.singles i).flatMap (one fun k => (own.lookup k).getD (a k []))
def HeadScale.on : HeadScale → Bool | .Scale _ => false | _ => true
def HeadScale.nums : HeadScale → ℤ × ℤ × ℤ | .Scale x => (x, 0, 0) | .HeadNorm e t .. => (0, e, t)
def HeadScale.arrays : HeadScale → Mat ℤ × Mat ℤ | .Scale _ => 0 | .HeadNorm _ _ w s => (w, s)
def OutScale.on : OutScale → Bool | .Scale _ => false | _ => true
def OutScale.nums : OutScale → ℤ × ℤ × ℤ | .Scale x => (x, 0, 0) | .OutNorm e t .. => (0, e, t)
def further (k : String) (n : ℤ × ℤ × ℤ) : List (String × ℤ) := [("plain_" ++ k, n.1), (k ++ "_eps", n.2.1), (k ++ "_target", n.2.2)]
def OutScale.more : OutScale → Mat ℤ × ℤ | .Scale _ => 0 | .OutNorm _ _ s p => (s, p.getD 0)
def RMSNorm.words (N : RMSNorm) : List (String × ℤ) := [("outer_eps", N.eps), ("gain", N.residual_gain.getD 0), ("outer_floor", N.min_rms)]
def timesOf (x : ℤ) : ℤ := if x = 0 then 96 else 96 / x - 1
/-- The expert at a place. -/
def tenant (E x : ℕ) : ℕ := x % 8 * (E / 8) + x / 8
def word (k : String) (room size : List ℕ) (b : ℕ) (f : List ℕ → ℤ) : Entry := ⟨"words/" ++ k, room, size, false, b, f⟩
variable (d m : ℕ) (A : Attention) (M : TiledMLP) (pick : Bool) (a : Layer)
def helper (k : String) (room size : List ℕ) (b : ℕ) : Entry := word k room size b (a k)
def headed (k : String) (N : HeadScale) (s : Mat ℤ) : List Entry := let P := A.heads / 2
  [word k [64, 2, 64] [P, 2, 64] 16 fun | [h, y, c] => s (2 * h + y) c | _ => 0, word (k ++ "_weights") [64, 2, 2, 64] [P, 2, 2, 64] 22 fun | [h, y, p, c] => N.arrays.1 (2 * h + y) (64 * p + c) | _ => 0,
   word (k ++ "_together") [64, 2, 64, 2] [P, 2, P, 2] 1 fun | [h, y, g, z] => N.arrays.2 (2 * h + y) (2 * g + z) | _ => 0, helper a (k ++ "_least") [64, 2, 2, 64] [P, 2, 2, 64] 19,
   helper a (k ++ "_squared") [64, 2] [P, 2] 1, helper a (k ++ "_most") [64, 2] [P, 2] 44, helper a (k ++ "_reach") [64, 2] [P, 2] 40, helper a (k ++ "_length") [64, 2] [P, 2] 22]
def attending : List Entry := let P := A.heads / 2
  let line k (W : Cube ℤ) : Entry := ⟨k, [64, 2, 2, 64, 3, 8192], [P, 2, 2, 64, 3, d], true, 8, fun | [h, y, p, c, j, x] => W (2 * h + y) (64 * p + c) (d * j + x) | _ => 0⟩
  let first k (W : Mat ℤ) : Entry := ⟨k, [64, 2, 2, 64], [P, 2, 2, 64], true, 23, fun | [h, y, p, c] => W (2 * h + y) (64 * p + c) | _ => 0⟩
  let out k (W : Mat ℤ) : Entry := ⟨k, [8192, 64, 2, 2, 64], [d, P, 2, 2, 64], true, 10, fun | [x, h, y, p, c] => W x (128 * (2 * h + y) + (64 * p + c)) | _ => 0⟩
  [line "q" A.q, line "k" A.k, line "v" A.v, first "first_k" A.first_k, first "first_v" A.first_v, out "o" A.out, out "second_o" A.out_norm.more.1,
   word "pick" [2] [2] 1 fun l => if A.pos.isSome ∧ l = [pick.toNat] then 1 else 0, word "far" [m / 32, 64] [m / 32, 64] 38 fun | [s, u] => if 32 + A.mask.getD m ≤ 32 * s + u then 11456042155 else 0 | _ => 0,
   word "join" [64, 2, 2] [P, 2, 2] 22 fun | [h, y, z] => A.pair_mixing (2 * h + y) z | _ => 0, word "o" [64, 2] [P, 2] 44 fun | [h, y] => A.pv_scale (2 * h + y) | _ => 0] ++
  headed A a "q" A.q_norm A.q_scale ++ headed A a "k" A.k_norm A.k_scale
def tiling (half : String) (room T : ℕ) (live : Bool) (scale loud : Vec ℤ) (act : Cube ℤ) : List Entry := let on k b (f : ℕ → ℤ) := word (half ++ k) [room] [T] b fun l => f (l.headD 0)
  [⟨"words/" ++ (half ++ "silu"), [room, 3, 43], [T, 3, 43], true, 25, fun | [g, f, k] => act g f k | _ => 0⟩, ⟨"words/" ++ (half ++ "half_silu"), [room], [T], true, 22, a (half ++ "half_silu")⟩,
   on "times" 7 (timesOf <| scale ·), on "gates" 7 (if live then scale · else 0), on "loudness" 11 loud] ++ [("peaks", 24), ("grain", 22), ("farthest", 27), ("curve", 24)].map fun q => helper a (half ++ q.1) [room] [T] q.2
def feeding : List Entry := let T := M.dense_tiles; let E := M.experts; let G := M.expert_tiles; let X := if M.top_k = 0 then 0 else E
  let into k (W : Mat ℤ) : Entry := ⟨k, [256, 128, 2, 8192], [T, 128, 2, d], true, 8, fun | [g, i, j, x] => W (128 * g + i) (d * j + x) | _ => 0⟩
  let out k b (W : Mat ℤ) : Entry := ⟨k, [8192, 256, 128], [d, T, 128], true, b, fun | [x, g, i] => W x (128 * g + i) | _ => 0⟩
  let routed k (W : Cube ℤ) : Entry := ⟨k, [256, 64, 128, 2, 8192], [X, G, 128, 2, d], true, 8, fun | [e, g, i, j, x] => W (tenant E e) (128 * g + i) (d * j + x) | _ => 0⟩
  [into "gate" M.gate, into "up" M.up, out "down" 10 M.down, out "second_down" 8 M.out_norm.more.1, routed "routed_gate" M.expert_gate, routed "routed_up" M.expert_up,
   ⟨"routed_down", [256, 8192, 64, 128], [X, d, G, 128], true, 10, fun | [e, x, g, i] => M.expert_down (tenant E e) x (128 * g + i) | _ => 0⟩,
   ⟨"router", [256, 8192], [X, d], true, 16, fun | [e, x] => M.router.proj (tenant E e) x | _ => 0⟩,
   word "bias" [256] [E] 46 (M.router.logit_bias <| tenant E <| ·.headD 0), word "bonus" [256] [E] 22 (M.router.selection_bias <| tenant E <| ·.headD 0),
   word "rule" [8, 8] [7, 8] 38 fun | [k, r] => M.router.routing_coefs k r | _ => 0, helper a "largest" [8] [8] 16] ++
  tiling a "" 256 T true M.gate_scale M.tile_scale M.act ++ tiling a "routed_" 64 G (M.top_k ≠ 0) M.expert_gate_scale M.expert_tile_scale M.expert_act
def numbers : List (String × ℤ) := M.norm.words ++ [("still", if A.pos.isSome then 0 else 1), ("keep", M.residual_scale), ("aside", A.out_norm.more.2), ("inner_eps", A.norm.eps), ("inner_floor", A.norm.min_rms),
  ("lift", M.router.logit_offset), ("by_sigmoid", M.router.sigmoid_rank_weight), ("far_most", if A.mask = none then 0 else 11456042155)] ++ further "q" A.q_norm.nums ++ further "k" A.k_norm.nums ++ further "o" A.out_norm.nums ++ further "down" M.out_norm.nums
/-- **A layer**, with the helper words a. -/
def entries : List Entry := ones 1 (numbers A M) a ++ (attending d m A pick a ++ feeding d M a)
def switches : List (String × Bool) := [("block", true), ("plain", M.top_k = 0), ("experts", M.top_k ≠ 0), ("q", A.q_norm.on), ("k", A.k_norm.on), ("o", A.out_norm.on), ("down", M.out_norm.on)]
/-- The helper words of kinds that are off are 0. -/
def Quiet : Prop := (M.top_k = 0 → ∀ k ∈ ["flat", "loudest", "routed_down_line", "largest", "routed_half_silu", "routed_peaks", "routed_grain", "routed_farthest", "routed_curve"], a k = 0) ∧
  (¬A.out_norm.on → a "o_root" [] = 0 ∧ a "second_o_line" [] = 0) ∧ (¬M.out_norm.on → a "down_root" [] = 0) ∧
  ∀ x ∈ [("q", A.q_norm), ("k", A.k_norm)], ¬x.2.on → a (x.1 ++ "_root") [] = 0 ∧ ∀ h < A.heads / 2, ∀ y < 2, a (x.1 ++ "_squared") [h, y] = 0 ∧ ∀ p c, a (x.1 ++ "_least") [h, y, p, c] = 0

variable {t : List Entry} {w : Layer} {q : Entry}
theorem Entry.zero (q : Entry) : q.Ranged 0 := by unfold Ranged IsSigned IsUnsigned; split <;> simp
theorem Fit.at (h : Fit t) (m : q ∈ t) (l) : q.Ranged (q.at l) := by unfold Entry.at; split; exacts [h q m l ‹_›, q.zero]
theorem Fit.all (h : Fit t) (k : Laid t w) : ∀ q ∈ t, ∀ l, q.Ranged (w q.key l) := fun q m l => k q m ▸ h.at m l
theorem Laid.in (k : Laid t w) : ∀ q ∈ t, Everywhere q.size fun l => w q.key l = q.f l := fun q m l h => by rw [k q m]; exact if_pos h
theorem fit_ones {i own} (h : ∀ q ∈ Broad.singles i, IsUnsigned q.2 ((own.lookup q.1).getD (a q.1 []))) : Fit (ones i own a) := List.forall_mem_flatMap.2 fun q m => by
  have := h q m; unfold one; dsimp only; generalize Option.getD .. = x at *
  refine List.forall_mem_cons.2 ⟨fun _ _ => this, ?_⟩; split
  · exact List.forall_mem_singleton.2 fun _ _ => this
  · exact List.forall_mem_cons.2 ⟨fun _ _ => show IsUnsigned 48 (x % _) from ⟨by omega, by omega⟩, List.forall_mem_singleton.2 fun _ _ => show IsUnsigned q.2 (x / _) from by unfold IsUnsigned at *; omega⟩
theorem laid_ones {i own} (f : Fit (ones i own a)) (k : Laid (ones i own a) w) : ∀ q ∈ Broad.singles i, IsSingle w q.1 q.2 ∧ w ("words/" ++ q.1) [0] = (own.lookup q.1).getD (a q.1 []) := fun q m => by
  have f := List.forall_mem_flatMap.1 f q m _ (.head _) [0] (by simp); have k := List.forall_mem_flatMap.1 k q m
  simp only [one, List.forall_mem_cons] at k; unfold IsSingle; dsimp only; rw [k.1]
  refine ⟨⟨f, fun j hj => if_neg (by simp at hj ⊢; omega), ?_⟩, rfl⟩
  have k := k.2; split_ifs at k ⊢ <;> simp only [List.forall_mem_cons] at k <;> simp only [k] <;> trivial
theorem sum_split (n k : ℕ) (f : ℕ → ℤ) : ∑ i ∈ range (n * k), f i = ∑ g ∈ range n, ∑ j ∈ range k, f (k * g + j) := by
  induction n with | zero => simp | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm]
theorem times_ok {x t : ℤ} (h : IsUnsigned 7 t) (e : x = 96 / (1 + t)) : IsUnsigned 7 (timesOf x) ∧ IsUnsigned 7 x ∧ 96 / (1 + timesOf x) = x := by
  obtain ⟨a, b⟩ := h; subst e; unfold IsUnsigned; interval_cases t <;> decide
theorem times_of {x : ℤ} (a : 0 < x) (b : x ≤ 16) (c : x ∣ 96) : IsUnsigned 7 (timesOf x) ∧ IsUnsigned 7 x ∧ 96 / (1 + timesOf x) = x ∧ x * (1 + timesOf x) = 96 := by
  unfold IsUnsigned; interval_cases x <;> revert c <;> decide
theorem tenant_lt {E x : ℕ} (e : 8 ∣ E) (h : x < E) : tenant E x < E := by
  obtain ⟨n, rfl⟩ := e; rw [tenant, Nat.mul_div_cancel_left _ (by decide)]; have : x % 8 * n ≤ 7 * n := Nat.mul_le_mul_right _ (by omega); omega
end KL.Eval.General
