-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalTop

/-! In int_hybrid, weights alone decide the saturation bit. -/

namespace KL.Eval.Hybrid
open Finset

def Kind.hush : Kind → Kind
  | .mamba2 M => .mamba2 { M with out := 0 } | .attention A => .attention { A with out := 0 } | .moe E => .moe { E with latent_out := 0, shared_down := 0 }
def Block.hush (B : Block) : Block := { B with kind := B.kind.hush }
def level (b : Bool) : ℤ := if b then 4226943 else 0
/-- Blocks that add nothing, a head of zeros, and one row for all tokens. -/
def hushed (N : Network scheme) (b : Bool) : Network scheme :=
  ⟨{ (N.ends : Ends) with head := 0, embedding := ⟨0, fun _ => ⟨0, fun _ => level b⟩⟩ }, N.layers.map (·.map Block.hush)⟩
theorem written_hush (B : Block) : B.hush.written = B.written := by obtain ⟨_ | _ | _, _, _⟩ := B <;> rfl
theorem layers_hushed (N : Network scheme) (b) : (hushed N b).layers.map (.list <| ·.map scheme.written) = N.layers.map (Dsl.Value.list <| ·.map scheme.written) := by
  simp only [hushed, List.map_map, Function.comp_def]
  exact List.map_congr_left fun x _ => congrArg _ (List.map_congr_left fun B _ => written_hush B)
theorem written_hushed (N : Network scheme) (b) : (hushed N b).written = N.written := by
  unfold Network.written; rw [layers_hushed]; rfl
theorem inst_hushed {N : Network scheme} {m b} (h : N.Instantiates m) : (hushed N b).Instantiates m := by
  obtain ⟨⟨a, c⟩, σ, l, e, -⟩ := h
  refine ⟨⟨a, written_hushed N b ▸ c⟩, σ, layers_hushed N b ▸ l, ?_, fun _ _ _ _ _ k => nomatch k⟩
  rw [show (hushed N b).layers.length = N.layers.length from List.length_map _]; exact e
theorem short_zero {k r c B m m₀} : ShortRows k r c 0 B m m₀ := fun _ _ =>
  ⟨fun _ _ => by simp [bytes, InBytes]; exact Int.ediv_nonneg (by have : (1 : ℤ) ≤ 256 ^ k := one_le_pow₀ (by norm_num); omega) (by norm_num), by simp [dot]; positivity⟩
theorem bounds_hush {B : Block} {d} (h : B.InBounds d) : B.hush.InBounds d := by
  obtain ⟨M | A | E, r, e⟩ := B
  · obtain ⟨a, b, c, ⟨p, q, s, t, -⟩, u⟩ := h; exact ⟨a, b, c, ⟨p, q, s, t, short_zero⟩, u⟩
  · obtain ⟨a, b, ⟨p, q, s, t, -⟩, u⟩ := h; exact ⟨a, b, ⟨p, q, s, t, short_zero⟩, u⟩
  · obtain ⟨a, b, p, q, ⟨s, -, t⟩, u, w⟩ := h
    exact ⟨a, b, p, q, ⟨s, short_zero, t⟩, u, fun c k => ⟨(w c k).1, fun _ _ => by simp [bytes, InBytes], by simp [dot]⟩⟩
theorem agree_hush {a b : Kind} (h : a.Agree b) : a.hush.Agree b.hush := by cases a <;> cases b <;> exact h
theorem bounds_hushed {N : Network scheme} {b} (h : InBounds N) : InBounds (hushed N b) := by
  obtain ⟨⟨a, c⟩, d, ⟨e, p, q, r, K, s, t, all⟩, f⟩ := h
  have fl : ((hushed N b).layers.flatten : List Block) = (N.layers.flatten : List Block).map Block.hush := List.map_flatten.symm
  refine ⟨⟨by simpa [hushed] using a, List.forall_mem_map.2 fun x m => ?_⟩, ?_, ⟨e, p, q, r, K, s, t, fun v l => ⟨fun _ _ => ?_, fun _ _ => by simp [hushed, IsSigned], ?_⟩⟩, ?_⟩
  · have k (f : Block → Bool) (e : ∀ B, f B.hush = f B) (l : List Block) : (l.map Block.hush).map f = l.map f := (List.map_map ..).trans (List.map_congr_left fun B _ => e B)
    exact (congrArg (· ∈ _) (k _ (by rintro ⟨_ | _ | _, _, _⟩ <;> rfl) x)).mpr (c x m)
  · rw [fl]; exact List.forall_mem_map.2 fun x m => List.forall_mem_map.2 fun y n => agree_hush (d x m y n)
  · show level b ∈ _; cases b <;> simp [level]
  · have := s.1; simp [hushed]; split <;> omega
  · rw [fl]; exact List.forall_mem_map.2 fun x m => bounds_hush (f x m)
theorem member_hushed {spec} {N : Network scheme} {b} (h : IsMember spec (.hybrid N)) : IsMember spec (.hybrid (hushed N b)) :=
  let ⟨m, a, is, paid, k⟩ := h; ⟨m, a, inst_hushed is, written_hushed N b ▸ paid, bounds_hushed k⟩

theorem root_lt {y z : ℤ} {m : ℕ} (e : (m : ℤ) = z) (pos : 0 < z) (h : y < z * z) : Int.sqrt y < z := by
  subst e; unfold Int.sqrt; refine Int.ofNat_lt.2 (Nat.sqrt_lt.2 ?_)
  have : 0 < m * m := by have : 0 < m := by exact_mod_cast pos
                         positivity
  exact (Int.toNat_lt' this).2 (by exact_mod_cast h)
theorem le_root {y z : ℤ} {m : ℕ} (e : (m : ℤ) = z) (h : z * z ≤ y) : z ≤ Int.sqrt y := by
  subst e; unfold Int.sqrt; refine Int.ofNat_le.2 (Nat.le_sqrt.2 ?_)
  exact (Int.le_toNat ((mul_self_nonneg _).trans h)).2 (by exact_mod_cast h)

theorem value_zero (C : NormConstants) (n ε) {V : Vec ℤ} {c} (z : V c = 0) : (C.rmsNorm n ε V).value c = clampHigh (round 0 C.s + C.m) C.ℓ C.h - C.m := by
  show clampHigh (round (V c * _) C.s + C.m) C.ℓ C.h - C.m = _; rw [z, zero_mul]
theorem fold_marks {S : Scheme} (N : Network S) {l : List S.Block} {B r} (k : l = B :: r) (s : Vec (Marked S.Stream)) (t) (x : (N.step s B t).2 = true) : ((l.foldl N.step s) t).2 = true := by
  have keep (l : List S.Block) (s : Vec (Marked S.Stream)) (x : (s t).2 = true) : ((l.foldl N.step s) t).2 = true := by
    induction l generalizing s with
    | nil => exact x
    | cons B l ih => exact ih _ (Bool.or_eq_true_iff.2 (.inl x))
  subst k; exact keep r _ x
def Still (r : Row) : Prop := (∀ c, r.value c = 0) ∧ r.capped = false
theorem still_norm {u a s n : ℕ} {ε : ℤ} {V : Vec ℤ} (z : ∀ c, V c = 0) (wide : 512 ≤ n) (small : ε ≤ 2 ^ u * 2 ^ 38) : Still ((streamNorm u a s).rmsNorm n ε V) := by
  refine ⟨fun c => ?_, ?_⟩
  · have : round 0 s = 0 := by
      unfold round; rw [zero_add]; exact Int.ediv_eq_zero_of_lt (by positivity) (by have : (0 : ℤ) < 2 ^ s := by positivity
                                                                                    omega)
    have c : clampHigh (0 + 8194) 12 2 - 8194 = 0 := by norm_num [clampHigh]
    exact (value_zero _ n ε (z _)).trans ((congrArg (fun x => clampHigh (x + 8194) 12 2 - 8194) this).trans c)
  · have g : (0 : ℤ) < 2 ^ u := by positivity
    have k : ε / (2 ^ u * n) ≤ 2 ^ 29 := Int.ediv_le_of_le_mul (by positivity) (by have : (512 : ℤ) ≤ n := by exact_mod_cast wide
                                                                                   nlinarith)
    have : Int.sqrt (ε / (2 ^ u * n)) < 2 ^ 15 := root_lt (m := 32768) (by norm_num) (by norm_num) (k.trans_lt (by norm_num))
    simp only [NormConstants.rmsNorm, streamNorm, dot, z, mul_zero, sum_const_zero, zero_add, decide_eq_false_iff_not]; push_cast
    exact not_le.2 ((Int.add_one_le_iff.2 this).trans_lt (by norm_num))
theorem still_block {B : Block} {d} (h : B.InBounds d) (wide : 512 ≤ d) {X : Vec Row} (x : ∀ t, Still (X t)) (t) : Still (B.hush.apply d X t).1 ∧ (B.hush.apply d X t).2 = false := by
  have e : total 8 B.eps ≤ 2 ^ 25 := (sum_le_sum fun i m => (h.1 i (mem_range.1 m)).2).trans (by simp)
  suffices Still (B.hush.apply d X t).1 from ⟨this, by
    have k : (B.hush.apply d X t).2 = ((X t).capped || (B.hush.apply d X t).1.capped) := rfl
    rw [k, (x t).2, this.2]; rfl⟩
  obtain ⟨M | A | E, r, ε⟩ := B
  · cases p : M.high_precision <;> simp only [Block.apply, Block.hush, Kind.hush, p, rows_get, if_true, if_false, Bool.false_eq_true] <;>
      exact still_norm (fun c => by simp [(x t).1, Mamba2.update, dot]) wide (by dsimp only at e; omega)
  all_goals simp only [Block.apply, Block.hush, Kind.hush, rows_get]
  · exact still_norm (fun c => by simp [(x t).1, Attention.update, dot]) wide (by dsimp only at e; omega)
  · exact still_norm (fun c => by simp [(x t).1, MoE.update, dot]) wide (by dsimp only at e; omega)
theorem unsaturated {N : Network scheme} (h : InBounds N) (wide : 512 ≤ Ends.d_model N.ends) (L text) : ((hushed N false).run L).saturated text = false := by
  have fold (l : List Block) (k : ∀ B ∈ l, B.InBounds (Ends.d_model N.ends)) (s : Vec (Marked Row)) (x : ∀ t, Still (s t).1 ∧ (s t).2 = false) :
      ∀ t, Still (((l.map Block.hush).foldl (hushed N false).step s) t).1 ∧ (((l.map Block.hush).foldl (hushed N false).step s) t).2 = false := by
    induction l generalizing s with
    | nil => exact x
    | cons B l ih =>
      refine ih (fun _ m => k _ (.tail _ m)) _ fun t => ?_
      have := still_block (k B (.head _)) wide (X := vec s.size fun t => (s t).1) (fun t => (x t).1) t
      exact ⟨this.1, Bool.or_eq_false_iff.2 ⟨(x t).2, this.2⟩⟩
  simp only [Network.run, Network.tap, List.getElem?_length, Option.bind_none, Network.streams, List.take_length]
  rw [show ((hushed N false).layers.flatten : List Block) = (N.layers.flatten : List Block).map Block.hush from List.map_flatten.symm]
  refine Bool.or_eq_false_iff.2 ⟨(fold _ h.2.2.2 _ (fun t => ⟨?_, rfl⟩) _).2, rfl⟩
  exact still_norm (fun c => mul_zero _) wide (by have := h.2.2.1.1.2; show Ends.eps N.ends ≤ _; omega)
theorem root_large {n : ℕ} {ε v : ℤ} (d : 1 ≤ n) (e : 0 ≤ ε) (big : v = 4226943) :
    (2 : ℤ) ^ 18 ≤ Int.sqrt ((dot n (fun _ => 2 ^ 12 * v) (fun _ => 2 ^ 12 * v) + ε) / (((2 ^ 31 : ℕ) : ℤ) * n)) + 1 := by
  have p : (1 : ℤ) ≤ n := by exact_mod_cast d
  have : 2 ^ 36 ≤ (dot n (fun _ => 2 ^ 12 * v) (fun _ => 2 ^ 12 * v) + ε) / (((2 ^ 31 : ℕ) : ℤ) * n) :=
    Int.le_ediv_of_mul_le (by positivity) (by subst big; simp [dot]; nlinarith)
  exact (le_root (m := 262144) (by norm_num) (le_of_eq_of_le (by norm_num) this)).trans (le_add_of_nonneg_right zero_le_one)
theorem saturated {N : Network scheme} (h : InBounds N) (L text) : ((hushed N true).run L).saturated text = true := by
  simp only [Network.run, Network.tap, List.getElem?_length, Option.bind_none, Network.streams, List.take_length]
  refine Bool.or_eq_true_iff.2 (.inl ?_)
  obtain ⟨⟨some, shape⟩, -, ⟨e, d, -⟩, -⟩ := bounds_hushed (b := true) h
  obtain ⟨B, l, k⟩ : ∃ B l, (hushed N true).layers.flatten = B :: l := by
    obtain ⟨x, r, k⟩ := List.exists_cons_of_ne_nil some
    have := shape x (k ▸ .head _); obtain _ | ⟨B, y⟩ := x; · exact absurd (show [] ∈ [[false], [true, false]] from this) (by decide)
    exact ⟨B, _, by rw [k]; rfl⟩
  have on (B : Block) (s : Vec (Marked Row)) (t) (x : (s t).1.capped = true) : ((hushed N true).step s B t).2 = true := by
    show ((s t).2 || ((s t).1.capped || _)) = true; rw [x, Bool.true_or, Bool.or_true]
  refine fold_marks _ k _ _ (on B _ _ (decide_eq_true ?_))
  exact root_large (v := level true) (mem_Icc.1 d).1 e.1 rfl
end KL.Eval.Hybrid
