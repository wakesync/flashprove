-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralAid.lean: helper words for norms, heads and tiles of int_general. -/
import KL.MemberGeneralLay
import KL.MemberLines
namespace KL.Eval.General
open Finset Allow.WideShared
open Ints (Layer)
macro "spread" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
  implies_true, and_true, String.reduceAppend, String.append_assoc, word, helper, Entry.Ranged, Bool.false_eq_true, if_false, if_true, List.headD_cons, ev_nil, ev_cons, $l,*] $[$loc]?)
instance {b x} : Decidable (IsUnsigned b x) := inferInstanceAs (Decidable (_ ∧ _))
theorem nil_unsigned (b) : IsUnsigned b 0 := ⟨le_rfl, by positivity⟩
theorem nil_signed (b) : IsSigned b 0 := ⟨by simp, by positivity⟩
def Factored (on : Bool) (n : ℤ × ℤ × ℤ) (r F : ℤ) : Prop := (IsUnsigned 20 n.1 ∧ IsUnsigned 90 n.2.1 ∧ IsUnsigned 60 n.2.2 ∧ IsUnsigned 46 r ∧ IsUnsigned 20 F) ∧ (¬on → r = 0) ∧ n.1 ≤ F ∧ (on → n.1 = 0 ∧ r ^ 2 ≤ n.2.1 ∧ n.2.2 < (F + 1) * (r + 1))
theorem aid_plain {k F} (u : IsUnsigned 20 F) (h : 0 ≤ k ∧ k ≤ F) : ∃ r, Factored false (k, 0, 0) r F := ⟨0, ⟨⟨h.1, h.2.trans_lt u.2⟩, nil_unsigned _, nil_unsigned _, nil_unsigned _, u⟩, fun _ => rfl, h.2, nofun⟩
theorem aid_normed {e t F} (u : IsUnsigned 20 F) (h : FactorAtMost e t F) : ∃ r, Factored true (0, e, t) r F := let ⟨a, b, r, c, d⟩ := h; ⟨r, ⟨nil_unsigned _, a, b, c, u⟩, (absurd rfl ·), u.1, fun _ => ⟨rfl, d⟩⟩
def HeadScale.Arrays (n : ℕ) (N : HeadScale) : Prop := ∀ h < n, (∀ e < 128, IsUnsigned 22 (N.arrays.1 h e)) ∧ ∀ g < n, IsUnsigned 1 (N.arrays.2 h g)
theorem HeadScale.factored {n F} (u : IsUnsigned 20 F) : ∀ {N : HeadScale}, N.AtMost n F → (∃ r, Factored N.on N.nums r F) ∧ N.Arrays n
  | .Scale _, h => ⟨aid_plain u h, fun _ _ => ⟨fun _ _ => nil_unsigned _, fun _ _ => nil_unsigned _⟩⟩ | .HeadNorm .., h => ⟨aid_normed u h.1, h.2⟩
theorem OutScale.factored {b d n F} (u : IsUnsigned 20 F) : ∀ {N : OutScale}, N.AtMost b d n F → (∃ r, Factored N.on N.nums r F) ∧ ∀ c < d, ∀ i < n, IsSigned b (N.more.1 c i)
  | .Scale _, h => ⟨aid_plain u h, fun _ _ _ _ => nil_signed _⟩ | .OutNorm .., h => ⟨aid_normed u h.1, h.2⟩
section
variable (d h : ℕ) (N : HeadScale) (W : ℕ → ℕ → ℤ) (f s : ℕ → ℤ) (F often σ ρ ℓ : ℤ)
def Headed (b M r : ℤ) (least : ℕ → ℕ → ℤ) : Prop := let e (x : ℕ × ℕ) := 64 * x.1 + x.2
  ((∀ c < 64, IsUnsigned 16 (s c)) ∧ (∀ p < 2, ∀ c < 64, IsUnsigned 19 (least p c)) ∧ IsUnsigned 1 b ∧ IsUnsigned 44 M ∧ IsUnsigned 40 r ∧ IsUnsigned 22 ℓ) ∧
  (∀ p < 2, ∀ c < 64, least p c ^ 2 ≤ 2 ^ 16 * N.arrays.2 h h * N.arrays.1 h (64 * p + c) ∧ 1449 * s c * M * ρ ≤ 32637 * 2 ^ 41 ∧
    if b = 1 then N.on ∧ 256 * N.nums.2.2 ≤ M * least p c ∧ s c * N.nums.2.2 ≤ r * least p c else s c ≠ 0 → F ≤ 256 ∧ 256 * σ ≤ M) ∧
  HasRadius (fun x z => (1 - b) * s x.2 * s z.2 * (often * gaugedInner gaugeOfThree d (W (e x)) (W (e z)) + f (e x) * f (e z))) r ∧ r * ρ < 2 ^ 23 * (ℓ - 10) ∧ (¬N.on → b = 0 ∧ ∀ p c, least p c = 0)
variable {d h N W f s F often σ ρ ℓ}
theorem headed_of {n} (t : N.Arrays n) (k : h < n) (H : HeadInBounds d h N W f s F often σ ρ ℓ) : ∃ x : ℤ × ℤ × ℤ × (ℕ → ℕ → ℤ), Headed d h N W f s F often σ ρ ℓ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  obtain ⟨l, M, r, a, b, c, e, ⟨_, T, u, v, rfl, R, z⟩ | ⟨p, R⟩⟩ := H
  · choose! y z using z
    exact ⟨(1, M, r, y), ⟨fun i j => (c i j).1, fun i j x o => (z i j x o).1, ⟨zero_le_one, one_lt_two⟩, a, b, l⟩, fun i j x o => ⟨(z i j x o).2.1, (c x o).2, (if_pos rfl).mpr ⟨rfl, (z i j x o).2.2⟩⟩, by simpa using R, e, (absurd rfl ·)⟩
  · exact ⟨(0, M, r, 0), ⟨fun i j => (c i j).1, fun _ _ _ _ => nil_unsigned _, nil_unsigned _, a, b, l⟩,
      fun i j x o => ⟨mul_nonneg (mul_nonneg (by norm_num) ((t h k).2 h k).1) ((t h k).1 _ (by omega)).1, (c x o).2, (if_neg zero_ne_one).mpr (p x o)⟩, by simpa using R, e, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
end
def Tiled (act : Mat ℤ) (x peak M η γ F : ℤ) : Prop := Typed (act ·) x M ∧ Bent (act ·) x M η γ F ∧ M * maxSum < 2 ^ 22 * peak
def Sized (peak M η γ F : ℤ) : Prop := IsSigned 22 η ∧ IsUnsigned 24 peak ∧ IsUnsigned 22 γ ∧ IsUnsigned 27 F ∧ IsUnsigned 24 M
theorem aid_tile {act x peak} (h : TileInBounds act x peak) : ∃ y : ℤ × ℤ × ℤ × ℤ, Sized peak y.1 y.2.1 y.2.2.1 y.2.2.2 ∧ Tiled act x peak y.1 y.2.1 y.2.2.1 y.2.2.2 :=
  let ⟨p, M, a, b⟩ := h; let ⟨t, η, γ, F, u, B⟩ := activation_iff.1 a; ⟨(M, η, γ, F), ⟨u.1, p, u.2.1, u.2.2, t.2.2.2.2.1, by have := t.2.2.2.2.2; unfold maxSum at this; omega⟩, t, B, b⟩
variable {A : Attention} {a : Layer} {L : Conditions.Wide.Layer} {k : String}
section
variable {d : ℕ} {N : HeadScale} {W : Cube ℤ} {f : ℕ → ℕ → ℤ} {s : Mat ℤ} {F often σ ρ : ℤ}
abbrev HeadedBy (a : Layer) (k : String) (d : ℕ) (N : HeadScale) (W : Cube ℤ) (f : ℕ → ℕ → ℤ) (s : Mat ℤ) (F often σ ρ : ℤ) (h y : ℕ) := let n := 2 * h + y
  Headed d n N (W n ·) (f n) (s n) F often σ ρ (a (k ++ "_length") [h, y]) (a (k ++ "_squared") [h, y]) (a (k ++ "_most") [h, y]) (a (k ++ "_reach") [h, y]) fun p c => a (k ++ "_least") [h, y, p, c]
theorem head_fit (t : N.Arrays A.heads) (H : ∀ h < A.heads / 2, ∀ y < 2, HeadedBy a k d N W f s F often σ ρ h y) : Fit (headed A a k N s) := by
  spread [Fit, headed]
  exact ⟨fun h i y j => (H h i y j).1.1, fun h i y j p _ c _ => (t _ (by omega)).1 _ (by omega), fun h i y j p _ c _ => (t _ (by omega)).2 _ (by omega), fun h i y j => (H h i y j).1.2.1, fun h i y j => (H h i y j).1.2.2.1,
    fun h i y j => (H h i y j).1.2.2.2.1, fun h i y j => (H h i y j).1.2.2.2.2.1, fun h i y j => (H h i y j).1.2.2.2.2.2⟩
theorem head_to {h y g} (lay : Laid (headed A a k N s) L.w) (i : h < A.heads / 2) (j : y < 2) (H : HeadedBy a k L.n N W f s (L.number (k ++ "_factor")) (L.number "often") (L.number "head_sum") (L.number "root") h y)
    (T : L.number (k ++ "_target") = N.nums.2.2) (on : N.on → L.switch k = 1) (first : ∀ p < 2, ∀ c < 64, g [h, y, p, c] = f (2 * h + y) (64 * p + c))
    (lines : ∀ p < 2, ∀ c < 64, ∀ j < 3, ∀ x < L.n, L.w k [h, y, p, c, j, x] = W (2 * h + y) (64 * p + c) (L.n * j + x)) : L.HeadFits k h y g := by
  have v := lay.in; spread [headed] at v; obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  simp only [Conditions.Wide.Layer.HeadFits, Conditions.Wide.Layer.words, T, v3 h i y j h i y j, v5 h i y j, v6 h i y j, v7 h i y j, v8 h i y j]
  refine ⟨fun x m => ?_, (HasRadius.congr fun x m z o => ?_).2 H.2.2.1, H.2.2.2.1⟩ <;> simp only [mem_product, mem_range] at *
  · rw [v1 h i y j _ m.2, v2 h i y j _ m.1 _ m.2, v4 h i y j _ m.1 _ m.2]
    refine (H.2.1 _ m.1 _ m.2).imp_right (.imp_right fun u => ?_); split_ifs at u ⊢; exacts [u.imp_left on, u]
  · rw [v1 h i y j _ m.2, v1 h i y j _ o.2, first _ m.1 _ m.2, first _ o.1 _ o.2, inner_eq (K := .finest) fun _ b _ c => ⟨lines _ m.1 _ m.2 _ b _ c, lines _ o.1 _ o.2 _ b _ c⟩]; rfl
end
variable {room T g : ℕ} {live : Bool} {scale loud : Vec ℤ} {act : Cube ℤ}
abbrev SizedBy (a : Layer) (k : String) (g : ℕ) := Sized (a (k ++ "peaks") [g]) (a (k ++ "curve") [g]) (a (k ++ "half_silu") [g]) (a (k ++ "grain") [g]) (a (k ++ "farthest") [g])
abbrev TiledBy (a : Layer) (k : String) (act : Cube ℤ) (scale : Vec ℤ) (g : ℕ) := Tiled (act g) (scale g) (a (k ++ "peaks") [g]) (a (k ++ "curve") [g]) (a (k ++ "half_silu") [g]) (a (k ++ "grain") [g]) (a (k ++ "farthest") [g])
theorem tiling_fit (h : ∀ g < T, SizedBy a k g ∧ IsUnsigned 11 (loud g) ∧ (IsUnsigned 7 (timesOf (scale g)) ∧ IsUnsigned 7 (scale g)) ∧ ∀ f < 3, ∀ j < 43, IsSigned 25 (act g f j)) : Fit (tiling a k room T live scale loud act) := by
  spread [Fit, tiling]
  exact ⟨fun g i => (h g i).2.2.2, fun g i => (h g i).1.1, fun g i => (h g i).2.2.1.1, fun g i => by split; exacts [(h g i).2.2.1.2, nil_unsigned _], fun g i => (h g i).2.1, fun g i => (h g i).1.2.1, fun g i => (h g i).1.2.2.1, fun g i => (h g i).1.2.2.2.1, fun g i => (h g i).1.2.2.2.2⟩
theorem group_to {x} {u : String → ℕ → ℕ → ℤ} (lay : Laid (tiling a k room T live scale loud act) L.w) (on : live) (i : g < T) (H : TiledBy a k act scale g)
    (lines : ∀ n ∈ ["gate", "up"], ∀ j < 128, gaugedInner gaugeOfTwo L.n (u n j) (u n j) ≤ L.number "inner_cap" ∧ ∀ b < 2, ∀ c < L.n, L.w (k ++ n) (x ++ [g, j] ++ [b, c]) = u n j (L.n * b + c)) : L.GroupFits k x g := by
  have v := lay.in; spread [tiling, on] at v; obtain ⟨v1, v2, v3, v4, -, v6, v7, v8, v9⟩ := v
  have c : ∀ j < 3, ∀ n < 43, L.w ("words/" ++ k ++ "silu") [g, j, n] = act g j n := by rw [String.append_assoc]; exact v1 g i
  obtain ⟨⟨t, p, q, r, -, s⟩, B, M⟩ := H
  refine ⟨(small_iff c).2 fun j m => (t j m).2, (bent_iff c).2 ?_, ?_, fun n m j o => (inner_eq (K := .fine) fun _ b _ c => ⟨(lines n m j o).2 _ b _ c, (lines n m j o).2 _ b _ c⟩).trans_le (lines n m j o).1⟩ <;>
    simp only [Conditions.Wide.Layer.words, String.append_assoc, v2 g i, v3 g i, v4 g i, v6 g i, v7 g i, v8 g i, v9 g i]
  exacts [⟨⟨(times_of p q r).2.2.2, q, s⟩, B⟩, M]
end KL.Eval.General
