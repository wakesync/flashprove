-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHybridRead.lean: the bounds of a block that is read from a layer's tensors are the format's conditions on them. -/
import KL.MemberHybridSame
import KL.ReadHybrid
import KL.AllowHybridFormat
namespace KL.Eval.Hybrid
open Finset Allow.HybridFormat
open Conditions (Everywhere)
open Conditions.Hybrid (Lengths ShortLines squared AllowsHeads AllowsAttention AllowsExperts Sizes)
open Nemotron (Layer)
def numbered (s l : List ℕ) : ℕ := (s.zip l).foldl (fun a x => a * x.1 + x.2) 0
/-- p counts the places within the sizes s. -/
structure Counts (n : ℕ) (s : List ℕ) (p : ℕ → List ℕ) : Prop where
  all : ∀ P, (∀ c < n, P (p c)) ↔ Everywhere s P
  sum : ∀ w l, ∑ c ∈ range n, w (l ++ p c) * w (l ++ p c) = squared w s l
  back : ∀ c < n, numbered s (p c) = c
variable {n m : ℕ} {s s' : List ℕ} {p q : ℕ → List ℕ}
theorem every_append {P} : ∀ {s}, Everywhere (s ++ s') P ↔ Everywhere s fun l => Everywhere s' fun l' => P (l ++ l')
  | [] => by simp [every_nil]
  | _ :: s => by simp only [List.cons_append, every_cons]; exact forall₂_congr fun _ _ => every_append
theorem squared_snoc (w) : ∀ s l, squared w (s ++ [m]) l = ∑ j ∈ range m, squared (fun x => w (x ++ [j])) s l
  | [], _ => rfl
  | _ :: s, l => by simp only [List.cons_append, squared, squared_snoc w s]; exact sum_comm
theorem Counts.inside (h : Counts n s p) : ∀ c < n, List.Forall₂ (· < ·) (p c) s := (h.all _).2 fun _ => id
theorem Counts.none : Counts 1 [] fun _ => [] := ⟨by simp [every_nil], by simp [squared, sq], by simp [numbered]⟩
theorem Counts.one : Counts n [n] ([·]) := ⟨by simp [every_nil, every_cons], by simp [squared, sq], by simp [numbered]⟩
theorem sum_split (f : ℕ → ℕ → ℤ) : ∀ n, ∑ c ∈ range (n * m), f (c / m) (c % m) = ∑ a ∈ range n, ∑ b ∈ range m, f a b
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_split f n, sum_range_succ]; congr 1
    exact sum_congr rfl fun b k => by have := mem_range.1 k; rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl
theorem Counts.snoc (h : Counts n s p) (m) {k} (e : k = n * m := by ring) : Counts k (s ++ [m]) fun c => p (c / m) ++ [c % m] := by
  subst e
  have lt {c} (l : c < n * m) : c / m < n ∧ c % m < m := ⟨Nat.div_lt_of_lt_mul (mul_comm n m ▸ l), Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt l))⟩
  refine ⟨fun P => ?_, fun w l => ?_, fun c l => ?_⟩
  · simp only [every_append, ← h.all, ← Counts.one.all]
    refine ⟨fun a x u y v => ?_, fun a c l => a _ (lt l).1 _ (lt l).2⟩
    have := a (m * x + y) (by have := Nat.mul_le_mul_left m u; rw [Nat.mul_succ, mul_comm m n] at this; omega)
    rwa [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt v, Nat.mod_eq_of_lt v] at this
  · rw [squared_snoc, sum_split fun a b => w (l ++ (p a ++ [b])) * w (l ++ (p a ++ [b])), sum_comm]; simp only [← h.sum, List.append_assoc]
  rw [numbered, List.zip_append (h.inside _ (lt l).1).length_eq.symm, List.foldl_append]; exact (congrArg (· * m + c % m) (h.back _ (lt l).1)).trans (Nat.div_add_mod' ..)
theorem Counts.two (n m) {k} (e : k = n * m := by ring) : Counts k [n, m] fun c => [c / m, c % m] := Counts.one.snoc m e
theorem Counts.three (n m k) {j} (e : j = n * m * k := by ring) : Counts j [n, m, k] fun c => [c / k / m, c / k % m, c % k] := (Counts.two n m rfl).snoc k e
theorem short_iff (a : Counts n s p) (b : Counts m s' q) {W : Mat ℤ} {w} (e : ∀ r k, W r k = w (p r ++ q k)) {k B x y} :
    ShortRows k n m W B x y ↔ Everywhere (s ++ s') (w · ∈ bytes k) ∧ Lengths w s s' x (y * B ^ 2) := by
  simp only [ShortRows, AllIn, dot, e, every_append, Lengths, ← a.all, ← b.all, b.sum, forall_and]
variable {v : Layer} {key : String}
theorem lines_iff (a : Counts n s p) {k B x y} : ShortRows k n m (lines v key n m p) B x y ↔ Everywhere (s ++ [m]) (v key · ∈ bytes k) ∧ Lengths (v key) s [m] x (y * B ^ 2) := short_iff a .one fun _ _ => rfl
theorem coded_iff (a : Counts n s p) {k B x y b b'} : ShortRows k n (b * m) (codedLines v key n b' m p) B x y ↔ Everywhere (s ++ [b, m]) (v key · ∈ bytes k) ∧ Lengths (v key) s [b, m] x (y * B ^ 2) :=
  short_iff a (.two b m) fun _ _ => congrArg (v key) (List.append_assoc ..)
theorem words_iff (a : Counts n s p) {S} : AllIn S n (words v key n p) ↔ Everywhere s (v key · ∈ S) := a.all (v key · ∈ S)
theorem taps_in {t : ℤ} {w : List ℕ → ℤ} (h : Everywhere s fun l => ∑ a ∈ range 4, |w (l ++ [a])| ≤ t) (le : t ≤ 32000) : Everywhere (s ++ [4]) (w · ∈ bytes 2) := every_append.2 fun l k => (Counts.one.all _).1 fun a u => by
  have := abs_le.1 ((single_le_sum (f := fun a => |w (l ++ [a])|) (fun _ _ => abs_nonneg _) (mem_range.2 u)).trans (h l k)); simp only [bytes, InBytes, Set.mem_setOf_eq]; omega

/-- A tensor's key, its sizes in three runs, and its range. -/
structure Form where
  (key : String) (first lines line : List ℕ) (ends : ℤ × ℤ)
abbrev Form.sizes (f : Form) := f.first ++ f.lines ++ f.line
def Form.range (f : Form) := Set.Icc f.ends.1 f.ends.2
def signed (k : ℕ) : ℤ × ℤ := (-128 * ((256 ^ k - 1) / 255), 127 * ((256 ^ k - 1) / 255))
def upTo (n : ℤ) : ℤ × ℤ := (-n, n)
theorem ends_are (k n) : Set.Icc (signed k).1 (signed k).2 = bytes k ∧ Set.Icc (upTo n).1 (upTo n).2 = within n := ⟨rfl, rfl⟩
variable (N : Sizes)
def closing (key : String) (most : ℤ) : List Form := [⟨key ++ "_keep", [], [8], [], upTo most⟩, ⟨key ++ "_least", [], [8], [], (0, 2 ^ 22)⟩]
def mambaForms (high : Bool) : List Form := let h := [N.groups, N.heads]; let c := [N.groups, N.heads, 64]; let g := [N.groups, 2, 128]; let F := [3, N.width]; let last := Super.Mamba.last high
  [⟨"x", [], c, F, signed 1⟩, ⟨"x_taps", [], c, [4], signed 2⟩, ⟨"x_bias", [], c, [], upTo 5000000⟩, ⟨"bc", [], g, F, signed 1⟩, ⟨"bc_taps", [], g, [4], signed 2⟩, ⟨"bc_bias", [], g, [], upTo (2 ^ 22)⟩,
   ⟨"step", [], h, F, signed 1⟩, ⟨"z", [], c, F, signed 1⟩, ⟨"step_scale", [], h, [], upTo 31⟩, ⟨"z_scale", [], c, [], upTo 64⟩, ⟨"floor", [], h, [], upTo 9⟩, ⟨"step_bias", [], h, [], signed 3⟩,
   ⟨"rate", [], h, [], signed 3⟩, ⟨"skip", [], h, [], signed 3⟩, ⟨last, [], [N.width], c, signed (if high then 3 else 2)⟩] ++ closing last (if high then 4096 else 256)
def attentionForms : List Form := let h := [N.queries, N.keyHeads, 128]; let k := [N.keyHeads, 128]
  [⟨"q", [], h, [3, N.width], signed 1⟩, ⟨"k", [], k, [N.width], signed 2⟩, ⟨"v", [], k, [N.width], signed 2⟩, ⟨"o", [], [N.width], h, signed 2⟩] ++ closing "o" 256
def moeForms (three : Bool) : List Form := let e := [8, N.experts]
  [⟨"router_scale", [], e, [], signed 1⟩, ⟨"expert_scale", [], e, [], upTo 640⟩, ⟨"shared_down_scale", [], [N.width], [], upTo 3900⟩, ⟨"bonus", [], e, [], upTo (2 ^ 22)⟩, ⟨"router", [], e, [N.width], signed 2⟩,
   ⟨"latent", [], [1024], [N.width], signed 2⟩, ⟨"routed_out", [], [N.width], [1024], signed 2⟩, ⟨"grade", [], e, [N.neurons], signed 1⟩, ⟨"shared_up", [], [N.shared], [3, N.width], signed 1⟩,
   ⟨"shared_down", [], [N.width], [N.shared], signed 2⟩, ⟨"up", e, [N.neurons], [if three then 3 else 2, 1024], signed 1⟩, ⟨"down", e, [5, 256], [N.neurons], signed 1⟩] ++ closing "shared_down" 256
/-- Keys whose ranges hold on live entries alone. -/
def loose : List String := ["x_bias", "bc_bias", "step_bias", "rate", "skip", "bonus", "out_least", "wide_out_least", "o_least", "shared_down_least"]
def Ranged (all : Bool) (l : List Form) (v : Layer) : Prop := ∀ f ∈ l, all ∨ f.key ∉ loose → Everywhere f.sizes (v f.key · ∈ f.range)
def Shut (v : Layer) (key : String) : Prop := ∀ j < 8, v (key ++ "_keep") [j] = v (key ++ "_keep") [0] ∧ v (key ++ "_least") [j] ∈ Set.Icc 0 (2 ^ 22)
variable {N} {far all : Bool} (alike : ∀ j < 8, v (key ++ "_keep") [j] = v (key ++ "_keep") [0])
theorem mem_within {x t : ℤ} : x ∈ within t ↔ |x| ≤ t := abs_le.symm
include alike
theorem closing_iff {most} (k : key ++ "_keep" ∉ loose) : AllIn (Set.Icc 0 (2 ^ 22)) 8 (words v (key ++ "_least") 8 ([·])) ∧ v (key ++ "_keep") [0] ∈ within most ↔ Ranged all (closing key most) v ∧ Shut v key := by
  simp only [Ranged, closing, List.forall_mem_cons, Form.sizes, List.nil_append, List.append_nil, ← Counts.one.all, k]
  exact ⟨fun ⟨a, b⟩ => ⟨⟨fun _ j u => alike j u ▸ b, fun _ => a, nofun⟩, fun j u => ⟨alike j u, a j u⟩⟩, fun ⟨a, b⟩ => ⟨fun j u => (b j u).2, a.1 (.inr not_false) 0 (by decide)⟩⟩
omit alike
theorem ranged_append {a b} : Ranged all (a ++ b) v ↔ Ranged all a v ∧ Ranged all b v := List.forall_mem_append
local macro "both" : tactic => `(tactic| (constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> with_reducible first | assumption | solve_by_elim))
theorem attention_read (alike : ∀ j < 8, v ("o" ++ "_keep") [j] = v ("o" ++ "_keep") [0]) (z : N.keyHeads ∈ Icc 1 32 ∧ ∃ k ∈ Icc 1 4, N.queries = 4 * k) :
    (closed v (.attention (attention N.width v N.keyHeads N.queries far)) "o").Held N.width far ↔ Ranged all (attentionForms N) v ∧ AllowsAttention N v ∧ Shut v "o" := by
  have h := Counts.three N.queries N.keyHeads 128 (j := 128 * (N.keyHeads * N.queries)); have k := Counts.two N.keyHeads 128 (k := 128 * N.keyHeads)
  have o := short_iff (W := (attention N.width v N.keyHeads N.queries far).out) (w := v "o") (.one (n := N.width)) h (fun _ _ => rfl) (k := 2) (B := 262144) (x := N.keyHeads * N.queries) (y := 96)
  have y : ∃ k ∈ Icc 1 4, N.keyHeads * N.queries = N.keyHeads * (4 * k) := by obtain ⟨-, k, a, e⟩ := z; exact ⟨k, a, by rw [e]⟩
  refine and_assoc.symm.trans ?_
  rw [attentionForms, ranged_append]; dsimp only [closed]; rw [closing_iff (all := all) alike (by decide +kernel)]
  simp only [attention] at o
  simp only [Attention.InBounds, attention, OnBytes, OnValues, o, coded_iff h, lines_iff k, z.1, y]
  simp [Ranged, Form.range, fun k => (ends_are k 0).1, fun n => (ends_are 0 n).2, loose, AllowsAttention, ShortLines, mul_comm N.keyHeads, -Set.mem_Icc]; both
theorem moe_read {three} (alike : ∀ j < 8, v ("shared_down" ++ "_keep") [j] = v ("shared_down" ++ "_keep") [0]) (z : N.experts ∈ Icc 1 64 ∧ 0 < N.picks ∧ N.neurons ∈ Icc 1 8192 ∧ ∃ k ∈ Icc 1 32, N.shared = 256 * k) :
    (closed v (.moe (moe N.width v N.experts N.picks N.neurons N.shared three)) "shared_down").Held N.width far ↔ Ranged all (moeForms N three) v ∧ AllowsExperts N three v ∧ Shut v "shared_down" := by
  have e := Counts.two 8 N.experts (k := 8 * N.experts)
  have cube {key s s' k x B} : (∀ c < 8 * N.experts, Everywhere (s ++ s') (fun l => v key (c / N.experts :: c % N.experts :: l) ∈ bytes k) ∧ Lengths (v key <| c / N.experts :: c % N.experts :: ·) s s' x B) ↔
      Everywhere ([8, N.experts] ++ (s ++ s')) (v key · ∈ bytes k) ∧ Lengths (v key) ([8, N.experts] ++ s) s' x B := by
    have this (a b) : ∀ s' l, squared (v key <| a :: b :: ·) s' l = squared (v key) s' (a :: b :: l) := fun s' => by induction s' with | nil => exact fun _ => rfl | cons _ _ ih => exact fun _ => sum_congr rfl fun _ _ => ih _
    simp only [Lengths, every_append (s := [8, N.experts]), ← e.all, forall_and, this]; rfl
  have up (c) := short_iff (W := (moe N.width v N.experts N.picks N.neurons N.shared three).up c) (w := (v "up" <| c / N.experts :: c % N.experts :: ·)) (.one (n := N.neurons)) (.two (if three then 3 else 2) 1024 rfl) (fun _ _ => rfl)
    (k := 1) (B := if three then 845 else 979) (x := 1) (y := 1)
  have down (c) := short_iff (W := (moe N.width v N.experts N.picks N.neurons N.shared three).down c) (w := (v "down" <| c / N.experts :: c % N.experts :: ·)) (.two 5 256 (k := 5 * (1024 / 4))) (.one (n := N.neurons)) (fun _ _ => rfl)
    (k := 1) (B := 4100) (x := 1) (y := 1)
  have y : 8 * N.experts ∈ Icc 1 512 ∧ N.shared ∈ Icc 1 8192 := by obtain ⟨a, -, -, k, b, c⟩ := z; simp only [mem_Icc] at *; omega
  have sh : (∀ d < N.width, v "shared_down_scale" [d] ∈ within 3900 ∧ AllIn (bytes 2) N.shared (lines v "shared_down" N.width N.shared ([·]) d) ∧
      N.shared * dot N.shared (lines v "shared_down" N.width N.shared ([·]) d) (lines v "shared_down" N.width N.shared ([·]) d) * v "shared_down_scale" [d] ^ 2 ≤ 5376 * 196608 ^ 2) ↔
      Everywhere [N.width] (v "shared_down_scale" · ∈ within 3900) ∧ Everywhere ([N.width] ++ [N.shared]) (v "shared_down" · ∈ bytes 2) ∧ ∀ c < N.width, N.shared * squared (v "shared_down") [N.shared] [c] * v "shared_down_scale" [c] ^ 2 ≤ 5376 * 196608 ^ 2 := by
    simp only [every_append, ← Counts.one.all, forall_and, ← Counts.one.sum]; rfl
  refine and_assoc.symm.trans ?_
  rw [moeForms, ranged_append]; dsimp only [closed]; rw [closing_iff (all := all) alike (by decide +kernel)]
  unfold MoE.InBounds; rw [forall₂_and]; erw [forall₂_congr fun c _ => up c]; simp only [moe] at down
  simp only [moe, down, OnBytes, OnValues, cube, coded_iff .one, lines_iff e, lines_iff .one, words_iff e, z.2.2.1, y]
  refine (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' sh))))).trans ?_
  have := z.2.1
  cases all <;> simp [Ranged, Form.range, fun k => (ends_are k 0).1, fun n => (ends_are 0 n).2, loose, AllowsExperts, ShortLines, mem_within, words, Nat.succ_le_iff, this, -Set.mem_Icc] <;> both
theorem mamba_read {high} (alike : ∀ j < 8, v (Super.Mamba.last high ++ "_keep") [j] = v (Super.Mamba.last high ++ "_keep") [0]) (z : (N.groups ∈ Icc 1 8 ∧ (far → N.groups = 8) ∧ ∃ k ∈ Icc 1 8, N.heads = 2 * k) ∧ N.ε ∈ Set.Ico (2 ^ 20) (2 ^ 33)) :
    (closed v (.mamba2 (mamba N.width v N.groups N.heads high far N.ε)) (Super.Mamba.last high)).Held N.width far ↔ Ranged all (mambaForms N high) v ∧ AllowsHeads N v ∧
      Lengths (v (Super.Mamba.last high)) [N.width] [N.groups, N.heads, 64] N.groups (8 * if high then 9955842 ^ 2 else 2 ^ 36) ∧ Shut v (Super.Mamba.last high) := by
  have h := Counts.two N.groups N.heads rfl; have c := Counts.three N.groups N.heads 64 (j := 64 * (N.groups * N.heads)); have g := Counts.three N.groups 2 128 (j := 256 * N.groups)
  have o := short_iff (W := (mamba N.width v N.groups N.heads high far N.ε).out) (w := v (Super.Mamba.last high)) (.one (n := N.width)) c (fun _ _ => rfl) (k := if high then 3 else 2) (B := if high then 9955842 else 262144) (x := N.groups) (y := 8)
  have y : ∃ k ∈ Icc 1 8, N.groups * N.heads = N.groups * (2 * k) := by obtain ⟨k, a, e⟩ := z.1.2.2; exact ⟨k, a, by rw [e]⟩
  have t1 := c.all fun l => ∑ a ∈ range 4, |v "x_taps" (l ++ [a])| ≤ 30400; have t2 := g.all fun l => ∑ a ∈ range 4, |v "bc_taps" (l ++ [a])| ≤ 30720
  have t3 := h.all fun l => v "step_scale" l ∈ within 31 ∧ v "floor" l ∈ Set.Icc 0 9 ∧ v "step_bias" l ∈ bytes 3 ∧ v "rate" l ∈ bytes 3 ∧ v "skip" l ∈ bytes 3 ∧ |v "skip" l| ≤ 32735 * 2 ^ (v "floor" l).toNat
  have fl : Everywhere [N.groups, N.heads] (v "floor" · ∈ Set.Icc 0 9) ↔ Everywhere [N.groups, N.heads] (0 ≤ v "floor" ·) ∧ Everywhere [N.groups, N.heads] (|v "floor" ·| ≤ 9) :=
    (forall₂_congr fun _ _ => by simp only [Set.mem_Icc, abs_le]; omega).trans every_and
  have i1 := taps_in (s := [N.groups, N.heads, 64]) (w := v "x_taps") (t := 30400) (le := by decide); have i2 := taps_in (s := [N.groups, 2, 128]) (w := v "bc_taps") (t := 30720) (le := by decide)
  refine and_assoc.symm.trans ?_
  rw [mambaForms, ranged_append]; dsimp only [closed]; rw [closing_iff (all := all) alike (by cases high <;> decide +kernel)]
  unfold Mamba2.InBounds; erw [o]
  simp only [Conv.InBounds, mamba, conv, OnBytes, coded_iff h, coded_iff c, coded_iff g, words_iff c, words_iff g, z.1.1, z.2, y]
  simp only [words, lines, String.reduceAppend, t1, t2, t3, every_and, fl, AllowsHeads, List.forall_mem_cons, show Set.Icc (-128 * 65793) (127 * 65793) = bytes 3 by ext; norm_num [bytes, InBytes]]
  cases high <;> cases all <;> simp [Ranged, Form.range, fun k => (ends_are k 0).1, fun n => (ends_are 0 n).2, loose, ShortLines, mem_within, Super.Mamba.last, Conditions.Everywhere.eq_1 _ fun _ => True, -Set.mem_Icc] at i1 i2 ⊢ <;> both
end KL.Eval.Hybrid
