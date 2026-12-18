-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralTo.lean: a layer of int_general in range has helper words that meet the family wide's conditions. -/
import KL.MemberGeneralAid
set_option maxRecDepth 20000
namespace KL.Eval.General
open Finset Allow.WideShared Conditions.Wide
open Conditions (hiddenPositions extraBits HasBits Unsigned)
variable {d m : ℕ} {A : Attention} {M : TiledMLP} {pick long : Bool} {ω η middle aside : ℤ} {turn : ℕ → ℤ} {a w : Ints.Layer} {sw : String → ℤ}
theorem in_range (f : Fit (entries d m A M pick a)) (k : Laid (entries d m A M pick a) w) : Allow.WideEq.Four w ∧ LayerInRange m w := by
  have s q u := (laid_ones a (List.forall_mem_append.1 f).1 (List.forall_mem_append.1 k).1 q u).1
  have r := (List.forall_mem_append.1 (f.all k)).2
  refine ⟨fun q u => s q (List.mem_append_left _ u), fun q u => s q (List.mem_append_right _ u), ?_⟩
  spread [attending, feeding, headed, tiling, IsSigned, IsUnsigned] at r
  spread [Conditions.NeuronsInRange, HasBits, Unsigned, r, and_self]
theorem head_sum {P} {f : ℕ → ℤ} {g : ℕ → ℕ → ℕ → ℕ → ℤ} (h : ∀ i < P, ∀ y < 2, ∀ p < 2, ∀ c < 64, g i y p c = f (128 * (2 * i + y) + (64 * p + c))) :
    ∑ i ∈ range P, ∑ y ∈ range 2, ∑ p ∈ range 2, ∑ c ∈ range 64, g i y p c ^ 2 = ∑ i ∈ range (P * 2 * 128), f i ^ 2 := by
  rw [sum_split, sum_split]; refine sum_congr rfl fun i u => sum_congr rfl fun y v => ?_; rw [sum_split 2 64]
  exact sum_congr rfl fun p x => sum_congr rfl fun c z => by rw [h i (mem_range.1 u) y (mem_range.1 v) p (mem_range.1 x) c (mem_range.1 z)]
theorem tile_sum {T} {f : ℕ → ℤ} {g : ℕ → ℕ → ℤ} (h : ∀ i < T, ∀ j < 128, g i j = f (128 * i + j)) : ∑ i ∈ range T, ∑ j ∈ range 128, g i j ^ 2 = ∑ i ∈ range (T * 128), f i ^ 2 := by
  rw [sum_split]; exact sum_congr rfl fun p x => sum_congr rfl fun c z => by rw [h p (mem_range.1 x) c (mem_range.1 z)]
theorem beside {n α} (s : 0 ≤ aside) : ∀ {N : OutScale}, (∀ e T S p, N = .OutNorm e T S p → ∃ x l, p = some x ∧ IsUnsigned 22 x ∧ IsUnsigned 16 l ∧ ShortRows d n (S ·) l ∧ x * l * α ≤ aside) →
    ∃ l, IsUnsigned 22 N.more.2 ∧ IsUnsigned 16 l ∧ (N.on → ShortRows d n (N.more.1 ·) l) ∧ (N.on.toNat : ℤ) * N.more.2 * l * α ≤ aside ∧ (¬N.on → l = 0)
  | .Scale _, _ => ⟨0, nil_unsigned _, nil_unsigned _, nofun, by simpa, fun _ => rfl⟩
  | .OutNorm .., h => by obtain ⟨x, l, rfl, p, q, r, u⟩ := h _ _ _ _ rfl; exact ⟨l, p, q, fun _ => r, by simpa [OutScale.on, OutScale.more], (absurd rfl ·)⟩
/-- ExpertsInBounds behind its helpers. -/
def Routed (M : TiledMLP) (d : ℕ) (ω κ : ℤ) (a : Ints.Layer) : Prop := let R := M.router; let x := R.routing_coefs; let μ (r : ℕ) (σ π : ℤ) := x 0 r + x 1 r * σ + x 2 r * π; let n := M.expert_tiles * 128
  (ω ≤ 136 ∧ R.logit_offset ≤ 2 ^ 41 ∧ (a "flat" [] = 0 ∨ R.sigmoid_rank_weight = 0 ∧ ∀ e < M.experts, R.selection_bias e = 0)) ∧
  (∀ e < M.experts, (∀ c < d, IsSigned 16 (R.proj e c)) ∧ R.logit_bias e ≤ 2 ^ 42 ∧ 2048 * R.sigmoid_rank_weight + R.selection_bias e ≤ 16382) ∧
  (∀ r < 8, μ r (2 ^ 11) (2 ^ 23) < 2 ^ 24 ∧ x 3 r + 2 ^ 23 * (M.experts * x 4 r + 8 * x 6 r) + x 5 r * ∑ s ∈ range 8, μ s (2 ^ 11) (2 ^ 23) < 2 ^ 56 ∧ 1 ≤ x 3 r + x 4 r + x 5 r * μ 0 0 (a "flat" []) ∧
    ∀ σ ∈ [0, 2 ^ 11], ∀ π ∈ [0, 2 ^ 23], 2 ^ 32 * μ r σ π ≤ a "largest" [r] * (x 3 r + (x 4 r + if r < 2 then x 6 r else 0) * π + x 5 r * μ r σ π)) ∧
  (∀ g < M.expert_tiles, TiledBy a "routed_" M.expert_act M.expert_gate_scale g) ∧ 128 * ∑ g ∈ range M.expert_tiles, (M.expert_tile_scale g * a "routed_peaks" [g]) ^ 2 ≤ a "loudest" [] ^ 2 ∧
  ∀ e < M.experts, ShortRows d n (M.expert_down e ·) (a "routed_down_line" []) ∧ ∀ i < n, ShortCodedRow gaugeOfTwo d κ (M.expert_gate e i) ∧ ShortCodedRow gaugeOfTwo d κ (M.expert_up e i) ∧ ∀ c < d, IsSigned 10 (M.expert_down e c i)
def ahead (l : List (String × (List ℕ → ℤ))) (a : Ints.Layer) : Ints.Layer := fun k => (l.lookup k).getD (a k)
macro "looked" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [ahead, List.lookup, String.reduceBEq, String.reduceAppend, Option.getD_some, Option.getD_none, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, List.cons_append, List.nil_append] $[$loc]?)
def tileAids (k : String) (peak : ℕ → ℤ) (y : ℕ → ℤ × ℤ × ℤ × ℤ) : List (String × (List ℕ → ℤ)) :=
  [(k ++ "peaks", (peak <| ·.headD 0)), (k ++ "curve", fun l => (y (l.headD 0)).1), (k ++ "half_silu", fun l => (y (l.headD 0)).2.1), (k ++ "grain", fun l => (y (l.headD 0)).2.2.1), (k ++ "farthest", fun l => (y (l.headD 0)).2.2.2)]
theorem routed_of {κ routed} (r : 0 ≤ routed) (h : M.top_k ≠ 0 → M.ExpertsInBounds d ω κ routed) : ∃ a : Ints.Layer, (IsUnsigned 1 (a "flat" []) ∧ IsUnsigned 40 (a "loudest" []) ∧ IsUnsigned 28 (a "routed_down_line" []) ∧
    (∀ r < 8, IsUnsigned 16 (a "largest" [r])) ∧ ∀ g < M.expert_tiles, SizedBy a "routed_" g) ∧ (M.top_k ≠ 0 → Routed M d ω κ a) ∧
    ((decide (M.top_k ≠ 0)).toNat : ℤ) * a "routed_down_line" [] * (∑ r ∈ range 8, a "largest" [r]) * a "loudest" [] ≤ routed ∧ (M.top_k = 0 → a = 0) := by
  by_cases c : M.top_k = 0
  · exact ⟨0, ⟨nil_unsigned _, nil_unsigned _, nil_unsigned _, fun _ _ => nil_unsigned _, fun _ _ => ⟨nil_signed _, nil_unsigned _, nil_unsigned _, nil_unsigned _, nil_unsigned _⟩⟩, (absurd c ·), by simpa, fun _ => rfl⟩
  obtain ⟨⟨-, o⟩, line, loud, most, peak, a, b, ⟨l, E, flat, f, S⟩, T, p, X, u⟩ := h c
  choose! y Y using fun g i => aid_tile (T g i)
  refine ⟨ahead (tileAids "routed_" peak y ++ [("flat", fun _ => flat), ("loudest", fun _ => loud), ("routed_down_line", fun _ => line), ("largest", (most <| ·.headD 0))]) 0, ?_⟩
  simp only [Routed, SizedBy, TiledBy, tileAids]; looked
  exact ⟨⟨by rcases f with rfl | ⟨rfl, -⟩ <;> decide, b, a, fun r i => (S r i).1, fun g i => (Y g i).1⟩, fun _ => ⟨⟨o, l, f.imp_right (·.2)⟩, E, fun r i => (S r i).2, fun g i => (Y g i).2, p, X⟩, by simpa [c] using u, (absurd · c)⟩
abbrev viewed (d : ℕ) (A : Attention) (M : TiledMLP) (long : Bool) (ω η : ℤ) (turn : ℕ → ℤ) (w : Ints.Layer) (sw : String → ℤ) : Layer := ⟨w, sw, d, A.heads / 2, M.experts, M.expert_tiles, range M.dense_tiles, ω, η, turn, long⟩
theorem experts_to (k : Laid (feeding d M a) w) (c : M.top_k ≠ 0) (e : 8 ∣ M.experts) (R : Routed M d ω (w "words/inner_cap" [0]) a) (s : w "words/lift" [0] = M.router.logit_offset ∧ w "words/by_sigmoid" [0] = M.router.sigmoid_rank_weight ∧
    w "words/flat" [0] = a "flat" [] ∧ w "words/loudest" [0] = a "loudest" [] ∧ w "words/routed_down_line" [0] = a "routed_down_line" []) : (viewed d A M long ω η turn w sw).ExpertsFit := by
  obtain ⟨k, t⟩ := List.forall_mem_append.1 k; have v := Laid.in (List.forall_mem_append.1 k).1; have u := Laid.in t
  spread [if_neg c] at v; spread [tiling] at u
  obtain ⟨-, -, -, -, v1, v2, v3, -, v5, v6, v7, v8⟩ := v; obtain ⟨⟨o, l, f⟩, E, S, T, p, X⟩ := R
  simp only [Layer.ExpertsFit, Layer.SharesFit, Layer.number, Layer.words, String.reduceAppend, s]
  refine ⟨o, l, fun r i => ?_, f.imp_right fun z => ?_, ?_, fun x i => ?_⟩
  · rw [sum_congr rfl fun j n => by rw [v7 0 (by decide) j (mem_range.1 n), v7 1 (by decide) j (mem_range.1 n), v7 2 (by decide) j (mem_range.1 n)]]
    simp (disch := omega) only [v7, v8]; exact S r i
  · rw [z.1, zero_add]; exact sum_eq_zero fun x n => (v6 x (mem_range.1 n)).trans (z.2 _ (tenant_lt e (mem_range.1 n)))
  · rwa [sum_congr rfl fun g n => by rw [u.2.2.2.2.1 g (mem_range.1 n), u.2.2.2.2.2.1 g (mem_range.1 n)]]
  have j := tenant_lt e i
  refine ⟨v5 x i ▸ (E _ j).2.1, v6 x i ▸ (E _ j).2.2, fun g n => group_to (u := fun k j => (if k = "gate" then M.expert_gate else M.expert_up) (tenant M.experts x) (128 * g + j)) t (decide_eq_true c) n (T g n) ?_, fun c n => (tile_sum (v3 x i c n)).trans_le ((X _ j).1 c n)⟩
  spread [String.reduceEq]
  exact ⟨fun y z => ⟨((X _ j).2 _ (by omega)).1.2, v1 x i g n y z⟩, fun y z => ⟨((X _ j).2 _ (by omega)).2.1.2, v2 x i g n y z⟩⟩
def headAids (k : String) (ℓ : ℕ → ℤ) (x : ℕ → ℤ × ℤ × ℤ × (ℕ → ℕ → ℤ)) : List (String × (List ℕ → ℤ)) := let n (l : List ℕ) := 2 * l.getD 0 0 + l.getD 1 0
  [(k ++ "_length", (ℓ <| n ·)), (k ++ "_squared", fun l => (x (n l)).1), (k ++ "_most", fun l => (x (n l)).2.1), (k ++ "_reach", fun l => (x (n l)).2.2.1), (k ++ "_least", fun l => (x (n l)).2.2.2 (l.getD 2 0) (l.getD 3 0))]
theorem layer_to (rows : hiddenPositions long = m) (hA : A.InBounds d m ω η middle aside) (hM : M.InBounds d ω η middle aside) (s : 0 ≤ aside ∧ 0 ≤ ω) (two : 2 ∣ A.heads) (eight : 8 ∣ M.experts) (fixed : A.pv_shift = (if m = 1024 then 40 else 43) ∧ A.min_reciprocal = if m = 1024 then 0 else 18)
    (root : ∀ R ∈ A.pos, ∀ ρ, 0 ≤ ρ → R.ModulusAtMost m ρ → turn pick.toNat ≤ ρ) : ∃ a, let t := entries d m A M pick a
      (Fit t ∧ Quiet A M a) ∧ ∀ w (sw : String → ℤ), Laid t w → (∀ q ∈ switches A M, sw q.1 = q.2.toNat) → (viewed d A M long ω η turn w sw).Allowed := by
  subst rows
  obtain ⟨shift, least⟩ := fixed
  obtain ⟨-, κ, often, σ, peak, ρ, Fq, Fk, Fo, rt, line, ℓq, ℓk, U, sums, lines, ⟨nq, nk, pos⟩, H, ⟨r1, o1, o2, no, sec⟩, mid, mid', -, e1, e2, e3⟩ := hA
  obtain ⟨⟨-, -, t1, t2, t3, t4, t5⟩, κ', ℓ, F, rt', line', last, routed, pk, V, cap, T, lines', len, ⟨r2, dn, nd, sq⟩, ⟨r0, ex⟩, fin, fin', n1, n2, n3, g, cg, n4, L, n5, n6, n7, n8⟩ := hM
  spread [] at U V lines; obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := U; obtain ⟨v1, v2, v3, v4, v5, v6⟩ := V
  obtain ⟨⟨rq, fq⟩, aq⟩ := HeadScale.factored u5 nq; obtain ⟨⟨rk, fk⟩, ak⟩ := HeadScale.factored u6 nk; obtain ⟨⟨ro, fo⟩, ao⟩ := OutScale.factored u7 no; obtain ⟨⟨rd, fd⟩, ad⟩ := OutScale.factored v3 nd
  obtain ⟨l2, s1, s2, s3, s4, s5⟩ := beside s.1 sec; obtain ⟨b, ⟨b1, b2, b3, b4, b5⟩, b6, b7, b8⟩ := routed_of r0 ex
  choose! xq Xq using fun h i => headed_of aq i (H h i).1; choose! xk Xk using fun h i => headed_of ak i (H h i).2.1; choose! y Y using fun g i => aid_tile (T g i).1
  have m0 : 0 ≤ middle := le_trans (by have := s.2; have := u7.1; have := u9.1; have := u8.1; have := u3.1; positivity) mid
  have l0 : 0 ≤ last := le_trans (by have := s.1; have := s.2; have := v6.1; have := v3.1; have := v5.1; have := v2.1; positivity) fin
  obtain ⟨P, hP⟩ := two; have half : A.heads / 2 = P := by omega
  obtain ⟨a, ea⟩ : ∃ a, a = ahead ([("longest", L), ("root", ρ), ("peak", peak), ("middle", middle), ("end", last), ("cap", κ), ("inner_cap", κ'), ("often", often), ("head_sum", σ), ("h_length", ℓ), ("heads_root", rt), ("dense_root", rt'),
    ("o_line", line), ("second_o_line", l2), ("down_line", line'), ("q_root", rq), ("q_factor", Fq), ("k_root", rk), ("k_factor", Fk), ("o_root", ro), ("o_factor", Fo), ("down_root", rd), ("down_factor", F)].map (fun q => (q.1, fun _ => q.2)) ++
    headAids "q" ℓq xq ++ headAids "k" ℓk xk ++ tileAids "" pk y) b := ⟨_, rfl⟩
  simp only [headAids, tileAids] at ea
  have Hq h (i : h < A.heads / 2) z (j : z < 2) : HeadedBy a "q" d A.q_norm A.q 0 A.q_scale Fq often σ ρ h z := by simp only [HeadedBy, ea]; looked; exact Xq _ (by omega)
  have Hk h (i : h < A.heads / 2) z (j : z < 2) : HeadedBy a "k" d A.k_norm A.k (A.first_k ·) A.k_scale Fk often σ ρ h z := by simp only [HeadedBy, ea]; looked; exact Xk _ (by omega)
  have Z g (i : g < M.dense_tiles) : SizedBy a "" g ∧ TiledBy a "" M.act M.gate_scale g := by simp only [SizedBy, TiledBy, ea]; looked; exact Y g i
  have B : (∀ g < M.expert_tiles, SizedBy a "routed_" g) ∧ (M.top_k ≠ 0 → Routed M d ω κ' a) ∧ a "largest" = b "largest" ∧ (∀ g, a "peaks" [g] = pk g) ∧ ∀ h z, a "q_length" [h, z] = ℓq (2 * h + z) ∧ a "k_length" [h, z] = ℓk (2 * h + z) := by
    simp only [SizedBy, Routed, TiledBy, ea] at b5 b6 ⊢; looked at b5 b6 ⊢; exact ⟨b5, b6, by simp⟩
  have f1 : Fit (ones 1 (numbers A M) a) := fit_ones a <| by
    spread [Broad.singles, one_ne_zero, numbers, RMSNorm.words, further, ea, cg]; looked
    refine ⟨n1, n4, ⟨n5.1, by have := n5.2; omega⟩, n2, by split <;> decide, v6, s1, e1, e3, t1, t2, u4, ⟨u3.1, by have := u3.2; omega⟩, ⟨m0, by omega⟩, ⟨l0, by omega⟩, u1, v1, u2, ⟨by omega, by omega⟩, by split <;> decide, b1, v2, b2, u8, v4, u9, s2, v5, b3, ?_⟩
    simp only [fq.1, fk.1, fo.1, fd.1, and_self]
  have fit : Fit (entries d (hiddenPositions long) A M pick a) := by
    refine List.forall_mem_append.2 ⟨f1, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, head_fit aq Hq⟩, head_fit ak Hk⟩, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_,
      tiling_fit fun g i => have t := (Z g i).2.1; have u := times_of t.2.1 t.2.2.1 t.2.2.2.1; ⟨(Z g i).1, (T g i).2, ⟨u.1, u.2.1⟩, fun f j => (t.1 f j).1⟩⟩,
      tiling_fit fun g i => let ⟨p, ⟨_, x, u⟩, q⟩ := t5 g i; ⟨B.1 g i, p, ⟨(times_ok x u).1, (times_ok x u).2.1⟩, q⟩⟩⟩⟩ <;> spread []
    · have l h (i : h < A.heads / 2) z (j : z < 2) p (k : p < 2) c (n : c < 64) := lines (2 * h + z) (by omega) (64 * p + c) (by omega)
      exact ⟨fun h i z j p k c n => (l h i z j p k c n).1.1.1, fun h i z j p k c n => (l h i z j p k c n).1.2.1.1, fun h i z j p k c n => (l h i z j p k c n).1.2.2.1, fun h i z j p k c n => (l h i z j p k c n).2.1, fun h i z j p k c n => (l h i z j p k c n).2.2,
        fun x o h i z j p k c n => o1 x o _ (by omega), fun x o h i z j p k c n => ao x o _ (by omega), fun _ _ => by split <;> decide, fun _ _ _ _ => by split <;> decide, fun h i z j => (H _ (by omega)).2.2.1, fun h i z j => (H _ (by omega)).2.2.2.2.1⟩
    · have X e (i : e < if M.top_k = 0 then 0 else M.experts) : M.top_k ≠ 0 ∧ tenant M.experts e < M.experts := by split at i; exacts [by omega, ⟨‹_›, tenant_lt eight i⟩]
      have E e i := (B.2.1 (X e i).1).2.2.2.2.2 _ (X e i).2
      exact ⟨fun g i j k => (lines' _ (by omega)).1.1, fun g i j k => (lines' _ (by omega)).2.1.1, fun x o g i j k => (lines' _ (by omega)).2.2 x o, fun x o g i j k => ad x o _ (by omega),
        fun e n g i j k => ((E e n).2 _ (by omega)).1.1, fun e n g i j k => ((E e n).2 _ (by omega)).2.1.1, fun e n x o g i j k => ((E e n).2 _ (by omega)).2.2 x o, fun e n => ((B.2.1 (X e n).1).2.1 _ (X e n).2).1,
        fun e n => (t3 _ (tenant_lt eight n)).1, fun e n => (t3 _ (tenant_lt eight n)).2, t4, B.2.2.1 ▸ b4⟩
  refine ⟨a, ⟨fit, ?_, ?_, ?_, List.forall_mem_cons.2 ⟨fun u => ⟨?_, fun h i z j => (Hq h i z j).2.2.2.2 u⟩, List.forall_mem_singleton.2 fun u => ⟨?_, fun h i z j => (Hk h i z j).2.2.2.2 u⟩⟩⟩, fun w sw k lit => ?_⟩
  iterate 5 (spread [ea]; looked; first | exact fq.2.1 u | exact fk.2.1 u | exact fd.2.1 | exact fun u => ⟨fo.2.1 u, s5 u⟩ | exact fun u => by simp [b8 u])
  obtain ⟨k1, k2⟩ := List.forall_mem_append.1 k; obtain ⟨k2, k3⟩ := List.forall_mem_append.1 k2; obtain ⟨k2, kk⟩ := List.forall_mem_append.1 k2; obtain ⟨k2, kq⟩ := List.forall_mem_append.1 k2
  obtain ⟨k4, kt⟩ := List.forall_mem_append.1 (List.forall_mem_append.1 k3).1
  have S q u := (laid_ones a f1 k1 q u).2; have x := Laid.in k2; have z := Laid.in k4; have xq := Laid.in kq; have xk := Laid.in kk; have xt := Laid.in kt
  have S' := S; spread [Broad.singles, one_ne_zero, numbers, RMSNorm.words, further, cg] at S S'; looked at S'; simp only [ea] at S; looked at S
  spread [switches, headed, tiling, B.2.2] at x z lit xq xk xt
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := x; obtain ⟨z1, z2, z3, -, -, -, -, -, -, -, -, z4⟩ := z
  have on {c : Bool} : (c.toNat : ℤ) = 1 ↔ c := by cases c <;> simp
  refine ⟨(in_range fit k).2, fun _ _ _ => lit.1, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun u => ?_⟩
  · spread [Layer.FactorFits, Layer.number, Layer.words, S, lit, on]; exact ⟨fq.2.2, fk.2.2, fo.2.2, fd.2.2⟩
  · have N k : (viewed d A M long ω η turn w sw).number k = w ("words/" ++ k) [0] := rfl
    simp only [Layer.AttentionFits, N, Layer.words, String.reduceAppend, S, sum_range_succ, sum_range_zero, zero_add, x8 0 two_pos, x8 1 one_lt_two]
    refine ⟨⟨sums.1, sums.2.1, sums.2.2.1, sums.2.2.2.1, sums.2.2.2.2, u3.2⟩, ⟨by cases pick <;> cases A.pos <;> simp, ?_, fun c i u j => ?_⟩, fun h i z j => ?_⟩
    · revert root pos; cases A.pos; · simp
      intro root pos; have := root _ rfl _ u4.1 pos; cases pick <;> simpa using this
    · rw [x9 c i u j]; cases A.mask <;> simp only [Option.getD, reduceCtorEq, if_true, if_false] <;> split <;> omega
    obtain ⟨-, -, -, sc, -, lo, hi⟩ := H (2 * h + z) (by omega); have l p (k : p < 2) c (n : c < 64) := lines (2 * h + z) (by omega) (64 * p + c) (by omega)
    refine ⟨head_to kq i j (by simpa only [N, String.reduceAppend, S] using Hq h i z j) (by simp only [N, String.reduceAppend, S]) (by simp only [lit, on]; exact id) (fun _ _ _ _ => rfl) (x1 h i z j),
      head_to kk i j (by simpa only [N, String.reduceAppend, S] using Hk h i z j) (by simp only [N, String.reduceAppend, S]) (by simp only [lit, on]; exact id) (x4 h i z j) (x2 h i z j), ?_, ?_, ?_, ?_⟩
    · spread [HasBits]; exact ⟨fun p k c n => x4 h i z j p k c n ▸ (l p k c n).2.1, fun p k c n => x5 h i z j p k c n ▸ (l p k c n).2.2⟩
    · have c {key} {W : Cube ℤ} {p c} (x : ∀ j < 3, ∀ x < d, w key [h, z, p, c, j, x] = W (2 * h + z) (64 * p + c) (d * j + x)) := inner_eq (K := .finest) (u := [h, z, p, c]) (v := [h, z, p, c]) fun j a y b => And.intro (x j a y b) (x j a y b)
      spread []; exact ⟨fun p k y n => (c (x1 h i z j p k y n)).trans_le (l p k y n).1.1.2, fun p k y n => (c (x2 h i z j p k y n)).trans_le (l p k y n).1.2.1.2, fun p k y n => (c (x3 h i z j p k y n)).trans_le (l p k y n).1.2.2.2⟩
    · simp (disch := omega) only [x10, xq.2.2.2.2.2.2.2, xk.2.2.2.2.2.2.2]
      simpa only [sum_range_succ, sum_range_zero, zero_add, show 2 * h + z - (2 * h + z) % 2 = 2 * h by omega] using sc
    rw [x11 h i z j, show Ints.power 0 = exp 0 by decide +kernel]; rw [shift] at hi; rw [least] at lo
    cases long <;> norm_num [hiddenPositions, extraBits] at lo hi ⊢ <;> omega
  · simp only [Layer.NeuronsFit, Layer.number, Layer.words, String.reduceAppend, S]
    refine ⟨cap, fun g i => have i := mem_range.1 i; group_to (u := fun k j => (if k = "gate" then M.gate else M.up) (128 * g + j)) kt rfl i (Z g i).2 ?_, by rwa [sum_congr rfl fun g n => by rw [xt.2.2.2.2.2.1 g (mem_range.1 n)]]⟩
    spread [String.reduceEq, Layer.number, Layer.words, S]
    exact ⟨fun y u => ⟨(lines' _ (by omega)).1.2, z1 g i y u⟩, fun y u => ⟨(lines' _ (by omega)).2.1.2, z2 g i y u⟩⟩
  · simp only [Layer.LengthsFit, Conditions.NormTakes, Layer.number, Layer.words, String.reduceAppend, S, lit, on, card_range]
    rw [hP, mul_comm 2, ← half] at o2 s3
    refine ⟨⟨le_trans (by omega) r1, le_trans (by omega) r2⟩, ⟨fun c i => (head_sum (x6 c i)).trans_le (o2 c i), fun c i => (tile_sum fun g j y u => ?_).trans_le (dn c i)⟩, fun u c i => (head_sum (x7 c i)).trans_le (s3 u c i), ?_,
      ⟨mid, le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left s4 _) ?_) s.2) _) fin, mid', fin'⟩, e2, ⟨n3, n6, n5.2, n8⟩, n7⟩
    · simp only [z3 c i g j y u, xt.2.2.2.2.1 g j, show (128 * g + y) / 128 = g by omega]
    · revert sq; cases M.out_norm; exacts [fun _ => nofun, fun sq _ => (sq _ _ _ _ rfl).2]
    · rwa [sum_congr rfl fun r n => z4 r (mem_range.1 n)]
  · have c : M.top_k ≠ 0 := of_decide_eq_true (on.1 (lit.2.2.1.symm.trans u))
    exact experts_to k3 c eight (by simpa only [S] using B.2.1 c) (by simp only [S', and_self])
end KL.Eval.General
