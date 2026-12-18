-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRangeBf16.lean: a test for the range rules of bf16. -/
import KL.EvalBoundsBf16
import KL.EvalRunBf16
namespace KL.Eval.Bf16
open Finset
def isBf16 (x : ℚ) : Bool := let k := exponent x.den
  if x.num.natAbs ≤ 255 then k ≤ 133 else let z := x.num.natAbs.log2 - 7; x.den = 1 ∧ z ≤ 120 ∧ |x.num / 2 ^ z| ≤ 255 ∧ x.num = x.num / 2 ^ z * 2 ^ z
theorem isBf16_ok {x} (h : isBf16 x) : IsBf16 x := by
  unfold isBf16 at h; dsimp only at h; split at h <;> replace h := of_decide_eq_true h
  · refine ⟨x.num, -exponent x.den, by rw [abs_le]; omega, by omega, by omega, ?_⟩
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, show (2 : ℚ) ^ exponent x.den = x.den by exact_mod_cast (exponent_ok (by omega)).symm, Rat.num_div_den]
  · obtain ⟨d, z, m, e⟩ := h; generalize x.num.natAbs.log2 - 7 = k at *
    exact ⟨x.num / 2 ^ k, k, m, by omega, by omega, by rw [← Rat.coe_int_num_of_den_eq_one d, zpow_natCast]; exact_mod_cast e⟩
def all (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p
def spread (n : ℕ) (p : ℕ → Bool) : Bool := let x := rows n p; all n x
@[simp] theorem all_iff {n p} : all n p ↔ ∀ i < n, p i := by simp [all]
@[simp] theorem spread_iff {n p} : spread n p ↔ ∀ i < n, p i := by simp [spread]
def in₁ (n : ℕ) (w : Vec ℚ) : Bool := all n fun i => isBf16 (w i)
def in₂ (m n : ℕ) (w : Mat ℚ) : Bool := spread m fun i => in₁ n (w i)
def in₃ (k m n : ℕ) (w : Cube ℚ) : Bool := spread k fun i => have x := w i; all m fun j => in₁ n (x j)
theorem in₁_ok {n w} (h : in₁ n w) : InBf16₁ n w := fun i l => isBf16_ok (all_iff.1 h i l)
theorem in₂_ok {m n w} (h : in₂ m n w) : InBf16₂ m n w := fun i l => in₁_ok (spread_iff.1 h i l)
theorem in₃_ok {k m n w} (h : in₃ k m n w) : InBf16₃ k m n w := fun i l j o => in₁_ok (all_iff.1 (spread_iff.1 h i l) j o)
/-- Parts up to the top that add up to x: each time one of the two neighbours with 8 bits. Untrusted. -/
def parts (top : ℚ) (signed : Bool) : ℕ → ℚ → Option (List ℚ)
  | 0, x => if x = 0 then some [] else none
  | n + 1, x => let u : ℚ := 2 ^ max (Int.log 2 |x| - 7) (-133)
    (if signed then [⌊x / u⌋, ⌈x / u⌉] else [⌊x / u⌋]).findSome? fun m : ℤ => let p := max (-top) (min top (m * u)); (parts top signed n (x - p)).map (p :: ·)
def isSum (n : ℕ) (top : ℚ) (signed : Bool) (P : ℚ → Bool) (x : ℚ) : Bool :=
  (parts top signed n x).any fun l => all n (fun j => isBf16 (l.getD j 0) && P (l.getD j 0)) && x = ∑ j ∈ range n, l.getD j 0
theorem isSum_ok {n top s P x} {Q : ℚ → Prop} (h : isSum n top s P x) (k : ∀ y, P y → Q y) : IsSum n Q x := by
  obtain ⟨l, -, h⟩ := (Option.any_eq_true ..).1 h; simp only [Bool.and_eq_true, all_iff, decide_eq_true_eq] at h
  exact ⟨(l.getD · 0), fun j o => ⟨isBf16_ok (h.1 j o).1, k _ (h.1 j o).2⟩, h.2⟩
theorem multiple {b} {y : ℚ} (h : (y * 2 ^ b).den = 1) : IsMultiple b y := ⟨(y * 2 ^ b).num, by rw [Rat.coe_int_num_of_den_eq_one h]; field_simp⟩
def most : ℚ := 255 * 2 ^ 120
def isNumber (x : ℕ) : Bool := isSum 4 most false (fun y => 0 ≤ y ∧ (y * 2 ^ 64).den = 1) (x / 2 ^ 64)
theorem isNumber_ok {x} (h : isNumber x) : IsSum 4 (fun y => 0 ≤ y ∧ IsMultiple 64 y) (x / 2 ^ 64) := isSum_ok h fun _ k => (of_decide_eq_true k).imp_right multiple
def RMSNorm.ok (N : RMSNorm) (n B : ℕ) : Bool := in₁ n N.gain && (isNumber N.eps && decide (1 ≤ N.eps ∧ N.eps ≤ 2 ^ 64 * (B - 1) + 1)) && N.dim.all fun d => isNumber d && decide (2 ^ 64 ≤ d ∧ d ≤ 2 ^ 64 * B)
theorem RMSNorm.of_ok {N : RMSNorm} {n B} (h : N.ok n B) : N.InBounds n B := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true, ← mem_Icc] at h
  exact ⟨in₁_ok h.1.1, ⟨isNumber_ok h.1.2.1, h.1.2.2⟩, fun d m => (h.2 d m).imp_left isNumber_ok⟩
def tableOk (context : ℕ) (T : RotaryTable) : Bool := T.size = context && spread context fun t => have row := T t; all 64 fun i => isSum 2 7 true (|·| ≤ 7) (row i).1 && isSum 2 7 true (|·| ≤ 7) (row i).2
def Attention.ok (A : Attention) (d context : ℕ) : Bool := (in₃ A.heads 128 d A.q && in₃ A.kv_heads 128 d A.k && in₃ A.kv_heads 128 d A.v && in₃ d A.heads 128 A.o) &&
  (match A.kv_map with | none => 0 < A.kv_heads ∧ A.kv_heads ∣ A.heads | some map => map.size = A.heads ∧ ∀ h < A.heads, map h < A.kv_heads) &&
  match A.pos with | .secret q k => tableOk context q && tableOk context k | _ => true
theorem Attention.of_ok {A : Attention} {d context} (h : A.ok d context) : A.InBounds d context := by
  simp only [ok, Bool.and_eq_true] at h; obtain ⟨⟨⟨⟨⟨q, k⟩, v⟩, o⟩, m⟩, t⟩ := h
  refine ⟨⟨in₃_ok q, in₃_ok k, in₃_ok v, in₃_ok o⟩, by revert m; cases A.kv_map <;> exact of_decide_eq_true, fun q k e T m => ?_⟩
  rw [e] at t; simp only [Bool.and_eq_true] at t
  have : tableOk context T := by rcases List.mem_pair.1 m with rfl | rfl; exacts [t.1, t.2]
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq, spread_iff, all_iff] at this
  exact ⟨this.1, fun t l i o => (this.2 t l i o).imp (isSum_ok · fun _ => of_decide_eq_true) (isSum_ok · fun _ => of_decide_eq_true)⟩
def MLP.ok (M : MLP) (d : ℕ) : Bool := in₂ M.hidden d M.gate && in₂ M.hidden d M.up && in₂ d M.hidden M.down
theorem MLP.of_ok {M : MLP} {d} (h : M.ok d) : M.InBounds d := by simp only [ok, Bool.and_eq_true] at h; exact ⟨in₂_ok h.1.1, in₂_ok h.1.2, in₂_ok h.2⟩
def MoE.ok (E : MoE) (d : ℕ) : Bool := 0 < E.experts && in₂ E.experts d E.router && E.shared.ok d && all E.experts fun e => MLP.ok ⟨E.hidden, E.gate e, E.up e, E.down e⟩ d
theorem MoE.of_ok {E : MoE} {d} (h : E.ok d) : E.InBounds d := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, all_iff] at h; exact ⟨h.1.1.1, in₂_ok h.1.1.2, MLP.of_ok h.1.2, fun e l => MLP.of_ok (h.2 e l)⟩
def Conv.ok (C : Conv) (groups n d : ℕ) : Bool := in₃ groups n d C.proj && in₃ groups n 4 C.taps && in₂ groups n C.bias
theorem Conv.of_ok {C : Conv} {g n d} (h : C.ok g n d) : C.InBounds g n d := by simp only [ok, Bool.and_eq_true] at h; exact ⟨in₃_ok h.1.1, in₃_ok h.1.2, in₂_ok h.2⟩
def Mamba2.ok (M : Mamba2) (d : ℕ) : Bool := let n := M.heads / M.groups; let S := n * 64; let G := M.groups
  G ∣ M.heads && (M.norm.ok (G * S) S && M.norm.dim = none && 2 ^ 44 * S ≤ M.norm.eps) && (M.x.ok G S d && M.B.ok G 128 d && M.C.ok G 128 d) && (in₃ G S d M.z && in₃ G n d M.step && in₃ d G S M.out) &&
  (in₂ G n M.step_bias && in₂ G n M.skip) && all G fun g => all n fun h => |M.rate g h| ≤ 128 && isSum 4 128 true (fun y => |y| ≤ 128 ∧ (y * 2 ^ 20).den = 1) (M.rate g h)
theorem Mamba2.of_ok {M : Mamba2} {d} (h : M.ok d) : M.InBounds d := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, all_iff] at h; obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩ := h
  exact ⟨a, ⟨RMSNorm.of_ok b.1.1, b.1.2, b.2⟩, ⟨Conv.of_ok c.1.1, Conv.of_ok c.1.2, Conv.of_ok c.2⟩, ⟨in₃_ok e.1.1, in₃_ok e.1.2, in₃_ok e.2⟩, ⟨in₂_ok f.1, in₂_ok f.2⟩,
    fun i l j o => (g i l j o).imp_right (isSum_ok · fun _ k => (of_decide_eq_true k).imp_right multiple)⟩
def LatentMoE.ok (E : LatentMoE) (d maxExperts : ℕ) : Bool := decide (1 ≤ E.top_k ∧ E.top_k ≤ E.experts) && ([E.gain, E.shared_gain].all fun x => isBf16 (x / 2 ^ 64) && x < 2 ^ 120) &&
  (all E.experts fun e => isSum 4 most true (fun _ => true) (E.selection_bias e) && decide (E.experts < maxExperts → E.selection_bias e ≠ -1020 * 2 ^ 120)) &&
  (in₁ d E.latent_input_gain && in₁ d E.shared_input_gain) && (in₂ E.experts d E.router && in₂ E.latent d E.latent_in && in₂ d E.latent E.latent_out) &&
  (in₂ E.shared_hidden d E.shared_up && in₂ d E.shared_hidden E.shared_down) && in₃ E.experts E.hidden E.latent E.up && in₃ E.experts E.latent E.hidden E.down
theorem LatentMoE.of_ok {E : LatentMoE} {d n} (h : E.ok d n) : E.InBounds d n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, all_iff, List.all_eq_true, ← mem_Icc] at h; obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩, i⟩, j⟩ := h
  exact ⟨a, fun x m => (b x m).imp_left isBf16_ok, fun x l => (c x l).imp_left (isSum_ok · fun _ _ => trivial), ⟨in₁_ok e.1, in₁_ok e.2⟩, ⟨in₂_ok f.1.1, in₂_ok f.1.2, in₂_ok f.2⟩,
    ⟨in₂_ok g.1, in₂_ok g.2⟩, in₃_ok i, in₃_ok j⟩
def Sublayer.ok (E : Ends) (maxExperts : ℕ) : Sublayer → Bool
  | .attention A => A.ok E.d_model E.context | .mlp M => M.ok E.d_model | .moe M => M.ok E.d_model | .mamba2 M => M.ok E.d_model | .latentMoE M => M.ok E.d_model maxExperts
theorem Sublayer.of_ok {E n} : ∀ {s : Sublayer}, s.ok E n → s.InBounds E n
  | .attention _, h => Attention.of_ok h | .mlp _, h => MLP.of_ok h | .moe _, h => MoE.of_ok h | .mamba2 _, h => Mamba2.of_ok h | .latentMoE _, h => LatentMoE.of_ok h
def Ends.ok (E : Ends) (B : ℕ) : Bool := decide ((1 ≤ E.d_model ∧ E.d_model ≤ B) ∧ 1 ≤ E.used_tokens ∧ E.used_tokens ≤ E.vocab) && E.norm.ok E.d_model B && in₂ E.vocab E.d_model E.embedding && in₂ E.vocab E.d_model E.head &&
  spread E.vocab fun v => v < E.used_tokens || have row := E.head v; all E.d_model fun c => row c = 0
theorem Ends.of_ok {E : Ends} {B} (h : E.ok B) : E.InBounds B := by
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, spread_iff, all_iff, ← mem_Icc] at h
  exact ⟨h.1.1.1.1, RMSNorm.of_ok h.1.1.1.2, in₂_ok h.1.1.2, in₂_ok h.1.2, fun v m => (h.2 v (mem_Ico.1 m).2).resolve_left (mem_Ico.1 m).1.not_gt⟩
def layersOk (E : Ends) (B maxExperts : ℕ) (layers : List (List Block)) : Bool := E.ok B && layers.all fun layer =>
  layer.map (·.sublayer.mixes) ∈ [[true], [true, false]] && layer.all fun b => b.norm.ok E.d_model B && b.sublayer.ok E maxExperts
def inBounds (N : Network scheme) (B maxExperts : ℕ) : Bool := layersOk N.ends B maxExperts N.layers
/-- **A yes of the test gives the range rules.** -/
theorem inBounds_ok {N B n} (h : inBounds N B n) : InBounds N B n := by
  simp only [inBounds, layersOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨Ends.of_ok h.1, fun l m => ⟨(h.2 l m).1, fun b k => ((h.2 l m).2 b k).imp RMSNorm.of_ok Sublayer.of_ok⟩⟩
/-- ranges MEMBER B EXPERTS -/
def rangeMain : List String → IO UInt32
  | ["ranges", member, B, n] => do let (s, j) ← readJson member; pure (if inBounds (← IO.ofExcept (load s j)) B.toNat! n.toNat! then 0 else 1)
  | other => main other
end KL.Eval.Bf16
