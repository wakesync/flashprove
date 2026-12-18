-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberEnds.lean: the shared range rules of members against a class's words. -/
import KL.MemberClass
import KL.AllowClassCommon
import KL.EvalBoundsKit
namespace KL.Menu
open Finset Spec Eval Allow.ClassFormat Allow.ClassPositions
open Conditions (TurnsEvenly)

/-! ## Angles -/
def turnPower (z : ℤ × ℤ) (u : ℕ) : ℤ × ℤ := if z = 0 then 0 else powers z u
variable {z : ℤ × ℤ} {a : ℤ} {n : ℕ}
theorem spin_zero (x) : spin 46 x 0 = 0 ∧ spin 46 0 x = 0 := by simp [spin, Ints.round]
theorem turnPower_succ (u) : turnPower z (u + 1) = spin 46 (turnPower z u) z := by unfold turnPower; split; exacts [(spin_zero _).2.symm, rfl]
theorem turnPower_one : turnPower z 1 = z := by
  unfold turnPower; split; · exact .symm ‹_›
  simp only [powers, spin, Ints.round]; ext <;> dsimp only <;> omega
theorem turnPower_last : turnPower z 32 = powers z 32 := by unfold turnPower; split; exacts [by subst z; exact (spin_zero _).1.symm, rfl]
theorem angles_eq (t) : angles n z a t = spin 77 (starts a z (t / 32)) (turnPower z (t % 32)) := by
  have r (x y) : roundedProduct 46 x y = spin 46 x y ∧ roundedProduct 77 x y = spin 77 x y := by simp [roundedProduct, spin, Eval.round, Ints.round]
  have B (u) : walk (if z = 0 then 0 else (2 ^ 46, 0)) (fun _ b => roundedProduct 46 b z) u = turnPower z u := by
    induction u with | zero => rfl | succ u ih => rw [walk, ih, (r ..).1, turnPower_succ]
  have A (s) : walk (a, 0) (fun _ x => roundedProduct 46 x (powers z 32)) s = starts a z s := by induction s with | zero => rfl | succ u ih => rw [walk, ih, (r ..).1]; rfl
  simp only [angles, scan, vec, B, turnPower_last, A, (r ..).2]
theorem _root_.KL.Eval.RotationFits.sizes (h : RotationFits n z a) (pos : 0 < n) : (∀ u ≤ 32, Small (2 ^ 47 - 1) (turnPower z u)) ∧ ∀ s ≤ 256, Small (2 ^ 46 - 1) (starts a z s) := by
  obtain ⟨⟨a0, a1⟩, rfl | ⟨lo, u0, u1⟩, T⟩ := h
  · refine ⟨fun _ _ => by simp [turnPower, Small], fun | 0, _ => ⟨abs_le.2 (by simp only [starts]; omega), by simp [starts]⟩ | s + 1, _ => ?_⟩
    rw [starts, ← turnPower_last, turnPower, if_pos rfl, (spin_zero _).1]; simp [Small]
  have ne : z ≠ 0 := by rintro rfl; norm_num at u0
  have top : a ≤ 2 ^ 44 := by have : (angles n z a 0).1 < 2 ^ (14 - 1) := (T 0 pos).1.2; rw [angles_eq, turnPower, if_neg ne] at this; simp only [Nat.zero_div, starts, powers, spin, Ints.round] at this; omega
  have n : ‖whole z‖ ≤ 2 ^ 46 * (1 + 1 / 2 ^ 45) := by
    have : ‖whole z‖ ^ 2 = (z.1 ^ 2 + z.2 ^ 2 : ℤ) := by rw [Complex.sq_norm, show whole z = (z.1 : ℝ) + (z.2 : ℝ) * .I by simp [whole], Complex.normSq_add_mul_I]; push_cast; rfl
    have k : ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) - 2 ^ 92 < 2 ^ 48 := by exact_mod_cast u1
    exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have p := grow (y := powers z) (A := 2 ^ 46) (ε := 4) (N := 32) (by norm_num [whole, powers]) (fun _ => rfl) n (by norm_num) (by norm_num)
  have A : ‖whole (starts a z 0)‖ ≤ 2 ^ 44 := by simp only [whole, starts, Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast]; exact_mod_cast abs_le.2 (by omega)
  have s := grow (y := starts a z) (δ := 1 / 2 ^ 39) (ε := 64) (N := 256) A (fun _ => rfl) ((p 32 le_rfl).trans (by norm_num)) (by norm_num) (by norm_num)
  simp only [turnPower, if_neg ne]
  refine ⟨fun u m => small_of ((p u m).trans_lt ?_), fun u m => small_of ((s u m).trans_lt ?_)⟩ <;> (have := (Nat.cast_le (α := ℝ)).2 m; push_cast at this ⊢; linarith)
section
variable [Reach] {h : String} {w : Tensors} {l : List ℕ}
/-- The words and the table of the turn z at the amplitude a. -/
abbrev LaysTurn (h : String) (w : Tensors) (l : List ℕ) (z : ℤ × ℤ) (a : ℤ) : Prop := Lays h w l (turnPower z) (starts a z) (angles (32 * Reach.spans) z a)
theorem evenly_of (f : RotationFits (32 * Reach.spans) z a) (L : LaysTurn h w l z a) : TurnsEvenly w (h ++ "words/") l (32 * Reach.spans) := by
  have sp : 2 ≤ Reach.spans ∧ Reach.spans ≤ 256 := by rcases Reach.is with p | p <;> omega
  obtain ⟨B, A⟩ := f.sizes (by omega); obtain ⟨b, s, c, t⟩ := L
  have i {k x} (y : Small (2 ^ k - 1) x) : Inside k x := by have := abs_le.1 y.1; have := abs_le.1 y.2; unfold Inside; omega
  refine (evenly_iff ..).2 ?_; generalize pairOf h w = P at *
  simp only [Chain, List.cons_append, List.nil_append, s, b 0 (by omega), b 1 (by omega), b 31 le_rfl, c 0 (by omega), turnPower_one]
  refine ⟨⟨fun u m => b u (by omega) ▸ i (B u m.le), i (B _ le_rfl), fun u m => c u m ▸ i (A u (by omega))⟩, ?_, fun u m => by rw [b _ m, b _ m.le, turnPower_succ], turnPower_succ _,
    fun u m => by rw [c _ m, c _ (by omega), turnPower_last]; rfl, fun u m v k => by rw [t _ (by omega), c u m, b v (by omega), angles_eq, show (32 * u + v) / 32 = u by omega, show (32 * u + v) % 32 = v by omega]⟩
  obtain ⟨⟨a0, -⟩, rfl | ⟨lo, u0, u1⟩, -⟩ := f; · simpa [turnPower, starts]
  have ne : z ≠ 0 := by rintro rfl; norm_num at u0
  simp only [turnPower, if_neg ne, powers, starts, sq, and_true] at *; omega
theorem fits_of (E : TurnsEvenly w (h ++ "words/") l (32 * Reach.spans)) (T : ∀ t < 32 * Reach.spans, IsSigned 14 (pairOf h w "" (t :: l)).1 ∧ IsSigned 14 (pairOf h w "" (t :: l)).2) :
    let z := pairOf h w "within_" (1 :: l); let a := (pairOf h w "span_" (0 :: l)).1; RotationFits (32 * Reach.spans) z a ∧ LaysTurn h w l z a := by
  rw [evenly_iff] at E; unfold LaysTurn Lays; generalize pairOf h w = P at *; intro z a
  have sp : 2 ≤ Reach.spans := by rcases Reach.is with p | p <;> omega
  obtain ⟨⟨-, -, rA⟩, ⟨⟨b1, b2, a2⟩, loud, u0, u1⟩, sB, sS, sA, sT⟩ := E
  have top := (rA 0 (by omega)).1.2
  simp only [List.cons_append, List.nil_append] at b1 b2 a2 loud u0 u1 sB sS sA sT top
  have k : (z = 0 ∧ P "within_" (0 :: l) = 0) ∨ z ≠ 0 ∧ P "within_" (0 :: l) = (2 ^ 46, 0) := (mul_eq_zero.1 b1).imp
    (fun x => have y := Prod.ext (y := 0) x b2; ⟨(sB 0 (by omega)).trans (y ▸ (spin_zero _).2), y⟩) fun x => ⟨fun y => by rw [sub_eq_zero.1 x, show P "within_" (1 :: l) = 0 from y] at u0; norm_num at u0, Prod.ext (sub_eq_zero.1 x) b2⟩
  have B (u) (m : u ≤ 31) : P "within_" (u :: l) = turnPower z u := by
    induction u with | zero => exact k.elim (fun x => x.2.trans (if_pos x.1).symm) fun x => x.2.trans (if_neg x.1).symm | succ u ih => rw [sB u m, ih (by omega), turnPower_succ]
  have S : P "step_" l = turnPower z 32 := by rw [sS, B 31 le_rfl, turnPower_succ 31]
  have A (s) (m : s < Reach.spans) : P "span_" (s :: l) = starts a z s := by
    induction s with | zero => exact Prod.ext rfl a2 | succ s ih => rw [sA s m, ih (by omega), S, turnPower_last]; rfl
  have X (t) (m : t < 32 * Reach.spans) : P "" (t :: l) = angles (32 * Reach.spans) z a t := by
    rw [angles_eq, ← A _ (by omega), ← B _ (by omega), ← sT _ (by omega) _ (by omega), Nat.div_add_mod]
  refine ⟨⟨⟨?_, top⟩, k.imp (·.1) fun x => ?_, fun t m => X t m ▸ T t m⟩, B, S, A, X⟩
  · rcases k with x | x <;> rw [x.2] at loud <;> simp only [Prod.fst_zero] at loud <;> omega
  rw [x.2] at loud u0 u1; simp only [IsSigned, sq, z, a] at *; omega
end

/-! ## Ends -/
theorem sum_rows (f : ℕ → ℤ) (n) : ∀ b, ∑ c ∈ range (b * n), f c = ∑ j ∈ range b, ∑ c ∈ range n, f (n * j + c)
  | 0 => by simp | b + 1 => by rw [Nat.succ_mul, sum_range_add, sum_rows f n b, sum_range_succ, mul_comm]
theorem roots_some (h : n ≤ 8192) : RootsFit n 91 45 := by simp only [RootsFit, IsUnsigned]; omega
/-- The head's lines have byte after byte. -/
def Outer.of (depth width bytes : ℕ) (ω ρ τ κ gain : ℤ) (embedding head : ℕ → ℕ → ℤ) (unused : ℕ → Bool) : Outer := ⟨depth, width, bytes, ω, ρ, τ, κ, gain, embedding, fun v j c => head v (width * j + c), unused⟩
variable [Depth] {d b : ℕ} {ω ρ τ g Λ : ℤ} {x y u}
theorem _root_.KL.Eval.EndsFit.fits (E : EndsFit tokens n (b * n) x y u g Λ) (R : RootsFit n ω ρ) (t : IsUnsigned 14 τ) (deep : 0 < d ∧ d ≤ layers) (step : 512 ∣ n) : ∃ κ, (Outer.of d n b ω ρ τ κ g x y u).Fits Λ := by
  obtain ⟨m, gain, first, κ, cap, most, E⟩ := E; rw [mem_Icc] at m; obtain ⟨k, rfl⟩ := step
  refine ⟨κ, deep, ⟨show 0 < 512 * k by omega, show 512 * k ≤ _ by omega, k, rfl⟩, by simp only [List.forall_mem_cons]; exact ⟨R.1, R.2.1, t, cap, gain, nofun⟩, R.2.2, fun v hv => (E v hv).1,
    fun v hv => ⟨fun j (hj : j < b) c (hc : c < 512 * k) => (E v hv).2.1 _ (by nlinarith), (sum_rows (y v · ^ 2) ..).symm.trans_le (E v hv).2.2⟩, Bool.eq_false_iff.2 first, most⟩
variable {fs : List Family} {w : Tensors} {F : Family}
omit [Depth] in
theorem sum_head {f : ℕ → ℕ → ℤ} (le : b ≤ 3 ∧ n ≤ 8192) {v} (h : ∀ j < 3, ∀ c < 8192, w 0 "head/lines" [v, 8192 * j + c] = if j < b ∧ c < n then f j c else 0) : ∑ c ∈ range (3 * 8192), w 0 "head/lines" [v, c] ^ 2 = ∑ j ∈ range b, ∑ c ∈ range n, f j c ^ 2 := by
  rw [sum_rows, ← sum_subset (range_mono le.1) fun j hj m => sum_eq_zero fun c hc => by rw [h j (mem_range.1 hj) c (mem_range.1 hc), if_neg fun k => m (mem_range.2 k.1)]; rfl]
  refine sum_congr rfl fun j hj => ?_; rw [mem_range] at hj
  rw [← sum_subset (range_mono le.2) fun c hc m => by rw [h j (by omega) c (mem_range.1 hc), if_neg fun k => m (mem_range.2 k.2)]; rfl]
  exact sum_congr rfl fun c hc => by rw [mem_range] at hc; rw [h j (by omega) c (by omega), if_pos ⟨hj, hc⟩]
/-- For any reading of the ends. -/
theorem _root_.Allow.ClassFormat.Common.endsFit (A : Common fs w F d n) (a : ∀ v < tokens, (∀ c < n, x v c = w 0 "embedding/lines" [v, c]) ∧ (∀ j < F.head.length, ∀ c < n, y v (n * j + c) = w 0 "head/lines" [v, 8192 * j + c]) ∧ (u v = true ↔ w 0 "head/unused" [v] = 1)) :
    EndsFit tokens n (F.head.length * n) x y u (w 0 "model/gain" [0]) (F.squares.val (ofWeights w) fun _ => 0) ∧ RootsFit n (w 0 "model/wide" [0]) (w 0 "model/half_root" [0]) ∧ IsUnsigned 14 (w 0 "model/turn" [0]) := by
  obtain ⟨⟨nums, r⟩, emb, bits, past, u0, tok, lg⟩ := A.ends; obtain ⟨n0, le, ⟨k, hk⟩, -⟩ := A.width; have lb : F.head.length ≤ 3 := A.bytes.1
  replace le : n ≤ 8192 := le; replace hk : n = 512 * k := hk
  simp only [List.forall_mem_cons, String.reduceAppend] at nums r tok lg
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := nums
  refine ⟨⟨mem_Icc.2 (by omega), a5, fun z => by have := (a 0 tokens_le.1).2.2.1 z; omega, _, a4, lg.trans_eq (by norm_num), fun v hv => ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩⟩, ⟨a1, a2, r⟩, a3⟩
  · have := (emb v hv c (by omega)).1; rw [(a v hv).1 c hc]; norm_num at this ⊢; exact this
  · have j : c / n < F.head.length := Nat.div_lt_of_lt_mul (mul_comm n _ ▸ hc); have m := Nat.mod_lt c n0
    rw [← Nat.div_add_mod c n, (a v hv).2.1 _ j _ m]; exact bits [v, _] (.cons hv (.cons (by omega) .nil))
  obtain ⟨⟨p, q⟩, s⟩ := tok v hv
  rw [sum_head (f := fun j c => y v (n * j + c)) ⟨lb, le⟩ fun j hj c hc => by split; exacts [((a v hv).2.1 j (And.left ‹_›) c (And.right ‹_›)).symm, past v hv j hj c hc (by omega)]] at s
  refine (sum_rows (y v · ^ 2) ..).trans_le (s.trans ?_)
  split; · rw [(a v hv).2.2.1 ‹_›]; simp
  nlinarith [mul_nonneg a4.1 p]
variable {O : Outer}
theorem Has.allows (h : Has w .all O.tensors) (f : O.Fits Λ) (lb : O.bytes ≤ 3) : Conditions.AllowsEnds w tokens O.bytes O.width Λ := by
  have n := f.words; simp only [List.forall_mem_cons] at n
  have a := h.word (.head _); have b := h.word (.tail _ (.head _)); have c := h.word (k := "turn") (x := O.turn) (by simp); have k := h.word (k := "head_cap") (x := O.headCap) (by simp); have g := h.word (k := "gain") (x := O.gain) (by simp)
  simp only [Conditions.AllowsEnds, List.forall_mem_cons, a, b, c, k, g]
  refine ⟨⟨⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, n.2.2.2.2.1, nofun⟩, f.roots⟩, fun v hv c _ => ?_, fun l hl => ?_, fun v hv j _ c hc z => ((h.ends hv).2.1 j c hc).trans (if_neg (by omega)), by rw [(h.ends tokens_le.1).2.2, f.first]; rfl, fun v hv => ?_, f.logit.trans_eq (by norm_num)⟩
  · rw [(h.ends hv).1]; split
    · have := f.embedding v hv c ‹_›; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · norm_num
  · obtain ⟨v, c, rfl, hv, -⟩ := two hl
    rw [← Nat.div_add_mod c 8192, (h.ends hv).2.1 _ _ (by omega)]; split; exacts [(f.head v hv).1 _ (And.left ‹_›) _ (And.right ‹_›), by norm_num]
  rw [sum_head ⟨lb, f.width.2.1⟩ fun j _ => (h.ends hv).2.1 j, (h.ends hv).2.2]
  have := (f.head v hv).2; split_ifs at this ⊢ <;> simpa
theorem Outer.tiny (f : O.Fits Λ) : Tiny O.tensors := fun i k l => by
  have n := f.words; simp only [List.forall_mem_cons] at n
  have one (x) (h : |x| ≤ 2 ^ 44) : |lone' x l| ≤ 2 ^ 44 := by unfold lone'; split; exacts [h, by simp]
  have run (n) : |leading n l| ≤ 2 ^ 44 := by unfold leading; split <;> [split; skip] <;> simp
  suffices |O.tensors i k l| ≤ 2 ^ 44 by rw [prime_val]; omega
  have z : |(0 : ℤ)| ≤ 2 ^ 44 := by simp
  have c {p} [Decidable p] {x y : List ℕ → ℤ} (a : |x l| ≤ 2 ^ 44) (b : |y l| ≤ 2 ^ 44) : |(if p then x else y) l| ≤ 2 ^ 44 := by split <;> assumption
  refine c (c (one _ ?_) z) (c (run _) (c (run _) (c (run _) (c (one _ ?_) (c (one _ ?_) (c (one _ ?_) (c (one _ ?_) (c (one _ ?_) (c ?_ (c ?_ (c ?_ z)))))))))))
  iterate 6 exact abs_le.2 (by omega)
  all_goals split <;> [split; exact z] <;> [skip; exact z]
  · rename_i h; have := f.embedding _ h.1 _ h.2; exact abs_le.2 (by omega)
  · rename_i h; have := (f.head _ h.1).1 _ h.2.1 _ h.2.2; exact abs_le.2 (by omega)
  simp
end KL.Menu
