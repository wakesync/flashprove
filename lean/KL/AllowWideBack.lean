-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideBack.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowWideRanges
/-! Weights that meet the plain conditions (KL/CondWide) are in the implementation's format. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Allow.WideEq
open KL KL.Spec KL.Ints KL.Broad Finset Function Allow.WideRooms
open KL.Nemotron (each vals_each update_other)
open Llama (pA cA member position)
open Sized (channel dense group told capped model)
open KL.Wide (yA partner apart keysApart)
open Conditions (Everywhere HasBits Unsigned IsSingle innerOver productBound HasRadius ActivationFits SmallCoefficients NormTakes)
open Allow.WideShared (FitAt single_word told_iff holds_iff ev_nil ev_cons innerG Gauged)
attribute [local instance] Llama.Dial.plain
variable [Reach] [Menu.Depth] {U : World} {i : ℕ} {e : Env}
theorem Fine.append {a b} (p : Fine U a) (q : Fine U b) : Fine U (a ++ b) := List.forall_mem_append.2 ⟨p, q⟩
theorem fine_easy {qs : List Room} (h : ∀ e, Ok e → At U e qs) (c : qs.all (fun q => !hard q.key) = true) : Fine U qs := fun q m e he => ⟨h e he q m, fun x => by simpa [x] using List.all_eq_true.1 c q m⟩
theorem fine_fit {qs : List Room} (h : ∀ e, Ok e → ∀ q ∈ qs, FitAt U e q) : Fine U qs := fun q m e he => ⟨(h e he q m).1, fun _ => (h e he q m).2⟩
theorem lt_top (he : Ok e) (v : Var) : e v < v.top + 1 := Nat.lt_succ_of_le (he v)
def IsRoot (A : ℕ × ℕ → ℕ × ℕ → ℤ) (r : ℤ) (R : ℕ × ℕ → ℕ × ℕ → ℤ) : Prop := ∀ x ∈ range 2 ×ˢ range 64, ∀ y ∈ range 2 ×ˢ range 64, (-2 ^ 40 ≤ R x y ∧ R x y < 3 * 2 ^ 40) ∧
  |(if x = y then r ^ 2 - 2048 * r else 0) - A x y - ∑ z ∈ range 2 ×ˢ range 64, R x z * R y z| ≤ 16 * r
noncomputable def someRoot (L : Conditions.Wide.Layer) (k : String) (h y : ℕ) := Classical.epsilon (IsRoot (matrix L k h y (firstOf L k)) (L.words (k ++ "_reach") [h, y]))
section
variable [Z : Shape]
theorem outer_to (S : Singles (U.weights i) i) {c b l} (h : ∀ e, NormTakes (U.weights i) c b 50 (Ex.val U l e)) : Fine U (outerRooms i c b l) := by
  refine Fine.append (a := (outerRooms i c b l).take 3) (b := (outerRooms i c b l).drop 3) (fine_easy (fun e _ q m => (outer_at S).2 (h e) q (List.mem_of_mem_take m)) (by computes)) (fine_fit fun e _ => List.forall_mem_singleton.2 ?_)
  have wd q m := single_word (S q (List.mem_append_left _ m)); have p := (S ("longest", 56) (by simp [Broad.singles])).1.1
  simp only [List.forall_mem_cons, String.reduceAppend] at wd p
  obtain ⟨h1, h2, h3, -⟩ := h e
  have : (2 : ℤ) ^ b * 2 ^ b ≤ 128 ^ ((2 * b + 6) / 7) := by rw [← pow_add, show (128 : ℤ) = 2 ^ 7 from rfl, ← pow_mul]; exact pow_le_pow_right₀ (by decide) (by omega)
  refine Allow.WideShared.fit_atMost ?_ ?_ <;> wv [wd]
  exacts [by linarith only [h2], by nlinarith only [this, h1, h3, p, sq_nonneg c, mul_self_nonneg (l.val U e)]]
variable (z : Z.ok) (b : Based boundData U) (S : Singles (U.weights (i + 1)) (i + 1)) (R : ∀ r ∈ ranges (i + 1), r.Holds (U.weights (i + 1))) (IR : Conditions.Wide.LayerInRange (Conditions.hiddenPositions Reach.long) (U.weights (i + 1)))
include z b S R IR
theorem bounds_to (aim : Z.aim = .whole) (ns : ∀ k ∈ normedKinds, (view U.weights (i + 1)).switch k = 0 ∨ (view U.weights (i + 1)).switch k = 1) (F : ∀ k ∈ normedKinds, (view U.weights (i + 1)).FactorFits k)
    (A : (view U.weights (i + 1)).AttentionFits) (N : (view U.weights (i + 1)).NeuronsFit) (L : (view U.weights (i + 1)).LengthsFit) : Fine U (bounds (i + 1)) := by
  obtain ⟨⟨m2, m3, m4, m17, m18, m10⟩, ⟨-, m6, m7⟩, A⟩ := A; obtain ⟨m5, G, hl⟩ := N; obtain ⟨⟨m11, m12⟩, -, -, -, ⟨m13, m14, m15, m16⟩, i1, o, m1⟩ := L
  have i2 : (view U.weights (i + 1)).number "middle" ^ 2 + (view U.weights (i + 1)).number "inner_eps" < (2 ^ 53 - 1) ^ 2 := by
    have a : 0 ≤ (view U.weights (i + 1)).number "middle" := (S ("middle", 56) (by simp [Broad.singles])).1.1
    have c : (view U.weights (i + 1)).number "inner_eps" < 2 ^ 90 := (S ("inner_eps", 90) (by simp [Broad.singles])).1.2
    have d := pow_le_pow_left₀ a m15 2
    linarith only [c, d, show (140185576636287 : ℤ) ^ 2 + 2 ^ 90 < (2 ^ 53 - 1) ^ 2 by norm_num]
  replace A e (he : Ok e) := A _ (lt_top he hA) _ (lt_top he yA); replace G e (he : Ok e) := G _ (mem_range.2 (lt_top he dense))
  have fit e (he : Ok e) : ∀ q ∈ Sized.siluRoom (i + 1) "" dense :: Sized.halfRooms (i + 1) "" dense, FitAt U e q :=
    List.forall_mem_cons.2 ⟨Allow.WideShared.silu_to rfl he (G e he).1, (Allow.WideShared.activation_to b rfl he (G e he).2.1 IR.2.2.2.1 ((he dense).trans_lt z.2.1)).1⟩
  rw [bounds_eq aim]
  refine ((((((fine_easy (fun e he => (misc_at S aim).2 ⟨m1, m2, m3, m4, m5, m6, m7 _ ((lt_top he (apart Reach.spans)).trans_eq (apart_size.trans Allow.ClassKind.spans_eq.symm)) _ (lt_top he keysApart), (A e he).2.2.2.2.1, (A e he).2.2.2.2.2.1, m10, m11, m12, m13, m14, m15, m16, m17, m18⟩) (by computes)).append
    (fine_easy (fun e he => floor_at.2 (A e he).2.2.2.2.2.2) (by unfold floorRooms Sized.floors; split <;> computes))).append (fine_easy (fun e _ => (number_at S).2 fun k m => (F k m).1) (by computes))).append
    (fine_easy (fun e he => List.forall_mem_flatMap.2 fun k m => (head_at S z he R m (ns k (List.mem_append_left ["o", "down"] m))).2 ?_) (by computes))).append (fine_easy (fun e _ => (inner_at S).2 ⟨i1, i2⟩) (by computes))).append
    (outer_to S fun e => ?_)).append (Fine.append (fine_fit fit) (fine_easy (fun e he => (List.forall_mem_append.1 ((peaks_at S).1.2 ⟨fun q m => (fit e he q m).1, (G e he).2.2.1, hl⟩)).2) (by computes)))
  · have x : (e pA, e cA) ∈ range 2 ×ˢ range 64 := mem_product.2 ⟨mem_range.2 (lt_top he pA), mem_range.2 (lt_top he cA)⟩
    rcases List.mem_pair.1 m with rfl | rfl; exacts [⟨(A e he).1.1 _ x, (A e he).1.2.2⟩, ⟨(A e he).2.1.1 _ x, (A e he).2.1.2.2⟩]
  · wordsOf S as wd; wv [wd]; exact o
theorem gauged_to {xs : List Lines} (g : (gauges (i + 1) xs).Hold U) {x} (m : x ∈ xs) (among : x ∈ blockLines ++ routedLines) (he : Ok e) :
    Gauged U (i + 1) x.key x.G 1 (x.axes.map e) ∧ (innerG x.G (U.weights (i + 1) x.key) (x.axes.map e) (x.axes.map e) ≤ U.weights (i + 1) x.cap [0] → FitAt U e (x.room (i + 1))) := by
  have k : (x.G = gaugeFinest ∨ x.G = gaugeFine) ∧ Allow.WideShared.Apart x.axes ∧ (x.cap = "words/cap" ∨ x.cap = "words/inner_cap") ∧ ∃ f ∈ [three, two], x.G.length = f.top + 1 ∧ Broad.bytes x.key (x.axes ++ [f, channel]) 8 ∈ ranges (i + 1) := by
    clear m; revert x; simp [blockLines, routedLines, Allow.WideShared.Apart, Broad.ranges, Broad.halfRanges, show gaugeFinest.length = 3 from rfl, show gaugeFine.length = 2 from rfl]
  obtain ⟨hG, ap, cap, f, -, hf, r⟩ := k
  have G : Gauged U (i + 1) x.key x.G 1 (x.axes.map e) := Allow.WideShared.gauge_exact (g := 1) b hG ap (fun e he => (g e he).zero _ (List.mem_map_of_mem m)) he nofun (.inr rfl) hf (R _ r)
  have c : word (U.weights (i + 1)) x.cap = U.weights (i + 1) x.cap [0] ∧ 0 ≤ U.weights (i + 1) x.cap [0] ∧ U.weights (i + 1) x.cap [0] < 2 ^ 44 := by
    have p := S ("cap", 44) (by simp [Broad.singles]); have q := S ("inner_cap", 44) (by simp [Broad.singles])
    rcases cap with c | c <;> rw [c]; exacts [⟨single_word p, p.1⟩, ⟨single_word q, q.1⟩]
  exact ⟨G, fun h => Allow.WideShared.cap_to (by omega) ap G (c.1 ▸ c.2) (.inr ⟨rfl, c.1 ▸ h⟩)⟩
theorem block_to (g : (gauges (i + 1) blockLines).Hold U) (A : (view U.weights (i + 1)).AttentionFits) (N : (view U.weights (i + 1)).NeuronsFit) (L : (view U.weights (i + 1)).LengthsFit)
    (root : ∀ k ∈ ["q", "k"], ∀ h y x x', let r := someRoot (view U.weights (i + 1)) k h y x x'; (-2 ^ 40 ≤ r ∧ r < 3 * 2 ^ 40) → Allow.WideShared.rootOf U (i + 1) k [h, y] x x' = r) :
    Fine U (inBlockRooms (i + 1)) ∧ Zeros U (blockZeros (i + 1)) := by
  obtain ⟨-, ⟨pick, -⟩, A0⟩ := A
  have A e (he : Ok e) := A0 _ (lt_top he hA) _ (lt_top he yA); have G e (he : Ok e) := N.2.1 _ (mem_range.2 (lt_top he dense))
  refine ⟨((fine_fit fun e he => List.forall_mem_flatMap.2 fun r m => ?_).append (fine_fit fun e he => List.forall_mem_map.2 fun x m => (gauged_to z b S R IR g m (List.mem_append_left _ m) he).2 ?_)).append
    (Fine.append (a := (blockRooms (i + 1)).take 2) (b := reachRooms (i + 1)) (fine_easy (fun e he => (lines_at S).1.2 ⟨L.2.1.1 _ (lt_top he channel), L.2.1.2 _ (lt_top he channel)⟩) (by computes))
      (fine_fit fun e he => List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun k m => ?_))),
    List.forall_mem_cons.2 ⟨fun e _ => (zeros_at S).1.trans (sub_eq_zero.2 pick), fun a m e he => (Allow.WideShared.activation_to b rfl he (G e he).2.1 IR.2.2.2.1 ((he dense).trans_lt z.2.1)).2 a m⟩⟩
  · have := firsts_iff.2 (fun h hh y hy => (A0 h hh y hy).2.2.1) r m _ (Ok.tops he _)
    rcases List.mem_pair.1 m with rfl | rfl <;> wv [FitAt] at this ⊢ <;> omega
  · have a k m := (A e he).2.2.2.1 k m _ (lt_top he pA) _ (lt_top he cA); have c k m := (G e he).2.2.2 k m _ (lt_top he member)
    rcases List.mem_append.1 m with m | m <;> obtain ⟨k, m', rfl⟩ := List.mem_map.1 m
    exacts [a k m', by have := c k m'; rwa [String.empty_append] at this]
  · have hr : IsRoot _ _ (someRoot (view U.weights (i + 1)) k (e hA) (e yA)) := Classical.epsilon_spec (by rcases List.mem_pair.1 m with rfl | rfl; exacts [(A e he).1.2.1, (A e he).2.1.2.1])
    have x : (e pA, e cA) ∈ range 2 ×ˢ range 64 := mem_product.2 ⟨mem_range.2 (lt_top he pA), mem_range.2 (lt_top he cA)⟩
    have y : (e pB, e cB) ∈ range 2 ×ˢ range 64 := mem_product.2 ⟨mem_range.2 (lt_top he pB), mem_range.2 (lt_top he cB)⟩
    have mem : (⟨k, "words/cap", gaugeFinest, Q⟩ : Lines) ∈ blockLines := List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_append_left ["v"] m, rfl⟩)
    have v := val_rest S m b he fun p hp c hc => by
      simpa using (gauged_to z b S R IR g mem (List.mem_append_left _ mem) ((he.update (v := pA) (Nat.le_of_lt_succ hp)).update (v := cA) (Nat.le_of_lt_succ hc))).1
    dsimp only at v
    rw [sum_congr rfl fun u mu => by rw [root k m _ _ _ _ (hr _ x u mu).1, root k m _ _ _ _ (hr _ y u mu).1]] at v
    have le := abs_le.1 (hr _ x _ y).2; rw [← v] at le
    have r : ((16 : Ex) * (headOf (i + 1) k).reach (i + 1)).val U e = 16 * (view U.weights (i + 1)).words (k ++ "_reach") [e hA, e yA] := by wv [Heads.reach, Conditions.Wide.Layer.words, String.append_assoc]
    have s : (view U.weights (i + 1)).words (k ++ "_reach") [e hA, e yA] ≤ 2 ^ 40 - 1 :=
      (R (Broad.words (k ++ "_reach") Broad.H 40) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, m, by simp⟩)))) _ (Ok.tops he _)).2
    refine List.forall_mem_cons.2 ⟨Allow.WideShared.fit_atMost ?_ ?_, List.forall_mem_singleton.2 (Allow.WideShared.fit_atMost ?_ ?_)⟩ <;> simp only [r, Ex.val_sub, Ex.val_zero] <;> clear * - le s <;> simp only [headOf] at le <;> omega
theorem routed_to (aim : Z.aim = .whole) (g : (gauges (i + 1) routedLines).Hold U) (E : (view U.weights (i + 1)).ExpertsFit) (ω : 0 ≤ U.weights 0 "model/wide" [0]) (eight : 7 ≤ Z.e) :
    Fine U [routedLine (i + 1)] ∧ Fine U (routedLines.map (·.room (i + 1))) ∧ Fine U (shareRooms (i + 1)) ∧ Zeros U (flatZeros (i + 1)) := by
  obtain ⟨w, lift, sh, flat, loud, X⟩ := E
  replace X e (he : Ok e) := X _ (lt_top he expert); have G e (he : Ok e) := (X e he).2.2.1 _ (lt_top he group)
  have act e (he : Ok e) := Allow.WideShared.activation_to (g := group) b rfl he (G e he).2.1 IR.2.2.2.2 ((he group).trans_lt z.2.2.1)
  have fit e (he : Ok e) : ∀ q ∈ Sized.siluRoom (i + 1) "routed_" group :: Sized.halfRooms (i + 1) "routed_" group, FitAt U e q := List.forall_mem_cons.2 ⟨Allow.WideShared.silu_to rfl he (G e he).1, (act e he).1⟩
  refine ⟨fine_easy (fun e he => (lines_at S).2.2.2 ((X e he).2.2.2 _ (lt_top he channel))) (by computes), fine_fit fun e he => List.forall_mem_map.2 fun x m => (gauged_to z b S R IR g m (List.mem_append_right _ m) he).2 ?_, ?_,
    List.forall_mem_cons.2 ⟨fun e _ => (zeros_at S).2.trans (mul_eq_zero.2 flat), fun a m e he => (act e he).2 a m⟩⟩
  · have c k m := (G e he).2.2.2 k m _ (lt_top he member)
    rcases List.mem_pair.1 m with rfl | rfl; exacts [c "gate" (by simp), c "up" (by simp)]
  rw [share_eq]
  refine (fine_easy (fun e he => (share_at S aim).2 ?_) (by computes)).append (Fine.append (fine_fit fit) (fine_easy (fun e he => (List.forall_mem_append.1 ((peaks_at S).2.2 ⟨fun q m => (fit e he q m).1, (G e he).2.2.1, loud⟩)).2) (by computes)))
  obtain ⟨a1, a2, a3, a⟩ := sh _ (lt_top he rank)
  exact ⟨(X e he).1, lift, (X e he).2.1, a1, a2, a3, a _ (.head _) _ (.head _), a _ (.head _) _ (.tail _ (.head _)), a _ (.tail _ (.head _)) _ (.head _), a _ (.tail _ (.head _)) _ (.tail _ (.head _)),
    by dsimp only at w ⊢; nlinarith only [w, ω], by dsimp only; omega⟩
theorem normed_to {k} (m : k ∈ normedKinds) (u : (view U.weights (i + 1)).switch k = 1) (F : (view U.weights (i + 1)).FactorFits k) (A : (view U.weights (i + 1)).AttentionFits) (L : (view U.weights (i + 1)).LengthsFit) (ω : 0 ≤ (view U.weights (i + 1)).ω ∧ (view U.weights (i + 1)).ω ≤ 2 ^ 8) : Fine U (normRooms (i + 1) k) := by
  have s k n (m : (k, n) ∈ Broad.singles (i + 1) := by simp [Broad.singles]) : 0 ≤ (view U.weights (i + 1)).number k ∧ (view U.weights (i + 1)).number k ≤ 2 ^ n - 1 := (S _ m).1.imp_right Int.le_sub_one_of_lt
  refine fine_easy (fun e _ => (norm_at S m).2 ⟨(F.2 u).2.1, (F.2 u).2.2, ?_, ?_⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> computes) <;> rintro rfl
  · have p := (mul_le_mul (s "second_o_line" 16).2 (mul_le_mul (s "heads_root" 8).2 (Int.le_sub_one_of_lt A.1.2.2.2.2.2) (s "peak" 22).1 (by decide)) (mul_nonneg (s "heads_root" 8).1 (s "peak" 22).1) (by decide))
    have q := mul_nonneg (s "second_o_line" 16).1 (mul_nonneg (s "heads_root" 8).1 (s "peak" 22).1)
    have d := pow_le_pow_left₀ (mul_nonneg ω.1 q) (mul_le_mul ω.2 p q (by decide)) 2
    exact ⟨p.trans (by norm_num), by rw [mul_assoc]; exact (add_le_add d (s "o_eps" 90).2).trans_lt (by norm_num)⟩
  · exact ⟨(mul_le_mul (mul_le_mul_of_nonneg_left (s "dense_root" 8).2 (by decide)) (s "h_length" 31).2 (s "h_length" 31).1 (by decide)).trans (by norm_num), L.2.2.2.1 u⟩
end
attribute [local irreducible] Menu.Mask.live
theorem format_to {w : Tensors} (T : family.Tidy w) (small : ∀ i k l, 2 * |w i k l| < prime) (O : Own w) : family.Format w := by
  refine format_of (root := fun i k l => someRoot (@view _ (shape i w) w i) (if k = "q/root" then "q" else "k") (l.getD 0 0) (l.getD 1 0) (l.getD 2 0, l.getD 3 0) (l.getD 4 0, l.getD 5 0)) T small fun U r i hi => ?_
  obtain rfl := r.weights; have b := r.based
  have tl {i} (S : Singles (U.weights i) i) q (m : q ∈ Broad.singles i) : (told i q).Hold U := (told_iff b (by revert q; unfold Broad.singles; split_ifs <;> decide)).2 (S q m)
  obtain _ | i := i
  · obtain ⟨S, R, last, use⟩ : Singles (U.weights 0) 0 ∧ (@view _ (shape 0 U.weights) U.weights 0).AllowedStart := O 0 hi
    let _ := shape 0 U.weights
    refine ⟨⟨tl S, start_iff.2 R⟩, fun a m e he => ?_, fun up => ?_, (absurd rfl ·), (absurd rfl ·), (absurd rfl ·), (absurd rfl ·)⟩
    · have m := List.mem_map_of_mem (f := (·.val U e)) m; rw [val_ties T he] at m
      have p : e piece ≤ 15 := he _; have l : e Wide.lane ≤ 31 := he _; have n : e Broad.run ≤ 15 := he _
      rcases List.mem_pair.1 m with m | m <;> rw [m]
      · exact sub_eq_zero.2 ((last _ (by omega)).trans (if_congr (by omega) (congrArg (U.weights 0 "words/last" [·]) (by omega)) rfl))
      · refine mul_eq_zero.2 ((T.lead 0 (Nat.zero_le _)).imp_right fun u => sub_eq_zero.2 ?_)
        rw [← Nat.sub_add_cancel T.width.2]; exact (use u.1).1
    obtain ⟨-, turn, o, fl⟩ := use up
    rw [start_eq rfl]
    exact (fine_easy (fun e he => (start_at S).2 ⟨fl, turn _ ((lt_top he position).trans_eq position_size) _ (lt_top he angles) _ (lt_top he yA) _ (lt_top he cA)⟩) (by computes)).append (outer_to S fun _ => o)
  obtain ⟨four, IR, inb, block, ex⟩ : Four (U.weights (i + 1)) ∧ (@view _ (shape (i + 1) U.weights) U.weights (i + 1)).Allowed := O (i + 1) hi
  obtain ⟨S, R0⟩ := (range_iff (i := i)).2 ⟨four, IR⟩
  have z := shape_ok (i + 1) U.weights; let _ := shape (i + 1) U.weights; have R := ranges_at z R0; have ns := (kind T hi (Nat.succ_ne_zero i)).2.2.2.2
  refine ⟨⟨tl S, R0⟩, List.forall_mem_flatMap.2 fun k m => ?_, fun up => have h := block up; bounds_to z b S R IR rfl ns h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun _ up g => have h := block up; block_to z b S R IR g h.2.1 h.2.2.1 h.2.2.2 fun k m h y x x' bd => ?_,
    fun _ u => fine_easy (fun e he => (lines_at S).2.1.2 (((block (inb "o" (by simp) u)).2.2.2.2.2.1 u) _ (lt_top he channel))) (by computes),
    fun _ u g => routed_to z b S R IR rfl g (ex u) (T.words _ (.head _)).1 ?_, fun _ k m u => have h := block (inb k m u); normed_to z b S R IR m u (h.1 k m) h.2.1 h.2.2.2 ⟨(T.words _ (.head _)).1, le_trans (T.words _ (.head _)).2.le (by norm_num)⟩⟩
  · have s : ("plain_" ++ k, 20) ∈ Broad.singles (i + 1) := List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, m, .head _⟩))
    have w := single_word (S _ s)
    simp only [List.forall_mem_cons, inBlock, Broad.single, Ex.val_sub, Ex.val_mul, Broad.val_switch, val_wordOf, w]
    rcases ns k m with u | u; · simp [u]
    have p : family.on (i + 1) U.weights "block" = 1 := inb k m u
    have q : U.weights (i + 1) ("words/" ++ ("plain_" ++ k)) [0] = 0 := (((block p).1 k m).2 u).1
    simp [u, p, q]
  · rcases List.mem_pair.1 m with rfl | rfl
    exacts [r.root (k := "q/root") (l := [h, y, x.1, x.2, x'.1, x'.2]) (Nat.lt_succ_of_le hi) (by simp) bd, r.root (k := "k/root") (l := [h, y, x.1, x.2, x'.1, x'.2]) (Nat.lt_succ_of_le hi) (by simp) bd]
  · have p : 0 < expertMask.live U.weights := T.needs i hi ("experts", expertMask) (List.mem_append_right _ (.head _)) u
    have d : 8 ∣ expertMask.live U.weights := (T.masks 0 (Nat.zero_le _) expertMask (.tail _ (.tail _ (.head _)))).1
    change 7 ≤ expertMask.live U.weights - 1; omega
end Allow.WideEq
