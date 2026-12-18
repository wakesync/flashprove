-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysMenuHybrid.lean: Super's family of a class is the meaning of a program. -/
import KL.SaysMenu
import KL.SaysHybrid
namespace KL.Says.Menu.Mixed
open Finset
open Spec (Tensors)
open KL.Super hiding Site stream caps
open KL.Super.Hybrid (Shape shapeOf family stream caps firstLeast across)
open Says.Hybrid (Numbers Stream normed closing takes squared marker)
open StatementLanguage hiding Model Layer
open KL.Ends (Model)
open KL.Menu (Depth depth layers)
open Nemotron (Layer)
/-- The format of KL/SaysHybrid, with a gain on the logits and one gain for the whole stream. -/
def rules : Rules := { Hybrid.rules with
  supports a := a.logitGain ∈ [.one, .scalar] ∧ Hybrid.supports { a with logitGain := .one, layers := [] } ∧ ∀ layer ∈ a.layers, ∀ b ∈ layer, b = Ints.block (b.parts.map (·.operation)) ∧ takes (b.parts.map (·.operation))
  leave a N site b r y := { Hybrid.rules.leave a N site b r y with V c := N.weights site ((closing b (N.finer site)).2 ++ "_keep") [0] * (r.step * r.x c) + (y.map (· c)).sum } }
section
variable [Z : Shape]
def mixing := Ints.block [.stateSpace (Hybrid.mixer ((Z.group + 1) * (Z.head + 1)) 64 (Z.group + 1) 128 4)]
def picked := Hybrid.routed (8 * (Z.expert + 1)) (Z.pick + 1) (Z.neuron + 1) 1024
def last (attends : Bool) := Ints.block (if attends then [.attention (Hybrid.heads ((Z.keyHead + 1) * (Z.query + 1)) (Z.keyHead + 1) 128)] else [.dense (squared (Z.shared + 1)), .experts picked])
/-- Experts go by card and place. -/
def counted (y : Layer) : Layer := fun key l => if key ∈ ["router_scale", "router", "bonus", "expert_scale", "up", "finer_up", "grade", "down"] then
  y (if key = "finer_up" then "up" else key) (l.headD 0 / (Z.expert + 1) :: l.headD 0 % (Z.expert + 1) :: l.tail) else y key l
omit Z in
theorem order {n a b : ℕ} {x y : ℤ} (ha : a < n) (hb : b < n) : n * x - a < n * y - b ↔ x < y ∨ x = y ∧ b < a := by
  rcases lt_trichotomy x y with k | rfl | k
  · exact iff_of_true (by nlinarith) (.inl k)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)
open Super.Hybrid.Experts in
theorem routes {f y r d} : Hybrid.dense Super.Hybrid.width (counted y) (squared (Z.shared + 1)) r d + Hybrid.experts Super.Hybrid.width f (counted y) picked r d = update f y r d := by
  have h : 0 < Z.expert + 1 ∧ Z.expert + 1 ≤ 64 := by have := Z.fits; omega
  let φ : ℕ ↪ ℕ := ⟨placed (Z.expert + 1), (StrictMono.injective fun _ _ => (placed_lt h).2)⟩
  have L : live = (range (8 * (Z.expert + 1))).map φ := by ext k; simp only [live, mem_filter, mem_map, mem_range, ← Nat.lt_succ_iff]; exact placed_iff h
  have P (e) : φ e / 64 = _ ∧ φ e % 64 = _ := placed_parts h e
  let k e := let l := [e / (Z.expert + 1), e % (Z.expert + 1)]; sigmoid.value (y "router_scale" l * Nemotron.line Super.Hybrid.width r.x (y "router") l) + 256 * y "bonus" l; let n := 8 * (Z.expert + 1)
  have c : chosen y r = ((range n).filter fun e => ((range n).filter fun e' => n * k e - e < n * k e' - e').card < Z.pick + 1).map φ := by
    have lt (e) (m : e ∈ range n) : φ e < 512 := ((placed_iff h).2 ⟨e, mem_range.1 m, rfl⟩).1
    rw [chosen, L, filter_map]; refine congrArg (map φ) (filter_congr fun e m => ?_)
    rw [Function.comp, filter_map, card_map, Nat.lt_succ_iff]
    exact iff_of_eq (congrArg (#· ≤ _) (filter_congr fun e' m' => .trans (by simp only [Function.comp, rank, score, P]; exact order (lt e m) (lt e' m')) (.trans (by rw [show φ e' < φ e ↔ _ from placed_lt h]) (order (mem_range.1 m) (mem_range.1 m')).symm)))
  rw [add_comm]; unfold update gathered down share; simp only [c, sum_map, neuron, score, P]
  have u (key) (m : key ∈ ["router_scale", "router", "bonus", "expert_scale", "grade", "down"]) : counted y key = fun l => y key (l.headD 0 / (Z.expert + 1) :: l.headD 0 % (Z.expert + 1) :: l.tail) := by revert key; simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩
  have v (key) (m : key ∈ ["latent", "routed_out", "shared_up", "shared_down", "shared_down_scale"]) : counted y key = y key := by revert key; simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
  have x : counted y (Experts.upKey f) = fun l => y "up" (l.headD 0 / (Z.expert + 1) :: l.headD 0 % (Z.expert + 1) :: l.tail) := by cases f <;> rfl
  simp (disch := decide) only [Hybrid.experts, Hybrid.dense, Hybrid.read, u, v, x]
  unfold latent shared Super.Hybrid.onStream
  dsimp only [picked, Hybrid.routed, squared, Option.getD_some, Nemotron.line, coded, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons, n, k]; rfl
variable {a : Architecture} {N : Numbers} {s : ℕ → Stream × Bool} {t : ℕ} {site : Site} {y : Layer} {f : Bool} (h : a.width = Super.Hybrid.width) (hf : N.finer site = f)
include h hf
theorem mixing_eq (e : N.groupEps = Z.least) (k : N.weights site = y) : let r := (normed <| s · |>.1)
    normed (rules.block a N site mixing s t).1 = Super.Hybrid.add (Super.Hybrid.mixer f) y (Mamba.last f) (r t) (Super.Hybrid.Mamba.update f y r t) := by
  simp only [Rules.block, rules, Hybrid.rules, mixing, Ints.block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, h, hf, e, k, Hybrid.stateSpace, Hybrid.mixer, Nat.mul_div_cancel_left _ Z.group.succ_pos]; cases f <;> rfl
theorem last_eq {b : Bool} (k : N.weights site = if b then y else counted y) : let r := (normed <| s · |>.1); normed (rules.block a N site (last b) s t).1 =
    if b then Super.Hybrid.add afterNarrow y "o" (r t) (Super.Hybrid.Attention.update y r t) else Super.Hybrid.add afterExperts y "shared_down" (r t) (Super.Hybrid.Experts.update f y (r t)) := by
  cases b <;> simp only [Rules.block, rules, Hybrid.rules, last, Ints.block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, h, hf, k, Bool.false_eq_true, if_false, if_true, routes,
    Hybrid.attention, Hybrid.heads, Nat.mul_div_cancel_left _ Z.keyHead.succ_pos] <;> rfl
end
attribute [local irreducible] KL.Menu.Mask.live
variable [Depth] (M : Model) (w : Tensors)
def blocks (i : ℕ) : List StatementLanguage.Block := letI := shapeOf w; let b := last (Hybrid.lit w (i + 1) "attention"); if Hybrid.lit w (i + 1) "through" then [b] else [mixing, b]
def program (y : Tensors) : Architecture := shape M w (blocks y)
def numbers (y : Tensors) : Numbers := let on (s : Site) := Hybrid.lit y (s.layer + 1); let mixes s := ¬on s "through" ∧ s.block = 0
  { ends M w with weights s := let x := y (256 + (s.layer + 1)); if mixes s ∨ on s "attention" then x else @counted (shapeOf y) x
                  finer s := on s (if mixes s then "wide" else "three_bytes"), firstEps := firstLeast y, groupEps := (shapeOf y).least }
variable {w}
theorem means {fs X G y B q low} (C : KL.Menu.Chosen fs w G) (S : Sees G w family y) (flat : KL.Menu.capped w = 0) : let M := classed fs X B q low; Means M w (rules.meaning (program M w y) (numbers M w y)) G := by
  intro M; rw [Means, S.x, S.code]; set a := program M w y; set N := numbers M w y; let Z := shapeOf y
  have wide : a.width = Super.Hybrid.width := S.wide.symm.trans (Super.Hybrid.width_is S.tidy).symm; have deep := C.deep.1
  have len : a.layers.length = depth w := by simp [a, program, shape]
  have at' (i) (h : i < depth w) : a.layers.getD i [] = blocks y i := layer_at h
  have flag (site b s t) : (rules.block a N site b s t).2 ↔ (s t).2 ∨ (site = ⟨0, 0⟩ ∧ (normed (s t).1).marker ≠ 0) ∨ (normed (rules.block a N site b s t).1).marker ≠ 0 := by simp [Rules.block, rules, Hybrid.rules]
  have all (l i) (h : i ≤ depth w) : (normed <| rules.before a N l i · |>.1) = stream y (M.embed w l) i ∧ ∀ t, ((rules.before a N l i t).2 ↔ i ≠ 0 ∧ ∃ j < i + 1, caps y (M.embed w l) j t ≠ 0) := by
    induction i with
    | zero => exact ⟨funext fun t => by rw [stream, across, ← wide]; rfl, by simp [Rules.before]⟩
    | succ i ih =>
      obtain ⟨e, f⟩ := ih (by omega)
      have z (t) : (∃ j < i + 1 + 1, caps y (M.embed w l) j t ≠ 0) ↔ ((rules.before a N l i t).2 ∨ i = 0 ∧ (stream y (M.embed w l) i t).marker ≠ 0) ∨ caps y (M.embed w l) (i + 1) t ≠ 0 := by
        rw [Nat.exists_lt_succ_right, f]; cases i <;> simp [caps]
      have v (k s t) (m : ¬(¬Hybrid.lit y (i + 1) "through" ∧ k = 0)) : normed (rules.block a N ⟨i, k⟩ (last (Hybrid.lit y (i + 1) "attention")) s t).1 = Super.Hybrid.closed y (i + 1) (normed <| s · |>.1) t :=
        last_eq wide (by simp only [N, numbers, m, if_false]) (by simp only [N, numbers, m, false_or])
      rw [Rules.before, at' i h, blocks]; simp only [z]; simp only [caps, stream, ← e]
      by_cases m : Hybrid.lit y (i + 1) "through" <;> simp only [m, if_true, if_false, Bool.false_eq_true, List.zipIdx, List.foldl, flag]
      · have u (r) : Super.Hybrid.mixed y (i + 1) r = r := funext fun _ => if_pos m
        simp only [u, v _ _ _ (by simp [m])]; exact ⟨trivial, fun t => by simp [or_assoc]⟩
      · have u (t) : normed (rules.block a N ⟨i, 0⟩ mixing (rules.before a N l i) t).1 = Super.Hybrid.mixed y (i + 1) (normed <| rules.before a N l i · |>.1) t :=
          (mixing_eq wide (by simp [N, numbers, m]) rfl (by simp [N, numbers, m])).trans (if_neg m).symm
        replace v t := v (0 + 1) (rules.block a N ⟨i, 0⟩ mixing (rules.before a N l i)) t (by simp)
        refine ⟨funext fun t => (v t).trans (by rw [funext u]), fun t => ?_⟩
        have p := u t ▸ marker _; have q := v t ▸ marker _
        simp only [u, v] at p q ⊢; simp [or_assoc, add_eq_zero_iff_of_nonneg p q, imp_iff_not_or]
  have form (s k) : ((normed s).x k : ℚ) = family.x.of ((normed s).code k) := by
    have r := Spec.spell_bit ((normed s).code k) 14; simp only [Spec.spell, zero_add] at r
    simp only [family, KL.Menu.Form.of, Spec.weigh_range, zero_add, r]; simp only [normed, Cut.row, Box.code, streamBox]; refine congrArg _ ?_; omega
  refine Rules.agrees (a := a) (fun i => (blocks y i).headD default) (fun i h => by rw [at' i (len ▸ h), blocks]; split <;> exact ⟨_, rfl⟩) fun l => ⟨fun v => ?_, fun i h => funext fun k => ?_, funext fun k => ?_, ?_⟩ <;> simp only [len] at *
  · rw [← logit_eq C (n := 3) (x := (stream y (M.embed w l) (depth w) (l.length - 1)).feature streamCode) flat le_rfl fun j k => ?_, ← (all l _ le_rfl).1]; rfl
    rw [S.input, S.code]; split; exact Super.Hybrid.form_is _ k (by omega)
    rw [KL.Menu.Family.input, if_neg (by exact Bool.false_ne_true), List.getD_eq_default _ _ (show 3 ≤ j by omega)]; rfl
  · exact (form ..).trans (congrArg (fun r : Row => ((family.x.of (r.code k) : ℤ) : ℚ)) (congrFun (all l i h.le).1 _))
  · exact (form ..).trans (congrArg (fun r : Row => ((family.x.of (r.code k) : ℤ) : ℚ)) (congrFun (all l _ le_rfl).1 _))
  · rw [(all l _ le_rfl).2, show M.Capped w l ↔ _ from capped_iff C, S.now, S.later]; simp only [family, Pi.zero_apply, ite_self, add_zero]
    exact and_congr_right fun _ => exists_congr fun j => ⟨fun h => ⟨by omega, by rw [if_pos (by omega)]; exact h.2⟩, fun h => by split_ifs at h; exacts [⟨by omega, h.2⟩, absurd rfl h.2]⟩
end KL.Says.Menu.Mixed
