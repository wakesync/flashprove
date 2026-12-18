-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysReachSuper.lean: Super's family of the class far is the meaning of a program. After SaysMenuHybrid and SaysMenuText. -/
import KL.SaysMenuText
import KL.SaysReachSuperFull
namespace KL.Says.Menu.Distant
open Finset
open Spec (Tensors)
open KL.Super hiding Site stream caps
open KL.Super.Hybrid (Shape firstLeast across)
open KL.Super.Hybrid.Far (shapeOf family stream caps)
open Says.Hybrid (Numbers Stream normed read marker)
open Mixed (mixing last counted routes)
open StatementLanguage hiding Model Layer
open KL.Ends (Model)
open KL.Menu (Depth depth layers)
open Nemotron (Layer near line)
namespace Far
export KL.Super.Hybrid.Far (closed width_is few whole_of switches counted)
end Far
def attention (width : ℕ) (w : Layer) (A : StatementLanguage.Attention) (r : ℕ → Row) (t d : ℕ) : ℤ :=
  let score g h j := ∑ c ∈ range A.size, clamp 9 11 (read width w (r t) "q" [h, g, c]) * clamp 18 12 (line width (r j).x (w "k") [g, c])
  let out g h c := near (finer t * (2 ^ 68 / (finer t * ∑ j ∈ range (t + 1), weight t (score g h) j)) * ∑ j ∈ range (t + 1), weight t (score g h) j * clamp 18 14 (line width (r j).x (w "v") [g, c])) 68
  ∑ h ∈ range (A.heads / A.keyHeads), ∑ g ∈ range A.keyHeads, line A.size (out g h) (w "o") [d, h, g]
/-- As in KL/SaysHybrid, with the decays, the walk and the weights of KL/ReachMambaF. -/
def stateSpace (width : ℕ) (finer : Bool) (w : Layer) (M : StatementLanguage.StateSpace) (eps : ℤ) (r : ℕ → Row) (t d : ℕ) : ℤ :=
  let conv key l t := ∑ a ∈ range M.taps, w (key ++ "_taps") (l ++ [a]) * (if M.taps - 1 ≤ t + a then read width w (r (t + a - (M.taps - 1))) key l else 0) + 2 ^ 12 * w (key ++ "_bias") l
  let x t g h c := (xSilu finer).value (conv "x" [g, h, c] t); let long t g s k := bcSilu.value (conv "bc" [g, s, k] t)
  let choice t g s := Shorter.choice ((if s = 0 then 16 else 1) * ∑ k ∈ range M.state, long t g s k * long t g s k); let bc t g s k := near (long t g s k * Shorter.factor (choice t g s)) 15
  let log g h t := logStep.value (w "step_scale" [g, h] * read width w (r t) "step" [g, h] + w "step_bias" [g, h])
  let token g h t : Super.Token := ⟨log g h t + (Shorter.exponent (choice t g 0) + 2 ^ 22 * 44), fading.value (log g h t + 16 * w "rate" [g, h]), Shorter.exponent (choice t g 1) - 2 ^ 22 * 22⟩
  let words g h := Low.walk (w "floor" [g, h]) (token g h); let gain g h := gaining.value ((words g h t).depth / 16 + (token g h t).lift)
  let scanned g h c := ∑ j ∈ range (t + 1), Low.reads (words g h) t j * ((∑ k ∈ range M.state, bc t g 1 k * bc j g 0 k) * x j g h c)
  let gated g h c := near (scanned g h c + 16 * (2 ^ 41 * w "skip" [g, h] / gain g h) * x t g h c) 34 * (zSilu finer).value (w "z_scale" [g, h, c] * read width w (r t) "z" [g, h, c])
  let length g h := near (root 6 (∑ c ∈ range M.size, gated g h c * gated g h c) * gain g h) 35; let members := M.heads / M.groups
  let unit g h := Gate.unit finer / root 0 (∑ h ∈ range members, length g h * length g h + eps) * gain g h
  ∑ g ∈ range M.groups, ∑ h ∈ range members, line M.size (fun c => near (gated g h c * if finer then unit g h / 2 ^ 45 else unit g h / 2 ^ 47 + 1) (Gate.cut finer)) (w (Mamba.last finer)) [d, g, h]
/-- The format of KL/SaysMenuHybrid, with segments of keys joined past the first chunk, and smaller decays and finer weights. -/
def rules : Rules := { Mixed.rules with part a N site k o r t := match o with | .attention A => attention a.width (N.weights site) A r t | .stateSpace M => stateSpace a.width (N.finer site) (N.weights site) M N.groupEps r t | o => Mixed.rules.part a N site k o r t }
section
variable [Z : Shape]
theorem attends {y r t} : attention Super.Hybrid.width y (Hybrid.heads ((Z.keyHead + 1) * (Z.query + 1)) (Z.keyHead + 1) 128) r t = Super.Hybrid.Far.Attention.update y r t := by
  have j (S V) : Super.Hybrid.Far.joined S V t = near (finer t * (2 ^ 68 / (finer t * ∑ j ∈ range (t + 1), weight t S j)) * ∑ j ∈ range (t + 1), weight t S j * V j) 68 := by
    simp only [Super.Hybrid.Far.joined, Reached.joined_eq, Pi.one_apply, mul_one]; rfl
  funext d; unfold Super.Hybrid.Far.Attention.update Super.Hybrid.Far.Attention.out
  simp only [attention, j, Hybrid.heads, Nat.mul_div_cancel_left _ Z.keyHead.succ_pos]; rfl
variable {a : Architecture} {N : Numbers} {s : ℕ → Stream × Bool} {t : ℕ} {site : Site} {y : Layer} {f : Bool} (h : a.width = Super.Hybrid.width) (hf : N.finer site = f)
include h hf
theorem mixing_eq (e : N.groupEps = Z.least) (k : N.weights site = y) : let r := (normed <| s · |>.1)
    normed (rules.block a N site mixing s t).1 = Super.Hybrid.add (Super.Hybrid.mixer f) y (Mamba.last f) (r t) (Super.Hybrid.Far.Mamba.update f y r t) := by
  simp only [Rules.block, rules, Mixed.rules, Hybrid.rules, mixing, Ints.block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, h, hf, e, k, stateSpace, Hybrid.mixer, Nat.mul_div_cancel_left _ Z.group.succ_pos]; cases f <;> rfl
theorem last_eq {b : Bool} (k : N.weights site = if b then y else counted y) : let r := (normed <| s · |>.1); normed (rules.block a N site (last b) s t).1 =
    if b then Super.Hybrid.add afterNarrow y "o" (r t) (Super.Hybrid.Far.Attention.update y r t) else Super.Hybrid.add afterExperts y "shared_down" (r t) (Super.Hybrid.Experts.update f y (r t)) := by
  cases b <;> simp only [Rules.block, rules, Mixed.rules, Hybrid.rules, last, Ints.block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, h, hf, k, Bool.false_eq_true, if_false, if_true, routes, attends] <;> rfl
end
attribute [local irreducible] KL.Menu.Mask.live
variable [Depth] [KL.Reach.Deal] (M : Model) (w : Tensors)
omit [Depth] [KL.Reach.Deal] in
def blocks (i : ℕ) : List StatementLanguage.Block := letI := shapeOf w; let b := last (Hybrid.lit w (i + 1) "attention"); if Hybrid.lit w (i + 1) "through" then [b] else [mixing, b]
omit [KL.Reach.Deal] in
def program (y : Tensors) : Architecture := shape M w (blocks y)
omit [KL.Reach.Deal] in
def numbers (y : Tensors) : Numbers := let on (s : Site) := Hybrid.lit y (s.layer + 1); let mixes s := ¬on s "through" ∧ s.block = 0
  { ends M w with weights s := let x := y (256 + (s.layer + 1)); if mixes s ∨ on s "attention" then x else @counted (shapeOf y) x
                  finer s := on s (if mixes s then "wide" else "three_bytes"), firstEps := firstLeast y, groupEps := (shapeOf y).least }
variable {w}
theorem means {fs X G y B q low} (C : KL.Menu.Chosen fs w G) (S : Sees G w family y) (flat : KL.Menu.capped w = 0) : let M := classed fs X B q low; Means M w (rules.meaning (program M w y) (numbers M w y)) G := by
  intro M; rw [Means, S.x, S.code]; set a := program M w y; set N := numbers M w y; let Z := shapeOf y
  have wide : a.width = Super.Hybrid.width := S.wide.symm.trans (Far.width_is S.tidy).symm; have deep := C.deep.1
  have len : a.layers.length = depth w := by simp [a, program, shape]
  have at' (i) (h : i < depth w) : a.layers.getD i [] = blocks y i := layer_at h
  have flag (site b s t) : (rules.block a N site b s t).2 ↔ (s t).2 ∨ (site = ⟨0, 0⟩ ∧ (normed (s t).1).marker ≠ 0) ∨ (normed (rules.block a N site b s t).1).marker ≠ 0 := by simp [Rules.block, rules, Mixed.rules, Hybrid.rules]
  have all (l i) (h : i ≤ depth w) : (normed <| rules.before a N l i · |>.1) = stream y (M.embed w l) i ∧ ∀ t, ((rules.before a N l i t).2 ↔ i ≠ 0 ∧ ∃ j < i + 1, caps y (M.embed w l) j t ≠ 0) := by
    induction i with
    | zero => exact ⟨funext fun t => by rw [stream, across, ← wide]; rfl, by simp [Rules.before]⟩
    | succ i ih =>
      obtain ⟨e, f⟩ := ih (by omega)
      have z (t) : (∃ j < i + 1 + 1, caps y (M.embed w l) j t ≠ 0) ↔ ((rules.before a N l i t).2 ∨ i = 0 ∧ (stream y (M.embed w l) i t).marker ≠ 0) ∨ caps y (M.embed w l) (i + 1) t ≠ 0 := by
        rw [Nat.exists_lt_succ_right, f]; cases i <;> simp [caps]
      have v (k s t) (m : ¬(¬Hybrid.lit y (i + 1) "through" ∧ k = 0)) : normed (rules.block a N ⟨i, k⟩ (last (Hybrid.lit y (i + 1) "attention")) s t).1 = Far.closed y (i + 1) (normed <| s · |>.1) t :=
        last_eq wide (by simp only [N, numbers, m, if_false]) (by simp only [N, numbers, m, false_or])
      rw [Rules.before, at' i h, blocks]; simp only [z]; simp only [caps, stream, ← e]
      by_cases m : Hybrid.lit y (i + 1) "through" <;> simp only [m, if_true, if_false, Bool.false_eq_true, List.zipIdx, List.foldl, flag]
      · have u (r) : Super.Hybrid.Far.mixed y (i + 1) r = r := funext fun _ => if_pos m
        simp only [u, v _ _ _ (by simp [m])]; exact ⟨trivial, fun t => by simp [or_assoc]⟩
      · have u (t) : normed (rules.block a N ⟨i, 0⟩ mixing (rules.before a N l i) t).1 = Super.Hybrid.Far.mixed y (i + 1) (normed <| rules.before a N l i · |>.1) t :=
          (mixing_eq wide (by simp [N, numbers, m]) rfl (by simp [N, numbers, m])).trans (if_neg m).symm
        replace v t := v (0 + 1) (rules.block a N ⟨i, 0⟩ mixing (rules.before a N l i)) t (by simp)
        refine ⟨funext fun t => (v t).trans (by rw [funext u]), fun t => ?_⟩
        have p := u t ▸ marker _; have q := v t ▸ marker _
        simp only [u, v] at p q ⊢; simp [or_assoc, add_eq_zero_iff_of_nonneg p q, imp_iff_not_or]
  have form (s k) : ((normed s).x k : ℚ) = family.x.of ((normed s).code k) := by
    have r := Spec.spell_bit ((normed s).code k) 14; simp only [Spec.spell, zero_add] at r
    simp only [family, Super.Hybrid.family, KL.Menu.Form.of, Spec.weigh_range, zero_add, r]; simp only [normed, Cut.row, Box.code, streamBox]; refine congrArg _ ?_; omega
  refine Rules.agrees (a := a) (fun i => (blocks y i).headD default) (fun i h => by rw [at' i (len ▸ h), blocks]; split <;> exact ⟨_, rfl⟩) fun l => ⟨fun v => ?_, fun i h => funext fun k => ?_, funext fun k => ?_, ?_⟩ <;> simp only [len] at *
  · rw [← logit_eq C (n := 3) (x := (stream y (M.embed w l) (depth w) (l.length - 1)).feature streamCode) flat le_rfl fun j k => ?_, ← (all l _ le_rfl).1]; rfl
    rw [S.input, S.code]; split; exact Super.Hybrid.form_is _ k (by omega)
    rw [KL.Menu.Family.input, if_neg (by exact Bool.false_ne_true), List.getD_eq_default _ _ (show 3 ≤ j by omega)]; rfl
  · exact (form ..).trans (congrArg (fun r : Row => ((family.x.of (r.code k) : ℤ) : ℚ)) (congrFun (all l i h.le).1 _))
  · exact (form ..).trans (congrArg (fun r : Row => ((family.x.of (r.code k) : ℤ) : ℚ)) (congrFun (all l _ le_rfl).1 _))
  · rw [(all l _ le_rfl).2, show M.Capped w l ↔ _ from capped_iff C, S.now, S.later]; simp only [family, Super.Hybrid.family, Pi.zero_apply, ite_self, add_zero]
    exact and_congr_right fun _ => exists_congr fun j => ⟨fun h => ⟨by omega, by rw [if_pos (by omega)]; exact h.2⟩, fun h => by split_ifs at h; exacts [⟨by omega, h.2⟩, absurd rfl h.2]⟩
attribute [local simp] Operation.rules Attention.rules StateSpace.rules Grouping.rules HeadNorm.rules KeysAndValues.rules Position.rules Column.rules Span.rules Selection.rules Router.rules Ints.norm Nat.mod_one
theorem taken {M : Model} {more G v} (far : Depth.far) (S : Sees G w family v) (f : family.Format v) (lean : Depth.parted → (shapeOf v).neuron ≤ 8191 ∧ (shapeOf v).shared ≤ 8191)  (has : Depth.super) : Taken (owned M.vocabulary ++ more) rules (program M w v) := by
  have T := S.tidy; have : 0 < Menu.width w := S.wide ▸ T.width.2; have := KL.Menu.width_le w; let Z := shapeOf v
  refine ⟨⟨fun k => ([("W", Menu.width w), ("H", (Z.keyHead + 1) * (Z.query + 1)), ("K", Z.keyHead + 1), ("N", Z.neuron + 1), ("E", 8 * (Z.expert + 1)), ("S", Z.shared + 1), ("T", Z.pick + 1), ("G", Z.group + 1),
    ("M", (Z.group + 1) * (Z.head + 1))].lookup k).getD 1, ?_, _, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, .tail _ (.head _), if_pos has⟩), ?_⟩, formed fun i hi => ?_, ?_⟩
  · have z := Z.fits; have := Nat.mul_le_mul (Nat.succ_le_succ z.2.2.2.2.1) (Nat.succ_le_succ z.2.2.2.1); have := Nat.mul_le_mul (Nat.succ_le_succ z.2.1) (Nat.succ_le_succ z.2.2.1)
    have g : Z.group ≤ 7 := Far.few v; have := Nat.mul_le_mul (Nat.succ_le_succ g) (Nat.succ_le_succ z.2.2.1)
    have l p : Z.neuron ≤ 8191 ∧ Z.shared ≤ 8191 := lean p
    have few : Z.pick < _ := (Far.whole_of T f ((S.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).2.2
    clear_value Z; simp only [Nat.succ_eq_add_one] at *; unfold Menu.rooms; split_ifs <;> simp [List.lookup, Menu.width, Nat.succ_le_iff] at * <;> (try have := l ‹_›) <;> omega
  · simp only [program, shape, Architecture.toTerm, architectureNode, Term.admits_node, Term.admitsFields_cons]; rw [slots S.deep.1 fun i hi => ?_]; · split <;> simp [List.lookup]
    have eight : Super.Hybrid.lit v (i + 1) "through" = false → Z.group = 7 := fun n => by
      have lt := hi.trans_le S.deep.1; have s := Far.switches T lt; have up : v (i + 1) (Super.Hybrid.key "layer") [0] = 1 := (S.deep.2 _ lt).trans (if_pos hi)
      have all := Super.Hybrid.Far.all_groups T f lt (by simp [Super.Hybrid.lit] at *; omega)
      have t : Super.Hybrid.Far.topOf v 0 8 = _ := Super.Hybrid.Far.top_is (m := (Super.Hybrid.Far.masks 0).getD 1 KL.Menu.wide) (by simp [Super.Hybrid.Far.masks])
      refine t.trans ?_; rw [KL.Menu.Mask.live, filter_true_of_mem fun j m => by exact all j (Nat.le_of_lt_succ (mem_range.1 m))]; rfl
    rw [blocks, show shapeOf v = Z from rfl]; clear_value Z; revert eight
    cases Super.Hybrid.lit .. <;> cases Super.Hybrid.lit .. <;> simp +contextual [far, Mixed.mixing, last, Mixed.picked, Ints.block, Hybrid.mixer, Hybrid.heads, Hybrid.routed, Hybrid.squared, List.lookup, Term.listOf_eq]
  · have lt := hi.trans_le S.deep.1; have s := Far.switches T lt; have up : v (i + 1) (Super.Hybrid.key "layer") [0] = 1 := (S.deep.2 _ lt).trans (if_pos hi)
    have k : ∃ o, last (Super.Hybrid.lit v (i + 1) "attention") = Ints.block o ∧ ∀ x ∈ o, ∀ l, Rule.AllHold (x.rules l) := ⟨_, rfl, by
      split; · simp [Hybrid.heads]
      have : Z.pick < 8 * (Z.expert + 1) := (Far.counted T f lt (by simp [Super.Hybrid.lit] at *; omega)).2
      simpa [Mixed.picked, Hybrid.routed, Hybrid.squared] using this⟩
    rw [blocks]; split; exacts [⟨nofun, List.forall_mem_singleton.2 k⟩, ⟨nofun, List.forall_mem_cons.2 ⟨⟨_, rfl, by simp [Hybrid.mixer]⟩, List.forall_mem_singleton.2 k⟩⟩]
  · simp [rules, Mixed.rules, Hybrid.supports, program, shape]; intro i _
    rw [blocks]; cases Super.Hybrid.lit .. <;> cases Super.Hybrid.lit .. <;> simp [Mixed.mixing, last, Mixed.picked, Ints.block, Hybrid.takes, Hybrid.mixer, Hybrid.heads, Hybrid.routed, Hybrid.squared]
omit [KL.Reach.Deal] in
/-- A query sees all earlier keys. -/
theorem unmasked {M : Model} {y} : ∀ i < (program M w y).layers.length, ∀ b ∈ (program M w y).layers.getD i [], ∀ part ∈ b.parts, ∀ A, part.operation = .attention A → A.mask = {} := by
  intro i hi b m q n A e
  replace n := And.intro n e; clear e
  rw [show (program _ w _).layers.getD i [] = _ from layer_at (by simpa [program, shape] using hi), blocks] at m
  revert m; cases Super.Hybrid.lit _ _ "through" <;> cases Super.Hybrid.lit _ _ "attention" <;> intro m <;> simp at m <;> rcases m with rfl | rfl <;> simp [Ints.block, last, mixing] at n <;>
    first | (obtain ⟨rfl, ⟨⟩⟩ := n; rfl) | obtain ⟨rfl | rfl, ⟨⟩⟩ := n
end KL.Says.Menu.Distant
