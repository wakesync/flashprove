-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysBroad.lean: the format integers on layers with further norms and ranked experts (functions/menu/broad.py), and a class's family as the meaning of a program. -/
import KL.SaysMenuText
namespace KL.Says.Menu.Broad
open Finset KL.Broad KL.Ints
open Spec (Tensors)
open StatementLanguage hiding Model Layer Term
open KL.Ends (Model)
open KL.Menu (Depth depth layers Chosen)
/-- The model's words and each layer's weights, how many ranks tiles serve in a layer with experts, and whether the last norm's cap is counted. -/
structure Numbers extends Ends where
  weights : ℕ → Layer
  served : ℕ → ℕ
  counted : Bool
  aim : Aim
  /-- Requests have up to 8,192 rows, and heads' outputs three more bits of scale. -/
  long : Bool
structure Stream where
  (V behind : ℕ → ℤ)
structure Input extends Stream, Row
@[reducible] def across (a : Architecture) (aim : Aim) (p n r e k := 0) : Shape := {c := a.width - 1, g := 0, h := 0, n, r, p, e, k, aim}
@[instance_reducible] def sizes (a : Architecture) (N : Numbers) (i : ℕ) : Shape := match ((a.layers.getD i []).map (·.parts.map (·.operation)) : List (List Operation)) with
  | [[.attention A], [.pooledTiles P]] => let G := P.pool / P.experts
    across a N.aim (A.heads / 2 - 1) (P.tiles - (if KL.Broad.lit (N.weights (i + 1)) "experts" = 1 then N.served i * G else 0) - 1) (G - 1) (P.experts - 1) (N.served i - 1)
  | _ => across a N.aim
def opened (a : Architecture) (N : Numbers) (i : ℕ) (s : Stream) : Input := ⟨s, (outer (Z := across a N.aim) i).row (N.weights i) s.V⟩
def mixing (heads : ℕ) : StatementLanguage.Block := { Says.Wide.opening with parts := [{ operation := .attention { Says.Wide.mixer with heads, keyHeads := heads } }] }
def tile : Neurons := { count := 128, curve := .table, inputBias := .vector }
def pooling (tiles experts pool : ℕ) := Says.Ints.block [.pooledTiles ⟨tiles, tile, Says.Ints.norm false .map, experts, 8, pool⟩] true
def takes (l : List StatementLanguage.Block) : Bool := match (l.map (·.parts.map (·.operation)) : List (List Operation)) with
  | [[.attention A], [.pooledTiles P]] => l = [mixing A.heads, pooling P.tiles P.experts P.pool] ∧ 2 ∣ A.heads ∧ P.experts ∣ P.pool | _ => false
/-- A norm whose source is a map may be a plain number, and the weights mark the channels that carry biases. Experts share the pool evenly; tiles without lines of their own are those of the first ranks' experts. -/
def rules : Rules where
  Numbers := Numbers
  Stream := Stream
  Input := Input
  Branch := (ℕ → ℤ) × (ℕ → ℤ)
  supports a := a = { a with embeddingGain := .one, learnedPositions := false, embeddingNorm := none, finalNorm := Says.Ints.norm true, tied := false, headBias := .vector, logitGain := .scalar, logitCap := none } ∧ 0 < a.width ∧ a.layers.all takes
  embed _ N token := ⟨N.embedding token, 0⟩
  enter a N site _ s := if site.block = 0 then opened a N site.layer s else ⟨s, (inner (Z := sizes a N site.layer)).code (N.weights (site.layer + 1)) s.V, 0, 0⟩
  part a N site _ o X t := let m := N.weights 0; let w := N.weights (site.layer + 1); let code := (X t).code; letI := sizes a N site.layer; letI : Spec.Reach := ⟨N.long⟩; match o with
    | .attention _ => let y key := output m w (X · |>.toRow) key t; (y "o", y "second_o")
    | .pooledTiles _ => (fun c => factor w "down" (squared (second m w code)) * plain m w code c + KL.Broad.lit w "experts" * routed m w code c, 0)
    | _ => 0
  leave a N site _ X y := let w := N.weights (site.layer + 1); let y := y.sum
    if site.block = 0 then ⟨fun c => X.carry * sixteenths (X.code c) + factor w "o" (squared (Z := sizes a N site.layer) y.2) * y.1 c, fun c => KL.Broad.lit w "o" * (word w "words/aside" * y.2 c)⟩
    else ⟨fun c => word w "words/keep" * X.V c + X.behind c + y.1 c, 0⟩
  raises a N site X left := X.capped ≠ 0 ∨ (site = ⟨a.layers.length - 1, 1⟩ ∧ N.counted) ∧ (opened a N a.layers.length left).capped ≠ 0
  finish a N := opened a N a.layers.length
  logit a N X := N.logit a a.width fun c => if N.weights 0 "live/last" [c] = 1 then 1024 else (sixteenths (X.code c) + 3) / 8
  probed X c := sixteenths (X.code c)
  marked N v := N.unused v = 0
/-- What attention in layer i weighs keys by, and the scale of each head. -/
def weighing (N : Numbers) (i : ℕ) : Says.Ints.Heads := letI : Spec.Reach := ⟨N.long⟩
  { q := 0, k := 0, v := 0, firstKey := 0, firstValue := 0, qScale := 0, kScale := 0, qShift := 0, kShift := 0, shift := 40 + Spec.Reach.more, fine := false, value := ⟨8, 15, 6, 0, 0⟩, boost := 0, near := 1, curve := power, scale n := N.weights (i + 1) "words/o" [n / 2, n % 2], out := 0 }
def layer (Z : Shape) (x : Layer) := [mixing (2 * (Z.p + 1)), pooling (Z.n + 1 + if KL.Broad.lit x "experts" = 1 then (Z.k + 1) * (Z.r + 1) else 0) (Z.e + 1) ((Z.e + 1) * (Z.r + 1))]
theorem sizes_eq {a : Architecture} {N : Numbers} {Z : Shape} {i} (h : a.layers.getD i [] = layer Z (N.weights (i + 1))) (c : Z = across a N.aim Z.p Z.n Z.r Z.e Z.k) (n : N.served i = Z.k + 1) : sizes a N i = Z := by
  rw [sizes, h, c]; simp [layer, mixing, pooling, Says.Ints.block, n]; erw [Nat.add_sub_cancel]; rfl
theorem whole {a : Architecture} {N : Numbers} {Z : Shape} {l i t} (h : a.layers.getD i [] = layer Z (N.weights (i + 1))) (c : Z = across a N.aim Z.p Z.n Z.r Z.e Z.k) (n : N.served i = Z.k + 1) :
    let X t := opened a N i (rules.before a N l i t).1; let z := rules.before a N l (i + 1) t; letI : Spec.Reach := ⟨N.long⟩; z.1.V = ending (N.weights 0) (N.weights (i + 1)) (X · |>.toRow) t ∧
      (z.2 ↔ ((rules.before a N l i t).2 ∨ (X t).capped ≠ 0) ∨ (i = a.layers.length - 1 ∧ N.counted) ∧ (opened a N a.layers.length z.1).capped ≠ 0) := by
  have e := sizes_eq h c n
  rw [Rules.before, h]; refine ⟨funext fun d => ?_, by simp [layer, Rules.block, rules]⟩
  dsimp only [ending]; rw [add_assoc]; unfold middle; generalize rules.before a N l i = s; rw [layer, ← e]
  simp [Rules.block, rules, mixing, pooling, Says.Ints.block]

attribute [local instance] Depth.reach
variable [Depth] (M : Model) (w v : Tensors)
/-- The family reads the weights w as v. -/
def program : Architecture := { shape M w fun i => layer (KL.Broad.shape (i + 1) v) (v (i + 1)) with finalNorm := Says.Ints.norm true, headBias := .vector }
def numbers : Numbers := { ends M w with weights := v, served i := (KL.Broad.shape (i + 1) v).k + 1, counted := depth w < layers ∨ KL.Menu.tallied (depth w), long := Spec.Reach.long, aim := .of Depth.aim }
def pattern (vocabulary : ℕ) : StatementLanguage.Term :=
  let norm := (Says.Ints.norm true).toTerm; let map := (Says.Ints.norm false .map).toTerm; let A := StatementLanguage.Term.variable 1 "A"; let bias := StatementLanguage.Term.word "vector"; let n := Says.Ints.mapped.toTerm
  architectureNode (.number vocabulary) (.variable 1 "W") (.number context) (.word "marked") (finalNorm := norm) (headBias := bias) (logitGain := .word "scalar") (layers := .oneOf [.list [], .last (.replicate layers (.list
    [blockNode norm (.list [partNode (operation := attentionNode A A (.number 128) (queryBias := bias) (keyBias := bias) (valueBias := bias) (queryNorm := n) (keyNorm := n) (position := (Position.table true 2 .position).toTerm) (scale := .word "scalar")
       (mask := Mask.toTerm { span := .byDistance }) (firstIsWeight := .flag true) (mixedScores := .flag true))]) map (.word "scalar") (mapAgain := .flag true),
     blockNode norm (.list [partNode (operation := .node "pooled_tiles" [("tiles", .between 1 768), ("tile", tile.toTerm), ("norm", map), ("experts", .between 1 256), ("ranks", .number 8), ("pool", .between 1 16384)])]) (streamGain := .word "scalar")]))])
def heads : ℕ := 2 * ((KL.Broad.shape 0 v).p + 1)
variable {M w v}
attribute [local irreducible] KL.Menu.Mask.live
theorem heads_le : 1 ≤ heads v ∧ heads v ≤ 128 := by have := (shape_ok 0 v).2.2.2.1; unfold heads; omega
theorem taken {values} (deep : depth w ≤ layers) (W : values "W" = width w ∧ 0 < width w) (A : values "A" = heads v) : let a := program M w v
    (pattern M.vocabulary).admits values a.toTerm ∧ Rule.AllHold a.rules ∧ rules.supports a := by
  refine ⟨?_, ?_, by simp [rules, program, shape, W.2, takes, layer, mixing, pooling, Says.Ints.block]⟩
  · simp only [pattern, program, shape, Architecture.toTerm, architectureNode, Term.admits_node, Term.admitsFields_cons]; rw [slots deep fun i _ => ?_]; · simp [W.1, Says.Ints.norm]
    obtain ⟨-, n, r, -, e, k⟩ := shape_ok (i + 1) v
    replace A : _ = 2 * ((KL.Broad.shape (i + 1) v).p + 1) := A
    generalize KL.Broad.shape (i + 1) v = Z at *
    have : (Z.k + 1) * (Z.r + 1) ≤ 8 * 64 := Nat.mul_le_mul k r
    have : (Z.e + 1) * (Z.r + 1) ≤ 256 * 64 := Nat.mul_le_mul e r
    simp [layer, mixing, pooling, tile, Says.Ints.block, Says.Wide.opening, Says.Wide.mixer, Says.Ints.forties, Says.Ints.mapped, Says.Ints.norm, Term.listOf_eq, Span.toTerm, Operation.toTerm, Nat.succ_le_iff, A]; split_ifs <;> omega
  · simp [Architecture.rules, program, shape, Says.Ints.norm, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    rintro _ i hi rfl
    simp [layer, mixing, pooling, Says.Ints.block, Says.Wide.opening, Says.Wide.mixer, Says.Ints.forties, Says.Ints.mapped, Says.Ints.norm, Operation.rules, Attention.rules, Grouping.rules, HeadNorm.rules, KeysAndValues.rules, Position.rules, Column.rules, Span.rules, Selection.rules, Nat.mod_one]
/-- F is the family, read through v. -/
theorem own {fs X F B q low} (C : Chosen fs w F) (wide : width v = width w) (flat : KL.Menu.capped w = 0)
    (same : (F.x = family.x ∧ F.code w = family.code v) ∧ (F.now w = family.now v ∧ F.later w = family.later v) ∧ F.input w = family.input v) :
    let M := classed fs X B q low; Means M w (rules.meaning (program M w v) (numbers M w v)) F := by
  intro M; set a := program M w v; set N := numbers M w v
  have deep := C.deep.1; have len : a.layers.length = depth w := by simp [a, program, shape]
  have at' (i) (h : i < depth w) : a.layers.getD i [] = layer (KL.Broad.shape (i + 1) v) (v (i + 1)) := layer_at h
  have row (i s) : (opened a N i s).toRow = (@outer (KL.Broad.shape i v) i).row (v i) s.V := by rw [opened, across, show a.width = width v from wide.symm]; rfl
  have all (l i) (h : i ≤ depth w) (t) : let R := (rows v (M.embed w l) · t); (opened a N i (rules.before a N l i t).1).toRow = R i ∧
      ((rules.before a N l i t).2 ↔ (∃ j < i, (R j).capped ≠ 0) ∨ (i ≠ 0 ∧ i = depth w ∧ (i < layers ∨ KL.Menu.tallied i)) ∧ (R i).capped ≠ 0) := by
    induction i generalizing t with
    | zero => exact ⟨row 0 _, by simp [Rules.before]⟩
    | succ i ih =>
      replace h : i < _ := h; replace ih := ih h.le; dsimp only at ih ⊢
      have z := whole (N := N) (l := l) (t := t) (at' i h) (by rw [across, show a.width = width v from wide.symm]; rfl) rfl
      have next : (opened a N (i + 1) (rules.before a N l (i + 1) t).1).toRow = rows v (M.embed w l) (i + 1) t := by rw [row, z.1, funext fun t => (ih t).1]; rfl
      refine ⟨next, ?_⟩
      rw [z.2, (ih t).2, len, Nat.exists_lt_succ_right, ← (ih t).1, ← next, show N.counted = decide (depth w < layers ∨ KL.Menu.tallied (depth w)) from rfl]
      by_cases e : i + 1 = depth w
      · rw [← e]; simp
      · simp [e, h.ne, show i ≠ depth w - 1 by omega]
  have form (l i t k) : let y := (rows v (M.embed w l) i t).code k; family.x.of y = sixteenths y := by
    have := code_range v (M.embed w l) i t k
    generalize Row.code _ k = y at *
    have r := Spec.spell_bit y 14; simp only [Spec.spell, zero_add] at r
    simp only [family, KL.Menu.Form.of, Spec.weigh_range, zero_add, show ∀ k, (2 : ℤ) ^ (k + 1) * Spec.bit y k = 2 * (2 ^ k * Spec.bit y k) from fun _ => by ring, ← mul_sum, r]
    rw [sixteenths]; omega
  dsimp only at all
  refine Rules.agrees (a := a) _ (fun i h => ⟨_, at' i (len ▸ h)⟩) fun l => ⟨fun y => ?_, fun i h => funext fun k => ?_, funext fun k => ?_, ?_⟩ <;> simp only [len, same.1]
  · have s := sum_eq C (u := M.embed w l) (t := l.length - 1) (v := y) (n := 1) (x := fun _ c => if v 0 "live/last" [c] = 1 then 1024 else (sixteenths ((rows v (M.embed w l) (depth w) (l.length - 1)).code c) + 3) / 8) (by omega) fun j c k => by
      rw [same.2.2, same.1.2]; simp only [KL.Menu.Family.input, family, Option.isSome_some, if_true, Nat.lt_one_iff, KL.Menu.alive, if_pos (k.trans_eq wide.symm), head_form (code_range ..)]
    rw [Model.logits, Model.headSum, Model.bend, show Model.cap M w = 0 from flat, zero_mul, sub_zero, one_mul, add_zero, ite_self, Model.rawSum, show M.inputs = 3 * 8192 from rfl, show M.body.out = (KL.Menu.body fs).out from rfl, s, one_mul, ← (all l _ le_rfl _).1, ← len, show M.loss w y = 2 ^ 31 * w 0 "head/unused" [y] from if_neg (lt_irrefl KL.Menu.tokens)]
    exact congrArg (fun s : ℤ => (((_ * s - _) / _ : ℤ) : ℚ)) (sum_congr rfl fun k m => by simp only [Nat.mod_eq_of_lt (show k < width w from mem_range.1 m), N, numbers, ends]; rfl)
  · exact congrArg Int.cast (.trans (by rw [← (all l i (len ▸ h).le _).1]; rfl) (form ..).symm)
  · exact congrArg Int.cast (.trans (by rw [← (all l _ le_rfl _).1, ← len]; rfl) (form ..).symm)
  · rw [(all l _ le_rfl _).2, show M.Capped w l ↔ _ from capped_iff C]; simp only [same, family]
    refine .trans (by simp) (KL.Menu.tally (c := fun i => (rows v (M.embed w l) i (l.length - 1)).capped) (fun i => by rw [KL.Broad.rows_eq]; exact KL.Ints.Norm.capped_nonneg ..) deep)
end KL.Says.Menu.Broad
