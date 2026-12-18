-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysReachInts.lean: the integer family of the class far is the meaning of a program. After SaysMenuInts and SaysEvery. -/
import KL.SaysMenuText
import KL.SaysEvery
namespace KL.Says.Menu.Chunks
open Finset Spec KL.Ints Ints KL.Sized
open StatementLanguage hiding Model
open KL.Ends (Model)
open KL.Menu (Depth depth layers)
open Sized (turns routes second coded ended live opening)
open Reach.Int (dial family rows isFar tidy_old format_old halving)
/-- The factors on late queries with their bits under 1, and what joins segments of keys. -/
structure Numbers extends Ints.Numbers where
  (factor share : ℕ → ℤ)
  (bits live finer : ℕ)
  step : ℤ
section
variable (A : Attention) (width : ℕ) (N : Numbers) (l : ℕ) (X : ℕ → Input) (t : ℕ)
local notation "H" => Ints.Layer.heads (Ints.Numbers.layer (Numbers.toNumbers N) l)
/-- The table of angles has the rows of a chunk. -/
def query (n e : ℕ) : ℤ := A.queryFactor.elim (round ((H).qScale n (paired A.position e).1 * Ints.turned A N.toNumbers l (t % 8192) n (querySum A width N.toNumbers l X t n) e) (H).qShift) fun f =>
  round ((H).qScale n e * (N.factor ((t + f.offset) / f.step) * querySum A width N.toNumbers l X t n e)) ((H).qShift + N.bits)
def key (n e : ℕ) : ℤ := round ((H).kScale n (paired A.position e).1 * Ints.turned A N.toNumbers l (t % 8192) n (keySum A width N.toNumbers l X t n) e) (H).kShift
def score (n r : ℕ) : ℤ := (H).boost * ∑ e ∈ range A.size, query A width N l X t n e * key A width N l X r (Ints.group A n) e
/-- All keys that the mask shows, from o on, have exact scores and their own weights. Past the first chunk, a row with more than 2,048 keys joins segments of so many, and its divisor has more bits. -/
def mixed (n e : ℕ) : ℤ := let o := if A.mask.span = .all then 0 else t - t % 8192; let s r := score A width N l X t n (o + r); let joined := 8192 ≤ t ∧ 2048 ≤ t - o
  let P r := if joined then Joined.weight (H).curve N.step N.share 2048 (t - o) s r else (H).curve (largest s (t - o) - s r)
  let sum (v : ℕ → ℤ) := ∑ r ∈ range (t + 1) with A.mask.sees t r, P (r - o) * v r; let total := sum fun _ => 1; let more := if joined then N.live + N.finer else 0
  round ((2 * ((H).scale n * 2 ^ more) + (H).near * total) / (2 * total) * sum fun r => (H).value.of (Ints.valueSum A width N.toNumbers l X r (Ints.group A n) e)) ((H).shift + more)
def attention (c : ℕ) : ℤ := ∑ n ∈ range A.heads, ∑ e ∈ range A.size, mixed A width N l X t n e * (H).out c n e
end
def late : QueryFactor := { slope := .value { mantissa := 1, exponent := -1 }, step := 8192, offset := 1 }
/-- A layer turns and sees its chunk, or may have a factor on late queries and sees its chunk or all keys. -/
def takes : Operation → Bool
  | .attention A => (A.queryNorm = none ∧ A.keyNorm = none) ∧ A.mask ∈ [{ span := .chunk 8192 }, {}] ∧ ¬A.mixedScores ∧ if A.position = .none then A.queryFactor ∈ [none, some late] else A.queryFactor = none ∧ A.mask ≠ {} ∧ A.position = .table false 1 (.modulo 8192)
  | _ => true
def plain : Operation → Operation | .attention A => .attention { A with queryFactor := none, mask := {}, position := .none } | o => o
/-- Those of the class's integers, but for attention. -/
def rules : Rules := let R := Sized.rules
  { Numbers, Stream := Ints.Stream, Input, Branch := Ints.Branch, probed := R.probed
    supports a := R.supports { a with layers := a.layers.map (·.map fun b => { b with parts := b.parts.map fun p => { p with operation := plain p.operation } }) } ∧ ∀ layer ∈ a.layers, ∀ b ∈ layer, ∀ p ∈ b.parts, takes p.operation
    embed a N := R.embed a N.toNumbers, enter a N := R.enter a N.toNumbers
    part a N site k o X t := match o with | .attention A => { sum := attention A a.width N site.layer X t } | o => R.part a N.toNumbers site k o X t
    leave a N := R.leave a N.toNumbers, raises a N := R.raises a N.toNumbers, finish a N := R.finish a N.toNumbers, logit a N := R.logit a N.toNumbers, marked N := R.marked N.toNumbers }
def first (a : Architecture) (N : Numbers) (i : ℕ) (b : StatementLanguage.Block) (X : ℕ → Input) (t : ℕ) : Stream := rules.leave a N ⟨i, 0⟩ b (X t) (b.parts.zipIdx.map fun q => rules.part a N ⟨i, 0⟩ q.2 q.1.operation X t)
theorem two [Shape] {a N l i f n r t} (h : a.layers.getD i [] = [f, second n r]) : let X t := Ints.rules.enter a N.toNumbers ⟨i, 0⟩ f (rules.before a N l i t).1; let z := rules.before a N l (i + 1) t
    z.1 = after a N.toNumbers ⟨i, 1⟩ (second n r) (fun t => Ints.rules.enter a N.toNumbers ⟨i, 1⟩ (second n r) (first a N i f X t)) t ∧
    (z.2 ↔ ((rules.before a N l i t).2 ∨ (X t).capped ≠ 0) ∨ i = a.layers.length - 1 ∧ (Ints.rules.finish a N.toNumbers z.1).capped ≠ 0) := by
  rw [Rules.before, h]; exact ⟨by cases r <;> rfl, by simp [Rules.block, rules, Sized.rules, Ints.rules]⟩
theorem opens {a N i A X t k} (h : (X t).behind = 0) : (first a N i (Ints.block [.attention A]) X t).V k = (X t).carry * (X t).x k + (N.layer i).gain 0 * attention A a.width N i X t k := by
  simp [first, rules, Sized.rules, Ints.rules, Ints.block, h]
def mixer [Shape] (turns far heats : Bool) : Attention := { Sized.mixer turns with position := if turns then .table false 1 (.modulo 8192) else .none, queryFactor := if heats ∧ ¬turns then some late else none, mask := { span := if far ∧ ¬turns then .all else .chunk 8192 } }
/-- Segment by segment is key by key. -/
theorem merged_eq (C : Reach.Fall) {far t} (late : 8192 ≤ t) (S V : ℕ → ℤ) : let o := Reach.since far t
    C.merged far t S V = ∑ r ∈ range (t - o + 1), Joined.weight C.weight C.step C.join.weight 2048 (t - o) (S <| o + ·) r * V (o + r) := by
  intro o
  have z := Reach.cuts_keys (far := far) (t := t) fun y => Joined.weight C.weight C.step C.join.weight 2048 (t - o) (S <| o + ·) (y - o) * V y
  simp only [o, Nat.add_sub_cancel_left] at z ⊢
  suffices h : ∀ p l, Reach.Sees far t p l → _ = _ from (le_antisymm (Reach.cuts_le fun p l m => (h p l m).le) (Reach.cuts_le fun p l m => (h p l m).ge)).trans z
  intro p l m
  rw [Reach.Fall.share, Reach.Fall.part, mul_sum]
  refine sum_congr rfl fun r k => ?_
  have : (∀ y, Reach.since far t + (2048 * ((p + r - Reach.since far t) / 2048) + y) = p + y) ∧ min (t - Reach.since far t - 2048 * ((p + r - Reach.since far t) / 2048)) (2048 - 1) = l ∧ Reach.since far t + (p + r - Reach.since far t) = p + r := by
    have := mem_range.1 k
    rcases m with ⟨j, m, rfl, rfl⟩ | ⟨σ, m, rfl, rfl⟩ <;> simp only [Reach.since, Reach.Seen, Reach.segOf, Reach.ownFirst, Reach.ownLast, Reach.halves] at * <;> split_ifs at * <;> refine ⟨fun y => ?_, ?_⟩ <;> omega
  simp only [Joined.weight, Joined.steps, Joined.best, this, Reach.Fall.level, Reach.Fall.drop, Reach.top, mul_assoc, sub_right_comm _ (S _)]
theorem round_more (x : ℤ) : KL.Ints.round (2 ^ 11 * x) 35 = KL.Ints.round x 24 := by unfold KL.Ints.round; omega
variable {c : Cells}
section
attribute [local instance] Reach.far
variable [Z : Shape] {live} {x m : KL.Ints.Layer} {N : Numbers} {i t : ℕ} {o : Scale}
theorem attends {d} {heats : Bool} {X : ℕ → Input} (F : Facts m x) (hN : N.layer i = @Sized.layer (dial c) _ _ live x o) (tables : N.cos 0 0 = (m "words/cos" [·, ·]) ∧ N.sin 0 0 = (m "words/sin" [·, ·]) ∧ N.factor = (m "words/warm" [· % 32]) ∧
      N.share = halving.weight ∧ N.bits = 11 ∧ N.live = 22 ∧ N.finer = 5 ∧ N.step = (Reach.Int.fall c).step) (apart : isFar x → ¬turns x) (cold : ¬heats → ∀ j < 32, m "words/warm" [j] = 2 ^ 11) (h : ∀ t, (X t).coding = .finest ∧ (X t).less = 0) :
    (X t).carry * (X t).x d + word x "words/weight" * attention (mixer (turns x) (isFar x) heats) (Z.c + 1) N i X t d = Reach.Int.middle c m x (X · |>.toRow) t d := by
  set A := mixer (turns x) (isFar x) heats
  have l (r) : (X r).line (Z.c + 1) .none = KL.Sized.line codeFinest ((X r).code · / 8) := by rw [Input.line, (h r).1, coded.1]
  have g (n) : Ints.group A n = n / (Z.g + 1) := by simp [A, Ints.group, mixer, Sized.mixer, forties, Grouping.group]
  have turn (t n : ℕ) (y : ℕ → ℕ → ℤ) (e) : Ints.turned A N.toNumbers i t n (fun e => y (e % 2) (e / 2)) e = rotated m x t (y · (e / 2)) (e % 2) (e / 2) ∧
      (if turns x then (paired A.position e).1 else (paired A.position e).1 / 2) = e / 2 := by
    rcases F.turns with k | k <;> simp [A, Ints.turned, rotated, mixer, Sized.mixer, forties, turns, k, paired, tableOf, Nat.mod_one, tables]
    split_ifs <;> first | omega | rw [show (e - 1) % 2 = 0 by omega, show (e - 1) / 2 = e / 2 by omega] | rw [show (e + 1) % 2 = 1 by omega, show (e + 1) / 2 = e / 2 by omega]
  have s (r n e) : let Y := (X · |>.toRow); querySum A (Z.c + 1) N.toNumbers i X r n e = KL.Sized.sums x Y "q" r [n % (Z.g + 1), n / (Z.g + 1), e % 2, e / 2] ∧
      keySum A (Z.c + 1) N.toNumbers i X r n e = opened x Y "k" r [n, e % 2, e / 2] ∧ Ints.valueSum A (Z.c + 1) N.toNumbers i X r n e = opened x Y "v" r [n, e % 2, e / 2] := by
    simp only [querySum, keySum, Ints.valueSum, hN, KL.Sized.sums, opened, ← l]; cases r <;> exact ⟨rfl, rfl, rfl⟩
  have sc (n) : score A (Z.c + 1) N i X t n = Reach.Int.score m x (X · |>.toRow) t (n % (Z.g + 1)) (n / (Z.g + 1)) := funext fun r => by
    rw [Reach.Int.score, ← pairs, score, hN]; refine congrArg (word x "words/boost" * ·) (sum_congr rfl fun e _ => congrArg₂ _ ?_ ?_)
    · have u := (turn (t % 8192) n (KL.Sized.sums x (X · |>.toRow) "q" t [n % (Z.g + 1), n / (Z.g + 1), ·, ·]) e).1
      rw [query, show querySum A (Z.c + 1) N.toNumbers i X t n = _ from funext fun e => (s t n e).1, u]; dsimp only; rw [hN, Reach.Int.query, Reach.Int.warmed]
      simp only [Sized.layer, (turn 0 0 0 e).2, tables]
      rcases F.turns with k | k <;> cases heats <;> simp only [A, mixer, turns, k, rotated, zero_ne_one, decide_false, decide_true, Bool.false_eq_true, if_false, if_true, Option.elim, late, not_true, not_false_iff, and_true, and_false]
      · rw [cold nofun _ (Nat.mod_lt _ (by omega))]; exact (round_more _).symm.trans (congrArg (KL.Ints.round · 35) (by ring))
      · simp [KL.Llama.turnBits]; rfl
      all_goals exact (round_more _).symm.trans (congrArg (KL.Ints.round · 35) (by ring))
    · rw [g, Reach.Int.key, ← (turn (r % 8192) (n / (Z.g + 1)) (opened _ _ "k" r [_, ·, ·]) e).1]
      simp only [key, hN, show ∀ r n, keySum A (Z.c + 1) N.toNumbers i X r n = _ from fun r n => funext fun e => (s r n e).2.1, Sized.layer, (turn 0 0 0 e).2]; rfl
  rw [Reach.Int.middle, sum_comm, ← split, Input.x, (h t).1, (h t).2, ← steps, attention]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun n _ => ?_))
  rw [← pairs]; refine sum_congr rfl fun e _ => congrArg₂ (· * ·) ?_ (by rw [hN]; rfl)
  have mk : A.mask = { span := if isFar x then .all else .chunk 8192 } := by simp only [A, mixer]; revert apart; cases isFar x <;> simp
  have all : A.mask.span = .all ↔ isFar x := by rw [mk]; cases isFar x <;> simp
  have seen (f : ℕ → ℤ) : let o := if isFar x then 0 else t - t % 8192; ∑ r ∈ range (t + 1) with A.mask.sees t r, f r = ∑ r ∈ range (t - o + 1), f (o + r) := by
    intro o; have : o ≤ t := by simp only [o]; split <;> omega
    rw [show t - o + 1 = t + 1 - o by omega, ← sum_Ico_eq_sum_range]; refine sum_congr ?_ fun _ _ => rfl
    ext r; simp only [o, mk]; cases isFar x <;> simp [Mask.sees, Span.sees]; omega
  have o : (if isFar x then 0 else t - t % 8192) = Reach.since (isFar x) t := by unfold Reach.since; split <;> omega
  have j : 8192 ≤ t ∧ 2048 ≤ t - Reach.since (isFar x) t ↔ Reach.several (isFar x) t := by unfold Reach.since Reach.several; cases isFar x <;> simp <;> omega
  simp only [mixed, sc, s, g, hN, all, seen, Nat.add_sub_cancel_left, Reach.Int.attended, tables, o, j]
  split_ifs with y
  · simp only [merged_eq _ y.1, Sized.layer, Pi.one_apply, one_mul]; rfl
  have : Reach.since (isFar x) t = 8192 * (t / 8192) := by unfold Reach.since Reach.several at *; split <;> simp_all
  simp only [this, show t - 8192 * (t / 8192) = t % 8192 by omega, Sized.layer, pow_zero, mul_one, add_zero]; rfl
end
attribute [local irreducible] KL.Menu.Mask.live
variable [Depth] (c) (M : Model) (w : Tensors)
omit [Depth] in
def heats : Bool := w 0 "model/ints/heats" [0] = 1
def blocks (i : ℕ) : StatementLanguage.Block × StatementLanguage.Block := letI := KL.Sized.shape (i + 1) w; (Ints.block [.attention (mixer (turns (w (i + 1))) (isFar (w (i + 1))) (heats w))], second (live w) (routes (w (i + 1))))
def program (v : Tensors) : Architecture := shape M w fun i => [(blocks v i).1, (blocks v i).2]
def numbers (v : Tensors) : Numbers :=
  { @Sized.numbers (dial c) _ M w v with layer i := @Sized.layer (dial c) Reach.far (KL.Sized.shape (i + 1) v) (live v) (v (i + 1)) (opening v i)
                                         factor := (v 0 "words/warm" [· % 32]), share := halving.weight, bits := 11, live := 22, finer := 5, step := (Reach.Int.fall c).step
                                         last := { opening v (depth w) with spill := if depth w < layers then (opening v (depth w)).spill else 0 } }
variable {w c} [Reach.Deal]
attribute [local instance] Reach.far
/-- A layer that sees all keys doesn't turn. -/
theorem apart {i} (f : (family c).Format w) (hi : i < layers) (far : isFar (w (i + 1))) : ¬turns (w (i + 1)) := fun u => by
  obtain ⟨W, -, rfl, h⟩ := f
  have z : prime ∣ W.weights (i + 1) "mask/ints/far" [0] * word (W.weights (i + 1)) "words/turns" := ((h.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (Nat.succ_lt_succ hi)))))).of_all (.head _) _ ok_zero).zero _ (.head _)
  rw [of_decide_eq_true far, of_decide_eq_true u] at z; exact absurd (zero_of_le z (by simp) (by simp)) (by simp)
theorem warm_is (f : (family c).Format w) (up : (family c).on 0 w "family" = 1) {j} (hj : j < 32) : w 0 "words/warm" [j] = if heats w then Reach.Int.warmth.getD j 0 else 2 ^ 11 := by
  obtain ⟨W, b, rfl, h⟩ := f
  have H := (h.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (Nat.succ_pos _)))))).of_all (.head _) _ (ok_zero.update (v := Reach.heat) (Nat.le_of_lt_succ hj))
  have z := H.zero _ (.tail _ (.head _)); have r : 0 ≤ W.weights 0 "model/ints/heats" [0] ∧ W.weights 0 "model/ints/heats" [0] ≤ 1 := by simpa [World.weights] using H.within _ (.tail _ (.head _))
  have s : 0 ≤ W.weights 0 "words/warm" [j] ∧ W.weights 0 "words/warm" [j] ≤ 4095 := by simpa [World.weights] using H.within _ (.head _)
  have m := (by decide : ∀ j < 32, 2048 ≤ Reach.Int.warmth.getD j 0 ∧ Reach.Int.warmth.getD j 0 ≤ 2764) j hj
  rw [Ex.val_mul, show (awake 0).val W _ = 1 from up, one_mul] at z
  replace z : prime ∣ W.weights 0 "words/warm" [j] - 2048 - W.weights 0 "model/ints/heats" [0] * (Reach.Int.warmth.getD j 0 - 2048) := by simpa [hj, KL.Menu.word, World.weights] using z
  obtain k | k : W.weights 0 "model/ints/heats" [0] = 0 ∨ W.weights 0 "model/ints/heats" [0] = 1 := (by omega) <;> simp only [heats, k] at z ⊢ <;> have := zero_of_le z (by omega) (by omega) <;> simp only [decide_true, zero_ne_one, decide_false, Bool.false_eq_true, if_true, if_false] <;> omega
omit [Depth] [Reach.Deal] in
/-- In each whole group of four layers one sees all earlier keys. -/
def Floored (a : Architecture) : Prop := ∀ g, 4 * g + 4 ≤ a.layers.length → ∃ i, (4 * g ≤ i ∧ i < 4 * g + 4) ∧ ∃ A, (a.layers.getD i []).head? = some (Ints.block [.attention A]) ∧ A.mask = {}
theorem floored {M G v} (S : Sees G w (family c) v) (f : (family c).Format v) : Floored (program M w v) := fun g hg => by
  have len : (program M w v).layers.length = depth w := by simp [program, shape]
  have deep := S.deep.1; rw [len] at hg
  have up : v (4 * g + 4) "mask/ints/block" [0] = 1 := (S.deep.2 (4 * g + 3 + 1) (by omega)).trans (if_pos (by omega))
  have bit (j) (hj : j < 4) := (Reach.Int.far_is S.tidy (i := 4 * g + 4 - j) (by omega) (by omega)).1
  obtain ⟨j, hj, far⟩ : ∃ j < 4, isFar (v (4 * g + 4 - j)) := by
    obtain ⟨W, -, rfl, h⟩ := f
    have z := room_nonneg (h.of_all (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (show g < layers / 4 by omega)))))) (by simp [Reach.Int.floorRoom, atMost]) (by simp [Reach.Int.floorRoom, atMost]) ok_zero
    have v (i k e) : (switch i k).val W e = W.weights i ("mask/ints/" ++ k) [0] := rfl
    simp only [Reach.Int.floorRoom, atMost, Ex.val_sub, Ex.val_upTo, v, String.reduceAppend] at z
    by_contra! no
    rw [up, sum_eq_zero fun j m => (bit j (mem_range.1 m)).trans (if_neg (no j (mem_range.1 m)))] at z; exact absurd (z (by norm_num)) (by norm_num)
  obtain ⟨i, e⟩ : ∃ i, 4 * g + 4 - j = i + 1 := ⟨4 * g + 3 - j, by omega⟩
  rw [e] at far; have no := apart f (show i < layers by omega) far
  exact ⟨i, by omega, _, congrArg _ (layer_at (show i < depth w by omega)), by simp [mixer, far, no]⟩
theorem means {fs X G v B q low} (k : Reach.Int.fits c) (C : KL.Menu.Chosen fs w G) (S : Sees G w (family c) v) (f : (family c).Format v) (flat : KL.Menu.capped w = 0) : let M := classed fs X B q low; Means M w (rules.meaning (program M w v) (numbers c M w v)) G := by
  intro M; rw [Means, S.x, S.code]; set a := program M w v; set N := numbers c M w v
  let _ := dial c; have T := tidy_old S.tidy; have c' : KL.Sized.fits Reach.room := (of_decide_eq_true k).1; have deep := C.deep.1; have wide (i) : width w = (KL.Sized.shape i v).c + 1 := S.wide ▸ (Nat.sub_add_cancel T.width.2).symm
  have len : a.layers.length = depth w := by simp [a, program, shape]
  have at' (i) (h : i < depth w) : a.layers.getD i [] = [(blocks v i).1, (blocks v i).2] := layer_at h
  have row (i s) : (normed (Ints.norm false) (width w) (opening v i) s).toRow = (@outer (KL.Sized.shape i v) i).row (v i) s.V := worded_row (N := @outer (KL.Sized.shape i v) i) rfl (by cases i <;> rfl) (wide i).symm
  have last (s) : (Ints.rules.finish a N.toNumbers s).capped = if depth w < layers then (normed (Ints.norm false) (width w) (opening v (depth w)) s).capped else 0 := by simp only [Ints.rules, N, numbers, Sized.numbers]; split <;> rfl
  have all (l i) (h : i ≤ depth w) (t) : let R := (rows c v (M.embed w l) · t); ((normed (Ints.norm false) (width w) (opening v i) (rules.before a N l i t).1).toRow = R i ∧ (rules.before a N l i t).1.behind = 0) ∧
      ((rules.before a N l i t).2 ↔ (∃ j < i, (R j).capped ≠ 0) ∨ (i ≠ 0 ∧ i = depth w ∧ i < layers) ∧ (R i).capped ≠ 0) := by
    induction i generalizing t with
    | zero => exact ⟨⟨row 0 _, rfl⟩, by simp [Rules.before]⟩
    | succ i ih =>
      replace h : i < _ := h; replace ih := ih h.le; dsimp only at ih ⊢
      let := KL.Sized.shape (i + 1) v
      have F := (facts c' T (format_old f) (h.trans_le deep) ((S.deep.2 _ (h.trans_le deep)).trans (if_pos h))).2 i.succ_ne_zero
      have next : (normed (Ints.norm false) (width w) (opening v (i + 1)) (rules.before a N l (i + 1) t).1).toRow = rows c v (M.embed w l) (i + 1) t := by
        rw [row, (two (at' i h)).1, Reach.Int.rows]
        refine congrArg ((outer 1).row _) ((ended (N := N.toNumbers) (a := a) (i := i) (live := live v) (o := opening v i) (s := first a N i (blocks v i).1 fun t => Ints.rules.enter a N.toNumbers ⟨i, 0⟩ (blocks v i).1 (rules.before a N l i t).1) F rfl (wide _) rfl fun r => ?_).trans
          (congrArg (ending _ _) (funext fun k => ?_)))
        · have := T.needs i (h.trans_le deep) ("experts", expertMask) (by simp [KL.Sized.family]) ((on_is "experts").trans r); have : expertMask.live v ≤ 64 := Super.Hybrid.live_le expertMask
          obtain ⟨W, hW, rfl, o⟩ := format_old f; rw [Sized.live, Nat.sub_add_cancel ‹_›]; exact ⟨⟨‹_›, ‹_›⟩, fun _ => live_is hW T o⟩
        rw [← funext fun t => (ih t).1.1, ← attends (N := N) (i := i) (live := live v) (o := opening v i) F rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (apart f (h.trans_le deep)) (fun u j m => (warm_is f ((S.deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _))) m).trans (if_neg u)) fun _ => ⟨rfl, rfl⟩, ← wide]
        exact opens (a := a) (X := fun t => normed (Ints.norm false) (width w) (opening v i) (rules.before a N l i t).1) (ih t).1.2
      refine ⟨⟨next, by rw [(two (at' i h)).1]; rfl⟩, ?_⟩
      have z : (rules.before a N l (i + 1) t).2 ↔ ((rules.before a N l i t).2 ∨ (rows c v (M.embed w l) i t).capped ≠ 0) ∨ i = depth w - 1 ∧ (Ints.rules.finish a N.toNumbers (rules.before a N l (i + 1) t).1).capped ≠ 0 := by
        rw [← (ih t).1.1, ← len]; exact (two (at' i h)).2
      rw [z, (ih t).2, last, Nat.exists_lt_succ_right]
      by_cases e : i + 1 = depth w
      · rw [← e, show (normed ..).capped = _ from congrArg (·.capped) next]; simp
      · simp [e, h.ne, show i ≠ depth w - 1 by omega]
  have form (l i t k) : let y := (rows c v (M.embed w l) i t).code k; (family c).x.of y = sixteenths y ∧ KL.Menu.Form.of (-2049, 0 :: 1 :: (List.range 12).map (2 ^ ·)) y = (sixteenths y + 3) / 8 := by
    have : 0 ≤ (rows c v (M.embed w l) i t).code k ∧ (rows c v (M.embed w l) i t).code k < 2 ^ 14   := Reach.Int.rows_eq .. ▸ Norm.code_range (@roomy (KL.Sized.shape i v) _ _ i).1 k
    generalize Row.code _ k = y at *
    have p := spell_bit (y / 2 ^ 2) 12; have r := spell_bit y 14; simp only [Spec.spell, zero_add] at p r
    simp only [Reach.Int.family, KL.Sized.family, KL.Menu.Form.of, weigh, weigh_range, zero_add, Nat.reduceAdd, ← bit_div y 2, p, show ∀ k, (2 : ℤ) ^ (k + 1) * bit y k = 2 * (2 ^ k * bit y k) from fun _ => by ring, ← mul_sum, r]
    rw [bit, bit, sixteenths]; omega
  refine Rules.agrees (a := a) (blocks v · |>.1) (fun i h => ⟨_, at' i (len ▸ h)⟩) fun l => ⟨fun _ => ?_, fun i h => funext fun k => ?_, funext fun k => ?_, ?_⟩ <;> simp only [len] at *
  · rw [← logit_eq C (n := 1) (x := fun _ k => (sixteenths ((rows c v (M.embed w l) (depth w) (l.length - 1)).code k) + 3) / 8) flat (by omega) fun j k => by rw [S.input, S.code]; cases j; exacts [(form ..).2, rfl], ← (all l _ le_rfl _).1.1, one_mul]
    exact congrArg (fun s : ℤ => (((_ * s - _) / _ : ℤ) : ℚ)) (sum_congr rfl fun k m => by simp only [Nat.mod_eq_of_lt (show k < width w from mem_range.1 m), ← steps]; rfl)
  · exact congrArg Int.cast ((steps _).trans (.trans (by rw [← (all l i h.le _).1.1]; rfl) (form ..).1.symm))
  · exact congrArg Int.cast ((steps _).trans (.trans (by rw [← (all l _ le_rfl _).1.1]; rfl) (form ..).1.symm))
  · rw [(all l _ le_rfl _).2, show M.Capped w l ↔ _ from capped_iff C, S.now, S.later]; simp only [Reach.Int.family, KL.Sized.family, Pi.zero_apply, ite_self, zero_add]
    refine ⟨?_, fun ⟨d, j, h, k⟩ => ?_⟩
    · rintro (⟨j, h, k⟩ | ⟨h, k⟩); exacts [⟨by omega, j + 1, by omega, by rwa [if_pos (by omega)]⟩, ⟨h.1, depth w + 1, by omega, by rwa [if_pos (by omega)]⟩]
    split_ifs at k with y; swap; · omega
    exact y.2.lt_or_eq.imp (⟨_, ·, k⟩) fun e : j - 1 = depth w => ⟨⟨d, trivial, by omega⟩, e ▸ k⟩
set_option maxHeartbeats 800000 in
attribute [local simp] Operation.rules Attention.rules StateSpace.rules Grouping.rules HeadNorm.rules KeysAndValues.rules Position.rules Column.rules Span.rules Selection.rules Router.rules Ints.norm Nat.mod_one in
theorem taken {M : Model} {more G v} (far : Depth.far) (S : Sees G w (family c) v) (lean : Depth.parted → KL.Sized.groupMask.live v ≤ 63 + 1)  (has : Depth.ints) : Taken (owned M.vocabulary ++ more) rules (program M w v) := by
  have z (i) := KL.Sized.shape_ok i v; have : 0 < width w := S.wide ▸ S.tidy.width.2; have := KL.Menu.width_le w; have : KL.Sized.expertMask.live v ≤ 64 := Super.Hybrid.live_le _; let Z := KL.Sized.shape 0 v
  refine ⟨⟨fun k => ([("W", width w), ("H", (Z.h + 1) * (Z.g + 1)), ("K", Z.h + 1), ("N", (Z.r + 1) * 128), ("E", 8 * live v)].lookup k).getD 1, ?_, _, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, .head _, if_pos has⟩), ?_⟩, formed fun i _ => ⟨nofun, ?_⟩, ?_⟩
  · have k : Z.ok := z 0; have : (Z.h + 1) * (Z.g + 1) ≤ 32 * 16 := Nat.mul_le_mul k.2.2.1 k.2.1; have := k.2.2.1; have := k.2.2.2.2
    have := Depth.picks_pos
    have l : Depth.parted → Z.r < 64 := fun p => by have := lean p; show _ - 1 < _; omega
    clear_value Z; unfold rooms; split_ifs <;> simp [*, List.lookup, Sized.live, Nat.succ_le_iff] at l ⊢ <;> omega
  · simp only [program, shape, Architecture.toTerm, architectureNode, Term.admits_node, Term.admitsFields_cons]; rw [slots S.deep.1 fun i _ => ?_]; · split <;> simp [List.lookup]
    have := (z (i + 1)).2.2.2.1
    rw [blocks]; cases turns _ <;> cases isFar _ <;> cases heats _ <;> cases routes _ <;> simp [far, late, mixer, Sized.mixer, second, Sized.shared, Ints.block, Ints.forties, Ints.routed, Llama.neurons, List.lookup, Term.listOf_eq, Z] at * <;> omega
  · refine List.forall_mem_cons.2 ⟨⟨_, rfl, ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, ?_⟩⟩
    · cases turns _ <;> cases isFar _ <;> cases heats _ <;> simp [late, mixer, Sized.mixer, Ints.forties]
    · cases routes _ <;> simp [Sized.shared, Ints.routed, Llama.neurons, Sized.live]; omega
  · simp [rules, Sized.rules, Ints.supports, program, shape, Ints.opens, ← forall_and]; intro i _
    rw [blocks]; cases turns _ <;> cases isFar _ <;> cases heats _ <;> cases routes _ <;> simp [forall_and, late, takes, plain, mixer, Sized.mixer, second, Sized.shared, Ints.block, Ints.forties, Ints.routed, Llama.neurons, Ints.takes, Ints.whole, Ints.plain]
end KL.Says.Menu.Chunks
