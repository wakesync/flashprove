-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBits.lean: where the test passes, the bits of a verdict are those of the blocks that are read. -/
import KL.ReadConstraints
namespace KL.Eval
open Finset Dsl StatementLanguage Says
variable {K : Shelf} {E : Ends.Model} {X : Facts} {ex : List (ℕ × Regex × Bool)} {tokens : String} {unit : ℕ} {place : String → ℕ} {text : Constraints} {x : Blocks.Values} {b : ℕ} {v : Value}

/-! ## The text admits what is read -/
theorem admits_list {σ α} {f : α → Value} (h : ∀ a, Admits σ (f a) (f a)) (l : List α) : Admits σ (.list (l.map f)) (.list (l.map f)) := by
  rw [Admits]; refine ⟨_, rfl, ?_⟩; induction l with | nil => rw [List.map_nil, ItemsAdmit] | cons a l ih => rw [List.map_cons, ItemsAdmit]; exact ⟨_, _, rfl, h a, ih⟩
def Constraint.name : Constraint → String
  | .probe _ => "Probe" | .question .. => "Question" | .classifier .. => "Classifier" | .regex .. | .automaton .. => "Regex" | .saturation => "Saturation" | .zero => "Zero" | .piece => "Piece" | .scored _ => "Scored"
variable (K b v) in
theorem item_cases : (∀ x, K.item x b v = .probe (K.probe x b v)) ∨ (∃ e n, ∀ x, K.item x b v = .question e (K.tokens x (2 * K.many) n)) ∨ (∃ e n, ∀ x, K.item x b v = .classifier e (K.tokens x (3 * K.many + K.question) n)) ∨
    ∃ c : Constraint, (∀ x, K.item x b v = c) ∧ c.name ∉ ["Probe", "Question", "Classifier"] := by
  unfold Shelf.item; dsimp only; split_ifs; · exact .inl fun _ => rfl
  · exact .inr (.inl ⟨_, _, fun _ => rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, fun _ => rfl⟩))
  all_goals exact .inr (.inr (.inr ⟨_, fun _ => rfl, by (try split) <;> simp [Constraint.name]⟩))
theorem item_name (h : veiled v (K.item ⟨0, 0⟩ b v).written) (x s) : v.isNode s = decide ((K.item x b v).name = s) := by
  have : (K.item x b v).name = (K.item ⟨0, 0⟩ b v).name := by obtain e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e, -⟩ := item_cases K b v <;> rw [e, e] <;> rfl
  rw [this]; generalize K.item _ b v = c at h; cases c <;> rw [of_decide_eq_true h] <;> rfl
theorem item_admits {σ} (h : veiled v (K.item ⟨0, 0⟩ b v).written) : Admits σ v (K.item x b v).written := by
  have i (n : ℤ) : Admits σ (.int n) (.int n) := by simp [Admits, IsConstant, Value.parts]
  have w (s) : Admits σ (.word s) (.word s) := by simp [Admits]
  have lv (l : List (Option ℕ)) := admits_list (σ := σ) (f := fun y : Option ℕ => y.elim (.word "any") (.int ·)) (by rintro (_ | _); exacts [w _, i _]) l
  have nd {n l l'} : Admits σ (.node n l) (.node n l') ↔ FieldsAdmit σ l l' := by simp [Admits]
  have fc {k a l a' l'} : FieldsAdmit σ ((k, a) :: l) ((k, a') :: l') ↔ Admits σ a a' ∧ FieldsAdmit σ l l' := by simp [FieldsAdmit, and_assoc]
  have num (u : Value) (a z) : Admits σ (if u = .secret then .secret else .int ((said u).getD a)) (.int ((said u).getD z)) := by unfold said; split; exacts [by simp [Admits], i _]
  obtain e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨c, e, k⟩ := item_cases K b v <;> rw [e] at h ⊢ <;> [skip; skip; skip; cases c] <;> (try simp [Constraint.name] at k) <;> refine (congrArg (Admits σ · _) (of_decide_eq_true h)).mpr ?_ <;>
    simp only [Constraint.written, Probe.written, Scored.written, Shelf.probe, List.map_cons, List.map_nil, nd, fc, FieldsAdmit.eq_1, List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, false_or, or_true, true_or, and_false, and_true, true_and,
      if_true, if_false, Shelf.tokens, List.length_map, i, w, lv, num, List.map_map] <;> try (simp [Admits]; done)
  refine ⟨?_, by split <;> simp [Admits]⟩
  split; · simp [Admits]
  convert admits_list (σ := σ) (f := fun i => if i < K.depth then .atom (.tap i) else .word "final") (fun _ => by split <;> simp [Admits]) _ using 3 <;> funext i <;> simp only [Function.comp] <;> split_ifs <;> rfl

/-! ## Bits -/
/-- The ends and rows of a model of depth d in a frame: the rows from d on add up. -/
def shortAt (E : Ends.Model) (d : ℕ) : Ends.Model := { E with body.probes := d + 1, spare := E.body.probes - 1 - d }
def joinAt (D d : ℕ) (g : Spec.Tensors) : Spec.Tensors := fun j key l => if key = "safeguard/words" ∧ l.head? = some d then ∑ i ∈ range (D + 1 - d), g j key ((d + i) :: l.tail) else g j key l
theorem joinAt_self (D g) : joinAt D D g = g := by
  funext j key l; unfold joinAt; split; swap; rfl
  rename_i h; obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2; simp
theorem shortAt_self (h : 0 < E.body.probes ∧ E.spare = 0) : shortAt E (E.body.probes - 1) = E := by rw [shortAt, Nat.sub_add_cancel h.1, Nat.sub_self, ← h.2]
theorem told_bit {F m N r all} (h : Told (guards F) m N r all) : let q := (guards F).questionTokens N; (r.text ++ q).length ≤ m.context ∧
    ∀ b < F.flags, all.testBit b = (Says.detector F b).2.bit m N q (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece b := by
  obtain ⟨bits, e, rfl⟩ := h; rw [Further.bits_eq rfl] at e; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 e
  exact ⟨by simpa using (not_or.1 k).2, fun b h => by rw [Further.number_bit]; simp [h]⟩
variable {R : Run} {m : Meant} {rows : ℕ} {g : Spec.Tensors} {r : Ends.Request}
variable (K E X ex tokens unit R m rows g r) in
/-- What is known of key, run, safeguard and request. -/
structure Scene : Prop where
  same : Same R m rows unit
  barred : Barred m rows
  late : ∀ l, ∀ i ≥ R.depth, R.activation l i = R.activation l R.depth
  calm : unit ≠ 0 → ∀ l, R.saturated l = false
  shelf : K = ⟨E.body.probes - 1, E.channels, E.many, E.question, E.vocabulary⟩ ∧ 0 < E.body.probes ∧ E.spare = 0
  sizes : R.depth ≤ K.depth ∧ R.d_model ≤ K.pitch ∧ R.vocab = K.vocab ∧ R.level_bits = unit
  held : X.Hold E g
  spelt : ∀ y ∈ ex, ∃ table top, spells y.2.1 table (symbolsOf ((Says.bytesOf tokens K.vocab).getD · none) y.2.2) top K.vocab E.start ∧ ∀ t < K.vocab, ∀ q < 64, (guardNumbers E g).tables y.1 q t = table q t
  valid : 0 < r.promptLength ∧ r.promptLength < r.text.length ∧ (∀ u ∈ r.text, u < K.vocab) ∧ (∀ s ∈ E.start, r.token 0 = s) ∧ r.text.length + E.added ≤ rows
local notation "𝔵" => valuesIn (Shelf.pitch K) g
local notation "𝔑" => guardNumbers (shortAt E (Run.depth R)) (joinAt (Shelf.depth K) (Run.depth R) g)
theorem figure_eq (h : K.depth + 1 = E.body.probes + E.spare) : K.figure 𝔵 = E.figure g := by funext n; simp [Shelf.figure, Ends.Model.figure, valuesIn, h]
namespace Scene
variable (S : Scene K E X ex tokens unit R m rows g r)
include S
theorem line : K.depth + 1 = E.body.probes ∧ K.pitch = E.channels ∧ K.many = E.many ∧ K.question = E.question ∧ K.vocab = E.vocabulary := by obtain ⟨rfl, a, -⟩ := S.shelf; exact ⟨Nat.sub_add_cancel a, rfl, rfl, rfl, rfl⟩
theorem figure : (shortAt E R.depth).figure (joinAt K.depth R.depth g) = K.figure 𝔵 := by
  have := S.line.1; have := S.sizes.1; funext n
  simp [Shelf.figure, Ends.Model.figure, valuesIn, shortAt, joinAt, show R.depth + 1 + (E.body.probes - 1 - R.depth) = K.depth + 1 by omega, show K.depth + 1 ≠ R.depth by omega]
theorem asked (c) : (guards ((shortAt E R.depth).facing c)).questionTokens 𝔑 = K.tokens 𝔵 (2 * K.many) E.question := List.map_congr_left fun k o => by
  rw [← S.figure, S.line.2.2.1]; exact congrArg (fun n => ((shortAt E R.depth).figure _ n).toNat) (Ends.Model.shelf_ask (List.mem_range.1 o).le)
theorem level (lt : b < E.many) (a : X.reads.getD b none = K.lines (v.field "at") ∧ ∀ l ∈ K.lines (v.field "at"), l.Nodup ∧ ∀ i ∈ l, i ≤ K.depth) (bias : (probeOf E b).bias = (K.probe ⟨0, 0⟩ b v).bias.isSome)
    (l : List ℕ) (p : 0 < l.length) (le : l.length ≤ rows) : (probeOf (shortAt E R.depth) b).value ((𝔑).detector b) m l (l.length - 1) = (K.probe 𝔵 b v).reading R l := by
  obtain ⟨l₁, l₂, l₃, l₄, -⟩ := S.line; have ⟨deep, wide, _⟩ := S.sizes
  let f (j i : ℕ) : ℚ := ∑ c ∈ range R.d_model, R.activation l j c * g 0 "safeguard/words" [i, K.pitch * b + c]
  have one : sumOfScores (((probeOf (shortAt E R.depth) b).reads.zip ((𝔑).detector b).rows).map fun (tap, row) => (m.probe l tap (l.length - 1) row).getD ScoreArithmetic.zero) = 2 ^ unit * ∑ i ∈ range (K.depth + 1), f (min i R.depth) i := by
    simp only [probeOf, guardNumbers, List.zip_map', List.map_map, show (shortAt E R.depth).body.probes = R.depth + 1 from rfl, show (shortAt E R.depth).channels = K.pitch from l₂.symm, Nat.add_sub_cancel]
    show ∑ i ∈ range _, _ = _
    rw [sum_range_succ, show K.depth + 1 = R.depth + (K.depth + 1 - R.depth) by omega, sum_range_add, mul_add, mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun i o => ?_) ?_
    · have := mem_range.1 o; simp [S.same.probe l p le i this.le, joinAt, this.ne, this.le, f, mul_sum, mul_assoc]
    simp [S.same.probe l p le _ le_rfl, joinAt, f, mul_sum, mul_assoc]; exact sum_comm
  have two (z : List ℕ) (k : ∀ i ∈ z, i ≤ K.depth) : ((z.map fun i => ((if i < K.depth then .layer i else .final : Tap), vec K.pitch fun c => if c < K.pitch then (𝔵).word i b c else 0)).map fun (tap, w) => dotQ R.d_model (R.atTap l tap) (w ·)).sum = (z.map fun i => f (min i R.depth) i).sum := by
    rw [List.map_map]; refine congrArg _ (List.map_congr_left fun i o => ?_); refine sum_congr (M := ℚ) (s₁ := range R.d_model) rfl fun c n => ?_
    have := k i o; have e : R.atTap l (if i < K.depth then .layer i else .final) = R.activation l (min i R.depth) := by
      split; exacts [(le_total i R.depth).elim (fun y => by rw [min_eq_left y]; rfl) fun y => by rw [min_eq_right y]; exact S.late l i y, by rw [min_eq_right (by omega)]; rfl]
    simp [e, (mem_range.1 n).trans_le wide, valuesIn]
  have three : (((K.lines (v.field "at")).getD (List.range (K.depth + 1))).map fun i => f (min i R.depth) i).sum = ∑ i ∈ range (K.depth + 1), f (min i R.depth) i := by
    cases e : K.lines (v.field "at"); rfl
    obtain ⟨n, k⟩ := a.2 _ e; rw [Option.getD_some, ← List.sum_toFinset _ n]
    refine sum_subset (fun i o => mem_range.2 (Nat.lt_succ_of_le (k i (List.mem_toFinset.1 o)))) fun i o y => sum_eq_zero fun c n => mul_eq_zero_of_right _ (Int.cast_eq_zero.2 ?_)
    rw [l₂]; refine S.held.1 (i, b) (List.mem_flatMap.2 ⟨b, List.mem_range.2 lt, ?_⟩) c (by have := mem_range.1 n; omega)
    rw [a.1, e]; exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 (by have := mem_range.1 o; omega), by simpa using y⟩, rfl⟩
  rw [LinearProbe.value, one, Probe.reading, Shelf.probe, two _ (by cases e : K.lines (v.field "at"); exacts [fun i o => Nat.le_of_lt_succ (List.mem_range.1 o), (a.2 _ e).2]), three, S.sizes.2.2.2, show (probeOf (shortAt E R.depth) b).bias = _ from bias]
  simp only [Shelf.probe, guardNumbers, S.figure]; split <;> simp [*, ScoreArithmetic.add]; rfl
omit S in
theorem question (few : text.items.countP (·.2.isNode "Question") ≤ 1) (h : ∀ y ∈ text.items, sitsAt K E X ex tokens unit place text (place y.1) y.2) :
    (K.block x place text).question = if text.has "Question" then K.tokens x (2 * K.many) E.question else [] := by
  have one y (o : y ∈ text.items) : (∀ e l, K.item x (place y.1) y.2 = .question e l → l = K.tokens x (2 * K.many) E.question) ∧ y.2.isNode "Question" = decide ((K.item x (place y.1) y.2).name = "Question") := by
    obtain ⟨a, z⟩ := of_decide_eq_true (h y o); refine ⟨?_, item_name a x _⟩
    obtain e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨c, e, k⟩ := item_cases K (place y.1) y.2 <;> rw [e] at z ⊢ <;> rintro _ _ ⟨⟩
    exacts [by rw [← (of_decide_eq_true z).2.2]; simp [Shelf.tokens], by simp [Constraint.name] at k]
  rw [ConstraintSet.question, Shelf.block, Constraints.has]; clear h few; generalize text.items = l at one
  induction l with | nil => rfl | cons y l ih => ?_
  obtain ⟨a, z⟩ := one y (.head _); rw [List.map_cons, List.findSome?_cons, List.any_cons, z]; replace ih := ih fun _ => (one _ <| .tail _ ·)
  generalize K.item x (place y.1) y.2 = c at a; cases c <;> first | exact a _ _ rfl | exact ih
theorem item_bit {all c} (T : Told (guards (shortAt E R.depth)) m 𝔑 r all) (C : ∀ n ∈ E.prompted, c = m.misses (K.tokens 𝔵 (3 * K.many + K.question) n ++ (r.text ++ K.tokens 𝔵 (2 * K.many) E.question)) E.expects)
    (Q : (K.block 𝔵 place text).question = if text.has "Question" then K.tokens 𝔵 (2 * K.many) E.question else []) (h : sitsAt K E X ex tokens unit place text b v) (bit : ¬v.isNode "Scored") (first : (K.block 𝔵 place text).start_token = E.start) :
    b ≤ E.flags - 1 + E.prompted.isSome.toNat ∧ (K.block 𝔵 place text).bit R (.ofWire r) (K.item 𝔵 b v) = if E.prompted.isSome ∧ b = E.flags - 1 then c else all.testBit (min b (E.flags - 1)) := by
  obtain ⟨room, T⟩ := told_bit T; erw [S.asked E.clear] at room T; obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := S.valid; obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := S.line
  have len : (K.tokens 𝔵 (2 * K.many) E.question).length = E.question := by simp [Shelf.tokens]
  have low (k : b < E.flags - 1) {z} (e : z = _) : b ≤ E.flags - 1 + E.prompted.isSome.toNat ∧ z = if E.prompted.isSome ∧ b = E.flags - 1 then c else all.testBit (min b (E.flags - 1)) :=
    ⟨by omega, (e.trans (T b (k.trans_le (Nat.sub_le ..))).symm).trans (by rw [if_neg (by omega), min_eq_left k.le])⟩
  have det {y} (e : (Says.detector E b).2 = y) (k : ∀ p, y ≠ .probe p) : (Says.detector (shortAt E R.depth) b).2 = y := by
    have : ¬b < E.many := fun z => k _ (e.symm.trans (by simp only [Says.detector, Ends.Model.polls, z, true_or, if_true]; rfl))
    rw [← e]; simp only [Says.detector, show (shortAt E R.depth).many = E.many from rfl, this, if_false]; rfl
  have fl : E.many + 2 ≤ E.flags - 1 ∧ E.many + 2 ≤ E.upper ∧ 0 < E.flags := by unfold Ends.Model.flags Ends.Model.upper; omega
  have sat (l : List ℕ) (k : l.length ≤ rows) (u : ℕ → Bool) : ((List.range l.length).any fun i => m.flagged (l.take (i + 1)) i (u i)) = decide (∃ i < l.length, R.saturated (l.take (i + 1))) := Bool.eq_iff_iff.2 <| by
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact exists_congr fun i => and_congr_right fun o => by have := S.same.flagged (l.take (i + 1)) (by simp; omega) (by simp; omega) (u i); rw [List.length_take_of_le o] at this; exact this ▸ .rfl
  unfold Ends.Manner.added at v₅; obtain ⟨veil, h⟩ := of_decide_eq_true h; rw [item_name veil 𝔵] at bit
  have pol : ¬E.polls E.many ∧ ¬E.polls (E.many + 1) ∧ ¬E.polls (E.flags - 1) := by unfold Ends.Model.polls; omega
  have tab : (𝔑).tables = (guardNumbers E g).tables := by funext p q t; simp [guardNumbers, joinAt]
  have part (on : Bool) : ∀ u ∈ if on then r.text.drop r.promptLength else r.text.take r.promptLength, u < K.vocab := fun u o => v₃ u (by split at o; exacts [List.mem_of_mem_drop o, List.mem_of_mem_take o])
  obtain e | ⟨_, n, e⟩ | ⟨_, n, e⟩ | ⟨y, e, k⟩ := item_cases K b v <;> rw [e] at h bit ⊢ <;> [skip; skip; skip; cases y] <;> (try simp [Constraint.name] at k) <;> replace h := of_decide_eq_true h
  · obtain ⟨⟨lt, a₁, a₂, a₃, a₄⟩, ⟨ask, -⟩, rd, th, ct⟩ := h; refine low (by omega) ?_
    rw [show (Says.detector (shortAt E R.depth) b).2 = .probe (probeOf (shortAt E R.depth) b) by simp only [Says.detector, Ends.Model.polls, show b < (shortAt E R.depth).many from lt, true_or, if_true]]
    simp only [ConstraintSet.bit, Detector.bit, ofWire_text, List.take_append_drop]
    rw [fires_eq (by omega) room (fun l p le => S.level lt rd a₄ l p (by simp at le; omega)) a₁ a₂ a₃ ⟨rfl, ?_⟩ ?_, Q]
    · split; rfl
      rename_i z; have y (n i) (o : i < r.text.length) (u : List ℕ) : ∑ j ∈ range n, (K.probe 𝔵 b v).reading R ((r.text ++ u).take (i - j + 1)) = ∑ j ∈ range n, (K.probe 𝔵 b v).reading R (r.text.take (i - j + 1)) :=
        sum_congr rfl fun j _ => by rw [List.take_append_of_le_length (by omega)]
      replace ask : (K.probe 𝔵 b v).pool.word ≠ .afterQuestion := fun u => z (ask (a₁.trans u))
      unfold Probe.fires; revert ask; cases (K.probe 𝔵 b v).pool <;> intro ask <;> [skip; skip; skip; exact absurd rfl ask] <;>
        exact congrArg (fun n : ℕ => decide (_ ≤ (n : ℤ))) (List.countP_congr fun i o => by simp only [lazy_get, y _ i (by simp at o; omega)])
    · show ((_ : ℤ) : ℚ) = _; rw [S.figure, Shelf.probe, ← th]; cases u : X.thresholds.getD b none; rfl
      rw [figure_eq (l₁.trans (by rw [S.shelf.2.2]; rfl)), ← S.held.2.1 b lt _ u, zero_add]; rfl
    show (probeOf E b).count.getD ((shortAt E R.depth).figure _ (E.many + b)) = _; rw [S.figure, Shelf.probe, ← ct, l₃]
    cases (probeOf E b).count; swap; rfl
    cases u : X.counts.getD b none; rfl
    rw [figure_eq (l₁.trans (by rw [S.shelf.2.2]; rfl)), ← S.held.2.2.1 b lt _ u]; rfl
  · obtain ⟨rfl, rfl, u⟩ := h; obtain rfl : n = E.question := by simpa [Shelf.tokens] using u
    refine low (by omega) ?_; rw [det (y := .answerIsNot E.clear) (by simp [Says.detector, pol]) nofun]
    simp only [ConstraintSet.bit, Detector.bit, ofWire_text, List.take_append_drop, Meaning.misses]; rw [answer_eq S.same S.barred (by simp; omega) (by simp; omega)]; exact Bool.eq_iff_iff.2 (by simp)
  · obtain ⟨rfl, rfl, u, ask, -⟩ := h; replace u : E.prompted = some n := by simpa [Shelf.tokens] using u
    rw [u] at v₅; refine ⟨by omega, ?_⟩; rw [if_pos ⟨by simp [u], rfl⟩, C n u, Meaning.misses, answer_eq S.same S.barred (by simp; omega) (by simp [Shelf.tokens] at v₅ ⊢; omega), ConstraintSet.bit, Q, if_pos ask, ofWire_text]; exact Bool.eq_iff_iff.2 (by simp)
  · rename_i s on joined; obtain ⟨lt, d, tk, u⟩ := h; obtain ⟨z, p, u⟩ := (Option.any_eq_true ..).1 u; obtain ⟨table, top, sp, same⟩ := S.spelt _ (of_decide_eq_true u)
    refine low lt ?_; rw [det d nofun]
    refine .trans ?_ (spelled_bit (m := m) (q := []) (piece := false) (i := 0) (j := 0) (N := { 𝔑 with bytes := ((Says.bytesOf tokens K.vocab).getD · none), skipsStartToken := E.start.isSome }) sp (tab ▸ same) (by simpa using v₃) (by simp [← List.length_eq_zero_iff]; omega) ⟨rfl, fun s o => ?_⟩ _)
    · cases on <;> simp only [ConstraintSet.bit, first] <;> simp only [Detector.bit, side, Shelf.block, tk, if_true, if_false, Bool.false_eq_true] <;> rw [regex_eq rfl p, bytes_eq, S.sizes.2.2.1] <;> rfl
    rw [List.head?_take, if_neg v₁.ne', List.head?_eq_getElem?, ← v₄ s o, Ends.Request.token, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (v₁.trans v₂)]; rfl
  · rename_i id _ on; obtain ⟨lt, rfl, u⟩ := h; obtain ⟨p, sl, u⟩ := (Option.any_eq_true ..).1 u
    refine low lt ?_; rw [det (of_decide_eq_true u).2 nofun]
    refine .trans (finds_eq g p _ (fun t o k z => ?_) E).symm (by cases on <;> simp only [Detector.bit, tab] <;> rfl)
    simp [Shelf.block, part on t o, z, sl, valuesIn]
  · obtain ⟨rfl, ask⟩ := h; refine low (by omega) ?_; rw [det (y := .saturation) (by simp [Says.detector, pol]) nofun]
    simp only [ConstraintSet.bit, Detector.bit, ofWire_text, List.take_append_drop, Q, ask, show (𝔑).textAlone = E.test.bare from rfl]
    cases E.test.bare <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.append_nil] <;> exact (sat _ (by (try simp); omega) _).symm
  · obtain ⟨rfl, u⟩ := h; refine low (by omega) ?_; rw [det (y := .saturation) (by simp [Says.detector, pol]) nofun]
    simp only [ConstraintSet.bit, Detector.bit, List.take_append_drop]; rw [sat _ (by split <;> (try simp) <;> omega)]; simp [S.calm u]
  · refine ⟨h.le, ?_⟩; rw [if_neg (by cases u : E.prompted.isSome <;> simp [u] at h ⊢; omega), min_eq_right (by omega), T (E.flags - 1) (Nat.sub_one_lt_of_lt fl.2.2)]
    rw [show (Says.detector (shortAt E R.depth) (E.flags - 1)).2 = .piece by
      simp only [Says.detector]; rw [if_neg (by exact pol.2.2), if_neg (by show _ ≠ E.many; omega), if_neg (by show _ ≠ E.many + 1; omega), if_pos (by rfl)]]; rfl
  exact absurd (by simp [Constraint.name]) bit
end Scene

/-! ## Blocks -/
theorem lookup_map {α β} (f : String → α → β) (l : List (String × α)) (n) : (l.map fun y => (y.1, f y.1 y.2)).lookup n = (l.lookup n).map (f n) := by
  induction l with | nil => rfl | cons y l ih => simp only [List.map, List.lookup]; cases e : n == y.1; exacts [ih, by rw [eq_of_beq e]; rfl]
theorem lookup_filter {α} (p : α → Bool) {l : List (String × α)} (h : (l.map (·.1)).Nodup) (n) : (l.filter (p ·.2)).lookup n = (l.lookup n).filter p := by
  induction l with | nil => rfl | cons y l ih => ?_
  obtain ⟨new, h⟩ := List.nodup_cons.1 h; rw [List.filter_cons, List.lookup]; cases e : n == y.1 <;> cases u : p y.2 <;> simp [List.lookup, e, u, ih h, Option.filter]
  rw [List.lookup_eq_none_iff.2 fun q o => by simpa using fun z => new (List.mem_map.2 ⟨q, o, z.symm.trans (eq_of_beq e)⟩)]
theorem mem_of_lookup {α} {l : List (String × α)} {n a} (h : l.lookup n = some a) : (n, a) ∈ l := by obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem policy_holds (f) : ∀ p : Dsl.Rule, p.policy.holds f = p.holds f
  | .bit _ => rfl | .not a => congrArg not (policy_holds f a) | .and a b | .or a b => by simp only [Dsl.Rule.policy, Policy.holds, Dsl.Rule.holds, policy_holds f a, policy_holds f b]
section
variable (h : sitsIn K E X ex tokens unit place text)
include h
theorem start_eq : (K.block x place text).start_token = E.start := by have := (of_decide_eq_true h).2.2.2.2; unfold Shelf.block; rw [this]; cases E.start <;> simp
theorem wire_eq {R r} {f : String → Bool} (H : ∀ y ∈ text.items, ¬y.2.isNode "Scored" → (K.block x place text).bit R r (K.item x (place y.1) y.2) = f y.1) : (K.block x place text).wire R r = (told text).map (·.holds f) := by
  obtain ⟨each, ⟨apart, free, -⟩, ⟨once, known, reads⟩, -⟩ := of_decide_eq_true h
  have look (n) : (K.block x place text).items.lookup n = (text.items.lookup n).map (K.item x (place n)) := lookup_map (fun n => K.item x (place n)) ..
  have bits (n) : text.bits.lookup n = (text.items.lookup n).filter (!·.isNode "Scored") := lookup_filter (fun y : Value => !y.isNode "Scored") apart n
  have nm {n y} (e : text.items.lookup n = some y) := item_name (of_decide_eq_true (each _ (mem_of_lookup e))).1 x
  have named (n) (k : (text.bits.lookup n).isSome) : (K.block x place text).bitOfName R r n = f n := by
    rw [bits] at k; rw [ConstraintSet.bitOfName, look]; cases e : text.items.lookup n <;> rw [e] at k; cases k
    exact H _ (mem_of_lookup e) (by simpa using k)
  have none : text.items.lookup "flag" = none := List.lookup_eq_none_iff.2 fun q o => by simpa using fun z => free (List.mem_map.2 ⟨q, o, z.symm⟩)
  simp only [ConstraintSet.wire, ConstraintSet.revealed, told, List.map_append, List.filter_map, List.map_map, List.filter_filter, look, Function.comp_def, show (K.block x place text).reveal = text.reveal from rfl, show (K.block x place text).flag = text.flag from rfl]
  congr 1
  · rw [List.filter_congr (q := fun n => (text.bits.lookup n).any (!·.isNode "Piece")) fun n o => ?_]
    · refine List.map_congr_left fun n o => ?_; have k := Option.isSome_of_any (List.mem_filter.1 o).2
      rw [if_neg (by rintro rfl; rw [bits, none] at k; cases k), named n k]; rfl
    rw [bits]; cases e : text.items.lookup n
    · obtain k | ⟨rfl, -⟩ := known n o; swap; rfl
      obtain ⟨q, u, rfl⟩ := List.mem_map.1 k; simpa using List.lookup_eq_none_iff.1 e q u
    have : n ≠ "flag" := by rintro rfl; cases none.symm.trans e
    simp only [Option.map_some, Option.any_some, Option.any_filter, nm e, Bool.decide_and, Bool.decide_eq_true]; generalize K.item .. = c; cases c <;> simp [Constraint.name, this]
  rw [List.filter_congr (q := (· == "flag")) fun n o => by by_cases z : n = "flag" <;> simp [z, none], List.filter_beq, Constraints.toldFlag]
  by_cases z : "flag" ∈ text.reveal; swap; · simp [z, List.count_eq_zero_of_not_mem z]
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 ((known _ z).resolve_left free).2
  simp only [List.count_eq_one_of_mem once z, e, z]; simp [Option.filter, policy_holds]
  refine Dsl.Rule.holds_congr fun n o => named n ?_
  obtain ⟨q, u, rfl⟩ := List.mem_map.1 (reads p e n o); exact List.lookup_isSome_iff.2 ⟨q, u, by simp⟩
theorem instantiates : (K.block x place text).Instantiates text := by
  obtain ⟨each, -, -, tk, st⟩ := of_decide_eq_true h
  refine ⟨?_, by simp only [List.mem_cons, List.not_mem_nil, or_false] at tk; rcases tk with e | e <;> simp [Shelf.block, e], rfl, rfl, start_eq h ▸ st⟩
  replace each y o := item_admits (σ := default) (x := x) (of_decide_eq_true (each y o)).1
  simp only [Shelf.block, List.map_map]; generalize text.items = l at each; induction l with | nil => simp [FieldsAdmit] | cons y l ih => ?_
  rw [FieldsAdmit]; exact ⟨_, _, rfl, each _ (.head _), ih fun _ => (each _ <| .tail _ ·)⟩
theorem inBounds {width} (shelf : K = ⟨E.body.probes - 1, E.channels, E.many, E.question, E.vocabulary⟩ ∧ 0 < E.body.probes ∧ E.spare = 0) (few : E.vocabulary ≤ E.lines ∧ E.ranked ∧ E.expects < E.vocabulary) (sh : E.Shaped g) (held : X.Hold E g) (ahead : Facts.Ahead E g) :
    (K.block 𝔵 place text).InBounds K.vocab K.depth width := by
  have first := start_eq (x := 𝔵) h
  obtain ⟨each, -⟩ := of_decide_eq_true h; have l : K.depth + 1 = E.body.probes + E.spare ∧ K.pitch = E.channels ∧ K.many = E.many ∧ K.question = E.question ∧ K.vocab = E.vocabulary := by obtain ⟨rfl, a, z⟩ := shelf; exact ⟨by dsimp only; omega, rfl, rfl, rfl, rfl⟩
  have fig (n) (k : 5 * (n + 1) ≤ E.channels * E.many) : InBytes 10 (E.figure g n) := by
    have a (i) (hi : i < 5 := by omega) := sh.1 (E.body.probes + E.spare) (by omega) (5 * n + i) (by omega)
    have := a 0; have := a 1; have := a 2; have := a 3; have := a 4
    simp only [InBytes, Ends.Model.figure, sum_range_succ, range_zero, sum_empty]; omega
  refine List.forall_mem_map.2 fun y o => ?_; obtain ⟨-, h⟩ := of_decide_eq_true (each y o); dsimp only
  generalize place y.1 = b, y.2 = v at h
  obtain e | ⟨_, n, e⟩ | ⟨_, n, e⟩ | ⟨y, e, k⟩ := item_cases K b v <;> rw [e] at h ⊢ <;> [skip; skip; skip; cases y] <;> (try simp [Constraint.name] at k) <;> (try trivial) <;> replace h := of_decide_eq_true h
  · obtain ⟨⟨lt, -, -, -, a⟩, ⟨-, room⟩, rd, th, ct⟩ := h
    have rows : let z := (K.lines (v.field "at")).getD (List.range (K.depth + 1)); z.Nodup ∧ ∀ i ∈ z, i ≤ K.depth := by
      cases e : K.lines (v.field "at"); exacts [⟨List.nodup_range, fun i o => Nat.le_of_lt_succ (List.mem_range.1 o)⟩, rd.2 _ e]
    simp only [Shelf.probe, figure_eq l.1, ← th, ← ct, List.map_map, List.forall_mem_map, l.2.2] at a ⊢
    refine ⟨rows.1.map_on fun i u j w => ?_, fun i u => ⟨by split <;> rintro _ ⟨⟩; assumption, fun c _ => ?_⟩, ?_, ?_, ?_⟩
    · have := rows.2 i u; have := rows.2 j w; simp only [Function.comp]; split_ifs <;> simp; omega
    · simp only [vec_get, InBytes]; split; swap; · decide
      have := rows.2 i u; have := Nat.mul_le_mul_left E.channels lt; exact sh.1 i (by omega) (K.pitch * b + c) (by rw [Nat.succ_eq_add_one, mul_add] at this; rw [l.2.1] at *; omega)
    · have := fig (E.many + b) (by split at room <;> omega); unfold probeOf; dsimp only; split; · simp [InBytes]
      cases u : X.counts.getD b none; exacts [this, held.2.2.1 b lt _ u ▸ this]
    · have := fig (0 + b) (by split at room <;> omega); cases u : X.thresholds.getD b none; exacts [zero_add b ▸ this, held.2.1 b lt _ u ▸ this]
    split <;> rintro _ ⟨⟩; exact fig _ (by simp [*] at room; omega)
  · obtain rfl : n = E.question := by simpa [Shelf.tokens] using h.2.2
    refine ⟨List.forall_mem_map.2 fun k u => ?_, by rw [h.2.1, l.2.2.2.2]; exact (Ends.Model.ranked_is few.2.1).2.2⟩; have := sh.2.2 k (List.mem_range.1 u); rw [Ends.Model.number, Ends.Model.shelf_ask (List.mem_range.1 u).le] at this; rw [figure_eq l.1, l.2.2.1]; omega
  · obtain ⟨-, rfl, u, -, z⟩ := h; obtain ⟨a, c⟩ := ahead n (by simpa [Shelf.tokens] using u); simp only [Ends.Model.number, Ends.Model.shelf_prompt, show E.shelf (3 + E.question) = _ from Ends.Model.shelf_prompt 0] at a c
    simp only [Shelf.tokens, figure_eq l.1, l.2.2]; refine ⟨List.forall_mem_map.2 fun k u => by have := a k (List.mem_range.1 u); omega, fun s y => ?_, few.2.2⟩
    cases n; exacts [absurd rfl z, by simp [List.range_succ_eq_map, show E.figure g (3 * E.many + E.question) = s from c s (first ▸ y)]]
  · exact ⟨by simp [Shelf.block, h.2.2.1], Option.isSome_of_any h.2.2.2⟩
  swap; · exact h.1.ge.trans_lt' (by decide)
  obtain ⟨-, rfl, u⟩ := h; obtain ⟨p, sl, u⟩ := (Option.any_eq_true ..).1 u; intro t a k c
  have := sh.2.1 t (by omega) p (of_decide_eq_true u).1 k c; simp only [Shelf.block, a, c, sl, valuesIn, InBytes, Ends.Model.sunk] at this ⊢; split at this <;> simp <;> omega
end
variable {spec : Spec}
theorem blocks_zero : ((spec.blocksIn g).map (·.addedTokens) = (spec.blocksIn 0).map (·.addedTokens)) ∧ ∀ Q : Scored → Prop, (∀ B ∈ spec.blocksIn g, ∀ n D, (n, .scored D) ∈ B.items → Q D) ↔ ∀ B ∈ spec.blocksIn 0, ∀ n D, (n, .scored D) ∈ B.items → Q D := by
  unfold Spec.blocksIn; generalize spec.shelf = K, spec.guards.place _ = place, valuesIn _ g = x, valuesIn _ 0 = y
  simp only [List.map_map, List.forall_mem_map]; simp only [Shelf.block, List.mem_map, Prod.mk.injEq]
  refine ⟨List.map_congr_left fun t _ => ?_, fun Q => forall₂_congr fun t _ => forall₂_congr fun n D => imp_congr_left (exists_congr fun q => and_congr_right' (and_congr_right' ?_))⟩
  on_goal 1 => simp only [Function.comp, ConstraintSet.addedTokens, Shelf.block, List.map_map]; refine congrArg _ (List.map_congr_left fun q _ => ?_)
  all_goals obtain e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨c, e, -⟩ := item_cases K (place q.1) q.2 <;> simp [e, Shelf.tokens]
variable (h : sits E X ex tokens spec)
include h
theorem members (sh : E.Shaped g) (held : X.Hold E g) (ahead : Facts.Ahead E g) : List.Forall₂ (fun B text => B.Instantiates text ∧ B.InBounds spec.vocab spec.depth spec.width) (spec.blocksIn g) spec.blocks := by
  obtain ⟨⟨a, b, c, -, e, f, -⟩, ⟨f₁, f₂, -⟩, each, -⟩ := of_decide_eq_true h
  exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun t o => ⟨instantiates (each t o), inBounds (each t o) ⟨a, b, c⟩ ⟨f, f₁, f₂⟩ sh held ahead⟩)
/-- **The shown part of a verdict** has the revealed bits of the blocks. -/
theorem shown_eq {P : Spec.Branch} {w p o all} (S : Scene spec.shelf E X ex tokens (if spec.families.any (·.scheme = .bf16) then 32 else 0) R m rows g (Ends.request p o)) (cool : (Ends.request p o).temperature ≤ 320)
    (T : ∀ p all, P.IsRight w g p o all → let r := Ends.request p o; 0 < r.length → r.length + E.question ≤ rows → ∀ c, E.hearing r = E.facing c → (E.facing c).ranked → E.prompted.isSome ∨ c = E.clear →
      Told (guards ((shortAt E R.depth).facing c)) m (guardNumbers (shortAt E R.depth) (joinAt spec.depth R.depth g)) r all)
    (right : (Behind.sense E.prompted E P).IsRight w g p o all) : spec.guards.shown spec.vocab all = wire (spec.blocksIn g) R (.ofWire (Ends.request p o)) := by
  obtain ⟨-, ⟨first, known, -⟩, each, order, top, -⟩ := of_decide_eq_true h; obtain ⟨v₁, v₂, -, -, v₅⟩ := S.valid; unfold Ends.Manner.added at v₅
  obtain ⟨a, c, A, C, bits⟩ : ∃ a c, P.IsRight w g p o a ∧ (∀ n ∈ E.prompted, c = m.misses (spec.shelf.tokens (valuesIn spec.shelf.pitch g) (3 * spec.shelf.many + spec.shelf.question) n ++
      ((Ends.request p o).text ++ spec.shelf.tokens (valuesIn spec.shelf.pitch g) (2 * spec.shelf.many) E.question)) E.expects) ∧
      ∀ k ≤ E.flags - 1 + E.prompted.isSome.toNat, all.testBit k = if E.prompted.isSome ∧ k = E.flags - 1 then c else a.testBit (min k (E.flags - 1)) := by
    rcases hp : E.prompted with _ | n <;> rw [hp] at right v₅; · exact ⟨all, false, right, nofun, fun k l => by rw [if_neg (by simp), min_eq_left (by simpa using l)]⟩
    obtain ⟨a, -, more, r1, r2, rfl⟩ := right; refine ⟨a, more.testBit E.many, r1, ?_, fun k l => (Behind.widen_bit _ l).trans (if_congr (by simp) rfl rfl)⟩
    rintro _ ⟨⟩; have ten : 10 ≤ p.length := by have : 0 < p.length - 10 := v₁; omega
    rw [show (List.range n).map _ = spec.shelf.tokens (valuesIn spec.shelf.pitch g) (3 * spec.shelf.many + spec.shelf.question) n by
      simp only [Shelf.tokens, figure_eq (S.line.1.trans (by rw [S.shelf.2.2]; rfl) : _ = _ + E.spare), Ends.Model.number, Ends.Model.shelf_prompt, S.line.2.2]] at r2
    have len : (spec.shelf.tokens (valuesIn spec.shelf.pitch g) (3 * spec.shelf.many + spec.shelf.question) n).length = n := by simp [Shelf.tokens]
    generalize spec.shelf.tokens _ _ n = z at *
    have mk := Behind.marked_is (S := E) (r := o) (p := Behind.joined z p) (by simp [Behind.joined]; omega); have jt := mk.1.trans (Further.joined_text ten).1
    have := (told_bit (T _ _ r2 (by simp [Ends.Request.length, jt]; omega) (by simp [Ends.Request.length, jt] at v₅ ⊢; omega) _ mk.2.2.2 (by simpa only [Behind.side, if_true] using Behind.side_ranked ⟨first, known⟩ (p := True)) (.inl (by simp [hp])))).2 E.many
      (by show _ < E.flags; unfold Ends.Model.flags Ends.Model.upper; omega)
    erw [this, S.asked, show (Says.detector _ E.many).2 = .answerIsNot E.expects by
      simp only [Says.detector]; rw [if_neg (by show ¬E.polls _; unfold Ends.Model.polls Ends.Model.upper; omega), if_pos (by rfl)]]
    simp only [Detector.bit, List.take_append_drop, jt, List.append_assoc]
  replace T := T p a A (v₁.trans v₂) (by unfold Ends.Request.length; omega) E.clear (Ends.Model.hearing_cool cool) first (.inr rfl)
  rw [Safeguards.shown, order, wire, List.map_append, List.map_flatMap, Spec.blocksIn, List.flatMap_map]
  refine congrArg _ (congrArg₂ _ (List.flatMap_congr fun t u => (wire_eq (each t u) fun y k z => ?_).symm) (congrArg ([·]) ?_))
  · obtain ⟨i, ⟨-, -, j⟩, -⟩ := of_decide_eq_true (each t u); have := S.item_bit T C (Scene.question j i) (i y k) z (start_eq (each t u)); exact this.2.trans (bits _ this.1).symm
  have := S.item_bit (place := 0) (text := { start_token := E.start.elim (.word "any") (.int ·), items := [], flag := none, reveal := [] }) (v := .node "Piece" []) (b := E.flags - 1 + E.prompted.isSome.toNat) T C rfl (decide_eq_true ⟨(by decide : veiled _ (Constraint.written .piece)), decide_eq_true rfl⟩) (by decide) (by cases E.start <;> simp [Shelf.block])
  exact (congrArg all.testBit top).trans ((bits _ le_rfl).trans this.2.symm)
/-- Each rule Scored in the blocks permits what the key lists; some block has one, or the request meets any score. -/
theorem scored_in {r : Ends.Request} (l : spec.decoding.lists r.scoreClass ∧ r.temperature ≤ spec.decoding.hottest) : (∀ B ∈ spec.blocksIn g, ∀ n D, (n, .scored D) ∈ B.items → D.Permits (.ofWire r)) ∧
    ((∃ B ∈ spec.blocksIn g, ∃ n D, (n, .scored D) ∈ B.items) ∨ ∀ D : Scored, D.IsMet R (.ofWire r)) := by
  obtain ⟨-, ⟨-, -, -, one⟩, each, -⟩ := of_decide_eq_true h; obtain ⟨l, hot⟩ := l; obtain ⟨few, a, b, c⟩ := of_decide_eq_true l
  have nm t u y k := item_name (of_decide_eq_true ((of_decide_eq_true (each t u)).1 y k)).1 (valuesIn spec.shelf.pitch g)
  refine ⟨List.forall_mem_map.2 fun t u n D k => ?_, ?_⟩
  · obtain ⟨y, k, e⟩ := List.mem_map.1 k; replace e := (Prod.mk.inj e).2; replace nm := nm t u y k; rw [e] at nm
    replace one := one y (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, u, k⟩, by simp [nm, Constraint.name]⟩)
    simp only [Shelf.item, nm, Constraint.name, String.reduceEq, decide_false, decide_true, if_true, if_false, Bool.false_eq_true] at e; cases e
    have lv (grid : List ℕ) (i) : (if (levelAt grid i).isWord "any" then none else some (levelAt grid i).number) = grid[i]? := by unfold levelAt; cases grid[i]? <;> rfl
    simp only [Decoding.levels, Decoding.hottest, one] at a b hot; exact ⟨List.mem_map.2 ⟨_, a, lv ..⟩, List.mem_map.2 ⟨_, b, lv ..⟩, hot⟩
  cases e : spec.decoding.score
  · have lv (grid : List ℕ) (i) (k : levelAt grid i ∈ [Value.word "any"]) : grid[i]? = none := by unfold levelAt at k; revert k; cases grid[i]? <;> simp
    simp only [Decoding.levels, e] at a b c; refine .inr fun D => ⟨fun _ k => (nomatch (lv _ _ a).symm.trans k), fun _ k => (nomatch (lv _ _ b).symm.trans k), fun k => ?_⟩
    have := of_decide_eq_true k; simp at c; omega
  obtain ⟨y, k, -⟩ := Option.map_eq_some_iff.1 e; obtain ⟨k, z⟩ := List.mem_filter.1 (List.mem_of_mem_head? k); obtain ⟨t, u, k⟩ := List.mem_flatMap.1 k
  have := List.mem_map_of_mem (f := fun y => (y.1, spec.shelf.item (valuesIn spec.shelf.pitch g) (spec.guards.place spec.vocab y.1) y.2)) k
  dsimp only at z; rw [List.any_cons, nm t u y k] at z; generalize spec.shelf.item _ _ y.2 = q at this z
  cases q <;> first | exact .inl ⟨_, List.mem_map_of_mem u, _, _, this⟩ | simp [Constraint.name] at z
omit h in
theorem unscored {r : Ends.Request} (l : spec.decoding.lists r.scoreClass ∧ r.temperature ≤ spec.decoding.hottest) (e : spec.ofKind ["Scored"] = []) : (Request.ofWire r).score = ⟨none, none, false⟩ ∧ (Request.ofWire r).temperature = 0 := by
  have lv (grid : List ℕ) (i) (k : levelAt grid i ∈ [Value.word "any"]) : grid[i]? = none := by unfold levelAt at k; revert k; cases grid[i]? <;> simp
  obtain ⟨l, hot⟩ := l; obtain ⟨few, a, b, c⟩ := of_decide_eq_true l; simp only [Decoding.levels, Decoding.hottest, Spec.decoding, e, List.head?_nil, Option.map_none] at a b c hot
  exact ⟨congr (congr (congrArg _ (lv _ _ a)) (lv _ _ b)) (decide_eq_false (by simp at c; omega)), Nat.le_zero.1 hot⟩
theorem one_block : ∃ text, spec.blocks = [text] ∧ (∀ y ∈ text.items, ∃ n f, y.2 = .node n f) ∧ ∀ g, ∃ B, spec.blocksIn g = [B] ∧ B.Instantiates text := by
  obtain ⟨-, -, each, -, -, one⟩ := of_decide_eq_true h; obtain ⟨t, e⟩ := List.length_eq_one_iff.1 one; replace each := each t (e ▸ .head _)
  refine ⟨t, e, fun y m => ?_, fun g => ⟨_, by rw [Spec.blocksIn, e]; rfl, instantiates each⟩⟩
  have := (of_decide_eq_true ((of_decide_eq_true each).1 y m)).1; unfold veiled at this; split at this; exacts [⟨_, _, of_decide_eq_true this⟩, nomatch this]
theorem scored_usual : ∀ B ∈ spec.blocksIn g, ∀ n D, (n, .scored D) ∈ B.items → D.clip = 2816 ∧ D.padding = 128 ∧ D.outlier_interval = 1024 ∧ D.end_bound = 512 := List.forall_mem_map.2 fun t u n D k => by
  obtain ⟨y, k, e⟩ := List.mem_map.1 k; replace e := (Prod.mk.inj e).2; have := (of_decide_eq_true ((of_decide_eq_true ((of_decide_eq_true h).2.2.1 t u)).1 y k)).2
  obtain z | ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨c, z, -⟩ := item_cases spec.shelf (spec.guards.place spec.vocab y.1) y.2 <;> rw [z] at e this <;> cases e; exact of_decide_eq_true this
end KL.Eval
