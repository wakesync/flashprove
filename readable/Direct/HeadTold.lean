-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of a branch in parts: as they are, with bits that aren't shown, and with a classifier. -/
import Direct.HeadRules
import KL.ClassHears
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL KL.Spec Model Finset Function Nemotron
open Ends.Model (cell power)
/-- All rules but those on a reader's arrays and the table of the verdict. -/
def coreRules (E : Ends.Model) : Rules := .all ([E.body.rules E.toBatch, E.tokenRules, E.markRules, E.patternRules, reportRules E,
    E.limitRules] ++
  (List.range E.body.probes).map E.probeRules ++ (List.range E.turns).map (turnCore E))
def Each (R : Rules) (Z : Spec.Ex → Prop) (B : Spec.Cell × ℕ → Prop) (T : Nm × List Spec.Ix × ℤ × ℤ → Prop) : Prop :=
  (∀ z ∈ R.zero, Z z) ∧ (∀ q ∈ R.bits, B q) ∧ ∀ q ∈ R.within, T q
variable {Z : Spec.Ex → Prop} {B : Spec.Cell × ℕ → Prop} {T : Nm × List Spec.Ix × ℤ × ℤ → Prop} {E : Ends.Model} {j : ℕ}
theorem each_all {l} : Each (.all l) Z B T ↔ ∀ R ∈ l, Each R Z B T := by
    simp only [Each, Rules.all, List.forall_mem_flatMap, forall_and, imp_and]
abbrev heardNames : List Nm := [Says.heard, ⟨.own, 0, "number"⟩, Behind.table]
/-- The rules read neither these arrays nor the table. -/
def KeptAside (R : Rules) : Prop := Each R (Avoids heardNames) (·.1.table ≠ Behind.table) fun _ => True
section
variable {l : List Nm} {a : Spec.Ex}
@[simp] theorem avoids_tie {u v} : Avoids l (.tie u v) := nofun
@[simp] theorem avoids_ofNat {n} : Avoids l (no_index (OfNat.ofNat n)) := nofun
@[simp] theorem avoids_sums {vs} : Avoids l (a.sums vs) ↔ Avoids l a := by induction vs <;> simp [*]
@[simp] theorem avoids_total {m} : Avoids l (.total m) ↔ ∀ a ∈ m, Avoids l a := by
  induction m with
  | nil => simp [Ex.total]
  | cons a m ih => rw [List.forall_mem_cons, ← ih]; exact avoids_add
@[simp] theorem avoids_upTo {n f} : Avoids l (.upTo n f) ↔ ∀ k < n, Avoids l (f k) := by
  simp only [Spec.Ex.upTo, avoids_total, List.forall_mem_map, List.mem_range]
@[simp] theorem avoids_form {t : Spec.Cell} {k cs} (h : t.table ∉ l) : Avoids l (t.form k cs) := fun _ m =>
    names_form t _ _ _ m ▸ h
@[simp] theorem avoids_ite {c} [Decidable c] {b} : Avoids l (if c then a else b) ↔ (c → Avoids l a) ∧ (¬c → Avoids l b) := by
    split <;> simp [*]
theorem avoids_steps {t : Spec.Cell} {n} (h : t.table ∉ l) (s f) : Avoids l (Ten.stepValue t n f s) ∧
    ∀ z ∈ Ten.stepRules t n f s, Avoids l z := by
  induction s generalizing f with
  | nil => simp [Ten.stepValue, Ten.stepRules, Ints.pow2, h]
  | cons q s ih => simpa [Ten.stepValue, Ten.stepRules, Ints.pow2, h] using ih _
@[simp] theorem avoids_placed {c : Ints.Placed} {t f} (h : t.table ∉ l) : Avoids l (c.form t f) := fun _ m =>
    Ints.names_form m ▸ h
theorem not_muted {p n} (k : n ∈ l) (m : n ∈ p.names) (h : Avoids l a) : ¬Behind.muted p a := by
  induction a with
  | add a b u v => simp [Behind.muted, u (avoids_add.1 h).1]
  | mul a b u v => have := avoids_mul.1 h; simp [Behind.muted, u this.1, v this.2, show a ≠ p from fun e => this.1 n (e ▸ m) k]
  | «sum» _ a u => exact u h
  | _ => nofun
end
theorem aside_mk {z b w} : KeptAside ⟨z, b, w⟩ ↔ (∀ a ∈ z, Avoids heardNames a) ∧ ∀ q ∈ b, q.1.table ≠ Behind.table := by
    simp [KeptAside, Each]
theorem aside_all {l} : KeptAside (.all l) ↔ ∀ R ∈ l, KeptAside R := each_all
theorem aside_ite {c} [Decidable c] {a b} : KeptAside (if c then a else b) ↔ (c → KeptAside a) ∧ (¬c → KeptAside b) := by
    split <;> simp [*]
theorem mem_ite {α} {c} [Decidable c] {a b : List α} {p : α → Prop} : (∀ x ∈ (if c then a else b), p x) ↔ (c → ∀ x ∈ a, p x) ∧
    (¬c → ∀ x ∈ b, p x) := by
  split <;> simp [*]
macro "aside" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [aside_all, aside_mk, aside_ite, mem_ite, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_map, Ints.tab, Option.elim, $xs,*]
  simp [Ints.held, Ints.weight, Ints.cell, Ints.pow2, Ints.is, Ints.beyond, Ten.given, Spec.datum, Batch.reads, $xs,*]))
open Ten Ints in
theorem aside_layer (S : Ten.Settings) (B i) [Reach] : KeptAside (Ten.layer S B i) := by
  have words (N : Ten.Norm) (n) (a b) (h : a = "outer" ∨ a = "inner") (k : b ≠ "safeguard/verdict") :
    KeptAside (N.words B i a b n) := by
    obtain rfl | rfl := h <;> aside [Ten.Norm.words, Ten.Norm.roots, Ten.Norm.scale, Ten.Norm.times, Ten.Norm.divisor, k]
  have src : source i ≠ "safeguard/verdict" := by unfold source; split <;> simp
  have half (H : Half) (a g) (h : a = "" ∨ a = "routed_") (k : Avoids heardNames g) : KeptAside (H.table B i a g).own := by
    have s := avoids_steps (l := heardNames) (n := H.left) (t :=
      Ints.cell i (a ++ "neurons") (B.token ++ [.on [H.axis], .on [Llama.member]]))
      (by obtain rfl | rfl := h <;> simp [Ints.cell]) H.stages (H.left + 1)
    simp only [Half.table, Ten.neurons, tab, aside_mk, List.forall_mem_cons, avoids_sub, avoids_mul, s.1, k, eq_true s.2]
    obtain rfl | rfl := h <;> simp [held, Ints.cell, pow2, Ten.given]
  simp only [Ten.layer, aside_all, List.forall_mem_cons, mem_ite]
  refine ⟨?_, ?_, by simp, fun _ => ⟨?_, ?_, ?_, ?_, nofun⟩⟩
  · aside [Ten.Norm.outer, words _ _ _ _ (.inl rfl) src, Ten.Norm.rest, Ten.Norm.clamps, clampRules, Ten.Norm.past,
      Ten.Norm.stream, Ten.Norm.scale,
      Ten.Norm.times, Ten.Norm.divisor, Ten.Norm.roots, src]
  · aside [Ten.features, featured, Code.rule]
  · aside [Ten.project, Ten.queryTable, Ten.keyTable, queries, Ten.keys, clampRules, Ints.rounded, Ten.turned, Ten.sumsOf,
      Ten.openedOf, valueOf, onFeatures,
      featured, Ten.angle, Spec.byPosition, Llama.atStart, Llama.pastStart]
  · cases h : (S.block i).soft.cells <;> aside [Soft.attention, Soft.scores, Soft.output, Soft.entry, h, Cells.rules,
      Placed.rules, Soft.argument,
      Soft.stepOf, Soft.factorOf, Soft.marked, Soft.signedOf, Cells.argument, Cells.stepOf,
      Cells.factorOf, Placed.argument, Placed.overOf,
      Placed.underOf, Ints.heads, scoreOf, Spec.triangle, inRow, later, Spec.ahead, Spec.foreign]
  · aside [Ten.output]
  · have := half (S.block i).plain "" (plainSum (S.block i) B i "gate") (.inl rfl) (by
      simp [plainSum, onFeatures, featured, held, Ints.weight])
    have k (R : Router) := half R.half "routed_" (R.half.on B i "routed_" "gate_sums") (.inr rfl) (by simp [Half.on, held])
    cases h : (S.block i).router <;> aside [Ten.block, words _ _ _ "middle" (.inr rfl) (by
      simp), innerTable, plainTable, this, h, Option.map, routed,
      routedTable, k, Router.rules, Placed.rules, Ten.Norm.inner, Ten.Norm.clamps, clampRules,
      Ten.Norm.past, Ten.Norm.scale, Ten.Norm.times] <;>
    simp [Ten.features, featured, Code.rule, Half.on, Half.down, plainSum, routedSum, onFeatures, Router.picked, Ten.choice,
      Llama.shares,
      Placed.argument, Placed.overOf, Placed.underOf, held, Ints.weight, Ints.cell, pow2, Ints.is, Ten.given]
/-- What the body adds to the rules keeps aside. -/
structure Apart (E : Ends.Model) : Prop where
  (rules : KeptAside (E.body.rules E.toBatch)) (capped : ∀ i, Avoids heardNames (E.body.cappedEx E.toBatch i))
  marks : ∀ k, Avoids heardNames (E.limits.marks E.toBatch k)
  (out : E.body.outName ∉ heardNames) (probed : ∀ i, E.body.probedName i ∉ heardNames)
theorem apart_ends [M : Model] [Suits] : Apart ends := by
  refine ⟨aside_all.2 (List.forall_mem_map.2 fun i _ => @aside_layer _ _ i ends.reach), fun i => ?_, fun k => ?_,
    by simp [Fit.out], by simp [Fit.probed]⟩
  · show Avoids _ (if i = 0 then _ else _); simp [Ten.Norm.capped, Ten.Norm.scale, Ints.cell]
  · show Avoids _ ((Ends.tenLimits _).marks _ k); simp only [Ends.tenLimits]; split; swap; · nofun
    simp only [Every.limitsBy, Ten.limitsBy, avoids_total, List.forall_mem_map]
    simp [Ten.mark, Tally.mark, Tally.full, Ten.Norm.counting, Ints.counted, Ints.cell]
variable [M : Outline] [X : EndsFit E] [Y : Mannered]
open Ends.Model in
theorem aside_core (A : Apart E) : KeptAside (coreRules E) ∧ Avoids heardNames E.excess ∧
    (∀ j, ∀ q ∈ toldParts E j, Avoids heardNames q.2.2) ∧
    ∀ K, ∀ z ∈ E.closing :: Behind.cleared E K :: Behind.copies E K, Avoids heardNames z := by
  have gather (T k) : Avoids heardNames (gathered T k) := by cases k <;> simp [gathered]
  have cap (T k) : Avoids heardNames (E.caps T k) := by cases k <;> simp [caps]
  have lev (k) : Avoids heardNames (E.levels k) := by cases k <;> simp [levels]
  have place {p a} (h : ∀ l, Avoids heardNames (a l)) : Avoids heardNames (E.byPosition p a) := by
    simp [Ends.Model.byPosition, atRow, Batch.reads, h]
  have bk {n a p} (h : ∀ l, Avoids heardNames (a l)) : Avoids heardNames (E.back n a p) := by
    simp [Ends.Model.back, behind, onCard, place, h]
  have ov {a} (h : ∀ l, Avoids heardNames (a l)) : Avoids heardNames (E.overRows a) := by
    simp [overRows, together, atRow, Batch.reads, h]
  have fig (k) : Avoids heardNames (E.figures k) ∧ Avoids heardNames (E.numberEx k) := by simp [figures, numberEx, figureEx]
  have kind {α} [DecidableEq α] {k : ℕ → α} {f l} (h : ∀ c, Avoids heardNames (f c)) : Avoids heardNames (E.byKind k f l) := by
    simp only [byKind, avoids_total, List.forall_mem_map, Ends.Model.among, avoids_mul, avoids_ite, h]; simp
  have pr (p) : Avoids heardNames (E.probing p) := by
    simp only [probing, biasing, Ends.Model.among, avoids_ite, avoids_add, avoids_mul, avoids_total, List.forall_mem_map]
    simp [fig]
  have lg (v) : Avoids heardNames (E.logit v) ∧ Avoids heardNames E.chosen ∧ Avoids heardNames E.next ∧
    Avoids heardNames E.token := by
    simp [logit, chosen, Ends.Model.flat, gaining, lost, bowed, X.straight, A.out, Ends.Model.picking, digitOn, Ends.Model.spelled,
      Ends.Model.counting]
  have hit : Avoids heardNames (E.byKind E.hitting fun k => led k.2 (E.windowed k.1) E.probing (E.figures 0)) :=
    kind fun _ => by simp [led, windowed, place, pr, fig]
  have pool : Avoids heardNames (E.byKind (E.probeAt · |>.pool) E.pooling true) := kind fun _ =>
    avoids_ite.2 ⟨fun _ => kind fun _ => by simp [led, ov, pr, fig], fun _ => avoids_sub.2 ⟨ov fun p => by
      simp [watched, closing, bk], (fig _).1⟩⟩
  have un : Avoids heardNames E.under := by simp [Ends.Model.under, less, allOf]
  refine ⟨?_, ?_, fun j => by simp [toldParts, leadEx, Ends.Model.untied, Ends.Model.picked, closing, sixth, Ends.Model.asked, lg (.num 0),
    fig, un], fun K => by
    simp only [Behind.copies, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    simp [Behind.cleared, Behind.first, Behind.second, Behind.lagged, Behind.beside, Behind.crossed, Behind.ahead, Behind.last,
      onCard, closing, ov, fig, lg (.num 0)]⟩
  · simp only [coreRules, aside_all, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
    refine ⟨⟨⟨A.rules, ?_, ?_, ?_, ?_, ?_, nofun⟩, fun i _ => ?_⟩, fun j _ => ?_⟩
    · aside [tokenRules, hotRules, digitRules, digitOn, Ends.Model.picking, embedded]
    · aside [markRules, Ends.Model.lay, shutting, byRule, closing, bk, place]
    · aside [patternRules, Ends.Model.lay, Ends.Model.counting, Ends.Model.picking, digitOn, bk]
    · aside [reportRules, Ends.Model.lay, rankRules, avoids_add, hit, lg, lg (.num 0), bowed, X.straight, sooner, closing]
    · aside [limitRules, Ends.Model.lay, limiting, gather, avoids_sub, avoids_add, avoids_total, A.marks]
    · aside [probeRules, capping, lev, cap, A.capped, A.probed]
    · aside [turnCore, turnRules, turnGuard, Rules.all, margins, margin, Ends.Model.lay, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append,
        List.take, Ends.Model.picked, bowed, X.straight, lg, lg (.num 0), closing]
  · simp [excess, X.probes, polled, pool, ov, watched, closing, bk, pr, fig, met, alarm, cap, acting, place, matched, ended]
theorem rules_each : Each E.rules Z B T ↔ Each (coreRules E) Z B T ∧ Each (Behind.verdict E E.flag E.excess) Z B T ∧
    (∀ z ∈ E.unveilRule.zero, Z z) ∧ ∀ j < E.turns, ∀ z ∈ E.telling j, Z z := by
  have split (l : List Spec.Ex) (n) : (∀ z ∈ l, Z z) ↔ (∀ z ∈ l.take n, Z z) ∧ ∀ z ∈ l.drop n, Z z := by
    rw [← List.forall_mem_append, List.take_append_drop]
  have head (j) : Each (E.headRules j) Z B T ∧ Each (E.headGuard j) Z B T ↔ Each (turnCore E j) Z B T ∧
    ∀ z ∈ E.telling j, Z z := by
    simp only [Ends.Model.headRules, Ends.Model.headGuard, Ends.Model.bentRules, X.facts.2.1.2.1, X.straight, if_true,
      Bool.false_eq_true, if_false,
      Each, turnCore, Ends.Model.telling, X.facts.1.2, List.forall_mem_append]
    rw [split (E.turnRules j).zero 6, split (E.turnGuard j).zero 2]
    exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, _⟩ => ⟨⟨⟨a, d⟩, c⟩, b, e⟩, fun ⟨⟨⟨a, d⟩, c⟩, b, e⟩ => ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, nofun, nofun⟩⟩
  have all := forall_congr' fun j => imp_congr_right (a := j < E.turns) fun _ => head j
  have b : E.test.bounds = [] := by rw [X.test]
  have n : Each {} Z B T := ⟨nofun, nofun, nofun⟩
  have u : Each E.unveilRule Z B T ↔ ∀ z ∈ E.unveilRule.zero, Z z := and_iff_left ⟨nofun, nofun⟩
  simp only [Ends.Model.rules, Ends.Model.guardRules, Ends.Model.verdictRules, coreRules, reportRules, Behind.verdict, each_all,
    List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map, X.straight, X.facts.1.2, b, Bool.false_eq_true,
    if_false, n, u, List.mem_range, imp_and, forall_and,
    List.length_nil, Nat.not_lt_zero, List.not_mem_nil, false_imp_iff, implies_true] at all ⊢
  tauto
variable [Setting] [Booked] {x : Both} {b : Branch}
theorem rules_parts : E.rules.Hold x.W ↔ (coreRules E).Hold x.W ∧ (Behind.verdict E E.flag E.excess).Hold x.W ∧
    E.unveilRule.Hold x.W ∧
    ∀ j < E.turns, ∀ z ∈ E.telling j, x.Zero z := by
  simp only [x.hold_iff]; exact rules_each.trans (and_congr_right' (and_congr_right' (and_congr_left' (and_iff_left ⟨nofun,
    nofun⟩).symm)))
/-- What holds but for the rule of the bits' reader, with or without a classifier. -/
def Unheard (E : Ends.Model) (x : Both) : Prop := (coreRules E).Hold x.W ∧ match E.prompted with
  | none => (Behind.verdict E E.flag E.excess).Hold x.W ∧ ∀ j < E.turns, ∀ z ∈ E.telling j, x.Zero z
  | some n => let K := Behind.ints E n; ((Behind.verdict E (Behind.flag E) (Behind.excess E K)).Hold x.W ∧
      ∀ z ∈ Behind.copies E K, x.Zero z) ∧
      ∀ j < E.turns, if E.slots / 2 ≤ E.first j then x.Zero (E.picked j E.closing * leadEx E j) else ∀ z ∈ E.telling j, x.Zero z
theorem heard_iff (A : Apart E) (p : E.prompted.isSome → E.packed = false ∧ E.differs = 0) (h : b.rules = E.rules) :
    Each (Behind.laid E.prompted E (Behind.ints E) b).rules (fun z => Says.heard ∉ z.names → x.Zero z) x.Bits x.Within ↔
      Unheard E x := by
  obtain ⟨core, ex, parts, more⟩ := aside_core A
  have off {z} (a : Avoids heardNames z) : Avoids [Says.heard] z := fun n m k => a n m (by simp [List.mem_singleton.1 k])
  have drop {z} (a : Avoids [Says.heard] z) : (Says.heard ∉ z.names → x.Zero z) ↔ x.Zero z := imp_iff_right fun m => a _ m (by
    simp)
  have un (said) : Says.heard ∈ (Says.unveilBy E said).names := by unfold Says.unveilBy; split <;> simp
  have old : ∀ z ∈ E.unveilRule.zero, Says.heard ∈ z.names :=
    List.forall_mem_singleton.2 (un fun r => .total ((List.range E.flags).map fun b => power b * Says.flagAt E b r))
  have lay (v z) (a : Avoids heardNames z) : Each (Behind.verdict E v z) (fun z => Says.heard ∉ z.names →
    x.Zero z) x.Bits x.Within ↔
      (Behind.verdict E v z).Hold x.W := by
    simp only [x.hold_iff, Each, Behind.verdict, Ends.Model.lay, List.forall_mem_singleton]; rw [drop (by simp [off a])]
  have key (j) : ∀ q ∈ toldParts E j, q.1 ≠ "verdict" ∧ q.1 ≠ "number" := by simp [toldParts]
  have tell (j) (q) (m : q ∈ toldParts E j) {l} (s : l = [Says.heard] ∨ l = [Behind.table]) : Avoids l (toldBy E j q) := by
    have : Avoids l q.2.2 := fun n u k => parts j q m n u (by obtain rfl | rfl := s <;> simp [List.mem_singleton.1 k])
    obtain rfl | rfl := s <;> by_cases c : q.2.1 = 0 <;>
      simp [toldBy, Ends.Model.told, c, this, key j q m, Ends.Model.mine, Ends.Model.picked, Ends.Model.atRow, Batch.reads]
  unfold Unheard; cases c : E.prompted with
  | none =>
    rw [Behind.laid, Option.elim, h, rules_each, lay _ _ ex, x.hold_iff (coreRules E), and_iff_right fun z m k =>
      absurd (old z m) k]
    simp only [telling_eq, List.forall_mem_map]
    exact and_congr (and_congr_left' (forall₂_congr fun z m => drop (off (core.1 z m))))
      (and_congr_right' (forall₂_congr fun j _ => forall₂_congr fun q m => drop (tell j q m (.inl rfl))))
  | some n =>
    obtain ⟨flat, d⟩ := p (by simp [c]); have more := more (Behind.ints E n); simp only [List.forall_mem_cons] at more
    have calm (j) : (Behind.ints E n).calm j = [leadEx E j] := by
      simp only [Behind.ints, Behind.side, show E.expects = E.clear by simp [Ends.Model.expects, d], ite_self]; rfl
    have kept : Each (Behind.kept E E.rules) (fun z => Says.heard ∉ z.names → x.Zero z) x.Bits x.Within ↔ Each E.rules
        (fun z => (Behind.table ∉ z.names ∧ ∀ j ∈ Behind.late E, ¬Behind.muted (Behind.numbered E j) z) → Says.heard ∉ z.names →
          x.Zero z)
        (fun q => q.1.table ≠ Behind.table → x.Bits q) x.Within := by simp [Each, Behind.kept]
    have num (j) : ⟨.own, 0, "number"⟩ ∈ (Behind.numbered E j).names := by simp [Behind.numbered, Ends.Model.picked]
    simp only [Behind.laid, Option.elim, Behind.onto, Behind.twofold, d, if_true, h, Behind.rules, each_all, List.forall_mem_cons,
      kept, rules_each]
    rw [lay _ _ (by simp [Behind.excess, more.2.1, show (Behind.ints E n).excess = E.excess from rfl, ex]),
      x.hold_iff (coreRules E)]
    have a : Each (coreRules E) (fun z => (Behind.table ∉ z.names ∧ ∀ j ∈ Behind.late E, ¬Behind.muted (Behind.numbered E j) z) →
        Says.heard ∉ z.names → x.Zero z) (fun q => q.1.table ≠ Behind.table → x.Bits q) x.Within ↔
          Each (coreRules E) x.Zero x.Bits x.Within := and_congr (forall₂_congr fun z m =>
      (imp_iff_right ⟨fun k => core.1 z m _ k (by simp), fun j (_ : j ∈ Behind.late E) => not_muted (by
        simp) (num j) (core.1 z m)⟩).trans
        (drop (off (core.1 z m)))) (and_congr_left' (forall₂_congr fun q m => imp_iff_right (core.2.1 q m)))
    have t (j) (lt : j < E.turns) (q) (m : q ∈ toldParts E j) :
        (∀ i ∈ Behind.late E, ¬Behind.muted (Behind.numbered E i) (toldBy E j q)) ↔ ¬E.slots / 2 ≤ E.first j := by
      simp only [toldBy, Ends.Model.told, flat, Bool.false_eq_true, if_false, Behind.late, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      refine ⟨fun k late => k j ⟨lt, late⟩ (by simp [Behind.muted, Behind.numbered, HMul.hMul, Mul.mul]), fun early i late => ?_⟩
      have u := not_muted (l := heardNames) (a := (if q.2.1 = 0 then .sum E.row else id) q.2.2 - Ends.Model.own q.1 ([Spec.Ix.on
        [E.row], .on [E.word]].take q.2.1))
        (by simp) (num i) (by split <;> simp [parts j q m, key j q m])
      have : E.first j ≠ E.first i := fun e => early (e ▸ late.2)
      simpa [Behind.muted, HMul.hMul, Mul.mul, Behind.numbered, Ends.Model.picked, shift, this] using u
    rw [a, and_iff_right (a := Each (Behind.verdict ..) ..) (by
      simp [Each, Behind.verdict, Ends.Model.lay, Cell.number, List.range_succ_eq_map, Cell.form]),
      and_iff_right fun z m _ k => absurd (old z m) k]
    simp only [Each, List.forall_mem_cons, List.forall_mem_append, Behind.quiet, List.forall_mem_flatMap, calm, List.map, un,
      telling_eq, List.forall_mem_map]
    rw [forall₂_congr fun j lt => forall₂_congr fun q m => imp_congr ((and_iff_right fun k => tell j q m (.inr rfl) _ k (by
      simp)).trans (t j lt q m))
      (drop (tell j q m (.inl rfl))), forall₂_congr fun z m => drop (off (more.2.2 z m))]
    have this (j) := drop (z := E.picked j E.closing * leadEx E j) (off (by
      simp [Ends.Model.picked, more.1, parts j ("D", 2, leadEx E j) (by simp [toldParts])]))
    simp only [this, Behind.late, List.mem_filter, List.mem_range, decide_eq_true_eq, List.not_mem_nil, false_imp_iff,
      implies_true, not_true, and_true, true_and]
    refine ⟨fun ⟨⟨u, v⟩, w, y, z⟩ => ⟨u, ⟨w, y⟩, fun j lt => ?_⟩, fun ⟨u, ⟨w, y⟩, z⟩ => ⟨⟨u, fun j lt q m k =>
      ?_⟩, w, y, fun j k => ?_⟩⟩
    · split; exacts [z j ⟨lt, ‹_›⟩, fun q m => v j lt q m ‹_›]
    · exact (if_neg k).mp (z j lt) q m
    · exact (if_pos k.2).mp (z j k.1)
/-- **The branch whose reader of bits learns those of these names.** -/
theorem telling_iff (A : Apart E) (p : E.prompted.isSome → E.packed = false ∧ E.differs = 0) (h : b.rules = E.rules) {K :
    Says.Telling} {place}
    {names : List String} (k : K.items = names.map .inl) : (K.on E place (Behind.laid E.prompted E
      (Behind.ints E) b)).rules.Hold x.W ↔
      Unheard E x ∧ x.Zero (Says.unveilBy E (Says.gated E (Says.spelt ((names.map place).map (Says.flagAt E))))) := by
  have parts (n) : Says.partsFrom E place (names.map .inl) n = names.map fun a => ⟨Says.flagAt E (place a), 1, {}, n⟩ := by
    clear k; induction names with
    | nil => rfl
    | cons a l ih => exact congrArg (_ :: ·) ih
  rw [← heard_iff A p h]
  simp only [Says.Telling.on, Says.Telling.parts, k, parts, hold_all]
  simp only [List.forall_mem_cons, List.forall_mem_map, x.hold_iff, List.map_map, Each,
    List.mem_filter, decide_eq_true_eq, and_imp, Function.comp_def, List.not_mem_nil, false_imp_iff, implies_true]
  tauto
end Readable.Direct
