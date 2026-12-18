-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of a branch in parts: as they are, with bits that aren't shown, and with a classifier. -/
import Dyadic.HeadRules
import Dyadic.HeadBehind
import Direct.HeadTold
noncomputable section
namespace Readable.Direct.Dy
set_option linter.unusedSectionVars false
open KL KL.Spec Readable.Model Model Finset Function Nemotron
open Ends.Model (cell power)
/-- All rules but those on a reader's arrays and the table of the verdict. -/
def coreRules (U : Bf16.Whole) : Rules := let E := U.ends; .all ([E.hotRules E.byCard "token0" "token1" "token2" "token3",
  E.hotRules E.cut "next0" "next1" "next2" "next3", E.markRules, E.patternRules, reportRules U] ++ (List.range E.turns).map (turnCore E))
variable {Z : Spec.Ex → Prop} {B : Spec.Cell × ℕ → Prop} {T : Nm × List Spec.Ix × ℤ × ℤ → Prop} {U : Bf16.Whole} {j : ℕ}
variable [M : Bfloat] [X : Fit U.ends] [Y : Mannered]
open Ends.Model in
theorem aside_core : KeptAside (coreRules U) ∧ Avoids heardNames (U.ends.excess 100 100 0) ∧ (∀ j, ∀ q ∈ toldParts U.ends j, Avoids heardNames q.2.2) ∧
    ∀ K, ∀ z ∈ U.ends.closing :: Behind.cleared U.ends K :: Behind.copies U.ends K, Avoids heardNames z := by
  have place {p a} (h : ∀ l, Avoids heardNames (a l)) : Avoids heardNames (U.ends.byPosition p a) := by simp [Ends.Model.byPosition, atRow, Batch.reads, h]
  have bk {n a p} (h : ∀ l, Avoids heardNames (a l)) : Avoids heardNames (U.ends.back n a p) := by simp [Ends.Model.back, behind, onCard, place, h]
  have ov {a} (h : ∀ l, Avoids heardNames (a l)) : Avoids heardNames (U.ends.overRows a) := by simp [overRows, together, atRow, Batch.reads, h]
  have fig (k) : Avoids heardNames (U.ends.figures k) ∧ Avoids heardNames (U.ends.numberEx k) := by simp [figures, numberEx, figureEx]
  have lg : Avoids heardNames U.ends.next ∧ Avoids heardNames U.ends.token := by
    simp [digitOn, Ends.Model.spelled, Ends.Model.counting]
  have am (P) : Avoids heardNames (U.ends.among P) := by simp only [Ends.Model.among, avoids_ite, avoids_total, List.forall_mem_map]; simp
  have test : Avoids heardNames U.testing := by
    simp [Bf16.Whole.testing, led, windowed, biasing, am, Bf16.Words.limbs, Bf16.Words.cell, Bf16.Whole.sums, place, fig]
  have un : Avoids heardNames U.ends.under := by simp [Ends.Model.under, less, allOf]
  refine ⟨?_, ?_, fun j => by simp [toldParts, leadEx, freed, Ends.Model.picked, closing, sixth, Ends.Model.asked, lg, fig, un], fun K => by
    simp only [Behind.copies, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    simp [Behind.cleared, Behind.first, Behind.second, Behind.lagged, Behind.beside, Behind.crossed, Behind.ahead, Behind.last, onCard, closing, ov, fig, lg]⟩
  · simp only [coreRules, aside_all, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, nofun⟩, fun j _ => ?_⟩
    iterate 2 aside [hotRules, digitRules, digitOn]
    · aside [markRules, Ends.Model.lay, shutting, byRule, closing, bk, place]
    · aside [patternRules, Ends.Model.lay, Ends.Model.counting, Ends.Model.picking, digitOn, bk]
    · aside [reportRules, Ends.Model.lay, ordering, forcing, Bf16.Whole.carries, Bf16.Whole.signed, avoids_add, test, lg, closing, leading,
        Bf16.Whole.sooner, Bf16.Words.limbs, Bf16.Words.cell, Bf16.Whole.logitWords]
    · aside [turnCore, scoring, turnRules, turnGuard, Rules.all, margins, Ends.Model.lay, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.take, List.extract, List.drop, Ends.Model.picked, closing]
  · simp [excess, ov, watched, closing, bk, fig, alarm, matched, ended]
theorem rules_each : Each U.rules Z B T ↔ Each (coreRules U) Z B T ∧ Each (Behind.verdict U.ends U.ends.flag (U.ends.excess 100 100 0)) Z B T ∧
    (∀ z ∈ U.ends.unveilRule.zero, Z z) ∧ ∀ j < U.ends.turns, ∀ z ∈ telling U.ends j, Z z := by
  have head (j) : Each (U.turnRules j) Z B T ∧ Each (U.ends.turnGuard j 100) Z B T ↔ Each (turnCore U.ends j) Z B T ∧ ∀ z ∈ telling U.ends j, Z z := by
    have a : (U.turnRules j).zero = (U.ends.scoring j 0).take 3 ++ (telling U.ends j).take 7 := rfl
    have b : (U.ends.turnGuard j 100).zero = (U.ends.turnGuard j 100).zero.take 2 ++ (telling U.ends j).drop 7 := rfl
    conv_rhs => rw [← (telling U.ends j).take_append_drop 7]
    rw [Each, Each, a, b]; simp only [Each, turnCore, List.forall_mem_append]
    exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, _⟩ => ⟨⟨⟨a, d⟩, c⟩, b, e⟩, fun ⟨⟨⟨a, d⟩, c⟩, b, e⟩ => ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, nofun, nofun⟩⟩
  have all := forall_congr' fun j => imp_congr_right (a := j < U.ends.turns) fun _ => head j
  have q : U.question ≠ 0 := X.facts.1.2
  have u : Each U.ends.unveilRule Z B T ↔ ∀ z ∈ U.ends.unveilRule.zero, Z z := and_iff_left ⟨nofun, nofun⟩
  simp only [Bf16.Whole.rules, Bf16.Whole.verdictRules, leading, coreRules, reportRules, Behind.verdict, each_all, List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map, q, if_false, u, List.mem_range, imp_and, forall_and,
    List.not_mem_nil, false_imp_iff, implies_true] at all ⊢
  tauto
variable [Setting] [Booked] {x : Both} {b : Branch}
theorem rules_parts : U.rules.Hold x.W ↔ (coreRules U).Hold x.W ∧ (Behind.verdict U.ends U.ends.flag (U.ends.excess 100 100 0)).Hold x.W ∧ U.ends.unveilRule.Hold x.W ∧
    ∀ j < U.ends.turns, ∀ z ∈ telling U.ends j, x.Zero z := by
  simp only [x.hold_iff]; exact rules_each.trans (and_congr_right' (and_congr_right' (and_congr_left' (and_iff_left ⟨nofun, nofun⟩).symm)))
/-- What holds but for the rule of the bits' reader, with or without a classifier. -/
def Unheard (U : Bf16.Whole) (x : Both) : Prop := (coreRules U).Hold x.W ∧ match U.ends.prompted with
  | none => (Behind.verdict U.ends U.ends.flag (U.ends.excess 100 100 0)).Hold x.W ∧ ∀ j < U.ends.turns, ∀ z ∈ telling U.ends j, x.Zero z
  | some n => let K := floating U.ends n; ((Behind.verdict U.ends (Behind.flag U.ends) (Behind.excess U.ends K)).Hold x.W ∧ ∀ z ∈ Behind.copies U.ends K, x.Zero z) ∧
      ∀ j < U.ends.turns, if U.ends.slots / 2 ≤ U.ends.first j then x.Zero (U.ends.picked j U.ends.closing * leadEx U.ends j) else ∀ z ∈ telling U.ends j, x.Zero z
theorem heard_iff (p : U.ends.prompted.isSome → U.ends.packed = false ∧ U.ends.differs = 0) (h : b.rules = U.rules) :
    Each (Behind.laid U.ends.prompted U.ends (floating U.ends) b).rules (fun z => Says.heard ∉ z.names → x.Zero z) x.Bits x.Within ↔ Unheard U x := by
  obtain ⟨core, ex, parts, more⟩ := aside_core (U := U)
  have off {z} (a : Avoids heardNames z) : Avoids [Says.heard] z := fun n m k => a n m (by simp [List.mem_singleton.1 k])
  have drop {z} (a : Avoids [Says.heard] z) : (Says.heard ∉ z.names → x.Zero z) ↔ x.Zero z := imp_iff_right fun m => a _ m (by simp)
  have un (said) : Says.heard ∈ (Says.unveilBy U.ends said).names := by unfold Says.unveilBy; split <;> simp
  have old : ∀ z ∈ U.ends.unveilRule.zero, Says.heard ∈ z.names :=
    List.forall_mem_singleton.2 (un fun r => .total ((List.range U.ends.flags).map fun b => power b * Says.flagAt U.ends b r))
  have lay (v z) (a : Avoids heardNames z) : Each (Behind.verdict U.ends v z) (fun z => Says.heard ∉ z.names → x.Zero z) x.Bits x.Within ↔
      (Behind.verdict U.ends v z).Hold x.W := by
    simp only [x.hold_iff, Each, Behind.verdict, Ends.Model.lay, List.forall_mem_singleton]; rw [drop (by simp [off a])]
  have key (j) : ∀ q ∈ toldParts U.ends j, q.1 ≠ "verdict" ∧ q.1 ≠ "number" := by simp [toldParts]
  have tell (j) (q) (m : q ∈ toldParts U.ends j) {l} (s : l = [Says.heard] ∨ l = [Behind.table]) : Avoids l (toldBy U.ends j q) := by
    have : Avoids l q.2.2 := fun n u k => parts j q m n u (by obtain rfl | rfl := s <;> simp [List.mem_singleton.1 k])
    obtain rfl | rfl := s <;> by_cases c : q.2.1 = 0 <;>
      simp [toldBy, Ends.Model.told, c, this, key j q m, Ends.Model.mine, Ends.Model.picked, Ends.Model.atRow, Batch.reads]
  unfold Unheard; cases c : U.ends.prompted with
  | none =>
    rw [Behind.laid, Option.elim, h, rules_each, lay _ _ ex, x.hold_iff (coreRules U), and_iff_right fun z m k => absurd (old z m) k]
    simp only [telling, List.forall_mem_map]
    exact and_congr (and_congr_left' (forall₂_congr fun z m => drop (off (core.1 z m))))
      (and_congr_right' (forall₂_congr fun j _ => forall₂_congr fun q m => drop (tell j q m (.inl rfl))))
  | some n =>
    obtain ⟨flat, d⟩ := p (by simp [c]); have more := more (floating U.ends n); simp only [List.forall_mem_cons] at more
    have calm (j) : (floating U.ends n).calm j = [leadEx U.ends j] := rfl
    have kept : Each (Behind.kept U.ends U.rules) (fun z => Says.heard ∉ z.names → x.Zero z) x.Bits x.Within ↔ Each U.rules
        (fun z => (Behind.table ∉ z.names ∧ ∀ j ∈ Behind.late U.ends, ¬Behind.muted (Behind.numbered U.ends j) z) → Says.heard ∉ z.names → x.Zero z)
        (fun q => q.1.table ≠ Behind.table → x.Bits q) x.Within := by simp [Each, Behind.kept]
    have num (j) : ⟨.own, 0, "number"⟩ ∈ (Behind.numbered U.ends j).names := by simp [Behind.numbered, Ends.Model.picked]
    simp only [Behind.laid, Option.elim, Behind.onto, Behind.twofold, d, if_true, h, Behind.rules, each_all, List.forall_mem_cons, kept, rules_each]
    rw [lay _ _ (by simp [Behind.excess, more.2.1, show (floating U.ends n).excess = (U.ends.excess 100 100 0) from rfl, ex]), x.hold_iff (coreRules U)]
    have a : Each (coreRules U) (fun z => (Behind.table ∉ z.names ∧ ∀ j ∈ Behind.late U.ends, ¬Behind.muted (Behind.numbered U.ends j) z) →
        Says.heard ∉ z.names → x.Zero z) (fun q => q.1.table ≠ Behind.table → x.Bits q) x.Within ↔ Each (coreRules U) x.Zero x.Bits x.Within := and_congr (forall₂_congr fun z m =>
      (imp_iff_right ⟨fun k => core.1 z m _ k (by simp), fun j (_ : j ∈ Behind.late U.ends) => not_muted (by simp) (num j) (core.1 z m)⟩).trans
        (drop (off (core.1 z m)))) (and_congr_left' (forall₂_congr fun q m => imp_iff_right (core.2.1 q m)))
    have t (j) (lt : j < U.ends.turns) (q) (m : q ∈ toldParts U.ends j) :
        (∀ i ∈ Behind.late U.ends, ¬Behind.muted (Behind.numbered U.ends i) (toldBy U.ends j q)) ↔ ¬U.ends.slots / 2 ≤ U.ends.first j := by
      simp only [toldBy, Ends.Model.told, flat, Bool.false_eq_true, if_false, Behind.late, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨fun k late => k j ⟨lt, late⟩ (by simp [Behind.muted, Behind.numbered, HMul.hMul, Mul.mul]), fun early i late => ?_⟩
      have u := not_muted (l := heardNames) (a := (if q.2.1 = 0 then .sum U.ends.row else id) q.2.2 - Ends.Model.own q.1 ([Spec.Ix.on [U.ends.row], .on [U.ends.word]].take q.2.1))
        (by simp) (num i) (by split <;> simp [parts j q m, key j q m])
      have : U.ends.first j ≠ U.ends.first i := fun e => early (e ▸ late.2)
      simpa [Behind.muted, HMul.hMul, Mul.mul, Behind.numbered, Ends.Model.picked, shift, this] using u
    rw [a, and_iff_right (a := Each (Behind.verdict ..) ..) (by simp [Each, Behind.verdict, Ends.Model.lay, Cell.number, List.range_succ_eq_map, Cell.form]),
      and_iff_right fun z m _ k => absurd (old z m) k]
    simp only [Each, List.forall_mem_cons, List.forall_mem_append, Behind.quiet, List.forall_mem_flatMap, calm, List.map, un, telling, List.forall_mem_map]
    rw [forall₂_congr fun j lt => forall₂_congr fun q m => imp_congr ((and_iff_right fun k => tell j q m (.inr rfl) _ k (by simp)).trans (t j lt q m))
      (drop (tell j q m (.inl rfl))), forall₂_congr fun z m => drop (off (more.2.2 z m))]
    have this (j) := drop (z := U.ends.picked j U.ends.closing * leadEx U.ends j) (off (by simp [Ends.Model.picked, more.1, parts j ("D", 2, leadEx U.ends j) (by simp [toldParts])]))
    simp only [this, Behind.late, List.mem_filter, List.mem_range, decide_eq_true_eq, List.not_mem_nil, false_imp_iff, implies_true, not_true, and_true, true_and]
    refine ⟨fun ⟨⟨u, v⟩, w, y, z⟩ => ⟨u, ⟨w, y⟩, fun j lt => ?_⟩, fun ⟨u, ⟨w, y⟩, z⟩ => ⟨⟨u, fun j lt q m k => ?_⟩, w, y, fun j k => ?_⟩⟩
    · split; exacts [z j ⟨lt, ‹_›⟩, fun q m => v j lt q m ‹_›]
    · exact (if_neg k).mp (z j lt) q m
    · exact (if_pos k.2).mp (z j k.1)
/-- **The branch whose reader of bits learns those of these names.** -/
theorem telling_iff (p : U.ends.prompted.isSome → U.ends.packed = false ∧ U.ends.differs = 0) (h : b.rules = U.rules) {K : Says.Telling} {place}
    {names : List String} (k : K.items = names.map .inl) : (K.on U.ends place (Behind.laid U.ends.prompted U.ends (floating U.ends) b)).rules.Hold x.W ↔
      Unheard U x ∧ x.Zero (Says.unveilBy U.ends (Says.gated U.ends (Says.spelt ((names.map place).map (Says.flagAt U.ends))))) := by
  have parts (n) : Says.partsFrom U.ends place (names.map .inl) n = names.map fun a => ⟨Says.flagAt U.ends (place a), 1, {}, n⟩ := by
    clear k; induction names with
    | nil => rfl
    | cons a l ih => exact congrArg (_ :: ·) ih
  rw [← heard_iff p h]
  simp only [Says.Telling.on, Says.Telling.parts, k, parts, rules_all]
  simp only [List.forall_mem_cons, List.forall_mem_map, x.hold_iff, List.map_map, Each,
    List.mem_filter, decide_eq_true_eq, and_imp, Function.comp_def, List.not_mem_nil, false_imp_iff, implies_true]
  tauto
end Readable.Direct.Dy
