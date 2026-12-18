-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Marks, safeguards and answers of long requests are those of KL.Far.Whole. -/
import Chain.MarksSeating
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Chain Readable.Bfloat Bfloat Function Readable.Model Model
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [Booked] [M : Far] [S : Lengthy] [G : Guarded] {Q : Seating.V} {Y : Marked.V} {x : Both} {D : Dict}
def foundFar (i : ℕ) : Spec.Ex := far.overRows fun n =>
  (if i = 0 then far.mark 0 n - far.back 1 far.judged n else far.back 1 far.judged n) * (far.after n).plane 6 + far.ended i n
def Finds (Y : Marked.V) (x : Both) : Prop := ∀ i < 2, Is x ((ends.pattern, [pattern]) :: rowDict ends) Y.found[i]! ((foundFar i).val x.W)
abbrev Found (Y : Marked.V) : Prop := 0 < ends.patterns ∧ Y.found.length = 2 ∧ Y.fromLater = none
def MarkedFar (x : Both) : Prop := (far.markRules.Hold x.W ∧ far.patternRules.Hold x.W ∧
  (far.S.hotRules far.S.byCard "token0" "token1" "token2" "token3").Hold x.W) ∧ Stepped ends x
theorem Is.farBack {b lag g} {f : ℕ → Spec.Ex} (C : Chunks x.W) (l : lag = 1 ∨ lag = 2) (h : Is x D b (backBy lag 0 0 g))
    (s : ∀ e c s r, g (put 0 e c s r) = (f 74).val x.W (put 74 e c s r) := by intros; simp) : Is x D b ((far.back lag f).val x.W) :=
  h.congr fun _ e m => by simp only [C.back m.ok l (.inl rfl), backBy, s]
theorem Is.farOver {b g} {f : ℕ → Spec.Ex} (C : Chunks x.W) (h : Is x D b (overBy 0 g))
    (s : ∀ e c s r, (∀ n, Ok (put n e c s r)) → g (put 0 e c s r) = (f 70).val x.W (put 70 e c s r)) : Is x D b ((far.overRows f).val x.W) :=
  h.congr fun _ e m => Eq.trans (c := _) (h₂ := (C.overRows m.ok).symm) <| sum_congr rfl fun _ u => sum_congr rfl fun _ v => if_congr .rfl (sum_congr rfl fun _ w => s _ _ _ _ fun _ =>
    ok_put m.ok u v w) rfl
theorem overBy_add {f g e} : overBy 0 f e + overBy 0 g e = overBy 0 (fun e => f e + g e) e := by
  simp only [overBy, overSlots, ← sum_add_distrib, ite_add_ite, add_zero]
theorem Chunks.moved {W e c s r} {f : ℕ → Spec.Ex} (C : Chunks W) (o : ∀ n, Ok (put n e c s r))
    (h : ∀ a b d, (f 74).val W (put 74 (put 0 e c s r) a b d) = (f 144).val W (put 144 (put 70 e c s r) a b d) := by intros; simp) :
    (far.back 1 f).val W (put 0 e c s r) = (far.back 1 f 70).val W (put 70 e c s r) := by
  simp only [C.back (o _) (.inl rfl) (.inl rfl), C.back (o _) (.inl rfl) (.inr rfl), backBy, h]; simp
theorem not_short : ends.toTerms ≠ M.terms := fun e => by
  have k := S.seats ▸ S.ok.2.1; have t : M.frame.turns = 32 * M.spans := k.2.2.1; have := S.spans
  have := (if_pos ⟨k.2.2.2.2.2.2.2.2.2.2.2, t.trans (congrArg _ S.near.longest.symm)⟩).symm.trans ((congrArg (·.shut) e).trans unprompted.2)
  change M.frame.turns - 1 = 0 at this; omega
theorem proves_markRows (P : Chunked Q) : Proves (Chunks ·.W) (markRows.V Q) (fun Y => Mannered ∧ Found Y) (markKeys.map (cell ·))
    MarkedFar fun Y x => Y.Is ends x ∧ Finds Y x := by
  unfold markRows.V
  refine Does.require fun h => ?_
  replace h := of_decide_eq_true h
  obtain ⟨h, manner⟩ := h
  have Y : Mannered := ⟨Nat.pos_of_mul_pos_right h, manner⟩
  have some : Fact (0 < ends.patterns) := ⟨(Fit.patterns (E := ends)) ▸ Nat.pos_of_mul_pos_left h⟩
  clear manner
  obtain ⟨⟨q, q0⟩, ⟨marked, -, -, anchored⟩, -⟩ := (Fit.facts (E := ends))
  have bp : Bare position := fun a m => (Fit.named (E := ends)).bare a (by simp [tokens, m])
  have off : Outline.terms.prompted = none ∧ Outline.terms.shut = 0 := unprompted
  have c0 : Dict.Clear ([] ++ rowDict ends) := Dict.clear _
  have c1 : Dict.Clear ([(ends.pattern, [pattern])] ++ rowDict ends) := Dict.clear _
  have c2 : Dict.Clear ([(ends.stepRule, [axis "step_rule" M.terms.question])] ++ rowDict ends) := Dict.clear _
  have c3 := Dict.valid ((Ends.Model.state, [state]) :: ([(ends.pattern, [pattern])] ++ rowDict ends))
  have c4 := Dict.valid ((ends.step, [axis "step" (M.terms.question + 2)]) :: rowDict ends)
  have sub {D : Dict} : rowDict ends ⊆ D ++ rowDict ends := List.subset_append_right ..
  have run {x a f} (h : Is x ([(ends.pattern, [pattern])] ++ rowDict ends) a f) :
      Is x ([(ends.pattern, [pattern])] ++ rowDict ends) (Tensor.fix.V a [axis "pattern_run" 1] 0) f :=
    ((h.mono (List.subset_cons_self ..)).fix ⟨0, 99⟩ (Dict.valid _) le_rfl).congr fun _ e m => by
      rw [update_eq_self_iff.2 (Nat.le_zero.1 (m.ok ⟨0, 99⟩)).symm]
  have cover {A} (n : (pattern :: A).Nodup) : Covers [[pattern], A] ([axis "pattern_run" 1, pattern] ++ A) :=
    ⟨by simpa using n, by intro; simp; tauto, by simp +contextual [axis]⟩
  simp only [off, P.byPosition, ne_eq, not_true, if_false, Option.mapM, List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
  apply Proves.mono
  · refine .know (fun x => Rowed ends default x.W) (fun _ h => h.rowed) <| .weight G.words fun w _ _ => .bind (.words (E := ends)) (fun _ => And.right) fun words _ =>
      .bind (.marks (E := ends) "safeguard/marks" (D := [(ends.step, _)]) (Dict.valid _) (.one (.head _) .nil) (.all (gs := [[_]]) (by simp)) Names.bare) (fun _ _ => trivial) fun steps _ =>
      .made (makes_marks Names.bare) fun _ s1 => .made (makes_marks Names.bare) fun _ s2 => .made (P.back _ _) fun _ b1 =>
      .made (makes_marking bp) fun _ s3 => .made (makes_marks Names.bare) fun _ s4 =>
      .rule c2.1 (ends.byRule (fun k => ends.mark (k + 1)) + Ends.Model.is ends.stepRule 0 * ends.mark 0 -
        far.back 1 (fun n => ends.byRule (far.mark · n)) - .tie (var ends.row) (num 0) * far.starts * Ends.Model.is ends.stepRule 0) ?r1 <|
      .made (makes_marks Names.bare) fun _ s5 => .bind (.committedNumbers (E := ends) ends.step (Dict.valid _)) (fun _ _ => trivial) fun _ _ =>
      .bind (.oneHot "token0" "token1" "token2" "token3" .embedding) (fun _ h => h.1.1.1.1.2.data) fun _ _ => .hashLast <|
      .bind (.marks (E := ends) "safeguard/states" (D := [(ends.pattern, [pattern]), (Ends.Model.state, [state])]) (Dict.valid _) (.one (.head _) (.one (.tail _ (.head _)) .nil))
        (cover (Names.nodup _)) Names.bare) (fun _ _ => trivial) fun states _ =>
      .bind (.marks (E := ends) "safeguard/judged" (more := []) (slots := [_]) (D := [(Ends.Model.two, _)]) (Dict.valid _) (.one (.head _) .nil) (.all (gs := [[_]]) (by simp)) Names.bare)
        (fun _ _ => trivial) fun flags _ =>
      .know (fun x => Chunks x.W ∧ (∀ k ≤ ends.question + 1, Is x (rowDict ends) (Tensor.fix.V (Grid.field.V steps "on") [axis "step" (M.terms.question + 2)] k) ((ends.mark k).val x.W)) ∧
        ∀ k ≤ 1, Is x (rowDict ends) (Tensor.fix.V (Grid.field.V flags "on") [axis "is_judged" 2] k) (((ends.rowCell "safeguard/judged" 40 [.num k]).plane 0).val x.W))
        (fun x h => ⟨h.1.1.1.1.1.1.1.1, fun k => Is.mark h.1.1.1.1.2, fun k le => (h.2.fix (D := rowDict ends) _ (Dict.valid _) le).congr fun _ _ _ => by simp⟩) <|
      .made (P.back _ _) fun reply b2 => .made (P.back _ _) fun _ b3 =>
      .know (fun x => Is x (rowDict ends) reply ((far.back 1 far.judged).val x.W)) (fun x h => .farBack h.2.1 (.inl rfl) (b2 x [] _ c0 (h.2.2.2 1 le_rfl))) <|
      .layNumber "safeguard/anew" c0.1 .nil (.all (gs := []) .nil) nofun (far.back 1 far.judged - far.back 2 far.judged + ends.mark 1)
        (fun x h => ((h.2.sub (.farBack (f := far.judged) h.1.2.1 (.inr rfl) (b3 x [] _ c0 (h.1.2.2.2 1 le_rfl)))).add (h.1.2.2.1 1 (by omega))).congr
          fun _ _ _ => by simp only [Ex.val_add, Ex.val_sub]) fun begins wb =>
      .weight G.steps fun w' g' a' => .bind (Does.lines "token0" "token1" "token2" "token3" (D := [(ends.pattern, [pattern]), (Ends.Model.state, [state])]) .embedding
        (cell "safeguard/steps") _ g' a' (Dict.valid _) (.one (.head _) (.one (.tail _ (.head _)) .nil))) (fun _ h => ⟨h.1.1.1.1.1.1.2.2, h.2⟩) fun automata _ =>
      .layNumber "safeguard/after" c1.1 (.one (.head _) .nil) (by simpa [Covers] using cover (A := []) (by simp)) Names.bare
        (.sum Ends.Model.state (ends.states.plane 0 * ends.steps) + .num ends.sunk) ?r3 fun after wa =>
      .rule c1.1 (.sum Ends.Model.state (ends.states.plane 0) - 1) ?r4 <|
      .made (makes_counting Names.bare (by decide)) fun _ s6 => .made (makes_numbers Names.bare (fun _ => rfl) (by decide)) fun _ s7 => .made (P.back _ _) fun _ b4 =>
      .rule c1.1 (Ends.Model.counting Ends.Model.state (ends.states.plane 0) - (1 - (ends.rowCell "safeguard/anew" 40).plane 0) * far.back 1 fun p => (far.after p).number 0 6) ?r5 <|
      .made (P.back _ _) fun _ b5 => .made (P.total _) fun _ t1 => .made (P.total _) fun _ t2 =>
      .made (P.back _ _) fun _ b6 => .made (P.total _) fun _ t3 => .made (P.total _) fun _ t4 =>
      .made (makes_marks Names.bare) fun _ s8 => .pure ⟨Y, some.1, rfl, rfl⟩ ?r6
    case r1 =>
      rintro x ⟨⟨⟨⟨C, -⟩, -⟩, -⟩, lit⟩
      refine (((Is.steps lit s1).sub (b1 x _ _ c2 (Is.steps lit s2))).sub (((Is.shows s3 (g := fun e => if e ends.row = 0 then 1 else 0)
        fun η e m => by simp [m.row]).mul ((P.telling x).mono fun _ u => slot_sub (.tail _ u))).mul
        (.marked s4 (.head _)))).congr fun _ e m => ?_
      have lt := m.ok ends.stepRule
      have k (n f : ℕ) (g : ℕ → ℤ) (a : n + f < ends.question + 2) : (∑ i ∈ range (ends.question + 2), if ((ends.question + 2) * n + i) % (ends.question + 2) =
          ((ends.question + 2) * n + i) / (ends.question + 2) + f then g i else 0) = g (n + f) := by
        rw [sum_congr rfl fun i hi => by rw [Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt (mem_range.1 hi), Nat.div_eq_of_lt (mem_range.1 hi)]]
        simp [a]
      have k0 := fun g => k (e ends.stepRule) 0 g (by simp at lt; omega)
      have k1 (g : ℕ → ℤ) : (∑ i ∈ range (ends.question + 2), if (ends.question + 2) * e ends.stepRule + i = 0 ∨ ((ends.question + 2) * e ends.stepRule + i) % (ends.question + 2) =
          ((ends.question + 2) * e ends.stepRule + i) / (ends.question + 2) + 1 then g i else 0) = g (e ends.stepRule + 1) + if e ends.stepRule = 0 then g 0 else 0 := by
        rw [← k _ 1 g (by simp at lt; omega), sum_range_succ', sum_range_succ' _ (ends.question + 1), add_assoc]; simp
      have by' W e f := Ends.Model.byRule_val (S := ends) (W := W) (e := e) (f := f)
      have : e ends.stepRule < ends.question := by simp at lt; omega
      simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, C.back m.ok (.inl rfl) (.inl rfl), C.starts m.ok, decide_eq_true_eq, backBy]
      simp only [show Outline.terms.question = ends.question from q.symm, ← q, k1, add_zero] at k0 ⊢
      simp only [Nat.mul_add_mod] at k0; simp [k0, by', this]
    case r3 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨-, states⟩, -⟩, -⟩, -⟩, -⟩, -⟩, steps⟩
      exact ((((states.mul (steps.is (spells_row (.one (.head _) (.one (.tail _ (.head _)) .nil))))).mono (by intro; simp; tauto)).sum
        Ends.Model.state c3).add .ofNat).congr fun _ _ _ => by simp [Ends.Model.sunk, anchored]
    case r4 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, states⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
      exact (((states.mono (by intro; simp; tauto)).sum Ends.Model.state c3).sub .ofNat).congr fun _ _ _ => by simp
    case r5 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, states⟩, -⟩, C, -⟩, -⟩, anew⟩, -⟩, -⟩, after⟩
      have low : Is x _ (Tensor.slice.V _ 0 6) _ := slice_run (first := 0) (n := 8) (low := 0) (high := 6) wa.ge ▸ Is.run after (first := 0 + 0) (k := min 6 8 - 0) (by omega)
      refine ((Is.counted (.head _) C.rowed.data c3 s6 (states.mono (by intro; simp; tauto))).sub ((Is.ofNat.sub (((Is.plane anew (by omega)).mono sub).mul
        (.shows s7 (g := fun _ => 1) fun η _ m => ?_))).mul (.farBack (f := fun p => (far.after p).number 0 6) C (.inl rfl)
          (b4 x _ _ c1 low)))).congr fun _ _ _ => by simp only [Ex.val_sub, Ex.val_mul]; simp
      simp [show η (axis "pattern_run" 1) = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)]
    case r6 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, words⟩, lit⟩, g, number, figure⟩, token, hot⟩, -⟩, -⟩, C, mark, flag⟩, reply⟩, anew⟩, -⟩, -⟩, after⟩
      have six := run (Is.planeOf after (n := 8) (k := 6) (by omega))
      have seven : Is x _ _ ((1 - (ends.after 40).plane 7).val x.W) := ((Is.ofNat (k := 1)).sub (Is.planeOf after (n := 8) (k := 7) (by omega))).congr fun _ _ _ => by simp
      refine ⟨⟨(mark _ (q ▸ Nat.le_succ _)).congr fun _ _ _ => by rw [Ends.Model.closing, if_neg q0, q]; rfl,
        (((Is.marked s8 (.head _)).mul lit).sum ends.step c4).congr fun _ e _ => ?_, flag 1 le_rfl, flag 0 (by omega),
        ((((Is.marked s5 (.head _)).mul (number.mono (by simp))).mul lit).sum ends.step c4).congr fun _ e m => ?_, token, hot, (not_short · |>.elim),
        (words.sub (Is.ofNat.mul .ofNat)).congr fun _ _ _ => by simp⟩, fun i lt => ?_⟩
      · rw [sum_range_succ, liveEx, heeded_eq, Ex.val_total, List.map_map, sum_map_range, show Outline.terms.question = ends.question from q.symm]
        simp; exact sum_congr rfl fun i hi => if_pos (Nat.le_of_lt_succ (mem_range.1 hi))
      · rw [sum_range_succ, sum_range_succ', Ends.Model.asked, Ex.val_total, List.map_map, sum_map_range, show Outline.terms.question = ends.question from q.symm]
        simp; refine sum_congr rfl fun i hi => ?_
        have := ((Fit.guarded (E := ends)) q0).2.2; have := mem_range.1 hi
        rw [if_pos this, figure _ (m.ok.update (by simp; omega)) (by simp; omega), number_eq]; simp [Ends.Model.figureEx, Function.comp_def, ← add_assoc, add_comm i]
      have last {b} (h : Is x _ b (backBy 1 0 0 ((1 - (ends.after 40).plane 7).val x.W))) :=
        run (.farBack (f := fun p => 1 - (far.after p).plane 7) C (.inl rfl) h)
      have a : far.ends.anchored = true := anchored
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact .farOver C (((t1 x _ _ c1 ((((mark 0 (by omega)).sub reply).mono sub).mul six)).add (t2 x _ _ c1 (((Is.plane anew (by omega)).mono sub).mul
          (last (b5 x _ _ c1 seven))))).congr fun _ _ _ => overBy_add) fun _ _ _ _ o => by rw [C.moved o, C.moved o]; simp [KL.Far.Whole.ended, a]
      · exact .farOver C (((t3 x _ _ c1 ((reply.mono sub).mul six)).add (t4 x _ _ c1 (((mark 1 (by omega)).mono sub).mul
          (last (b6 x _ _ c1 seven))))).congr fun _ _ _ => overBy_add) fun _ _ _ _ o => by rw [C.moved o, C.moved o]; simp [KL.Far.Whole.ended, a]
  · exact .rfl
  · intro x _
    have words : far.wordsRule.Hold x.W ↔ (Ends.Model.lay (wordsCell ends) 16
        (Ends.Model.words (.on [ends.line]) (.on [ends.which, ends.channel]) + 32896)).Hold x.W := by
      simp only [KL.Far.Whole.wordsRule, x.lay_iff, Both.Bits, Both.Zero]
      refine and_congr ?_ ?_ <;> refine forall₂_congr fun e o => ?_ <;> simp [Cell.bits, Ix.val_on, which_zero (E := ends) o] <;> rfl
    simp only [MarkedFar, Stepped, KL.Far.Whole.markRules, KL.Far.Whole.patternRules, if_neg (show far.S.patterns ≠ 0 from some.1.ne'), hold_all,
      List.forall_mem_cons, show far.ends.anchored = true from anchored, words, x.hold_iff (Rules.mk _ _ []), List.not_mem_nil, false_imp_iff,
      implies_true, and_true, true_and, Bool.toNat_true]
    rw [KL.Far.Whole.S, near_eq]
    tauto
variable [Mannered]
/-- What speaks of one row is as for short requests. So Yields.probed serves, with L = default. -/
theorem near_rules : far.probeExact = whole.probeExact ∧ far.logitRule = whole.logitRule ∧ far.tokenExact = whole.tokenExact ∧
    whole.late.longData ⊆ far.late.longData := by
  have row : far.atRow = whole.atRow := by unfold KL.Far.Whole.atRow KL.Far.Whole.probedEx KL.Far.Whole.S; rw [near_eq, S.seats]; rfl
  have logit : far.logitRule = whole.logitRule := by unfold KL.Far.Whole.logitRule KL.Far.Whole.headSum; rw [row, near_eq]; rfl
  unfold KL.Far.Whole.probeExact KL.Far.Whole.tokenExact KL.Far.Whole.late KL.Far.Whole.S
  rw [row, logit, near_eq, S.seats]; refine ⟨rfl, rfl, rfl, List.append_subset.2 ⟨fun _ m => ?_, List.subset_append_right ..⟩⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))
/-- The shown bits of a row's verdict as one number. -/
def shownFar (W : Spec.World) (e : Env) : ℤ := ∑ b ∈ range Model.bit.size,
  (if b ∈ shown then 2 ^ shown.idxOf b else 0) * ((ends.rowCell "safeguard/verdict" 40 [.num b]).plane far.ends.verdictBits).val W e
/-- If all bits are shown, this is what far.unveilRule totals. -/
theorem shown_all (all : M.unshown = []) {W e} (C : Chunks W) (o : Ok e) :
    (if chunkAt 0 e % Chain.parts = 0 then 1 else 0) * shownFar W (update e ends.row 0) = (far.starts * .total ((List.range far.S.flags).map fun b =>
      power b * Cell.plane ⟨cell "safeguard/verdict", [.on [far.S.card], .on [far.S.slot], .num 0, .num b]⟩ far.ends.verdictBits)).val W e := by
  have f : Model.bit.size = far.S.flags := bit_size (E := ends) unprompted.1
  have s : shown = List.range far.S.flags := by rw [shown, show Outline.unshown = [] from all, f]; exact List.range_succ.symm
  simp only [shownFar, s, f, Ex.val_mul, C.starts o, Ex.val_total, List.map_map, sum_map_range]
  refine congrArg _ (sum_congr rfl fun b m => ?_)
  have := List.nodup_range.idxOf_getElem b (by simpa using m)
  rw [List.getElem_range] at this; simp [this, mem_range.1 m, show far.S.slot = ends.slot from (far_spot 0).2.1]
theorem flag_eq : Says.flagOf ends = far.S.flag := if_neg (by rw [show ends.prompted = none from unprompted.1]; nofun)
variable [Ended]
theorem finding (P : Chunked Q) (h : Found Y) : Finding Q default Y (fun x => Chunks x.W ∧ Finds Y x) far.excess (far.verdictRule.Hold ·.W)
    fun y x => Is x slotDict y fun e => (if chunkAt 0 e % Chain.parts = 0 then 1 else 0) * shownFar x.W (update e ends.row 0) := by
  refine ⟨fun a => (P.back a 0).mono fun _ u x D g c v => (u x D g c v).congr fun _ _ _ => by simp [backBy], fun next hit beaten => ?_,
    fun few a => ?_⟩; swap
  · let _ : Fit { ends with verdictBits := far.ends.verdictBits } := { (inferInstance : Fit ends) with verdictBits := (not_short · |>.elim) }
    refine Does.mono (Proves.mono (.spellBits (E := { ends with verdictBits := far.ends.verdictBits }) (u := far.excess) ?_
      (by simp [Classed, unprompted.1]) few) .rfl fun x _ => ?_) fun _ _ q => ⟨q.1, q.2.1, q.2.2.1, fun x k => ?_⟩
    · rw [P.axes.2.1, volume_cons, volume_position, add_right_comm]
      exact congrArg (101 + Nat.clog 2 ·) (S.seats ▸ S.ok.2.2.2.1.1 : slotted.length = _)
    · rw [KL.Far.Whole.verdictRule, ← flag_eq, KL.Far.Whole.S, near_eq]; rfl
    obtain ⟨y, rfl, u⟩ := q.2.2.2 x k
    rw [P.axes.2.2.1]
    exact (P.telling x).mul ((Is.fix ends.row (u.mono (row_first (D := [])).subset) ((Dict.valid _).perm (row_first (D := []))) (Nat.zero_le _)).congr
      fun _ _ _ => if_pos (by rw [show ends.prompted = none from unprompted.1]; nofun))
  dsimp only
  have := Fact.mk h.1; obtain ⟨⟨q, q0⟩, ⟨marked, -, pool, -⟩, many, -, flags⟩ := (Fit.facts (E := ends))
  obtain ⟨f0, f1, found⟩ := List.length_eq_two.1 h.2.1
  have c0 : Dict.Clear ([] ++ rowDict ends) := Dict.clear _
  have words : Outline.terms.vocabulary = ends.vocabulary := (congrArg (·.vocabulary) (Fit.terms (E := ends))).symm
  have clear {x} (a : Y.Is ends x) (b : Is x (rowDict ends) beaten ((ends.beaten 40 100).val x.W)) : Is x (rowDict ends) (Y.closing * (1 - beaten)) ((ends.closing * (1 - ends.beaten 40 100)).val x.W) :=
    (a.closing.mul (Is.ofNat.sub b)).congr fun _ _ _ => by simp
  have sub {v} : rowDict ends ⊆ v :: rowDict ends := List.subset_cons_self ..
  unfold findings.V
  simp only [found, h.2.2, Option.toList, mapIdxM_eq, List.zipIdx, List.mapM_cons, List.mapM_nil, words, bind_assoc, LawfulMonad.pure_bind]
  refine Proves.mono (.rule c0.1 (ends.closing * (1 - ends.beaten 40 100) * (ends.next - .num ends.clear)) (fun x h => ((clear h.1.1.2 h.2.2.2).mul (h.2.1.sub .natCast)).congr fun _ _ _ => ?_) <|
    .bind (B := fun _ => True) (Does.mono (Does.layOne "safeguard/named" 0 (more := []) ⟨by simp, rfl⟩ c0.1 .nil (.all (gs := []) .nil) nofun)
      fun _ _ u => ⟨trivial, u.2.1, u.2.2 (.num (ends.vocabulary - 1) - ends.next)⟩) (fun x h => ((Is.natCast.sub .ofNat).sub h.2.1).congr fun _ _ _ => by simp) fun _ _ =>
    .made (P.total _) fun _ t0 => .bind (.committedNumbers (E := ends) ends.which (Dict.valid _)) (fun _ _ => trivial) fun _ _ =>
    .made (makes_mapOf Names.bare (by simp)) fun _ m0 => .made (makes_mapOf Names.bare (by simp)) fun _ m1 =>
    .made (makes_mapOf Names.bare rfl) fun _ m2 => .made (makes_numbers Names.bare (fun _ => rfl) (by simp)) fun _ one =>
    .made (makes_marks Names.bare) fun _ s1 => .made (P.total _) fun _ t1 => .made (makes_marks Names.bare) fun _ s2 => .made (P.total _) fun _ t2 =>
    .made (makes_marks Names.bare) fun _ s3 => .made (P.total _) fun _ t3 => .pure trivial ?_) .rfl fun _ _ => by simp only [and_true]; rfl
  · simp [(Fit.clear (E := ends))]; exact .inl rfl
  rintro x ⟨⟨⟨⟨⟨-, Z⟩, C, finds⟩, -, hit, beaten⟩, -⟩, g, number, figure⟩
  have matched {y : Atom.V} {a} (i) (s : Shows y ([pattern] ++ [Model.bit]) fun η => if index [Model.bit] η = (List.range' (3 + i) pattern.size 2).getD (index [pattern] η) 0 then 1 else 0)
      (u : Is x ((ends.pattern, [pattern]) :: rowDict ends) a ((foundFar i).val x.W)) : Is x ((Says.flagOf ends, [Model.bit]) :: rowDict ends) (Tensor.summed.V (y * (a - 1)) [pattern])
      ((Spec.Ex.sum ends.pattern (.tie (var (Says.flagOf ends)) ⟨3 + i, [(2, ends.pattern)]⟩ * (foundFar i - 1))).val x.W) :=
    (((Is.shows s (g := fun e => if e (Says.flagOf ends) = 3 + i + 2 * e ends.pattern then 1 else 0) fun η e m => by
      have := m.range pattern (h.1.trans_eq (Fit.patterns (E := ends)))
      simp [m.get (v := Says.flagOf ends) (A := [Model.bit]) (by simp), m.get (v := ends.pattern) (.head _), this]).mul
      ((u.mono (by intro; simp; tauto)).sub .ofNat)).sum ends.pattern (Dict.valid _)).congr fun _ _ _ => by simp [Aff.val, var, flag_ne]
  have hits := (((Is.shows m2 (D := (ends.which, [probe]) :: (Says.flagOf ends, [Model.bit]) :: rowDict ends) (g := fun e => if e (Says.flagOf ends) = 0 then 1 else 0) fun η e m => by
      simp [m.get (v := Says.flagOf ends) (A := [Model.bit]) (by simp), show η probe = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)]).mul
    (.shows one (g := fun _ => 1) fun η e m => by simp [show η probe = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)])).mul
    (((Is.farOver (f := fun p => far.mark ends.question p * (far.cellAt "safeguard/hits" p).plane 100) C (t0 x [] _ c0 (Z.closing.mul hit))
      fun _ _ _ _ _ => by simp [Ends.Model.closing, q0]).mono (by intro; simp; tauto)).sub (number.mono (by simp)))).sum ends.which (Dict.valid _)
  have a0 := finds 0 (by omega); have a1 := finds 1 (by omega); rw [found] at a0 a1
  refine ⟨clear Z beaten, (((((hits.add ((Is.marked s1 (.head _)).mul (((Is.farOver (f := fun p => far.mark ends.question p * (far.cellAt "safeguard/answer" p).plane 100) C (t1 x [] _ c0 (Z.closing.mul beaten))
    fun _ _ _ _ _ => by simp [Ends.Model.closing, q0]).mono sub).sub .ofNat))).add ((Is.marked s2 (.head _)).mul
    (((Is.farOver (f := fun _ => 0) C (t2 x [] _ c0 (Z.live.mul .ofNat))
      fun _ _ _ _ _ => by simp).mono sub).sub .ofNat))).add
    ((Is.ofNat.add (matched 0 m0 a0)).add (matched 1 m1 a1))).sub (.ofNat (k := 0))).add ((Is.marked s3 (.head _)).mul
      (((Is.farOver (f := (far.cellAt "safeguard/judged" · [.num 0] |>.plane 0)) C (t3 x [] _ c0 Z.piece) fun _ _ _ _ _ => by simp).mono sub).sub .ofNat))).congr fun _ e m => ?_⟩
  have w := which_zero (E := ends) m.ok; have := ((Fit.guarded (E := ends)) q0).2.2
  rw [show ends.which.top = 0 by simp [many], sum_range_one, show update e ends.which 0 = e by rw [← w, update_eq_self],
    figure e m.ok (by omega), w, bit_top (E := ends), flag_eq]
  have w (f) : far.watched f = fun p => far.mark ends.question p * f p := funext fun _ => if_pos pool
  have z : (far.overRows fun _ => 0).val x.W e = 0 := by simp [C.overRows m.ok, overBy, overSlots]
  simp only [KL.Far.Whole.excess, KL.Far.Whole.matched, if_neg (show far.S.patterns ≠ 0 from h.1.ne'), w, show far.S.marked = true from marked,
    show far.ends.enough = 1 from if_pos marked, show far.S.numberEx 1 = _ from number_eq (E := ends) 1, Ex.val_add, Ex.val_mul, Ex.val_sub,
    Ex.val_tie, Ex.val_one, z, foundFar]
  simp; ring
theorem yields_answers (P : Chunked Q) (h : Found Y) {n before wait} (b : Summing layers before) :
    Yields (fun x => (Probes default Y n layers x ∧ ∀ t ∈ before, x.RowWords (whole.sums (layers - 1)) t) ∧ Lacks x.W ∧ Chunks x.W ∧ Finds Y x)
      (answers.V Q Y n before wait) (fun y => RowWords (whole.logitWords "ends/chosen") y.2.1) answerNames
      (AnsweredBy (far.verdictRule.Hold ·.W)) fun y x => Heads y.2.1 y.1 y.2.2.1 x ∧
        Is x slotDict y.2.2.2 fun e => (if chunkAt 0 e % Chain.parts = 0 then 1 else 0) * shownFar x.W (update e ends.row 0) := .answersBy (finding P h) b
theorem report_iff : (reportRules whole).Hold x.W ↔ far.namedRule.Hold x.W ∧ (Rules.all far.signRules).Hold x.W := by
  obtain ⟨q, ⟨-, -, pool, -⟩, many, ranked, -⟩ := Fit.facts (E := ends)
  have test : ends.test = _ := Fit.test
  have k : ends.probeAt 0 = ⟨0, 1, 0, false⟩ := by rw [Ends.Model.probeAt, test, pool]; rfl
  have testing : (whole.carries "safeguard/windows" 20 whole.testing).Hold x.W ↔ (whole.carries "safeguard/windows" 20
      ((whole.sums layers).limbs - ends.numberEx 0 * Ends.Model.is (Bf16.word 20) 12)).Hold x.W := by
    refine x.lay_iff.trans (.trans (and_congr_right' (forall₂_congr fun e _ => ?_)) x.lay_iff.symm)
    rw [Bf16.Whole.testing, show whole.ends = ends from rfl]
    simp [Ends.Model.hitting, k, Ends.Model.led, Ends.Model.windowed, Ends.Model.biasing, many, Ends.Model.byPosition, show ends.packed = _ from S.flat]
    rfl
  simp only [reportRules, KL.Far.Whole.namedRule, KL.Far.Whole.signRules, show far.ends.ranked = true from ranked, testing, if_true,
    show whole.ends = ends from rfl, Ends.Model.ordering, Ends.Model.forcing, Bf16.Whole.sooner, leading, ranked, rules_all, List.forall_mem_cons,
    KL.Far.Whole.ranking, KL.Far.Whole.sooner, KL.Far.Whole.sense, KL.Far.Whole.barEx, Ends.Model.tieRules, List.not_mem_nil, false_imp_iff,
    show far.S.test.compared = 0 from congrArg (·.compared) test, show far.S.test.biased = false from congrArg (·.biased) test, implies_true, and_true]
  rw [KL.Far.Whole.S, near_eq]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨e, a, b, c, d⟩, fun ⟨e, a, b, c, d⟩ => ⟨a, b, c, d, e⟩⟩
theorem hot_eq : far.S.hotRules far.S.cut = ends.hotRules ends.cut := by rw [KL.Far.Whole.S, near_eq]; rfl
end Readable.Direct.Dy
