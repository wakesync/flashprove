-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The marks on rows, the question and the patterns. -/
import Direct.HeadBehind
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Function
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [Booked] [M : Outline] [Lined] {E : Ends.Model} [X : EndsFit E] [G : Guarded] {Q : Seating.V} {L : Starts} {x : Both} {D :
    Dict}
structure _root_.Readable.Model.Marked.V.Is (Y : Marked.V) (E : Ends.Model) [EndsFit E] (x : Both) : Prop where
  (closing : Direct.Is x (rowDict E) Y.closing (E.closing.val x.W)) (live : Direct.Is x (rowDict E) Y.live ((liveEx E).val x.W))
  (judged : Direct.Is x (rowDict E) Y.judged (E.judged.val x.W)) (piece : Direct.Is x (rowDict E) Y.piece (E.branded.val x.W))
  (asked : Direct.Is x (rowDict E) Y.asked (E.asked.val x.W)) (token : Direct.Is x (rowDict E) Y.token (E.token.val x.W))
  hot : Hot "token0" "token1" "token2" "token3" E E.byCard ownedLines Y.hot x
  found : ∀ i < 2, Direct.Is x ((E.pattern, [pattern]) :: rowDict E) Y.found[i]! ((foundEx E i).val x.W)
def markKeys := ["safeguard/words", "safeguard/marks", "token0", "token1", "token2", "token3", "safeguard/states",
    "safeguard/judged",
  "safeguard/anew", "safeguard/steps", "safeguard/after"]
def MarksRows (y : Atom.V) (A : Axes) (p : ℕ → Bool) : Prop := Shows y A fun η => if p (index A η) then 1 else 0
theorem makes_marks {A p} (b : Bare A) : Makes (marking.V A p) (MarksRows · A p) := makes_marking b
theorem Is.planeOf {t c n k} (h : Sits x D t c) (w : k < n ∧ n ≤ t.table.width) :
    Is x D (Tensor.plane.V (t.run 0 n) k) ((c.plane k).val x.W) := by
  rw [plane_run (by omega) w.1, zero_add]; exact .plane h (by omega)
theorem Is.marked {y : Atom.V} {a v} {p : ℕ → Bool} (s : MarksRows y [a] p) (m : (v, [a]) ∈ D) :
    Is x D y fun e => if p (e v) then 1 else 0 := .shows s fun η e u => by rw [u.get m]; split <;> simp
theorem Is.marked₂ {y : Atom.V} {a b u v} {p : ℕ → Bool} (s : MarksRows y [a, b] p)
    (m : (u, [a]) ∈ D) (n : (v, [b]) ∈ D) : Is x D y fun e => if p (b.size * e u + e v) then 1 else 0 :=
  .shows s fun η e w => by rw [w.get m, w.get n]; simp [index]
/-- A tensor some rows back, as the rules write it. -/
theorem Is.behind {b lag} {f : ℕ → Spec.Ex} (P : Rowed E L x.W) (l : lag = 1 ∨ lag = 2)
    (h : Is x D b fun e => if lag ≤ depth E L e then (f 40).val x.W (update e E.row (e E.row - lag)) else 0)
    (s : ∀ e j, (f 40).val x.W (update e E.row j) = (f 41).val x.W (update e (E.row 41) j) := by intros; simp) :
    Is x D b ((E.back lag f).val x.W) := h.congr fun _ e m => by rw [P.back m.ok l (.inl rfl), s]
theorem Is.over {b} {f : ℕ → Spec.Ex} {g : Env → ℤ} (P : Rowed E L x.W)
    (h : Is x D b fun e => ∑ j ∈ range E.rows, if Fellow E L e j then g (update e E.row j) else 0)
    (s : ∀ e, Ok e → ∀ j < E.rows, g (update e E.row j) = (f 42).val x.W (update e (E.row 42) j)) :
      Is x D b ((E.overRows f).val x.W) :=
  h.congr fun _ e m => by rw [P.overRows m.ok]; exact sum_congr rfl fun j u => by rw [s e m.ok j (mem_range.1 u)]
theorem back_moved {W e j} {f : ℕ → Spec.Ex} (P : Rowed E L W) (o : Ok e) (h : j < E.rows)
    (s : ∀ i, (f 41).val W (update (update e E.row j) (E.row 41) i) = (f 41).val W (update (update e (E.row 42) j)
      (E.row 41) i) := by intros; simp) :
    (E.back 1 f).val W (update e E.row j) = (E.back 1 f 42).val W (update e (E.row 42) j) := by
  rw [P.back (o.update (by simp; omega)) (.inl rfl) (.inl rfl), P.back (o.update (by
    simp; omega)) (.inl rfl) (.inr rfl), s]; simp [depth]
theorem Proves.when {α β} {c} [Decidable c] {m : V α} {P H C names R post} {a : α → Tensor.V} {k : Unit → RV β} (h :
    Makes m P) (V : D.Valid)
    (z : Spec.Ex) (s : ∀ y, P y → ∀ x, H x → Is x D (a y) (z.val x.W)) (g : Proves H (k ()) C names R post) :
    Proves H (if c then StateT.lift m >>= fun y => rule.V (a y) (Tensor.sized.V (a y) true) [] >>= k else k ()) C names
      (fun x => (c → x.Zero z) ∧ R x) post :=
  Does.ite (fun p => Proves.mono (.made h fun y u => .rule V z (s y u) g) .rfl fun _ _ => by simp [p]) fun p =>
    g.mono .rfl fun _ _ => by simp [p]
variable [Y : Mannered]
instance : Names guardLines.tail ["guard_line"] := by simp only [guardLines, List.tail]; infer_instance
instance : Stands E.line (card :: guardLines.tail) 52 := ⟨rfl, volume_guardLines rfl⟩
instance : Stands E.step [axis "step" (M.terms.question + 2)] 46 := ⟨rfl, by simp [axis, X.facts.1.1]⟩
instance : Stands E.stepRule [axis "step_rule" M.terms.question] 47 := ⟨rfl, by
    have := Y.question; simp [axis, X.facts.1.1]; omega⟩
instance : Stands Ends.Model.two [axis "is_judged" 2] 48 := ⟨rfl, rfl⟩
instance : Stands ⟨0, 99⟩ [axis "pattern_run" 1] 99 := ⟨rfl, rfl⟩
instance [p : Fact (0 < E.patterns)] : Stands E.pattern [pattern] 49 := ⟨rfl, by
  have := p.1; have := X.patterns; show M.terms.test.patterns * 1 = E.patterns - 1 + 1; omega⟩
theorem Proves.words {w : Atom.V} : Proves (Named · ⟨.guard, 0, "safeguard/words"⟩ [guardLines, probe :: channels] w)
    (lay.V "words" (card :: guardLines.tail ++ probe :: channels) [("value",
      Tensor.rename.V w (guardLines.take 1) [card] + 128 * 257, 16)])
    (fun _ => True) [cell "safeguard/words"] (fun x => (Ends.Model.lay ⟨cell "safeguard/words", [.on [E.line], .on [E.which,
      E.channel]]⟩ 16
      (Ends.Model.words (.on [E.line]) (.on [E.which, E.channel]) + 32896)).Hold x.W) fun _ _ => True := by
  have s (A) : Spells [(E.line, A), (E.which, [probe]), (E.channel, channels)] [.on [E.line], .on [E.which, E.channel]] [A,
    probe :: channels] :=
    .one List.mem_cons_self (.two (A := [probe]) (by simp) (by simp) .nil)
  refine Does.mono (.lay (cell "safeguard/words") [card :: guardLines.tail, probe :: channels] Names.bare (by
    simp [guardLines])) ?_
  rintro t _ ⟨rfl, f, a⟩
  have V := Dict.valid [(E.line, card :: guardLines.tail), (E.which, [probe]), (E.channel, channels)]
  have u : Grid.axes.V t = [card :: guardLines.tail, probe :: channels].flatten := by simp [a]
  refine ⟨trivial, rfl, .mono (.table V (s _) f.good (u ▸ Covers.all (u ▸ f.good.axes.1)) f.width
    (.rule V _ (fun x h => ?_) (.nil fun _ _ => trivial)) (by simp [f.hashed])) (fun _ => id) .rfl
    (fun x _ => by rw [x.lay_iff, and_true]; rfl) fun _ => id⟩
  rw [f.field]
  refine ((Is.run h.2.2 (by simp [offset, f.width])).sub (((h.1.is (s _)).rename (A :=
    [axis "guard_share" M.cards]) Names.bare Names.bare (by simp; rfl) ?_).add
    (Is.ofNat.mul .ofNat))).congr fun _ _ _ => by simp [offset]
  have n := Names.disjoint [axis "guard_share" M.cards] (guardLines.tail ++ probe :: channels) (by decide +kernel) _ (.head _)
  simp only [List.mem_append, List.mem_cons, not_or] at n
  have : guardLines.map (newName [axis "guard_share" M.cards] [card]) = card :: guardLines.tail :=
    congrArg₂ List.cons (by simp [newName]) (map_newName n.1)
  simp only [List.forall_mem_cons, this, map_newName n.2.2, map_newName (A := [probe]) (by simpa using n.2.1)]; simp
theorem byRule_val {W e f} (o : Ok e) : (E.byRule f).val W e = (f (e E.stepRule)).val W e := by
  have := o E.stepRule; have := X.facts.1.2
  simp [Ends.Model.byRule, sum_map_range, show e E.stepRule < E.question by simp at *; omega]
section
variable {lit : Tensor.V} (h : Is x ((E.step, [axis "step" (M.terms.question + 2)]) :: rowDict E) lit
  (((E.rowCell "safeguard/marks" 40 [.on [E.step]]).plane 0).val x.W))
include h
theorem Is.mark {k} (le : k ≤ E.question + 1) : Is x (rowDict E) (Tensor.fix.V lit [axis "step" (M.terms.question + 2)] k)
    ((E.mark k).val x.W) :=
  (h.fix E.step (Dict.valid _) le).congr fun _ _ _ => by simp
theorem Is.steps {y : Atom.V} {p : ℕ → Bool} (s : MarksRows y [axis "step_rule" M.terms.question,
    axis "step" (M.terms.question + 2)] p) :
    Is x ([(E.stepRule, [axis "step_rule" M.terms.question])] ++ rowDict E) (Tensor.summed.V (y * lit) [axis "step"
      (M.terms.question + 2)])
      fun e => ∑ i ∈ range (E.question + 2), if p ((M.terms.question + 2) * e E.stepRule + i) then (E.mark i).val x.W e else 0 :=
  .congr (.sum E.step ((Is.marked₂ s (.tail _ (.head _)) (.head _)).mul (h.mono (by
    intro; simp; tauto))) (Dict.valid _)) fun _ _ _ => by simp [axis]
end
omit Y in
theorem Does.markRows' (S : Seated E Q L) (p : Classed E) : Proves (fun x => Rowed E L x.W ∧ Prompted E x) (markRows.V Q)
    (fun Y => Mannered ∧ 0 < E.patterns ∧ Y.found.length = 2 ∧ FromLater E Y.fromLater) (markKeys.map (cell ·)) (fun x =>
      (E.markRules.Hold x.W ∧
      E.patternRules.Hold x.W ∧ (E.hotRules E.byCard "token0" "token1" "token2" "token3").Hold x.W) ∧
        TextsCopied E x) (·.Is E) := by
  unfold markRows.V
  refine Does.require fun h => ?_
  replace h := of_decide_eq_true h
  obtain ⟨h, manner⟩ := h
  have Y : Mannered := ⟨Nat.pos_of_mul_pos_right h, manner⟩
  have some : Fact (0 < E.patterns) := ⟨X.patterns ▸ Nat.pos_of_mul_pos_left h⟩
  clear manner
  obtain ⟨⟨q, q0⟩, ⟨marked, -, -, anchored⟩, -⟩ := X.facts
  have bp : Bare position := fun a m => X.named.bare a (by simp [tokens, m])
  have shut : E.shut = Outline.terms.shut := congrArg (·.shut) X.terms
  have c0 : Dict.Clear ([] ++ rowDict E) := Dict.clear _
  have c1 : Dict.Clear ([(E.pattern, [pattern])] ++ rowDict E) := Dict.clear _
  have c2 : Dict.Clear ([(E.stepRule, [axis "step_rule" M.terms.question])] ++ rowDict E) := Dict.clear _
  have c3 := Dict.valid ((Ends.Model.state, [state]) :: ([(E.pattern, [pattern])] ++ rowDict E))
  have c4 := Dict.valid ((E.step, [axis "step" (M.terms.question + 2)]) :: rowDict E)
  have sub {D : Dict} : rowDict E ⊆ D ++ rowDict E := List.subset_append_right ..
  have run {x a f} (h : Is x ([(E.pattern, [pattern])] ++ rowDict E) a f) :
      Is x ([(E.pattern, [pattern])] ++ rowDict E) (Tensor.fix.V a [axis "pattern_run" 1] 0) f :=
    ((h.mono (List.subset_cons_self ..)).fix ⟨0, 99⟩ (Dict.valid _) le_rfl).congr fun _ e m => by
      rw [update_eq_self_iff.2 (Nat.le_zero.1 (m.ok ⟨0, 99⟩)).symm]
  have cover {A} (n : (pattern :: A).Nodup) : Covers [[pattern], A] ([axis "pattern_run" 1, pattern] ++ A) :=
    ⟨by simpa using n, by intro; simp; tauto, by simp +contextual [axis]⟩
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
  apply Proves.mono
  · refine .weight G.words fun w _ _ => .bind (.words (E := E)) (fun _ => And.right) fun words _ =>
      .bind (.marks (E := E) "safeguard/marks" (D := [(E.step, _)]) (Dict.valid _) (.one (.head _) .nil) (.all (gs := [[_]]) (by
        simp)) Names.bare) (fun _ _ => trivial) fun steps _ =>
      .made (makes_marks Names.bare) fun _ s1 => .made (makes_marks Names.bare) fun _ s2 => .made (S.back _ _) fun _ b1 =>
      .made (makes_marking bp) fun _ s3 => .made (makes_marks Names.bare) fun _ s4 =>
      .rule c2.1 (E.byRule (fun k => E.mark (k + 1)) + Ends.Model.is E.stepRule 0 * E.mark 0 -
        E.back 1 (fun p => E.byRule (E.mark · p)) - E.byPosition 40 (fun l =>
          .tie (radix l) (num 0)) * Ends.Model.is E.stepRule 0) ?r1 <|
      .made (makes_marks Names.bare) fun _ s5 => .bind (.committedNumbers (E := E) E.step (Dict.valid _)) (fun _ _ =>
        trivial) fun _ _ =>
      .bind (.oneHot "token0" "token1" "token2" "token3" .embedding) (fun _ h => h.1.1.1.1.1.data) fun ⟨token, hot⟩ _ =>
        .hashLast <|
      .bind (.marks (E := E) "safeguard/states" (D := [(E.pattern, [pattern]), (Ends.Model.state,
        [state])]) (Dict.valid _) (.one (.head _) (.one (.tail _ (.head _)) .nil))
        (cover (Names.nodup _)) Names.bare) (fun _ _ => trivial) fun states _ =>
      .bind (.marks (E := E) "safeguard/judged" (D := [(Ends.Model.two, _)]) (Dict.valid _) (.one (.head _) .nil) (.all (gs :=
        [[_]]) (by simp)) Names.bare)
        (fun _ _ => trivial) fun flags _ =>
      .know (fun x => Rowed E L x.W ∧ (∀ k ≤ E.question + 1, Is x (rowDict E) _ ((E.mark k).val x.W)) ∧
        ∀ k ≤ 1, Is x (rowDict E) _ (((E.rowCell "safeguard/judged" 40 [.num k]).plane 0).val x.W))
        (fun x h => ⟨h.1.1.1.1.1.1.1.1, fun k => Is.mark h.1.1.1.1.2, fun k le => (h.2.fix (D :=
          rowDict E) _ (Dict.valid _) le).congr fun _ _ _ => by simp⟩) <|
      .when (makes_marking bp) c0.1 (E.byPosition 40 (fun l => .tie (radix l) (num E.shut)) * (E.closing + E.judged)) ?r2 <|
      .behind S p (fun x h => ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.2.1, (h.2.2.1 _ (q ▸ Nat.le_succ _)).congr fun _ _ _ => by
        rw [Ends.Model.closing, if_neg q0, q]⟩) fun _ later =>
      .made (S.back _ _) fun reply b2 => .made (S.back _ _) fun _ b3 =>
      .know (fun x => Is x (rowDict E) reply ((E.back 1 (E.judged ·)).val x.W)) (fun x h =>
        .behind h.2.1 (.inl rfl) (b2 x [] _ c0 (h.2.2.2 1 le_rfl))) <|
      .layNumber "safeguard/anew" c0.1 .nil (.all (gs := []) .nil) nofun (E.back 1 (E.judged ·) - E.back 2
        (E.judged ·) + E.mark 1)
        (fun x h => ((h.2.sub (.behind (f := (E.judged ·)) h.1.2.1 (.inr rfl) (b3 x [] _ c0 (h.1.2.2.2 1 le_rfl)))).add
          (h.1.2.2.1 1 (by omega))).congr
          fun _ _ _ => by simp only [Ex.val_add, Ex.val_sub]) fun begins wb =>
      .weight G.steps fun w' g' a' => .bind (Does.lines "token0" "token1" "token2" "token3" (D :=
        [(E.pattern, [pattern]), (Ends.Model.state, [state])]) .embedding
        (cell "safeguard/steps") _ g' a' (Dict.valid _) (.one (.head _) (.one (.tail _ (.head _)) .nil))) (fun _ h =>
          ⟨h.1.1.1.1.1.1.2.2, h.2⟩) fun automata _ =>
      .layNumber "safeguard/after" c1.1 (.one (.head _) .nil) (by simpa [Covers] using cover (A := []) (by simp)) Names.bare
        (.sum Ends.Model.state (E.states.plane 0 * E.steps) + .num E.sunk) ?r3 fun after wa =>
      .rule c1.1 (.sum Ends.Model.state (E.states.plane 0) - 1) ?r4 <|
      .made (makes_counting Names.bare) fun _ s6 => .made (makes_numbers Names.bare fun _ => rfl) fun _ s7 =>
        .made (S.back _ _) fun _ b4 =>
      .rule c1.1 (Ends.Model.counting Ends.Model.state (E.states.plane 0) - (1 -
        (E.rowCell "safeguard/anew" 40).plane 0) * E.back 1 fun p => (E.after p).number 0 6) ?r5 <|
      .made (S.back _ _) fun _ b5 => .made (S.total _) fun _ t1 => .made (S.total _) fun _ t2 =>
      .made (S.back _ _) fun _ b6 => .made (S.total _) fun _ t3 => .made (S.total _) fun _ t4 =>
      .made (makes_marks Names.bare) fun _ s8 => .pure ⟨Y, some.1, rfl, later⟩ ?r6
    case r1 =>
      rintro x ⟨⟨⟨⟨P, -⟩, -⟩, -⟩, lit⟩
      refine (((Is.steps lit s1).sub (b1 x _ _ c2 (Is.steps lit s2))).sub (((S.mark (.inl rfl) (by simpa using s3)).mono sub).mul
        (.marked s4 (.head _)))).congr fun _ e m => ?_
      have lt := m.ok E.stepRule
      have k (n f : ℕ) (g : ℕ → ℤ) (a : n + f < E.question + 2) :
        (∑ i ∈ range (E.question + 2), if ((E.question + 2) * n + i) % (E.question + 2) =
          ((E.question + 2) * n + i) / (E.question + 2) + f then g i else 0) = g (n + f) := by
        rw [sum_congr rfl fun i hi => by rw [Nat.mul_add_mod, Nat.mul_add_div (by
          omega), Nat.mod_eq_of_lt (mem_range.1 hi), Nat.div_eq_of_lt (mem_range.1 hi)]]
        simp [a]
      have k0 := fun g => k (e E.stepRule) 0 g (by simp at lt; omega)
      have k1 (g : ℕ → ℤ) : (∑ i ∈ range (E.question + 2), if (E.question + 2) * e E.stepRule + i = 0 ∨
        ((E.question + 2) * e E.stepRule + i) % (E.question + 2) =
          ((E.question + 2) * e E.stepRule + i) / (E.question + 2) + 1 then g i else 0) = g
            (e E.stepRule + 1) + if e E.stepRule = 0 then g 0 else 0 := by
        rw [← k _ 1 g (by simp at lt; omega), sum_range_succ', sum_range_succ' _ (E.question + 1), add_assoc]; simp
      have o : Ok (update e (E.row 41) (e E.row - 1)) := m.ok.update ((Nat.sub_le ..).trans (m.ok E.row))
      simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, P.back m.ok (.inl rfl) (.inl rfl), byRule_val m.ok, byRule_val o,
        decide_eq_true_eq,
        P.byPosition (f := fun i => if i = 0 then 1 else 0) m.ok (p := 40) (by omega) (a := fun l => .tie (radix l) (num 0)) (by
          simp)]
      simp only [show Outline.terms.question = E.question from q.symm, ← q, k1, add_zero, Nemotron.update_other (u :=
        E.stepRule) (v := E.row) (by simp)] at k0 ⊢
      simp only [k0]; simp
    case r2 =>
      rintro y s x ⟨-, P, mark, flag⟩
      refine ((S.mark (.inr rfl) (by simpa [shut] using s)).mul ((mark _ (q ▸ Nat.le_succ _)).add (flag 1 le_rfl))).congr
        fun _ e m => ?_
      rw [Ex.val_mul, P.byPosition (f := fun i => if i = E.shut then 1 else 0) m.ok (by omega) (by
        simp), Ends.Model.closing, if_neg q0, q]; rfl
    case r3 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨-, states⟩, -⟩, -⟩, -⟩, -⟩, -⟩, steps⟩
      exact ((((states.mul (steps.is (spells_row (.one (.head _) (.one (.tail _ (.head _)) .nil))))).mono (by
        intro; simp; tauto)).sum
        Ends.Model.state c3).add .ofNat).congr fun _ _ _ => by simp [Ends.Model.sunk, anchored]
    case r4 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, states⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
      exact (((states.mono (by intro; simp; tauto)).sum Ends.Model.state c3).sub .ofNat).congr fun _ _ _ => by simp
    case r5 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨-, states⟩, -⟩, P, -⟩, -⟩, anew⟩, -⟩, -⟩, after⟩
      have low : Is x _ (Tensor.slice.V _ 0 6) _ := slice_run (first := 0) (n := 8) (low := 0) (high :=
        6) wa.ge ▸ Is.run after (first := 0 + 0) (k := min 6 8 - 0) (by omega)
      refine ((Is.counted (.head _) P.data c3 s6 (states.mono (by intro; simp; tauto))).sub ((Is.ofNat.sub (((Is.plane anew (by
        omega)).mono sub).mul
        (.shows s7 (g := fun _ => 1) fun η _ m => ?_))).mul (.behind (f := fun p => (E.after p).number 0 6) P (.inl rfl)
          (b4 x _ _ c1 low)))).congr fun _ _ _ => by simp only [Ex.val_sub, Ex.val_mul]; simp
      simp [show η (axis "pattern_run" 1) = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)]
    case r6 =>
      rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, lit⟩, g, number, figure⟩, token, hot⟩, -⟩, -⟩, P, mark, flag⟩, reply⟩, anew⟩, -⟩, -⟩, after⟩
      have six := run (Is.planeOf after (n := 8) (k := 6) (by omega))
      have seven : Is x _ _ ((1 - (E.after 40).plane 7).val x.W) := ((Is.ofNat (k := 1)).sub (Is.planeOf after (n := 8) (k :=
        7) (by omega))).congr fun _ _ _ => by simp
      refine ⟨(mark _ (q ▸ Nat.le_succ _)).congr fun _ _ _ => by rw [Ends.Model.closing, if_neg q0, q],
        (((Is.marked s8 (.head _)).mul lit).sum E.step c4).congr fun _ e _ => ?_, flag 1 le_rfl, flag 0 (by omega),
        ((((Is.marked s5 (.head _)).mul (number.mono (by simp))).mul lit).sum E.step c4).congr fun _ e m =>
          ?_, token, hot, fun i lt => ?_⟩
      · rw [sum_range_succ, liveEx, heeded_eq, Ex.val_total, List.map_map, sum_map_range,
          show Outline.terms.question = E.question from q.symm]
        simp; exact sum_congr rfl fun i hi => if_pos (Nat.le_of_lt_succ (mem_range.1 hi))
      · rw [sum_range_succ, sum_range_succ', Ends.Model.asked, Ex.val_total, List.map_map, sum_map_range,
          show Outline.terms.question = E.question from q.symm]
        simp; refine sum_congr rfl fun i hi => ?_
        have := (X.guarded q0).2.2; have := mem_range.1 hi
        rw [if_pos this, figure _ (m.ok.update (by simp; omega)) (by
          simp; omega), number_eq]; simp [Ends.Model.figureEx, Function.comp_def, ← add_assoc, add_comm i]
      · have fin {a b a' b' c d e'} {u v : ℕ → Spec.Ex} (ha : Is x (rowDict E) a ((u 40).val x.W)) (hb :
          Is x (rowDict E) b ((v 40).val x.W))
            (t : ∀ g, Is x _ (a * a') g → Is x ([(E.pattern, [pattern])] ++ rowDict E) c fun e =>
              ∑ j ∈ range E.rows, if Fellow E L e j then g (update e E.row j) else 0)
            (t' : ∀ g, Is x _ (b * Tensor.fix.V b' _ 0) g → Is x _ d fun e =>
              ∑ j ∈ range E.rows, if Fellow E L e j then g (update e E.row j) else 0)
            (six : Is x ([(E.pattern, [pattern])] ++ rowDict E) a' e') (back : Is x _ b' ((E.back 1 fun p =>
              1 - (E.after p).plane 7).val x.W)) :=
          (t _ ((ha.mono sub).mul six)).add (t' _ ((hb.mono sub).mul (run back)))
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · refine (fin (u := fun p => E.mark 0 p - E.back 1 (E.judged ·) p) (v := fun p => (E.rowCell "safeguard/anew" p).plane 0)
            (((mark 0 (by omega)).sub reply).congr fun _ _ _ => (Ex.val_sub ..).symm) (.plane anew (by
              omega)) (t1 x _ · c1) (t2 x _ · c1) six
            (.behind P (.inl rfl) (b5 x _ _ c1 seven))).congr fun _ e m => ?_
          rw [foundEx, P.overRows m.ok, ← sum_add_distrib]; refine sum_congr rfl fun j u => ?_
          rw [Ex.val_sub, back_moved P m.ok (mem_range.1 u), back_moved P m.ok (mem_range.1 u)]; simp [Ends.Model.ended, anchored,
            ite_add_ite]
        · refine (fin (u := fun p => E.back 1 (E.judged ·) p) (v := (E.mark 1 ·)) reply (mark 1 (by
            omega)) (t3 x _ · c1) (t4 x _ · c1) six
            (.behind P (.inl rfl) (b6 x _ _ c1 seven))).congr fun _ e m => ?_
          rw [foundEx, P.overRows m.ok, ← sum_add_distrib]; refine sum_congr rfl fun j u => ?_
          rw [back_moved P m.ok (mem_range.1 u), back_moved P m.ok (mem_range.1 u)]; simp [Ends.Model.ended, anchored,
            ite_add_ite]
  · exact .rfl
  · intro x _
    have shutting : (∀ z ∈ E.shutting, x.Zero z) ↔ (Outline.terms.shut ≠ 0 → x.Zero (E.byPosition 40 (fun l =>
      .tie (radix l) (num E.shut)) * (E.closing + E.judged))) := by
      rw [show Outline.terms.shut = E.shut from shut.symm, Ends.Model.shutting]; by_cases z : E.shut = 0 <;> simp [z]
    simp only [Ends.Model.markRules, Ends.Model.patternRules, if_neg some.1.ne', hold_all, List.forall_mem_cons, anchored,
      ← shutting,
      x.hold_iff (Rules.mk _ _ []), List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Bool.toNat_true]
    tauto
omit Y in
theorem Does.markRows (S : Seated E Q L) (p : M.terms.prompted = none) : Proves (fun x => Rowed E L x.W) (markRows.V Q)
    (fun Y => Mannered ∧ 0 < E.patterns ∧ Y.found.length = 2 ∧ Y.fromLater = none) (markKeys.map (cell ·))
    (fun x => E.markRules.Hold x.W ∧ E.patternRules.Hold x.W ∧
      (E.hotRules E.byCard "token0" "token1" "token2" "token3").Hold x.W) (·.Is E) :=
  have n : E.prompted = none := (congrArg (·.prompted) X.terms).trans p
  Does.mono (markRows' S (by simp [Classed, p])) fun _ _ ⟨⟨a, b, c, d, _⟩, e, f⟩ => ⟨⟨a, b, c, by simpa [p] using d⟩, e,
    f.mono (by simp [Prompted, n]) .rfl (by simp [TextsCopied, n]) fun _ => id⟩
end Readable.Direct
