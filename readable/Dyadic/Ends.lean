-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguards and the head on exact sums are those of KL.Bf16.Whole. -/
import Dyadic.Norm
import Dyadic.HeadOutputs
import Dyadic.SharingTold
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Bfloat Bfloat Function Readable.Model Model
open Finset hiding card
export KL.Ends.Model (cell)
open Ends.Model (power)
open Bf16 (Whole)
open Nemotron (each)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.sized.V Tensor.V.val Grid.V.run
variable [Setting] [Booked] [M : Bfloat] [S : Slotted] [Mannered] {Q : Seating.V} {L : Starts} {Y : Marked.V} {n : Normed.V} {x : Both}
  {a : Tensor.V} {t : Grid.V} {w : Bf16.Words} {i j : ℕ}
class Ended : Prop where
  lines : Booked.float "head/lines" ⟨.long, 0, "head/lines"⟩ [embeddingLines, channels]
  unused : Booked.float "head/unused" ⟨.long, 0, "head/unused"⟩ [embeddingLines]
/-- Words for each row. -/
def RowWords (w : Bf16.Words) (t : Grid.V) : Prop := ∃ A, Worded (rowDict ends) (rowGroups ends ++ []) A w t
abbrev Both.RowWords (x : Both) (w : Bf16.Words) (t : Grid.V) : Prop := x.Words (rowGroups ends ++ []) w t
/-- The marks, and what the probe of layer i reads. -/
structure Probes (L : Starts) (Y : Marked.V) (n : Normed.V) (i : ℕ) (x : Both) : Prop where
  (long : Based whole.late.longData x.W) (rowed : Rowed ends L x.W) (marked : Y.Is ends x)
  normed : Equals x streamDict (Normed.tensor.V n) ((whole.probedEx i).val x.W)
/-- The level so far. -/
def Summing (i : ℕ) (before : Option Grid.V) : Prop := (before = none ↔ i = 0) ∧ ∀ t ∈ before, RowWords (whole.sums (i - 1)) t
abbrev unusedAt : Spec.Dy := Bf16.weights 0 "head/unused" (each [ends.word])
def Lacks (W : Spec.World) : Prop := ∀ e, Ok e → Bf16.Grid 0 (unusedAt.val W e)
abbrev lacking : Spec.Dy := Whole.unused (.on [ends.word]) - unusedAt
abbrev lineDict : Dict := (M.frame.d, channels) :: rowDict ends

theorem Probes.atRow (h : Probes L Y n i x) : Equals x lineDict (Normed.tensor.V n) ((whole.atRow i).val x.W) := by
  have at' {η e} (m : Match lineDict η e) := m.seat (.tail _ (.tail _ (.tail _ (.head _))))
  have lt {η e} (m : Match lineDict η e) : η span ≤ batch.span.top ∧ η Model.pos ≤ 31 :=
    ⟨Nat.le_sub_one_of_lt (m.range span S.spans), Nat.le_of_lt_succ (m.range Model.pos (by decide))⟩
  refine (h.normed.pull (fun e => update (update e batch.span (e ends.row / 32)) Spec.pos (e ends.row % 32)) fun η e m => ?_).congr fun η e m => ?_
  · rw [(at' m).1, (at' m).2]
    refine ⟨m.range, (m.ok.update (lt m).1).update (lt m).2, fun q k => ⟨?_, (Dict.valid streamDict).size q k⟩⟩
    have a := m.get (.head _); have b := (m.one _ _ (.tail _ (.head _))).symm
    have c := (m.one _ card (.tail _ (.tail _ (.head _)))).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl | rfl | rfl <;> simp [Batch.span, Batch.slot, Batch.card, Bf16.Frame.d, Spec.pos] <;> assumption
  · have := lt m; rw [← (at' m).1, ← (at' m).2] at this
    simp only [Whole.atRow, Dy.sums_cons, Dy.sums_nil, Dy.val_sum, Dy.val_mul, Dy.val_whole, Ex.val_tie]
    have tie (a b) : (var whole.ends.row).val (update (update e whole.B.span a) Spec.pos b) = (radix [whole.B.span, Spec.pos]).val
        (update (update e whole.B.span a) Spec.pos b) ↔ e ends.row = 32 * a + b := by simp [Batch.span, Spec.pos]; rfl
    simp only [tie]
    refine ((sum_eq_single_of_mem _ (mem_range.2 (Nat.lt_succ_of_le this.1)) fun a _ ne => sum_eq_zero fun b k => ?_).trans
      ((sum_eq_single_of_mem _ (mem_range.2 (Nat.lt_succ_of_le this.2)) fun b k ne => ?_).trans (by simp [Nat.div_add_mod]; rfl))).symm
    all_goals have : b < 32 := mem_range.1 k; rw [if_neg (by omega)]; simp
theorem Probes.line (h : Probes L Y n j x) (le : i ≤ layers) : let line := guardLines[1]!
    Is x [(M.frame.d, channels)] (Tensor.fix.V (Tensor.fix.V Y.words [card] (i / line.size)) [line] (i % line.size))
      ((Cell.number ⟨cell "safeguard/words", [.num i, .on [M.frame.d]]⟩ 0 16 - 32896).val x.W) := by
  intro line
  have e : guardLines.tail = [line] := rfl
  have v := volume_guardLines (E := ends) (a := card) rfl
  have c : card.size = 8 := S.cards
  have big : layers + 1 ≤ ends.line.top := by show _ ≤ (layers + 1 + 0 + 8) / 8 * 8 - 1; omega
  rw [e, volume_cons, volume_cons, volume_nil, c] at v
  have : Stands ⟨7, 300⟩ [card] 300 := ⟨rfl, (mul_one _).trans c⟩
  have : Stands ⟨line.size - 1, 301⟩ [line] 301 := ⟨rfl, by simp; omega⟩
  have : Name line "guard_line" := ⟨rfl, rfl, rfl⟩
  have V := Dict.valid [(⟨7, 300⟩, [card]), (⟨line.size - 1, 301⟩, [line]), (M.frame.d, channels)]
  refine ((Is.fix _ (f := fun e => spell (Ends.Model.planes x.W (cell "safeguard/words") [line.size * e ⟨7, 300⟩ + e ⟨line.size - 1, 301⟩, e M.frame.d]) 0 16 - 32896)
    ⟨h.marked.words.1, fun η u m => ?_⟩ V (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by show _ < _ * 8; omega)))).fix _ V.tail
    (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega)))).congr fun _ _ _ => by simp [Nat.div_add_mod, Bf16.Frame.d, Cell.bits]
  obtain ⟨u', k⟩ := (Dict.valid (wordsDict ends)).env m.range
  rw [h.marked.words.2 η u' k]; dsimp only; rw [m.get (.head _), m.get (.tail _ (.head _)), m.get (.tail _ (.tail _ (.head _)))]
  simp [Cell.bits, Ix.val_on, k.get (.head _), k.get (.tail _ (.tail _ (.head _))), which_zero (E := ends) k.ok, e, index]
theorem Proves.done {H} : Proves H (Pure.pure ()) (fun _ => True) [] (fun _ => True) fun _ _ => True := .pure trivial fun _ _ => trivial
theorem Yields.passed {α β H C names R post y} {k : α → XV β} (h : Yields H (k y) C names R post) :
    Yields H (Pure.pure y >>= k) C names R post := h
theorem words_iff (h : w.fields = []) : w.rules.Hold x.W ↔ x.Bits (w.cell, 1) := by
  rw [x.exact_iff rfl]; simp [x.hold_iff, Bf16.Words.rules, h]
theorem Yields.rowWords (key) {name k more} (c : more = [] ∨ more = [probe]) (e : k + 1 = roundUp (k + 1) 4 := by rfl) :
    let w : Bf16.Words := ⟨i, key, whole.here, k + 1, []⟩
    Yields (fun _ => True) (wordTable.V name (k + 1) more tokens.tail) (RowWords w) [cell key i] (fun x => w.rules.Hold x.W)
      fun t x => x.RowWords w t := by
  intro w
  have : Names more ["probe"] := by rcases c with rfl | rfl; exacts [.wider, inferInstance]
  refine Declares.mono ((Yields.wordTable w e (D := rowDict ends) (Dict.valid _) (.row (E := ends) (fun _ => id) .nil) (covers_row (E := ends) (gs := [])
    (Names.nodup (tokens ++ more)) .rfl ⟨.nil, nofun, ?_⟩) Names.bare).mono .rfl fun _ _ => (words_iff rfl).symm) fun _ _ => .imp_left fun h => ⟨_, h⟩
  rcases c with rfl | rfl <;> simp [probe, axis]
theorem Probes.words (h : Probes L Y n i x) {k f} (m : (k, f) ∈ [(20, 0), (28, 0), (28, 17), (12, 0)] := by simp [Whole.sums, Whole.logitWords, Whole.ceiling]) :
    Based [Bf16.wordData k f (k - f), Bf16.powers 31] x.W := h.long.mono (by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Whole.late, Whole.bodyLong, Bf16.longData])
theorem Yields.probed (le : i ≤ layers) {before wait} (b : Summing i before) :
    Yields (fun x => Probes L Y n i x ∧ ∀ t ∈ before, x.RowWords (whole.sums (i - 1)) t) (Bfloat.probed.V Y n i before wait)
      (RowWords (whole.sums i)) [cell "safeguard/sums" i] (fun x => (whole.probeExact i).Hold x.W) fun t x => x.RowWords (whole.sums i) t := by
  have old : Declares (before.elim (Pure.pure 0) (signedIn.V · (-416) 0)) fun a l => l = [] ∧ ∀ x, Probes L Y n i x →
      (∀ t ∈ before, x.RowWords (whole.sums (i - 1)) t) → Equals x (rowDict ends) a ((whole.levels i).val x.W) := by
    obtain _ | u := before
    · exact .pure ⟨rfl, fun x _ _ => b.1.1 rfl ▸ Equals.ofNat.congr fun _ _ _ => Dy.val_zero.symm⟩
    obtain _ | i := i; · cases b.1.2 rfl
    obtain ⟨_, k⟩ := b.2 u rfl
    exact (Declares.signedIn k).mono fun _ _ => .imp_right fun q x p w => q x p.words (w u rfl)
  refine .mono (.bind (.rowWords _ (.inr rfl)) (fun _ _ => trivial) fun t ⟨_, k⟩ => .quiet (.signedIn k) fun a ha => .quiet old fun c hc =>
    .exact (Dict.valid (rowDict ends)) _ (fun x h => (((ha x h.1.1.words h.2).sub (hc x h.1.1 h.1.2)).sub ((h.1.1.atRow.mul
      ((h.1.1.line le).equals.mono (by simp))).sum _ (Dict.valid _))).congr fun _ _ _ => ?_) <|
    .closeAfter <| .pure ⟨_, k⟩ fun _ => And.right) .rfl fun x _ => by
      simp only [Whole.probeExact, both_all, exactly_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl
  simp only [Dy.val_sub, Dy.val_sum, Dy.val_mul, Dy.val_whole]; rfl
abbrev wordDict (k : ℕ) : Dict := [(Bf16.word k, [wordAxis k])] ++ rowDict ends
/-- Ones from the word first on. -/
theorem Declares.ones {k first count} : Declares (placed.V [wordAxis k] first (.replicate count 1)) fun a l => l = [] ∧
    ∀ x, Is x (wordDict k) a ((Spec.Ex.upTo count (Ends.Model.is (Bf16.word k) <| first + ·)).val x.W) :=
  (Declares.placed Names.bare (by simp +contextual)).mono fun _ _ => .imp_right fun h x => .of (h.2 _) fun η e m => by
    rw [← m.get (.head _)]; generalize q : e (Bf16.word k) = z
    have : ∑ i ∈ range count, (if z = first + i then (1 : F) else 0) = if first ≤ z ∧ z - first < count then 1 else 0 := by
      split
      · rw [sum_eq_single_of_mem (z - first) (mem_range.2 (by omega)) fun _ _ _ => if_neg (by omega), if_pos (by omega)]
      · exact sum_eq_zero fun i u => if_neg (by have := mem_range.1 u; omega)
    simp [-sum_boole, q, this, List.getElem?_replicate]; split_ifs <;> simp_all
theorem Declares.limbs (h : RowWords w t) (ix : w.ixs = whole.here := by rfl) : Declares (limbs.V t) fun a l => l = [] ∧
    ∀ x : Both, x.RowWords w t → Is x (wordDict w.n) a (w.limbs.val x.W) := by
  obtain ⟨_, h⟩ := h; unfold limbs.V; rw [h.slots, h.lanes]
  refine .bind (.lift ((Does.lift (makes_numbers Names.bare (by simp) (by decide +kernel))).mono fun _ _ q => ⟨q, by simp [q.1]⟩)) ?_
  rintro y _ ⟨rfl, s⟩; refine .bind (.ones (count := 1)) ?_
  rintro u _ ⟨rfl, o⟩; refine .pure ⟨rfl, fun x k => ((((Is.shows s (g := fun e => 2 ^ e Bf16.lane) fun η e m => ?_).mul ((h.on k).mono (by amid))).sum Bf16.lane
    (h.valid.reorder (.swap ..))).sub (Is.ofNat.pow.mul (o x))).congr fun η e m => ?_⟩
  · have : e Bf16.lane < 32 := Nat.lt_succ_of_le (m.ok _)
    rw [← m.get (.head _)]; simp [this]
  · simp [Bf16.Words.limbs, Bf16.Words.cell, Cell.bits, wordAxis, axis, ix, -sum_boole]
variable [Guarded]
theorem Yields.carried (key) {name k more} (c : more = [] ∨ more = [probe]) (z : Spec.Ex) :
    Yields (fun x => Is x (wordDict (k + 1)) a (z.val x.W)) (carried.V name a [wordAxis (k + 1)] more) (fun _ => True) [cell key]
      (fun x => (whole.carries key (k + 1) z).Hold x.W)
      fun y x => Is x ([] ++ rowDict ends) y (((ends.rowCell key 40 [.num k]).number 0 100 - power 99).val x.W) := by
  have : Names more ["probe"] := by rcases c with rfl | rfl; exacts [.wider, inferInstance]
  have V := Dict.valid (wordDict (k + 1))
  have v : Readable.volume [wordAxis (k + 1)] = k + 1 := mul_one _
  have : Stands ⟨k, 302⟩ [axis "lower" (k + 1)] 302 := ⟨rfl, mul_one _⟩
  unfold carried.V; simp only [v, bind_assoc, pure_bind]
  refine Declares.bind (.lift ((Does.table (cell key) (rowGroups ends ++ [[wordAxis (k + 1)]]) Names.bare).mono fun _ _ q => ⟨q, by simp [q.1, Event.Alters]⟩)) ?_
  rintro t _ ⟨rfl, T, ta⟩; have w : t.table.width = 100 := T.width
  simp only [T.field, offset, if_true, from_run (t := t) (first := 0) (k := 100) w.ge]
  refine Declares.mono (Yields.made (names := [] ++ []) (R := fun x => (x.Zero _ ∧ True) ∧ True) (makes_marks Names.bare) fun y s => .bind (.lift (Proves.rule (k := Pure.pure) V _ (fun x h => ?_)
    .done)) (fun _ => id) fun _ _ => .pure trivial fun x h => ?_) fun _ _ q =>
    ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩, (q.2.2.table V (spells_row (.one (.head _) .nil)) T.good (covers_row (more := more ++ [wordAxis (k + 1)])
      T.good.axes.1 ?_ ?_) w fun _ => trivial).mono (fun _ => id) .rfl (fun x _ => by simp only [and_true]; exact x.lay_iff.symm) fun _ => id⟩
  · have high := ((Is.run h.2.2 (first := 0 + 32) (k := 100 - 32) (by omega)).sub (Is.ofNat (k := 2)).pow (g := fun _ => _ ^ 67)).pull
      (E := (⟨k, 302⟩, [wordAxis (k + 1)]) :: rowDict ends) (fun e => update e (Bf16.word (k + 1)) (e ⟨k, 302⟩)) fun η e m =>
        m.get (.head _) ▸ (m.mono (List.subset_cons_self ..)).cons V m.range fun _ _ => rfl
    have low := high.rename (E := (⟨k, 302⟩, [axis "lower" (k + 1)]) :: wordDict (k + 1)) (A := [wordAxis (k + 1)]) (B := [axis "lower" (k + 1)])
      Names.bare Names.bare (by simp [wordAxis, axis]) (List.forall_mem_cons.2 ⟨by simp [newName], fun q u => by
        rw [map_newName fun c => (List.nodup_cons.1 V.nodup).1 (List.mem_flatMap.2 ⟨q, u, c⟩)]; exact .tail _ (.tail _ u)⟩)
    refine ((((Is.run h.2.2 w.ge).sub Is.ofNat.pow).sub h.1).sub (((Is.marked₂ s (.tail _ (.head _)) (.head _)).mul low).sum _ (Dict.valid (_ :: wordDict (k + 1))))).congr
      fun _ e m => ?_
    have : e (Bf16.word (k + 1)) ≤ k := m.ok _
    rw [sum_congr rfl (g := fun i => (if e (Bf16.word (k + 1)) = i + 1 then 1 else 0) * (((ends.rowCell key 40 [.num i]).number 32 68).val x.W e - 2 ^ 67))
      fun i u => ?_, sum_range_succ, if_neg (Nat.lt_succ_of_le this).ne]
    · simp; ring_nf; rfl
    · have := mem_range.1 u; simp [axis, Nat.mul_add_div, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Bf16.word]
  · exact (((Is.run h.1.2.2 w.ge).sub Is.ofNat.pow).fix _ V le_rfl).congr fun _ _ _ => by simp [Bf16.word]
  · simp [Grid.axes.V, Grid.place.V, ta, tokens, position_eq]; grind
  · rcases c with rfl | rfl <;> simp [Covers, probe, axis]
theorem Yields.logit (key) {name line lost} (u v : Spec.Ex) : let w := whole.logitWords ("ends/" ++ key)
    Yields (fun x => Probes L Y n layers x ∧ Equals x lineDict line (Spec.Dy.val x.W · ⟨u, 133⟩) ∧ Equals x (rowDict ends) lost (v.val x.W ·))
      (logit.V n name line lost) (RowWords w) [cell ("ends/" ++ key)] (fun x => (whole.logitRule key u v).Hold x.W) fun t x => x.RowWords w t := by
  refine .mono (.bind (.rowWords _ (.inl rfl)) (fun _ _ => trivial) fun t ⟨_, k⟩ => .quiet (.signedIn k) fun a ha =>
    .exact (Dict.valid (rowDict ends)) _ (fun x h => (((((h.1.1.atRow.mul h.1.2.1).sum _ (Dict.valid _)).sub (Equals.two.mul h.1.2.2)).add .two).sub .two).sub
      (ha x h.1.1.words h.2) |>.congr fun _ _ _ => ?_) <| .pure ⟨_, k⟩ fun _ => And.right) .rfl fun x _ => by
      simp only [Whole.logitRule, both_all, exactly_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl
  simp only [Whole.headSum, Dy.val_sub, Dy.val_add, Dy.val_sum, Dy.val_mul, Dy.val_whole, Dy.val_two]; rfl
variable [Ended]
variable (Q L Y) in
/-- What depends on the seating: given K, the findings are z, the verdict's table has the rule R, and the bits have T. -/
structure Finding (K : Known) (z : Spec.Ex) (R : Known) (T : Tensor.V → Known) : Prop where
  back : ∀ a, Makes (Q.back a 0) fun b => ∀ x D g, Dict.Clear (D ++ rowDict ends) → Is x (D ++ rowDict ends) a g → Is x (D ++ rowDict ends) b g
  finds : ∀ next hit beaten, let E := ends; let clear := E.closing * (1 - E.beaten 40 100)
    Proves (fun x => ((Rowed E L x.W ∧ Y.Is E x) ∧ K x) ∧ Is x (rowDict E) next (E.next.val x.W) ∧
        Is x (rowDict E) hit (((E.rowCell "safeguard/hits" 40).plane 100).val x.W) ∧ Is x (rowDict E) beaten ((E.beaten 40 100).val x.W))
      (findings.V Q Y next hit beaten 0) (fun _ => True) [cell "safeguard/named"] (fun x => x.Zero (clear * (E.next - .num E.clear)) ∧
        (Ends.Model.lay (E.rowCell "safeguard/named" 40) (Nat.clog 2 E.vocabulary) (.num (E.vocabulary - 1) - E.next)).Hold x.W)
      fun y x => Is x (rowDict E) y.1 (clear.val x.W) ∧ Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) y.2 (z.val x.W)
  spells : Model.bit.size ≤ 126 → ∀ a, Proves (fun x => Is x ((Says.flagOf ends, [Model.bit]) :: rowDict ends) a (z.val x.W))
    (spellBits.V Q a 100) (fun _ => True) [cell "safeguard/verdict"] R T
variable {K R : Known} {z : Spec.Ex} {T : Tensor.V → Known}
theorem Yields.report (P : Finding Q L Y K z R T)
    {sums chosen clear next} (a : RowWords (whole.sums layers) sums) (b : RowWords (whole.logitWords "ends/chosen") chosen)
    (d : RowWords (whole.logitWords "ends/clear") clear) :
    Yields (fun x => ((Rowed ends L x.W ∧ Y.Is ends x) ∧ K x) ∧ Is x (rowDict ends) next (ends.next.val x.W) ∧ x.RowWords (whole.sums layers) sums ∧
        x.RowWords (whole.logitWords "ends/chosen") chosen ∧ x.RowWords (whole.logitWords "ends/clear") clear)
      (Bfloat.report.V Q Y sums chosen clear next) (fun _ => True) (["safeguard/windows", "safeguard/hits", "safeguard/earlier",
        "safeguard/lead", "safeguard/answer", "safeguard/named", "safeguard/verdict"].map (cell ·))
      (fun x => (reportRules whole).Hold x.W ∧ R x) fun y x =>
      Is x (rowDict ends) y.1 ((ends.closing * (1 - ends.beaten 40 100)).val x.W) ∧ T y.2 x := by
  obtain ⟨q, ⟨-, -, pool, -⟩, many, ranked, flags⟩ := Fit.facts (E := ends); have V : Dict.Valid ([] ++ rowDict ends) := Dict.valid _
  have few : Model.bit.size ≤ 126 := by
    have : ends.patterns ≤ 16 := (S.sizes.2.2.2.2.2.2 q.2).2.2.1
    rw [bit_top (E := ends), Says.flagOf]; split <;> simp <;> omega
  unfold Bfloat.report.V; rw [a.choose_spec.slots, d.choose_spec.slots]
  refine .mono (.quiet (.limbs a) fun _ l0 => .made (P.back _) fun _ back =>
    .bind (.lift (Proves.committedNumbers (E := ends) ends.which (Dict.valid _))) (fun _ _ => trivial) fun _ _ =>
    .quiet (.ones (count := 1)) fun _ o0 => .bind (.carried "safeguard/windows" (.inr rfl) whole.testing) (fun x h => ?_) fun _ _ =>
    .bind (.lift (Proves.isNotNegative "safeguard/hits" V .nil (by simp [Covers, probe, axis]) Names.bare _)) (fun _ => And.right) fun _ _ =>
    .quiet (.ones (count := 1)) fun _ o1 => .quiet .ones fun _ o2 => .quiet (.limbs b) fun _ l1 => .quiet (.limbs d) fun _ l2 =>
    .bind (.lift (C := fun _ => True) ((Does.earlier (E := ends)).mono fun _ _ => .intro trivial)) (fun _ h => h.1.1.1.2.1) fun _ _ =>
    .bind (.carried "safeguard/lead" (.inl rfl) (leading whole)) (fun x h => ?_) fun _ _ =>
    .bind (.lift (Proves.isNotNegative "safeguard/answer" V .nil (.all (gs := []) .nil) nofun _)) (fun _ => And.right) fun _ _ =>
    .bind (.lift (P.finds _ _ _))
      (fun _ h => ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, h.1.1.1.2, h.2⟩) fun _ _ =>
    .bind (.lift (P.spells few _)) (fun _ h => h.2.2) fun _ _ => .pure trivial fun _ h => ⟨h.1.2.1, h.2⟩) .rfl fun x _ => ?_
  · obtain ⟨⟨⟨⟨R, -⟩, -⟩, -, u, -⟩, g, G, val⟩ := h
    have G := G.pull (E := wordDict 20) id fun η e m => ⟨m.range, m.ok, List.forall_mem_singleton.2
      ⟨by simp [which_zero (E := ends) m.ok, show η probe = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)], Stands.size⟩⟩
    refine ((back x _ _ (Dict.clear (wordDict (19 + 1))) (l0 x u)).sub (G.mul (o0 x))).congr fun η e m => ?_
    have k : ends.probeAt 0 = ⟨0, 1, 0, false⟩ := by rw [Ends.Model.probeAt, Fit.test, pool]; rfl
    have := (Fit.guarded (E := ends) q.2).2.2
    rw [id, val e m.ok (by rw [which_zero (E := ends) m.ok]; omega), which_zero (E := ends) m.ok, Whole.testing, show whole.ends = ends from rfl]
    simp [Ends.Model.hitting, k, Ends.Model.led, Ends.Model.windowed, Ends.Model.biasing, many, number_eq, -sum_boole,
      R.byPosition (a := fun _ => 1) (f := fun _ => 1) (p := 40) m.ok (by simp) fun _ _ => rfl]; rfl
  · obtain ⟨⟨⟨⟨⟨-, -, -, u, v⟩, -⟩, -⟩, -⟩, early⟩ := h
    exact ((((o2 x).mul ((l1 x u).sub (l2 x v))).sub (o1 x)).add ((o1 x).mul (early.mono (List.subset_cons_self ..)))).congr fun _ _ _ => by
      simp [leading, Whole.sooner, show whole.ends = ends from rfl, ranked, -sum_boole]; rfl
  · simp only [reportRules, rules_all, show whole.ends = ends from rfl, Ends.Model.ordering, Ends.Model.forcing, ranked, if_true,
      List.forall_mem_cons, x.hold_iff ⟨[_], [], []⟩, Whole.signed]
    simp; tauto
def answerNames : List Nm := cell "safeguard/sums" layers :: ["next0", "next1", "next2", "next3", "ends/chosen", "ends/clear",
  "safeguard/windows", "safeguard/hits", "safeguard/earlier", "safeguard/lead", "safeguard/answer", "safeguard/named",
  "safeguard/verdict"].map (cell ·) ++ [⟨.long, 0, "head/unused/bit"⟩, ⟨.long, 0, "own_line"⟩]
def AnsweredBy (R : Known) (x : Both) : Prop := ((whole.probeExact layers).Hold x.W ∧ x.Nil lacking ∧
    x.Nil ⟨whole.ownLine - ends.atNext (whole.lineOf "head/lines"), 133⟩ ∧
    (whole.logitRule "chosen" whole.ownLine (ends.atNext Whole.unused)).Hold x.W ∧
    (whole.logitRule "clear" (whole.lineOf "head/lines" (.num ends.clear)) (Whole.unused (.num ends.clear))).Hold x.W) ∧
  (ends.hotRules ends.cut "next0" "next1" "next2" "next3").Hold x.W ∧ (reportRules whole).Hold x.W ∧ R x
abbrev Answered := AnsweredBy fun x => (Behind.verdict ends (Says.flagOf ends) (excessOf ends)).Hold x.W
/-- What the turns of the head read. -/
structure Heads (chosen : Grid.V) (next allClear : Tensor.V) (x : Both) : Prop where
  (next : Is x (rowDict ends) next (ends.next.val x.W)) (chosen : x.RowWords (whole.logitWords "ends/chosen") chosen)
  (clear : Is x (rowDict ends) allClear ((ends.closing * (1 - ends.beaten 40 100)).val x.W)) (lacking : x.Nil lacking)
theorem Yields.answersBy (P : Finding Q L Y K z R T) {before wait} (b : Summing layers before) :
    Yields (fun x => (Probes L Y n layers x ∧ ∀ t ∈ before, x.RowWords (whole.sums (layers - 1)) t) ∧ Lacks x.W ∧ K x) (answers.V Q Y n before wait)
      (fun y => RowWords (whole.logitWords "ends/chosen") y.2.1) answerNames (AnsweredBy R) fun y x => Heads y.2.1 y.1 y.2.2.1 x ∧ T y.2.2.2 x := by
  have up : LinedUp ends ends.cut embeddingLines embeddingLines := .head Headed.toCut
  have cut := up.cut.1; have := cut.listed up.cut.2.2
  have le : M.terms.test.clear ≤ ends.word.top := Nat.le_sub_one_of_lt (Fit.guarded (E := ends) (Fit.facts (E := ends)).1.2).1
  have word {D} : Spells ((ends.word, embeddingLines) :: D) [.on [ends.word]] [embeddingLines] := .one (.head _) .nil
  refine .mono (.bind (.probed le_rfl b) (fun _ => And.left) fun sums hs =>
    .bind (.lift (Proves.oneHot "next0" "next1" "next2" "next3" up)) (fun _ h => h.1.1.1.rowed.data) fun y _ =>
    .weight Ended.lines fun head G ax => .reading Ended.unused fun u p e =>
    .title (n := ⟨.long, 0, "head/unused/bit"⟩) (k := 0) (a := u) (Dict.valid [(ends.word, embeddingLines)]) word (.of_perm p.1 (.of_eq e.symm)) p
      (fun _ => id) unusedAt (fun _ h => h.2.equals word) (fun _ h => h.1.1.1.1.2.1) <|
    .bind (.lines "next0" "next1" "next2" "next3" up ⟨.long, 0, "own_line"⟩ _ G ax (D := [(M.frame.d, channels)]) (Dict.valid _) (.one (.head _) .nil))
      (fun _ h => ⟨h.1.1.1.2.2, h.1.1.2⟩) fun own _ =>
    .bind (.logit "chosen" whole.ownLine (ends.atNext Whole.unused)) (fun x h => ⟨h.1.1.1.1.1.1.1.1, h.2.equals (.row (E := ends) (List.subset_cons_self ..) (.one (.head _) .nil)), ?_⟩)
      fun chosen hc =>
    .bind (.logit "clear" (whole.lineOf "head/lines" (.num ends.clear)) (Whole.unused (.num ends.clear))) (fun x h => ⟨h.1.1.1.1.1.1.1.1.1, ?_, ?_⟩)
      fun other ho =>
    .bind (.lift (Proves.hashLast (k := Pure.pure) .done)) (fun _ => id) fun _ _ =>
    .bind (.report P hs hc ho) (fun x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, _⟩, _, k⟩, b⟩, c, _⟩, _⟩, _⟩, _⟩, _⟩, d⟩, f⟩, _⟩ => ⟨⟨⟨a.rowed, a.marked⟩, k⟩, c, b, d, f⟩) fun _ _ =>
    .pure hc fun x ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, c, _⟩, _⟩, a⟩, b⟩, _⟩, d⟩, _⟩, _⟩, f⟩ => ⟨⟨c, d, f.1, fun e o => ?_⟩, f.2⟩) (by simp [answerNames]; decide +kernel) fun x _ => by
      simp only [and_true, true_and]
      exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨a, c, d, e, f⟩, b, g⟩, fun ⟨⟨a, c, d, e, f⟩, b, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
  · exact (Is.sums _ ((h.1.1.1.1.2.2.plain ..).mul (g := (Whole.unused (.on (Ends.Model.digits ends.cut))).val x.W) (Equals.is ((h.1.2.equals
      (.run (digitDict ends.cut embeddingLines) (List.subset_append_left ..) rfl cut.axes.symm .nil)).congr fun _ _ _ => Dy.val_whole _))) up.valid
      (cut.axes.symm ▸ .rfl)).equals.congr fun _ _ _ => congrArg _ (val_sums (x := _ * _)).symm
  · exact ((h.1.1.1.1.2.equals (.one (.head _) (.one (.tail _ (.head _)) .nil))).fix ends.word (D := lineDict) (Dict.valid _) le).congr fun _ _ _ => by
      simp [Dy.val, Dy.leaf, Bf16.Frame.d]; rfl
  · exact ((h.1.1.2.equals word).fix ends.word (D := rowDict ends) (Dict.valid _) le).congr fun _ _ _ => by simp [Dy.val, Dy.leaf]; rfl
  · obtain ⟨η, m⟩ := (Dict.valid [(ends.word, embeddingLines)]).place o
    rw [Dy.val_sub, sub_eq_zero]; exact ((b.equals word).2 η e m).symm.trans ((a.equals word).2 η e m)
theorem Yields.answers (P : Seated ends Q L) (c : Classed ends) (h : 0 < ends.patterns ∧ Y.found.length = 2 ∧ FromLater ends Y.fromLater)
    {before wait} (b : Summing layers before) :
    Yields (fun x => (Probes L Y n layers x ∧ ∀ t ∈ before, x.RowWords (whole.sums (layers - 1)) t) ∧ Lacks x.W) (answers.V Q Y n before wait)
      (fun y => RowWords (whole.logitWords "ends/chosen") y.2.1) answerNames Answered fun y x => Heads y.2.1 y.1 y.2.2.1 x ∧
        ∃ number, y.2.2.2 = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧ Is x (rowDict ends) number (toldAt ends x.W) :=
  Declares.mono (answersBy (K := fun _ => True) ⟨fun a => (P.back a 0).mono fun _ u x D g c v => by simpa using u x D g c v,
    fun _ _ _ => (Does.findings P c h).mono fun _ _ q => ⟨trivial, q.1, q.2.mono (fun _ => .imp_left And.left) .rfl (fun _ _ => .rfl) fun _ => id⟩,
    fun few _ => .spellBits P.bits c few⟩ b) fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono (fun _ u => ⟨u.1, u.2, trivial⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
def turnNames (j : ℕ) : List Nm :=
  ["score", "noise", "noise#stored", "ceiling", "margins"].map (cell · j) ++ (whole.margins j).roles.map (whole.margins j).name
def Judged (j : ℕ) (x : Both) : Prop := ((whole.turnExact j).Hold x.W ∧
    (x.honest → ∀ e, Ok e → Bf16.marginEntry.Firm false ((whole.margins j).bits x.W e) ((whole.marginSum j).val x.W e))) ∧
  x.Nil (.whole (ends.noiseValue j - (ends.noise j).number 0 15)) ∧ (turnCore ends j).Hold x.W ∧
  (clientSlots ≤ ends.first j → x.Zero (ends.picked j ends.closing * leadEx ends j))
set_option maxHeartbeats 400000 in
theorem Yields.judge (lt : j < ends.turns) {chosen next allClear} (c : RowWords (whole.logitWords "ends/chosen") chosen) :
    Yields (fun x => Probes L Y n layers x ∧ Heads chosen next allClear x)
      (Bfloat.judge.V Q Y n chosen next allClear (ends.first j) (fewAxis ends j))
      (fun y => y.2.2.length = if clientSlots ≤ ends.first j then 0 else 1) (turnNames j) (Judged j)
      fun y x => ∀ o ∈ y.2.2, Scored ends j Q.rows o x := by
  have := stands_its lt; have V : (turnDict ends j).Valid := Dict.valid _; have hi := high_eq (E := ends); obtain ⟨_, c⟩ := c
  have b : Bare (fewAxis ends j :: position ++ headLines) := Names.bare
  have c0 {A B : Axes} {g} (n : A.Nodup) (e : A = card :: fewAxis ends j :: position ++ B) (k : g.flatten = B) : Covers (turnGroups ends j ++ g) A :=
    .of_perm n (by rw [e, ← k, List.flatten_append]; exact .append_right _ (.of_eq (congrArg (_ :: _ :: ·) (List.append_nil _))))
  have s0 : Spells (turnDict ends j) _ _ := .turn (List.subset_cons_self ..) .nil
  have s1 : Spells (turnDict ends j) _ _ := .turn (List.subset_cons_self ..) (.one List.mem_cons_self .nil)
  have point : (whole.marginSum j).point ≤ 547 := by
    have : (whole.probedEx layers).point = 414 := by rw [Whole.probedEx, Bf16.probedEx, if_neg (by exact lt_irrefl _)]; cases layers <;> rfl
    exact max_le (show 10 ≤ 547 by decide) (show 0 + (whole.probedEx layers).point + 133 ≤ _ by omega)
  have noise : Proves (fun _ => True) (noiseTable.V embeddingLines (fewAxis ends j)) (fun t => Fields t [("value", 15)] true ∧
      Grid.axes.V t = card :: fewAxis ends j :: position ++ headLines) [cell "noise" j] (·.Bits (ends.noise j, 15) ∧ True)
      fun t x => Sits x (turnDict ends j) t (ends.noise j) := by
    refine (Does.table (cell "noise" j) (turnGroups ends j ++ [headLines]) (by simpa [headLines, embeddingLines, cutLines] using b)).mono ?_
    rintro t _ ⟨rfl, T, ta⟩
    replace ta : Grid.axes.V t = card :: fewAxis ends j :: position ++ headLines := by simp [Grid.axes.V, Grid.place.V, ta, headLines, embeddingLines, cutLines]
    exact ⟨⟨T, ta⟩, rfl, .table V s1 T.good (c0 T.good.axes.1 ta (by simp)) T.width (.nil fun _ k => k.2.2) fun _ => trivial⟩
  have score : Proves (fun _ => True) (scoreTable.V (fewAxis ends j) 0 0) (Score · 0 0) [cell "score" j]
      (fun x => x.Bits (ends.score j, 55) ∧ (∀ z ∈ scoreRules 0 (ends.score j), x.Zero z) ∧ True) fun t x => Sits x (turnDict ends j) t (ends.score j) := by
    refine (Does.scoreTable (cell "score" j) (turnGroups ends j ++ []) fun a m => b a (List.mem_append_left _ m)).mono ?_
    rintro s _ ⟨l, rfl, T, sa, cl, En⟩
    exact ⟨T, cl, .table V s0 T.good (c0 T.good.axes.1 (sa.trans (List.append_nil _).symm) rfl) T.width
      (l.append_nil ▸ .enters En V (fun x k => k.2.2) (.nil fun _ k => k.2.2)) fun _ => trivial⟩
  have kept {t : Grid.V} (T : Fields t [("value", 15)] true) (ta : Grid.axes.V t = card :: fewAxis ends j :: position ++ headLines) :
      Proves (Sits · (turnDict ends j) t (ends.noise j)) (StateT.lift (stored.V "noise" (Grid.field.V t "value") (Tensor.sized.V (Grid.field.V t "value") false)))
      (fun _ => True) [cell "noise#stored" j] (·.Nil (.whole (ends.noiseValue j - (ends.noise j).number 0 15)) ∧ True) fun y x =>
      Is x (turnDict ends j) y ((ends.noiseValue j).val x.W) ∧ Is x (turnDict ends j) y (((ends.noise j).number 0 15).val x.W) := by
    have w : 0 + 15 ≤ t.table.width := T.width.ge
    have G := (Has.run (θ := 0) T.good w).1
    rw [show Grid.field.V t "value" = t.run 0 15 from T.field _, G.sized]
    refine (Does.stored (cell "noise#stored" j) (turnGroups ends j ++ [headLines]) G.axes.2.1).mono ?_
    rintro y _ ⟨rfl, ya, hy⟩
    exact ⟨trivial, rfl, .kept V s1 (c0 (ya.1 ▸ ya.2.1) (ya.1.trans (axes_run.trans ta)) (by simp)) _ (fun x k => (Is.run k w).of_has hy)
      (.nil fun x k => ⟨k.2.is s1, (Is.run k.1 w).of_has hy⟩)⟩
  simp only [Bfloat.judge.V, Bfloat.margins.V, bind_assoc, pure_bind]
  refine .mono (.quiet (.lift ((Does.picking lt).mono fun _ _ q => ⟨q, by simp [q.1]⟩)) fun f P =>
    .bind (.lift score) (fun _ _ => trivial) fun s T => .bind (.lift noise) (fun _ _ => trivial) fun t N =>
    .reading Ended.unused fun u _ _ => .bind (.lift (kept N.1 N.2)) (fun _ h => h.1.2) fun y _ =>
    .bind (.lift (Proves.hashLast (k := Pure.pure) .done)) (fun _ => id) fun _ _ =>
    .bind (.wordTable (whole.ceiling j) rfl (Dict.valid ((Bf16.word (11 + 1), [wordAxis (11 + 1)]) :: _ :: turnDict ends j)) s0
      (c0 (B := []) (Names.nodup _) rfl rfl) Names.bare) (fun _ _ => trivial) fun top k =>
    .quiet (.signedIn k) fun _ h0 => .quiet (.signedIn c) fun _ h1 =>
    .exact V ((ends.sign j 0 + ends.picked j (ends.closing * (1 - ends.beaten 40 100)) : Spec.Ex) * ((whole.ceiling j).value (-10) -
      whole.picked j ((whole.logitWords "ends/chosen").value (-554) 17) - (ends.ownNoise j + ends.near j : Spec.Ex) * .two (-10))) ?_ <|
    .bind (names' := (whole.margins j).roles.map (whole.margins j).name ++ ([] ++ [])) (R' := fun x => (Summed false (whole.margins j) (whole.marginSum j) x ∧
      ∀ u ∈ none, x.Nil ((whole.margins j).part "masked" - u)) ∧ ((∀ z ∈ (ends.turnGuard j 100).zero.take 2, x.Zero z) ∧
      (clientSlots ≤ ends.first j → x.Zero (ends.picked j ends.closing * leadEx ends j))) ∧ True) (.siteTable [whole.margins j] (whole.margins j).table V s1 (c0 (Names.nodup _) rfl (by simp)) b (by simp)
      ⟨rfl, fun _ => rfl, List.forall_mem_singleton.2 ⟨rfl, Nat.add_comm .., by simp [Bf16.entries, Whole.margins, Bf16.site]⟩⟩) (fun _ _ => trivial) fun
    | [m], .cons hm .nil => .assoc <| .quiet (.signedIn k) fun _ h2 => .assoc <| .reading Ended.lines fun w _ _ => .assoc <|
      .bind (.equals hm (whole.marginSum j) point none nofun ?_) (fun _ => id) fun _ _ => .passed <|
      .bind (.lift ((Does.scores lt (hi ▸ T) P).mono fun _ _ q => ⟨q.2.1, q.1, q.2.2⟩)) ?_ fun _ len => .pure len fun _ => And.right)
    (by simp [turnNames, Whole.ceiling, Whole.margins, Bf16.site, Bf16.Words.cell]) fun x _ => ?_
  · rintro x ⟨⟨⟨⟨⟨⟨⟨p, h⟩, z⟩, -⟩, -⟩, -⟩, -⟩, w⟩; have := T.width; rw [T.close, T.noise, T.near]
    exact (((Is.run z (by omega)).add (P.row _ h.clear)).equals.mul (((h0 x p.words w).sub (P _ ((h1 x p.words h.chosen).mono
      (List.subset_cons_self ..)))).sub (((Is.run z (by omega)).add (.run z (by omega))).equals.mul .two))).congr fun _ _ _ => by simp [hi]; exact .inl rfl
  rotate_left
  · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨p, h⟩, -⟩, -⟩, u⟩, -, y⟩, -⟩, w⟩, z⟩, v⟩
    have used := (Equals.ofNat (k := 1)).sub ((u.equals (D := turnDict ends j) (.one (.head _) .nil)).congr fun _ e m =>
      (sub_eq_zero.1 ((Dy.val_sub ..).symm.trans (h.lacking e m.ok))).symm)
    refine ⟨z _ (.head _), (((used.mul (h2 x p.words w)).sub ((used.mul y.equals).mul .two)).sub (P (whole.headSum (whole.lineOf "head/lines" (.on [ends.word])))
      ((((p.atRow.mono (by amid)).mul (v.equals (.one (.tail _ (.head _)) (.one (.head _) .nil)))).sum M.frame.d (Dict.valid _)).congr
      fun _ _ _ => ?_))).congr fun _ _ _ => ?_, .none⟩
    · simp only [Whole.headSum, Dy.val_sum, Dy.val_mul]; rfl
    · simp only [Whole.marginSum, Whole.bounds, Dy.val_sub, Dy.val_mul, Dy.val_whole, Dy.val_two, Dy.val_one, Nat.cast_one]; rfl
  · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p, h⟩, z⟩, -⟩, -⟩, y, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩; have := T.width
    exact ⟨⟨p.marked, h.next, h.clear⟩, z, T.noise ▸ (y.sub (.run z (by omega))).congr fun _ _ _ => by simp [hi]⟩
  · have q : whole.question ≠ 0 := (Fit.facts (E := ends)).1.2
    have a : (∀ z ∈ (ends.scoring j 0).take 3, x.Zero z) ↔ (∀ z ∈ scoreRules 0 (ends.score j), x.Zero z) ∧
        x.Zero (ends.noiseValue j - (ends.noise j).number 0 15) := by
      simp [Ends.Model.scoring, Ends.Model.turnRules, Rules.all, Ends.Model.margins, Ends.Model.lay, scoreRules, Both.Zero, hi, and_assoc]
    have := Both.Nil.zero (x := x) (z := ends.noiseValue j - (ends.noise j).number 0 15)
    rw [Judged, x.hold_iff (turnCore _ _)]
    simp only [Summed, Whole.turnExact, Whole.marginRules, both_all, exactly_iff, rules_iff, words_iff (w := whole.ceiling j) rfl, if_neg q,
      turnCore, List.forall_mem_append, a, List.forall_mem_cons, List.not_mem_nil, Option.not_mem_none, false_imp_iff, implies_true, and_true, true_and]
    exact ⟨fun ⟨⟨a, b⟩, c, d, e, f, g, ⟨h, i⟩, k, l⟩ => ⟨⟨⟨e, ⟨g, h⟩, f⟩, i⟩, d, ⟨⟨⟨b, this d⟩, k⟩, a, c⟩, l⟩,
      fun ⟨⟨⟨e, ⟨g, h⟩, f⟩, i⟩, d, ⟨⟨⟨b, _⟩, k⟩, a, c⟩, l⟩ => ⟨⟨a, b⟩, c, d, e, f, g, ⟨h, i⟩, k, l⟩⟩
end Readable.Direct.Dy
