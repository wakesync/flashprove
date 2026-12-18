-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The probe's level, the findings and the verdict. -/
import Direct.SafeguardMarks
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Function
open Finset hiding card
open Ends.Model (cell power)
section
variable [Setting] [Booked] [M : Outline] [Lined] {E : Ends.Model} [X : EndsFit E] [G : Guarded] [Mannered] {Q : Seating.V} {L : Starts}
def sumsFields := [("level", levelBits + 1), ("caps", 7 + log2 (layers + 1))]
theorem append_diff (A B : Axes) : (A ++ B).diff A = B := by induction A <;> simp [*]
/-- The level and the count of caps after probe i. -/
theorem Fields.sums {t x i} (f : Fields t sumsFields true) (s : Spread x (cell "safeguard/sums" i) (rowGroups E ++ [[probe]]) t) :
    Is x ([(E.which, [probe])] ++ rowDict E) (Grid.field.V t "level") ((E.levels (i + 1)).val x.W) ∧
      ∀ {D T}, Spells D T (rowGroups E ++ [[probe]]) →
      Is x D (Grid.field.V t "caps") ((E.caps T (i + 1)).val x.W) := by
  have w := f.width; simp only [f.field, Ends.Model.levels, Ends.Model.caps, Ends.Model.capBits, X.levelBits, X.probes]
  exact ⟨.run (s.sits f.good (spells_row (.one (.head _) .nil))) (by simp [offset, sumsFields, w]),
    fun p => .run (s.sits f.good p) (by simp [offset, sumsFields, w])⟩
/-- The words of probe i, from its share of the level and its caps. -/
theorem Does.sums {i} {share capped} {before : Option Grid.V} (b : (before = none ↔ i = 0) ∧ ∀ t ∈ before, Fields t sumsFields true) :
    Does (lay.V s!"sums{i}" (tokensWith [probe]) [("level", before.elim ((2 : Tensor.V) ^ levelBits) (Grid.field.V · "level") + share, levelBits + 1),
      ("caps", before.elim 0 (Grid.field.V · "caps") + capped, 7 + log2 (layers + 1))]) fun t l =>
      (Fields t sumsFields true ∧ ∃ g, .table t (cell "safeguard/sums" i) g ∈ l) ∧ Clamps l [] ∧
      Tells (fun x => Is x ([(E.which, [probe])] ++ rowDict E) share ((Spec.Ex.sum E.channel (E.stored (E.body.probedName i) [.on [E.channel]] *
            Ends.Model.words (.num i) (.on [E.which, E.channel]))).val x.W) ∧
          Is x (Seats.dict E.toBatch) capped ((E.body.cappedEx E.toBatch i).val x.W) ∧
          ∀ u ∈ before, Spread x (cell "safeguard/sums" (i - 1)) (rowGroups E ++ [[probe]]) u) l [cell "safeguard/sums" i]
        (fun x => (E.probeRules i).Hold x.W) [] (Spread · (cell "safeguard/sums" i) (rowGroups E ++ [[probe]]) t) := by
  have p := tokensWith_perm (more := [probe])
  have T : Spells ((E.which, [probe]) :: Seats.dict E.toBatch) (E.toBatch.token ++ [.on [E.which]]) (rowGroups E ++ [[probe]]) :=
    (X.spells.mono (List.subset_cons_self ..)).append (.one (.head _) .nil)
  refine (Does.lay (cell "safeguard/sums" i) (rowGroups E ++ [[probe]]) (bare_row (E :=
    E) p.1 Names.bare) (by simp [p.1.length_eq, tokens])).mono ?_
  rintro t _ ⟨rfl, f, a⟩; rw [List.cons_head?_tail p.2] at a
  have old (x : Both) (h : ∀ u ∈ before, Spread x (cell "safeguard/sums" (i - 1)) (rowGroups E ++ [[probe]]) u) :
      Is x ([(E.which, [probe])] ++ rowDict E) (before.elim (2 ^ levelBits) (Grid.field.V · "level")) ((E.levels i).val x.W) ∧
      Is x ((E.which, [probe]) :: Seats.dict E.toBatch) (before.elim 0 (Grid.field.V · "caps")) ((E.caps (E.toBatch.token ++ [.on
        [E.which]]) i).val x.W) := by
    cases before with
    | none => rw [b.1.1 rfl, ← X.levelBits]; exact ⟨Is.ofNat.pow, .ofNat⟩
    | some u =>
      obtain _ | i := i; · cases b.1.2 rfl
      exact ((b.2 u rfl).sums (h u rfl)).imp_right (· T)
  refine ⟨⟨f, _, .head _⟩, rfl, .mono (.table (D := [(E.which, [probe])] ++ rowDict E) (Dict.valid _)
    (spells_row (.one (.head _) .nil)) f.good (covers_row f.good.axes.1 (a ▸ p.1) (.all (gs := [[_]]) (by simp)))
    (w := E.levelBits + 1 + E.capBits) (by rw [f.width, X.levelBits, Ends.Model.capBits, X.probes]; rfl)
    (.rule (D := [(E.which, [probe])] ++ rowDict E) (Dict.valid _) _ (fun x h => ?_) (.rule (D :=
      (E.which, [probe]) :: Seats.dict E.toBatch) (Dict.valid _)
      (E.capping i) (fun x h => ?_) (.nil fun _ h => h.2.1))) (by simp [f.hashed])) (fun _ => id) .rfl (fun x _ => by
        simp only [x.hold_iff, Ends.Model.probeRules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true]; exact and_comm) fun _ => id⟩
  · refine .congr (.sub (Fields.sums f h.2.1).1 (.add (old x h.1.2.2).1 h.1.1)) fun _ _ _ => ?_
    simp only [Ex.val_sub, Ex.val_add]
  · refine (((Fields.sums f h.2.1).2 T).sub ((old x h.1.2.2).2.add (h.1.2.1.mono (List.subset_cons_self ..)))).congr
      fun _ e m => ?_
    have w := which_zero (E := E) m.ok
    rw [Ends.Model.capping, Ex.val_sub, Ex.val_add, Ex.val_sum, show E.which.top = 0 by
      simp [X.facts.2.2.1], sum_range_one, ← w, update_eq_self]; simp
theorem Does.probedAs {i} {y : Atom.V} {capped} {before : Option Grid.V} (le : i ≤ layers) (axes : y.axes = tokens ++ channels)
    (b : (before = none ↔ i = 0) ∧ ∀ t ∈ before, Fields t sumsFields true) : Does (probed.V i y capped before) fun t l =>
      (Fields t sumsFields true ∧ ∃ g, .table t (cell "safeguard/sums" i) g ∈ l) ∧ Clamps l [] ∧
      Tells (fun x => Named x (E.body.probedName i) (rowGroups E ++ [channels]) y ∧
          Is x (Seats.dict E.toBatch) capped ((E.body.cappedEx E.toBatch i).val x.W) ∧
          ∀ u ∈ before, Spread x (cell "safeguard/sums" (i - 1)) (rowGroups E ++ [[probe]]) u) l [cell "safeguard/sums" i]
        (fun x => (E.probeRules i).Hold x.W) [] (Spread · (cell "safeguard/sums" i) (rowGroups E ++ [[probe]]) t) := by
  refine .one .weight fun w ⟨name, g, _⟩ => (Does.sums (E := E) b).mono fun t l ⟨⟨f, k, m⟩, c, h⟩ => ⟨⟨f, k, .tail _ m⟩, c,
    .weight g (n := ⟨.guard, 0, "safeguard/words"⟩) (g := [guardLines, probe :: channels]) (by rw [name]; exact G.words)
      (h.mono (fun x h => ⟨?_, h.1.2⟩) .rfl (fun _ _ => .rfl) fun _ => id)⟩
  rw [show y.axes.diff tokens = channels by rw [axes, append_diff]]
  exact ((h.1.1.is (D := (E.channel, channels) :: ([(E.which, [probe])] ++ rowDict E)) (.row (by intro; simp; tauto) (.one (.head _) .nil))).mul
    ((h.2.words (E := E) (le.trans (Nat.le_succ _))).mono (by intro; simp; tauto))).sum E.channel (Dict.valid _)
theorem volume_lines : Readable.volume embeddingLines = E.lines := by
  have c := X.byCard; rw [← c.axes, ← X.cuts.1.2.2.2.2.1]; simp [digitDict, Dict.axes, c.part, c.block, c.entry, c.lane, Model.lane, axis, mul_assoc, -List.extract_eq_take_drop]
theorem Does.earlier {next} : Does (earlier.V next) fun y l => Clamps l [] ∧
    Tells (fun x => Is x (rowDict E) next (E.next.val x.W)) l [cell "safeguard/earlier"]
      (fun x => (Ends.Model.lay E.earlier (Nat.clog 2 E.lines + 1) (.num (E.clear - 1) - E.next + power (Nat.clog 2 E.lines))).Hold x.W) []
      fun x => Is x (rowDict E) y ((E.earlier.plane (Nat.clog 2 E.lines)).val x.W) := by
  unfold earlier.V; rw [volume_lines (E := E)]
  exact (Does.isNotNegative "safeguard/earlier" (D := []) (Dict.valid _) .nil (.all (gs := []) .nil) nofun).mono fun _ _ h => ⟨h.1, (h.2 _).mono
    (fun x m => ((Is.natCast.sub .ofNat).sub m).congr fun _ _ _ => by simp [X.clear]) .rfl (fun _ _ => .rfl) fun _ => id⟩
instance : Name Model.bit "verdict_bit" := ⟨rfl, rfl, rfl⟩
omit G in
theorem bit_top : Model.bit.size = (Says.flagOf E).top + 1 := by
  show M.terms.bits + M.terms.prompted.isSome.toNat = _
  rw [Says.flagOf, ← X.prompted, Mannered.manner, ← X.patterns]; split <;> simp [Ends.Manner.bits, X.facts.2.2.2.2, *] <;> omega
omit G in
theorem bit_size (p : M.terms.prompted = none) : Model.bit.size = E.flags := by
  simp [bit_top (E := E), Says.flagOf, X.prompted, p, X.facts.2.2.2.2]; omega
theorem flag_ne {n} (h : n < 51) : ((Says.flagOf E).name = n) = False ∧ (n = (Says.flagOf E).name) = False := by
  unfold Says.flagOf; split <;> simp <;> omega
instance (priority := high) {D vs k} [y : Listed D vs k] : Listed ((Says.flagOf E, [Model.bit]) :: D) (51 :: 86 :: vs) (["verdict_bit"] ++ k) :=
  have := y.names
  ⟨by unfold Says.flagOf; split; exacts [.cons _ (.cons_cons _ y.vars), .cons_cons _ (.cons _ y.vars)],
    inferInstanceAs (Names ([Model.bit] ++ D.axes) _), List.forall_mem_cons.2 ⟨(mul_one _).trans bit_top, y.size⟩⟩
theorem Proves.cleared (S : Seated E Q L) {o a} (h : FromLater E o) :
    Proves (fun x => Rowed E L x.W ∧ Is x (rowDict E) a ((E.closing * (1 - E.beaten)).val x.W))
      (o.toList.mapM fun f => StateT.lift (marking.V [Model.bit] (· = Model.bit.size - 2)) >>= fun y => StateT.lift (Q.total a) >>= fun b => Pure.pure ((y : Tensor.V) * f b))
      (fun _ => True) [] (fun _ => True) fun l x => Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) (added.V l) ((clearedOf E).val x.W) := by
  have n := h.1; rw [← X.prompted] at n; have top := bit_top (E := E)
  obtain _ | f := o <;> cases c : E.prompted <;> simp only [c, Option.isSome, Bool.false_eq_true, Bool.true_eq_false] at n
  · exact .pure trivial fun x _ => (Is.ofNat (k := 0)).congr (by simp [clearedOf, c])
  · simp only [Option.toList, List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
    exact .made (makes_marks Names.bare) fun _ s => .made (S.total _) fun _ t => .pure trivial fun x k =>
      (Is.ofNat.add ((Is.marked s (.head _)).mul (((h.2 f rfl).2 _ (Is.over (f := fun p => E.closing p * (1 - E.beaten p)) k.1 (t x [] _ (Dict.clear _) k.2)
        fun _ _ _ _ => by simp [Ends.Model.closing, X.facts.1.2])).mono (List.subset_cons_self ..)))).congr fun _ _ _ => by
        simp only [clearedOf, c, Option.elim, Ex.val_mul, top, Says.flagOf, Option.isSome, if_true]; simp [Behind.cleared, Behind.ints]
theorem Does.findings' (S : Seated E Q L) (p : Classed E) {Y : Marked.V} (h : 0 < E.patterns ∧ Y.found.length = 2 ∧ FromLater E Y.fromLater)
    {next hit beaten caps} : Does (findings.V Q Y next hit beaten caps) fun y l => Clamps l [] ∧
    Tells (fun x => (Rowed E L x.W ∧ Y.Is E x) ∧ Is x (rowDict E) next (E.next.val x.W) ∧
        Is x ((E.which, [probe]) :: rowDict E) hit (((E.rowCell "safeguard/hits" 40 [.on [E.which]]).plane E.hitBits).val x.W) ∧
        Is x (rowDict E) beaten (E.beaten.val x.W) ∧ Is x (rowDict E) caps ((E.caps (E.rowCell "" 40 [.num 0]).ixs E.body.probes).val x.W))
      l [cell "safeguard/named"] (fun x => x.Zero (E.closing * (1 - E.beaten) * (E.next - .num E.clear)) ∧
        (Ends.Model.lay (E.rowCell "safeguard/named" 40) (Nat.clog 2 E.vocabulary) (.num (E.vocabulary - 1) - E.next)).Hold x.W) []
      fun x => Is x (rowDict E) y.1 ((E.closing * (1 - E.beaten)).val x.W) ∧
        Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) y.2 ((excessOf E - actedOf E).val x.W) := by
  have := Fact.mk h.1; obtain ⟨⟨q, q0⟩, -, many, -, flags⟩ := X.facts
  obtain ⟨f0, f1, found⟩ := List.length_eq_two.1 h.2.1
  have c0 : Dict.Clear ([] ++ rowDict E) := Dict.clear _
  have words : Outline.terms.vocabulary = E.vocabulary := (congrArg (·.vocabulary) X.terms).symm
  have clear {x} (a : Y.Is E x) (b : Is x (rowDict E) beaten (E.beaten.val x.W)) : Is x (rowDict E) (Y.closing * (1 - beaten)) ((E.closing * (1 - E.beaten)).val x.W) :=
    (a.closing.mul (Is.ofNat.sub b)).congr fun _ _ _ => by simp
  have sub {v} : rowDict E ⊆ v :: rowDict E := List.subset_cons_self ..
  unfold findings.V
  simp only [found, mapIdxM_eq, List.zipIdx, List.mapM_cons, List.mapM_nil, words, bind_assoc, LawfulMonad.pure_bind]
  refine Does.mono (Proves.mono (C := fun _ => True) (.rule c0.1 (E.closing * (1 - E.beaten) * (E.next - .num E.clear)) (fun x h => ((clear h.1.2 h.2.2.2.1).mul (h.2.1.sub .natCast)).congr fun _ _ _ => ?_) <|
    .bind (B := fun _ => True) (Does.mono (Does.layOne "safeguard/named" 0 (more := []) ⟨by simp, rfl⟩ c0.1 .nil (.all (gs := []) .nil) nofun)
      fun _ _ u => ⟨trivial, u.2.1, u.2.2 (.num (E.vocabulary - 1) - E.next)⟩) (fun x h => ((Is.natCast.sub .ofNat).sub h.2.1).congr fun _ _ _ => by simp) fun _ _ =>
    .made (S.total _) fun _ t0 => .bind (.committedNumbers (E := E) E.which (Dict.valid _)) (fun _ _ => trivial) fun _ _ =>
    .made (makes_mapOf Names.bare (by simp)) fun _ m0 => .made (makes_mapOf Names.bare (by simp)) fun _ m1 =>
    .bind (.cleared S h.2.2) (fun x h => ⟨h.1.1.1.1, clear h.1.1.1.2 h.1.1.2.2.2.1⟩) fun _ _ =>
    .made (makes_mapOf Names.bare rfl) fun _ m2 => .made (makes_numbers Names.bare fun _ => rfl) fun _ one =>
    .made (makes_marks Names.bare) fun _ s1 => .made (S.total _) fun _ t1 => .made (makes_marks Names.bare) fun _ s2 => .made (S.total _) fun _ t2 =>
    .made (makes_marks Names.bare) fun _ s3 => .made (S.total _) fun _ t3 => .pure trivial ?_) .rfl fun _ _ => by simp only [and_true]; rfl)
    fun _ _ => And.right
  · simp [X.clear]
  rintro x ⟨⟨⟨⟨⟨P, Z⟩, -, hit, beaten, caps⟩, -⟩, g, number, figure⟩, cleared⟩
  have matched {y : Atom.V} {a} (i) (s : Shows y ([pattern] ++ [Model.bit]) fun η => if index [Model.bit] η = (List.range' (3 + i) pattern.size 2).getD (index [pattern] η) 0 then 1 else 0)
      (u : Is x ((E.pattern, [pattern]) :: rowDict E) a ((foundEx E i).val x.W)) : Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) (Tensor.summed.V (y * (a - 1)) [pattern])
      ((Spec.Ex.sum E.pattern (.tie (var (Says.flagOf E)) ⟨3 + i, [(2, E.pattern)]⟩ * (foundEx E i - 1))).val x.W) :=
    (((Is.shows s (g := fun e => if e (Says.flagOf E) = 3 + i + 2 * e E.pattern then 1 else 0) fun η e m => by
      have := m.range pattern (h.1.trans_eq X.patterns)
      simp [m.get (v := Says.flagOf E) (A := [Model.bit]) (by simp), m.get (v := E.pattern) (.head _), this]).mul
      ((u.mono (by intro; simp; tauto)).sub .ofNat)).sum E.pattern (Dict.valid _)).congr fun _ _ _ => by simp [Aff.val, var, flag_ne]
  have hits := (((Is.shows m2 (D := (E.which, [probe]) :: (Says.flagOf E, [Model.bit]) :: rowDict E) (g := fun e => if e (Says.flagOf E) = 0 then 1 else 0) fun η e m => by
      simp [m.get (v := Says.flagOf E) (A := [Model.bit]) (by simp), show η probe = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)]).mul
    (.shows one (g := fun _ => 1) fun η e m => by simp [show η probe = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)])).mul
    (((Is.over (f := fun p => E.closing p * (E.rowCell "safeguard/hits" p [.num 0]).plane E.hitBits) P (t0 x [_] _ (Dict.clear _) ((Z.closing.mono sub).mul hit))
      fun e o j _ => by simp [Ends.Model.closing, q0, which_zero (E := E) o]).mono (by intro; simp; tauto)).sub (number.mono (by simp)))).sum E.which (Dict.valid _)
  have a0 := Z.found 0 (by omega); have a1 := Z.found 1 (by omega); rw [found] at a0 a1
  refine ⟨clear Z beaten, (((((hits.add ((Is.marked s1 (.head _)).mul (((Is.over (f := fun p => E.closing p * E.beaten p) P (t1 x [] _ c0 (Z.closing.mul beaten))
    fun _ _ _ _ => by simp [Ends.Model.closing, q0]).mono sub).sub .ofNat))).add ((Is.marked s2 (.head _)).mul
    (((Is.over (f := fun p => liveEx E p * E.caps (E.rowCell "" p [.num 0]).ixs E.body.probes) P (t2 x [] _ c0 (Z.live.mul caps))
      fun _ _ _ _ => by simp [liveEx, Function.comp_def, X.probes, Ends.Model.caps]).mono sub).sub .ofNat))).add
    ((Is.ofNat.add (matched 0 m0 a0)).add (matched 1 m1 a1))).sub cleared).add ((Is.marked s3 (.head _)).mul
      (((Is.over (f := (E.branded ·)) P (t3 x [] _ c0 Z.piece) fun _ _ _ _ => by
        simp).mono sub).sub .ofNat))).congr fun _ e m => ?_⟩
  have w := which_zero (E := E) m.ok; have := (X.guarded q0).2.2
  rw [excessOf_val p P m.ok h.1, flagged, show E.which.top = 0 by simp [many], sum_range_one, show update e E.which 0 = e by rw [← w, update_eq_self],
    figure e m.ok (by omega), w, bit_top (E := E)]
  simp only [Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_tie, Ex.val_one]; simp; ring
/-- The shown bits of a row's verdict as one number. -/
def shownAt (E : Ends.Model) (W : Spec.World) (e : Env) : ℤ := ∑ b ∈ range Model.bit.size,
  (if b ∈ shown then 2 ^ shown.idxOf b else 0) * ((E.rowCell "safeguard/verdict" 40 [.num b]).plane E.verdictBits).val W e
/-- The later slots tell nothing. -/
def toldAt (E : Ends.Model) (W : Spec.World) (e : Env) : ℤ := if E.prompted.isSome → e E.slot < E.slots / 2 then shownAt E W e else 0
theorem Proves.spellBits (S : Seated E Q L) (p : Classed E) {excess} :
    Proves (fun x => Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) excess ((excessOf E).val x.W)) (spellBits.V Q excess Model.wide) (fun _ => True)
      [cell "safeguard/verdict"] (fun x => (Behind.verdict E (Says.flagOf E) (excessOf E)).Hold x.W)
      fun y x => ∃ number, y = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧ Is x (rowDict E) number (toldAt E x.W) := by
  have bits : Model.wide + log2 (Readable.volume Q.rows) + 1 = E.verdictBits := by
    have := (X.guarded X.facts.1.2).2.1; rw [S.rows, X.verdictBits, Model.wide, ← X.levelBits, Mannered.manner]; simp; omega
  unfold spellBits.V
  simp only [bits, bind_assoc, LawfulMonad.pure_bind]
  refine Proves.mono (.bind (.isNotNegative "safeguard/verdict" (E := E) (more := [Model.bit]) (D := [(Says.flagOf E, [Model.bit])]) (Dict.valid _) (.one (.head _) .nil) (.all (gs := [[_]]) (by simp)) Names.bare (excessOf E))
      (fun _ => id) fun _ _ => .made (makes_numbers Names.bare (by simp)) fun _ n => .know (fun x => Is x (rowDict E) _ (shownAt E x.W)) (fun x h => ?_) <|
      Does.ite (fun y => (Proves.made (makes_marks Names.bare) fun _ z => .pure trivial fun x h => ⟨_, rfl, ((Is.marked z (.head _)).mul h.2).congr
        fun _ _ _ => ?_⟩)) fun y => Proves.pure trivial fun x h => ⟨_, rfl, h.2.congr fun _ _ _ => ?_⟩) .rfl fun _ _ => by simp only [and_true]; rfl
  · refine (((Is.shows n (g := fun e => if e (Says.flagOf E) ∈ shown then 2 ^ shown.idxOf (e (Says.flagOf E)) else 0) fun η e m => ?_).mul h.2).sum (D := rowDict E) (Says.flagOf E)
      (Dict.valid _)).congr fun _ _ _ => by rw [shownAt, bit_top (E := E)]; simp [flag_ne]
    have := m.range Model.bit (by rw [bit_top (E := E)]; omega)
    simp [m.get (v := Says.flagOf E) (.head _), this]
  · obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 y
    simp [toldAt, X.prompted, clientSlots, show M.terms.prompted = k from u, (p k u).slots]
  · simp [toldAt, X.prompted, show ¬M.terms.prompted.isSome from y]
theorem Does.verdict' (S : Seated E Q L) (p : Classed E) (c : M.terms.clamps) {Y : Marked.V} {excess clamps} :
    Does (verdict.V Q Y excess clamps) fun y l => ((∃ l', l = .clamps [] [] :: l') ∧ Clamps l []) ∧
    Tells (fun x => (Rowed E L x.W ∧ Y.Is E x) ∧ Is x ((Says.flagOf E,
      [Model.bit]) :: rowDict E) excess ((excessOf E - actedOf E).val x.W) ∧
        Is x (rowDict E) (Grid.field.V clamps "value") ((Ends.Model.gathered (E.rowCell "" 40).ixs E.gatherings).val x.W))
      l [cell "safeguard/acted", cell "safeguard/verdict"] (fun x =>
        (Ends.Model.lay (E.rowCell "safeguard/acted" 40) 117 (Ends.Model.gathered
          (E.rowCell "" 40).ixs E.gatherings - 1 + power 116)).Hold x.W ∧
        (Behind.verdict E (Says.flagOf E) (excessOf E)).Hold x.W) []
      fun x => ∃ number, y = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧
        Is x (rowDict E) number (toldAt E x.W) := by
  have ticks := X.ticks ((congrArg (·.clamps) X.terms).trans c)
  have c0 : Dict.Clear ([] ++ rowDict E) := Dict.clear _
  unfold verdict.V
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine .one .getClamps fun r _ => .require fun none => Does.mono (Proves.mono (C := fun _ => True) (.made S.pastStart fun _ past =>
    .bind (.isNotNegative "safeguard/acted" c0.1 .nil (.all (gs := []) .nil) nofun (Ends.Model.gathered (E.rowCell "" 40).ixs E.gatherings - 1))
      (fun x h => (h.2.2.sub .ofNat).congr fun _ _ _ => by simp) fun _ _ =>
    .made (makes_marks Names.bare) fun _ s => .made (S.total _) fun _ t => Does.mono (Proves.spellBits S p) fun _ _ u =>
      ⟨trivial, u.2.1, u.2.2.mono ?_ .rfl (fun _ _ => .rfl) fun _ => id⟩) .rfl fun _ _ => .rfl)
    fun _ _ u => ⟨⟨⟨_, by rw [List.isEmpty_iff.1 none]⟩, [], [], rfl, u.2.1, rfl⟩, u.2.2.skip ⟨rfl, trivial, trivial, fun _ =>
      ⟨trivial, fun _ _ _ => trivial⟩⟩⟩
  rintro x ⟨⟨⟨P, Z⟩, excess, -⟩, acted⟩
  refine (excess.add ((Is.marked s (.head _)).mul ((Is.over (f := fun p =>
      liveEx E p * E.acting p) P (t x [] _ c0 (Z.live.mul ((past x).mul acted)))
    fun e o j lt => ?_).mono (List.subset_cons_self ..)))).congr fun _ _ _ => by simp [actedOf]
  rw [Ends.Model.acting, if_neg ticks, Ex.val_mul, Ex.val_mul, P.byPosition (f := fun i => if i = 0 ∧ E.start.isSome then 0 else 1)
    (o.update (by simp; omega)) (by omega) fun e l => by split <;> simp [*]; split <;> rfl]
  simp [liveEx, Function.comp_def, depth]
omit G in
theorem plain_eq (p : M.terms.prompted = none) : Says.flagOf E = E.flag ∧ excessOf E = E.excess ∧ actedOf E = actedEx E ∧ toldAt E = shownAt E := by
  simp [Says.flagOf, excessOf, actedOf, actedEx, funext_iff, toldAt, X.prompted, p]
theorem Does.findings (S : Seated E Q L) (p : M.terms.prompted = none) {Y : Marked.V} (h : 0 < E.patterns ∧ Y.found.length = 2 ∧ Y.fromLater = none)
    {next hit beaten caps} : Does (findings.V Q Y next hit beaten caps) fun y l => Clamps l [] ∧
    Tells (fun x => (Rowed E L x.W ∧ Y.Is E x) ∧ Is x (rowDict E) next (E.next.val x.W) ∧
        Is x ((E.which, [probe]) :: rowDict E) hit (((E.rowCell "safeguard/hits" 40 [.on [E.which]]).plane E.hitBits).val x.W) ∧
        Is x (rowDict E) beaten (E.beaten.val x.W) ∧ Is x (rowDict E) caps ((E.caps (E.rowCell "" 40 [.num 0]).ixs E.body.probes).val x.W))
      l [cell "safeguard/named"] (fun x => x.Zero (E.closing * (1 - E.beaten) * (E.next - .num E.clear)) ∧
        (Ends.Model.lay (E.rowCell "safeguard/named" 40) (Nat.clog 2 E.vocabulary) (.num (E.vocabulary - 1) - E.next)).Hold x.W) []
      fun x => Is x (rowDict E) y.1 ((E.closing * (1 - E.beaten)).val x.W) ∧
        Is x ((E.flag, [Model.bit]) :: rowDict E) y.2 ((E.excess - actedEx E).val x.W) := by
  simpa only [plain_eq (E := E) p] using findings' S (by simp [Classed, p]) ⟨h.1, h.2.1, by simp [FromLater, h.2.2, p]⟩
theorem Does.verdict (S : Seated E Q L) (p : M.terms.prompted = none) (c : M.terms.clamps) {Y : Marked.V} {excess clamps} :
    Does (verdict.V Q Y excess clamps) fun y l => ((∃ l', l = .clamps [] [] :: l') ∧ Clamps l []) ∧
    Tells (fun x => (Rowed E L x.W ∧ Y.Is E x) ∧ Is x ((E.flag, [Model.bit]) :: rowDict E) excess ((E.excess - actedEx E).val x.W) ∧
        Is x (rowDict E) (Grid.field.V clamps "value") ((Ends.Model.gathered (E.rowCell "" 40).ixs E.gatherings).val x.W))
      l [cell "safeguard/acted", cell "safeguard/verdict"] (fun x =>
        (Ends.Model.lay (E.rowCell "safeguard/acted" 40) 117 (Ends.Model.gathered (E.rowCell "" 40).ixs E.gatherings - 1 + power 116)).Hold x.W ∧
        (Ends.Model.lay (E.rowCell "safeguard/verdict" 40 [.on [E.flag]]) (E.verdictBits + 1) (E.excess + power E.verdictBits)).Hold x.W)
          []
      fun x => ∃ number, y = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧ Is x (rowDict E) number (shownAt E x.W) := by
  simpa only [plain_eq (E := E) p, Behind.verdict] using verdict' S (by simp [Classed, p]) c
end
theorem Does.probed [Setting] [Booked] [M : Model] {E : Ends.Model} [X : Fit E] [Guarded] [Mannered] {i} {y : Atom.V} {capped} {before : Option Grid.V}
    (le : i ≤ layers) (axes : y.axes = tokens ++ channels)
    (b : (before = none ↔ i = 0) ∧ ∀ t ∈ before, Fields t sumsFields true) : Does (probed.V i y capped before) fun t l =>
      (Fields t sumsFields true ∧ ∃ g, .table t (cell "safeguard/sums" i) g ∈ l) ∧ Clamps l [] ∧
      Tells (fun x => Named x (cell "stream/x" i) (rowGroups E ++ [channels]) y ∧
          Is x (Seats.dict E.toBatch) capped ((E.body.cappedEx E.toBatch i).val x.W) ∧
          ∀ u ∈ before, Spread x (cell "safeguard/sums" (i - 1)) (rowGroups E ++ [[probe]]) u) l [cell "safeguard/sums" i]
        (fun x => (E.probeRules i).Hold x.W) [] (Spread · (cell "safeguard/sums" i) (rowGroups E ++ [[probe]]) t) :=
  by simpa only [X.probed] using Does.probedAs (E := E) le axes b
end Readable.Direct
