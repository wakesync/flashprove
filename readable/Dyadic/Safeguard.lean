-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The probe's level, the findings and the verdict. -/
import Dyadic.SafeguardMarks
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model Function
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [Booked] [M : Bfloat] {E : Ends.Model} [X : Fit E] [G : Guarded] [Mannered] {Q : Seating.V} {L : Starts}
theorem volume_lines : Readable.volume embeddingLines = E.lines := by
  have c := X.byCard; rw [← c.axes, ← X.cuts.1.2.2.2.2.1]; simp [digitDict, Dict.axes, c.part, c.block, c.entry, c.lane, Model.lane, axis, mul_assoc, -List.extract_eq_take_drop]
theorem Does.earlier {next} : Does (earlier.V next) fun y l => Clamps l [] ∧
    Tells (fun x => Is x (rowDict E) next (E.next.val x.W)) l [cell "safeguard/earlier"]
      (fun x => (Ends.Model.lay E.earlier (Nat.clog 2 E.lines + 1) (.num (E.clear - 1) - E.next + power (Nat.clog 2 E.lines))).Hold x.W) []
      fun x => Is x (rowDict E) y ((E.earlier.plane (Nat.clog 2 E.lines)).val x.W) := by
  unfold earlier.V; rw [volume_lines (E := E)]
  exact (Does.isNotNegative "safeguard/earlier" (D := []) (Dict.valid _) .nil (.all (gs := []) .nil) nofun).mono fun _ _ h => ⟨h.1, (h.2 _).mono
    (fun x m => ((Is.natCast.sub .ofNat).sub m).congr fun _ _ _ => by simp [X.clear]; rfl) .rfl (fun _ _ => .rfl) fun _ => id⟩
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
    Proves (fun x => Rowed E L x.W ∧ Is x (rowDict E) a ((E.closing * (1 - E.beaten 40 100)).val x.W))
      (o.toList.mapM fun f => StateT.lift (marking.V [Model.bit] (· = Model.bit.size - 2)) >>= fun y => StateT.lift (Q.total a) >>= fun b => Pure.pure ((y : Tensor.V) * f b))
      (fun _ => True) [] (fun _ => True) fun l x => Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) (added.V l) ((clearedOf E).val x.W) := by
  have n := h.1; rw [← X.prompted] at n; have top := bit_top (E := E)
  obtain _ | f := o <;> cases c : E.prompted <;> simp only [c, Option.isSome, Bool.false_eq_true, Bool.true_eq_false] at n
  · exact .pure trivial fun x _ => (Is.ofNat (k := 0)).congr (by simp [clearedOf, c])
  · simp only [Option.toList, List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
    exact .made (makes_marks Names.bare) fun _ s => .made (S.total _) fun _ t => .pure trivial fun x k =>
      (Is.ofNat.add ((Is.marked s (.head _)).mul (((h.2 f rfl).2 _ (Is.over (f := fun p => E.closing p * (1 - E.beaten p 100)) k.1 (t x [] _ (Dict.clear _) k.2)
        fun _ _ _ _ => by simp [Ends.Model.closing, X.facts.1.2])).mono (List.subset_cons_self ..)))).congr fun _ _ _ => by
        simp only [clearedOf, c, Option.elim, Ex.val_mul, top, Says.flagOf, Option.isSome, if_true]; simp [Behind.cleared, floating]
theorem Does.findings (S : Seated E Q L) (p : Classed E) {Y : Marked.V} (h : 0 < E.patterns ∧ Y.found.length = 2 ∧ FromLater E Y.fromLater)
    {next hit beaten} : Does (findings.V Q Y next hit beaten 0) fun y l => Clamps l [] ∧
    Tells (fun x => (Rowed E L x.W ∧ Y.Is E x) ∧ Is x (rowDict E) next (E.next.val x.W) ∧
        Is x (rowDict E) hit (((E.rowCell "safeguard/hits" 40).plane 100).val x.W) ∧
        Is x (rowDict E) beaten ((E.beaten 40 100).val x.W))
      l [cell "safeguard/named"] (fun x => x.Zero (E.closing * (1 - E.beaten 40 100) * (E.next - .num E.clear)) ∧
        (Ends.Model.lay (E.rowCell "safeguard/named" 40) (Nat.clog 2 E.vocabulary) (.num (E.vocabulary - 1) - E.next)).Hold x.W) []
      fun x => Is x (rowDict E) y.1 ((E.closing * (1 - E.beaten 40 100)).val x.W) ∧
        Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) y.2 ((excessOf E).val x.W) := by
  have := Fact.mk h.1; obtain ⟨⟨q, q0⟩, -, many, -, flags⟩ := X.facts
  obtain ⟨f0, f1, found⟩ := List.length_eq_two.1 h.2.1
  have c0 : Dict.Clear ([] ++ rowDict E) := Dict.clear _
  have words : Outline.terms.vocabulary = E.vocabulary := (congrArg (·.vocabulary) X.terms).symm
  have clear {x} (a : Y.Is E x) (b : Is x (rowDict E) beaten ((E.beaten 40 100).val x.W)) : Is x (rowDict E) (Y.closing * (1 - beaten)) ((E.closing * (1 - E.beaten 40 100)).val x.W) :=
    (a.closing.mul (Is.ofNat.sub b)).congr fun _ _ _ => by simp
  have sub {v} : rowDict E ⊆ v :: rowDict E := List.subset_cons_self ..
  unfold findings.V
  simp only [found, mapIdxM_eq, List.zipIdx, List.mapM_cons, List.mapM_nil, words, bind_assoc, LawfulMonad.pure_bind]
  refine Does.mono (Proves.mono (C := fun _ => True) (.rule c0.1 (E.closing * (1 - E.beaten 40 100) * (E.next - .num E.clear)) (fun x h => ((clear h.1.2 h.2.2.2).mul (h.2.1.sub .natCast)).congr fun _ _ _ => ?_) <|
    .bind (B := fun _ => True) (Does.mono (Does.layOne "safeguard/named" 0 (more := []) ⟨by simp, rfl⟩ c0.1 .nil (.all (gs := []) .nil) nofun)
      fun _ _ u => ⟨trivial, u.2.1, u.2.2 (.num (E.vocabulary - 1) - E.next)⟩) (fun x h => ((Is.natCast.sub .ofNat).sub h.2.1).congr fun _ _ _ => by simp) fun _ _ =>
    .made (S.total _) fun _ t0 => .bind (.committedNumbers (E := E) E.which (Dict.valid _)) (fun _ _ => trivial) fun _ _ =>
    .made (makes_mapOf Names.bare (by simp)) fun _ m0 => .made (makes_mapOf Names.bare (by simp)) fun _ m1 =>
    .bind (.cleared S h.2.2) (fun x h => ⟨h.1.1.1.1, clear h.1.1.1.2 h.1.1.2.2.2⟩) fun _ _ =>
    .made (makes_mapOf Names.bare rfl) fun _ m2 => .made (makes_numbers Names.bare (fun _ => rfl) (by simp)) fun _ one =>
    .made (makes_marks Names.bare) fun _ s1 => .made (S.total _) fun _ t1 => .made (makes_marks Names.bare) fun _ s2 => .made (S.total _) fun _ t2 =>
    .made (makes_marks Names.bare) fun _ s3 => .made (S.total _) fun _ t3 => .pure trivial ?_) .rfl fun _ _ => by simp only [and_true]; rfl)
    fun _ _ => And.right
  · simp [X.clear]; exact .inl rfl
  rintro x ⟨⟨⟨⟨⟨P, Z⟩, -, hit, beaten⟩, -⟩, g, number, figure⟩, cleared⟩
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
    (((Is.over (f := fun p => E.closing p * (E.rowCell "safeguard/hits" p).plane 100) P (t0 x [] _ c0 (Z.closing.mul hit))
      fun e o j _ => by simp [Ends.Model.closing, q0]).mono (by intro; simp; tauto)).sub (number.mono (by simp)))).sum E.which (Dict.valid _)
  have a0 := Z.found S.terms 0 (by omega); have a1 := Z.found S.terms 1 (by omega); rw [found] at a0 a1
  refine ⟨clear Z beaten, (((((hits.add ((Is.marked s1 (.head _)).mul (((Is.over (f := fun p => E.closing p * E.beaten p 100) P (t1 x [] _ c0 (Z.closing.mul beaten))
    fun _ _ _ _ => by simp [Ends.Model.closing, q0]).mono sub).sub .ofNat))).add ((Is.marked s2 (.head _)).mul
    (((Is.over (f := fun _ => 0) P (t2 x [] _ c0 (Z.live.mul .ofNat))
      fun _ _ _ _ => by simp).mono sub).sub .ofNat))).add
    ((Is.ofNat.add (matched 0 m0 a0)).add (matched 1 m1 a1))).sub cleared).add ((Is.marked s3 (.head _)).mul
      (((Is.over (f := (E.branded ·)) P (t3 x [] _ c0 Z.piece) fun _ _ _ _ => by simp).mono sub).sub .ofNat))).congr fun _ e m => ?_⟩
  have w := which_zero (E := E) m.ok; have := (X.guarded q0).2.2
  rw [excessOf_val p m.ok h.1, flagged, show E.which.top = 0 by simp [many], sum_range_one, show update e E.which 0 = e by rw [← w, update_eq_self],
    figure e m.ok (by omega), w, bit_top (E := E)]
  simp only [Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_tie, Ex.val_one, P.overRows (a := fun _ => 0) m.ok]; simp; ring
/-- The shown bits of a row's verdict as one number. -/
def shownAt (E : Ends.Model) (W : Spec.World) (e : Env) : ℤ := ∑ b ∈ range Model.bit.size,
  (if b ∈ shown then 2 ^ shown.idxOf b else 0) * ((E.rowCell "safeguard/verdict" 40 [.num b]).plane E.verdictBits).val W e
/-- The later slots tell nothing. -/
def toldAt (E : Ends.Model) (W : Spec.World) (e : Env) : ℤ := if E.prompted.isSome → e E.slot < E.slots / 2 then shownAt E W e else 0
theorem Seated.bits (S : Seated E Q L) : 100 + log2 (Readable.volume Q.rows) + 1 = E.verdictBits := by rw [S.rows, X.verdictBits S.terms]; omega
theorem Proves.spellBits (bits : 100 + log2 (Readable.volume Q.rows) + 1 = E.verdictBits) (p : Classed E) (few : Model.bit.size ≤ 126) {excess u} :
    Proves (fun x => Is x ((Says.flagOf E, [Model.bit]) :: rowDict E) excess (u.val x.W)) (spellBits.V Q excess 100) (fun _ => True)
      [cell "safeguard/verdict"] (fun x => (Behind.verdict E (Says.flagOf E) u).Hold x.W)
      fun y x => ∃ number, y = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧ Is x (rowDict E) number (toldAt E x.W) := by
  have small : ∀ z ∈ (List.range Model.bit.size).map fun i => if i ∈ shown then (2 : ℤ) ^ shown.idxOf i else 0, |z| ≤ 2 ^ 126 := by
    have := (List.diff_sublist (List.range (Model.bit.size - 1)) Outline.unshown).length_le
    refine List.forall_mem_map.2 fun i _ => ?_
    split; swap; · simp
    rw [abs_pow, abs_two]; exact two_pow_le (List.idxOf_le_length.trans (by simp [shown] at this ⊢; omega))
  unfold spellBits.V
  simp only [bits, bind_assoc, LawfulMonad.pure_bind]
  refine Proves.mono (
    .bind (.isNotNegative "safeguard/verdict" (E := E) (more := [Model.bit]) (D := [(Says.flagOf E, [Model.bit])]) (Dict.valid _) (.one (.head _) .nil) (.all (gs := [[_]]) (by simp)) Names.bare u)
      (fun _ => id) fun _ _ => .made (makes_numbers Names.bare (by simp) small) fun _ n => .know (fun x => Is x (rowDict E) _ (shownAt E x.W)) (fun x h => ?_) <|
      Does.ite (fun y => (Proves.made (makes_marks Names.bare) fun _ z => .pure trivial fun x h => ⟨_, rfl, ((Is.marked z (.head _)).mul h.2).congr
        fun _ _ _ => ?_⟩)) fun y => Proves.pure trivial fun x h => ⟨_, rfl, h.2.congr fun _ _ _ => ?_⟩) .rfl fun _ _ => by simp only [and_true]; rfl
  · refine (((Is.shows n (g := fun e => if e (Says.flagOf E) ∈ shown then 2 ^ shown.idxOf (e (Says.flagOf E)) else 0) fun η e m => ?_).mul h.2).sum (D := rowDict E) (Says.flagOf E)
      (Dict.valid _)).congr fun _ _ _ => by rw [shownAt, bit_top (E := E)]; simp [flag_ne]
    have := m.range Model.bit (by rw [bit_top (E := E)]; omega)
    simp [m.get (v := Says.flagOf E) (.head _), this]
  · obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 y
    simp [toldAt, X.prompted, clientSlots, Outline.terms, Outline.slots, show M.terms.prompted = k from u, (p k u).slots]
  · simp [toldAt, X.prompted, show ¬M.terms.prompted.isSome from y]
omit G in
theorem plain_eq (p : M.terms.prompted = none) : Says.flagOf E = E.flag ∧ excessOf E = E.excess 100 100 0 ∧ toldAt E = shownAt E := by
  simp [Says.flagOf, excessOf, funext_iff, toldAt, X.prompted, p]
end Readable.Direct.Dy
