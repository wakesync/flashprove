-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The words of each token and head of a state space mixer (KL.Bf16.Mix.Scan.worded). -/
import Mixed.Walk
import Mixed.Groups
import Dyadic.Experts
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 300
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Scan)
variable [M : Mixed] (i : ℕ) (z : Spec.Dy)
local notation "Z" => M.frame
def stepNames : List Nm := ["scan_steps", "scan_curves", "scan_state", "scan_marks", "scan_margins"].map (⟨.cell, i, ·⟩) ++ siteNames (scan.margins batch i)
variable [Setting] [Booked] [S : Short] [T : Spanned] [K : Scans]
def Paced (x : Both) : Prop := (∀ R ∈ scan.worded Z batch i z, R.Hold x.W) ∧
  (x.honest → Firms [(true, scan.margins batch i, scan.marginSum Z batch i z)] x.W)
structure Mixed.Steps.V.Is (w : Steps.V) (i : ℕ) (x : Both) : Prop where
  query : Equals x headDict w.query (Spec.Dy.val x.W · ⟨(Spec.Lin.number 237 20).on (scan.state batch i), 19⟩)
  octave : Equals x headDict w.octave (Spec.Dy.val x.W · ⟨(Spec.Lin.pick 183 62 (2 ^ ·)).on (scan.steps batch i), 40⟩)
  up : Equals x headDict w.up (Spec.Dy.val x.W · ⟨Scan.up.out.on (scan.steps batch i), 13⟩)
  down : Equals x headDict w.down (Spec.Dy.val x.W · ⟨Scan.down.out.on (scan.steps batch i), 14⟩)
  windows : Equals x (keyDict ++ headDict) w.windows ((scan.windows batch i).val x.W)
variable {i z} {name : String} {n : Normed.V}
theorem Shows.either {x : Both} {D y} {a b : ℤ} (h : Shows y [either] fun η => [a, b].getD (index [either] η) 0) (m : (Scan.which, [either]) ∈ D) :
    Equals x D y fun e => a * (Scan.is Scan.which 0).val x.W e + b * (Scan.is Scan.which 1).val x.W e := (Is.shows h
    (g := fun e => a * (Scan.is Scan.which 0).val x.W e + b * (Scan.is Scan.which 1).val x.W e) fun η e q => by
  have : e Scan.which ≤ 1 := q.ok _
  rw [← q.get m]; unfold Scan.is; interval_cases u : e Scan.which <;> simp [u]).equals.congr fun _ _ _ => by push_cast; rfl
def stepFields : List (String × ℕ) := [("piece", 30), ("power", 12), ("r", 22)] ++ Mixed.curveFields Scan.stepping "log" ++ [("key", 62)]
def curvedFields : List (String × ℕ) := [("key_piece", 15), ("key_r", 16)] ++ Mixed.curveFields Scan.rising "up" ++ Mixed.curveFields Scan.falling "down" ++
  [("octave", 36), ("below", 8), ("above", 8), ("piece", 7), ("r", 17)] ++ Mixed.curveFields Scan.decaying "decay"
def exactOfSteps (i : ℕ) (z : Spec.Dy) (k : ℕ) : Spec.Dy := ((scan.worded Z batch i z).getD 5 {}).exact.zero.getD k 0
def Logarithmic (i : ℕ) (z : Spec.Dy) (x : Both) : Prop := let T := scan.steps batch i; let m := scan.margins batch i; let r k := (Scan.stepRules.getD k []).on T
  (∀ s ∈ [m], s.laid.Hold x.W) ∧ x.Zero (r 0) ∧ x.Zero (r 1) ∧ x.Zero (r 2) ∧ x.Zero (r 3) ∧
  (Summed true m (scan.marginSum Z batch i z) x ∧ ∀ u ∈ (none : Option Spec.Dy), x.Nil (m.part "masked" - u)) ∧
  x.Nil (exactOfSteps i z 0) ∧ (∀ z ∈ Scan.soft.rules, x.Zero (z.on T)) ∧ True
omit [Setting] [Booked] S T K in
theorem point_marginSum (h : z.point = 133) : (scan.marginSum Z batch i z).point ≤ Bf16.scanMargin.point := by
  have a (a b : Spec.Dy) : (a + b).point = max a.point b.point ∧ (a - b).point = max a.point b.point ∧ (a * b).point = a.point + b.point := ⟨rfl, rfl, rfl⟩
  have b : (12102203 : Spec.Dy).point = 0 := rfl
  simp [Scan.marginSum, Scan.marginAt, Scan.argumentEx, Bf16.times, Bf16.first, Bf16.normedEx, Bf16.weights, Bf16.long, Bf16.Words.field, Bf16.scanMargin,
    Scan.heads', Spec.Dy.sums, Spec.Dy.sum, Spec.Dy.two, Spec.Dy.leaf, Spec.Dy.whole, a, b, h]
theorem Yields.stepLog {s} (F : Fields s stepFields true) (point : z.point = 133) (b : ∀ q ∈ stepGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => Based (scan.data batch) x.W ∧ n.Is i "norm1" "gain1" z x ∧ Onto x headDict s (scan.steps batch i) 0 0) (stepLog.V name n s) (fun _ => True)
      ([⟨.cell, i, "scan_margins"⟩] ++ (siteNames (scan.margins batch i) ++ [])) (Logarithmic i z) fun y x => Forms x headDict (scan.steps batch i) y Scan.logged := by
  let D : Dict := (scan.seat, margins) :: tokDict; let E : Dict := (Scan.which, [either]) :: headDict.take 2
  have V : headDict.Valid := Dict.valid _; have U : Dict.Valid D := Dict.valid _; have w : s.table.width = 245 := F.width
  refine .bind (.siteTable [scan.margins batch i] (scan.margins batch i).table (features := margins) (rows := tokens.tail) (j1 := []) U spells_on
    (covers_of (by simp [tokens, position_eq])) Names.bare nofun ⟨rfl, fun _ => rfl, by simp [Scan.margins, Bf16.site, Bf16.entries]⟩) (fun _ _ => trivial) ?_
  rintro _ (_ | ⟨h, ⟨⟩⟩); rename_i m
  refine .closeAfter (.statesOf V (F.at _ 0 30) F.good (by omega) (up := 0) (down := 0) rfl (fun _ k => k.1.2.2) fun piece _ hp =>
    .statesOf V (F.at _ 30 12) F.good (by omega) (up := 0) (down := 0) rfl (fun _ k => k.1.2.2) fun power _ hw => ?_)
  extract_lets first last width
  refine .entry V _ F.good (fun x k => List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ =>
    ⟨(hw x k).among _, (hp x k).among _⟩))) (.entry V _ F.good (fun x k => .cons ⟨(((hp x k).among _).add ((hp x k).among _)).congr fun _ _ _ => ?_,
      k.1.2.2.field F _ _ _⟩ .nil) ?_)
  · simp [Bf16.among, Spec.Lin.pick, Spec.Lin.val_weighed, sum_range_succ]; ring
  refine .reading (b _ (.head _)) fun step _ _ => .reading (b _ (.tail _ (.head _))) fun bias _ _ =>
    .made (makes_numbers Names.bare (by simp) (by decide)) fun a ha => .made (makes_numbers Names.bare (by simp) (by decide)) fun c hc =>
    .made (makes_mapOf' (B := margins) Names.bare) fun y ⟨hy, len, _⟩ => .made (makes_numbers Names.bare (by simp) (by decide)) fun d hd => ?_
  refine .bind (.equals h (scan.marginSum Z batch i z) (point_marginSum point) none nofun fun x k => ⟨k.1.1.2 _ (.head _), ?_, .none⟩) (fun _ => id)
    fun _ _ => .made (makes_marking (A := margins) Names.bare) fun up hu => .exact (Dict.valid tokDict) _ (fun x k => ?_) (.curve V Scan.soft (f := 64) F (F.at _ 42 22) (w ▸ by decide +kernel) ⟨rfl, rfl⟩
      (fun x k => ⟨k.1.1.1.1.2.2, hp x k.1.1.1⟩) fun q hq => .pure trivial fun x k =>
      ((hq x k).add ((Is.two (k := 20)).mul (hw x k.1.1.1).state)).congr fun _ _ _ => by simp [Scan.logged])
  · obtain ⟨⟨k, u⟩, v⟩ := k
    have sub : headDict ⊆ E ++ D := by unfold E D; simp only [List.take]; amid
    have P := fun f g e => ((hp x k).pick g (f := f) e).equals.mono sub; have A := fun g => ((hp x k).among g).equals.mono sub
    have W := ((hw x k).pick (2 ^ ·) (f := (2 ^ ·))).equals.mono sub; have m : (Scan.which, [either]) ∈ E ++ D := .head _
    have t := (Equals.sum _ ((k.1.2.1.tensor.mono (E := (Bf16.Frame.d Z, channels) :: (E ++ D)) (by unfold E D; simp only [List.take]; amid)).mul
      (u.equals (ixs := Nemotron.each scan.heads' ++ Nemotron.each [Bf16.Frame.d Z]) (.one (by simp [E]) (.one (by simp [E]) (.one (.head _) .nil))))) (by unfold E D; exact Dict.valid (_ :: ([_, _, _] ++ _)))).add
      (v.equals (ixs := Nemotron.each scan.heads') (.one (by simp [E]) (.one (by simp [E]) .nil)))
    refine .sums E (.congr (.mul (g := (scan.marginAt Z batch i z).val x.W) (Is.shows hy (g := (Spec.Ex.tie (radix (E.map (·.1))) (var scan.seat)).val x.W) fun η e m => ?_).equals
      ((((hd.either m).mul (((t.mul .ofNat).mul .two).sub (((((P _ (Scan.bases.getD · 0) fun _ => by simp).mul .two).add
        ((k.1.2.2.field F _ 42 22).equals.mono sub)).mul W).mul .two))).add (((ha.either m).mul ((A _).mul .two)).add ((hc.either m).mul
        (((W.sub ((A _).mul .ofNat)).mul .two).add ((A _).mul .two))))).congr fun _ _ _ => ?_)) fun _ _ _ => by rw [Dy.val_mul, Dy.val_whole]; rfl) (by unfold E D; exact Dict.valid ([_, _, _] ++ _)) (by simp [E, Dict.axes, scanHeads])
    · have lt := index_lt (A := either :: scanHeads) m.range (hy.proper.of_sub (List.nodup_append.1 hy.proper.1).1 (List.subset_append_left ..)).volume_pos
      rw [← len, List.length_range] at lt
      have := (m.radix (E := E) (List.subset_append_left ..)).1; rw [show E.axes = either :: scanHeads by simp [E, Dict.axes, scanHeads]] at this
      simp [this, lt, m.get (v := scan.seat) (A := margins) (by simp [D]), eq_comm, margins]
    · have this β : (Bf16.among 0 30 (· = 30)).val β = β 29 := by simp [Bf16.among, Spec.Lin.pick, Spec.Lin.val_weighed]
      simp [Scan.marginAt, Scan.argumentEx, Bf16.times, Bf16.first, Bf16.weights, Bf16.long, this, -List.getD_eq_getElem?_getD,
        show Scan.soft.of Scan.bases = .pick 0 30 (Scan.bases.getD · 0) from rfl]
      split_ifs <;> ring
  · replace k := k.1.1.1
    exact (Is.sum _ ((hu.known (v := scan.seat) 15 rfl (.head _) (fun _ _ => by simp [Scan.truth]; rfl) k.1.1).mul
      (h.same.1.symm ▸ h.form (f := (scan.margins batch i).entry.zero) (k.2 _ (.head _)) (by simp [Bf16.Entry.forms]))) U).equals.congr fun _ _ _ => by simp [exactOfSteps, Scan.worded, Bf16.exactly, h.same.1]; rfl
def Faded (i : ℕ) (z : Spec.Dy) (x : Both) : Prop := let T := scan.state batch i; let r k := (Scan.stateRules.getD k []).on T
  x.Zero (r 0) ∧ x.Zero (r 1) ∧ x.Zero (r 2) ∧ x.Nil (exactOfSteps i z 1) ∧ (∀ z ∈ Scan.fade.rules, x.Zero (z.on T)) ∧ True
theorem Yields.decay {k log} (F : Fields k curvedFields true) (b : ∀ q ∈ stepGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => Forms x headDict (scan.steps batch i) log Scan.logged ∧ Onto x headDict k (scan.state batch i) 0 97) (decay.V name log k) (fun _ => True)
      [] (Faded i z) fun y x => Is x headDict y ((Scan.decay.on (scan.state batch i)).val x.W) := by
  have V : headDict.Valid := Dict.valid _; have w : k.table.width = 238 := F.width
  refine .statesOf V (F.at _ 97 36) F.good (by omega) (up := 0) (down := 97) rfl (fun _ k => k.2) fun octave _ ho => ?_
  have full x u : Forms x headDict (scan.state batch i) (States.among.V octave (· = 36)) (.plane 35) := ((ho x u).among _).congr fun _ _ _ => by
    simp [Bf16.among, Spec.Lin.pick, Spec.Lin.val_weighed]
  refine .entry V _ F.good (fun x u => .cons ⟨((ho x u).among _).congr fun _ _ _ => ?_, u.2.field F _ _ _⟩ (.cons ⟨(Is.ofNat.sub (full x u)).congr fun _ _ _ => by simp,
    u.2.field F _ _ _⟩ .nil)) (.statesOf V (F.at _ 149 7) F.good (by omega) (up := 0) (down := 97) rfl (fun _ k => k.2) fun part _ hp => .reading (b _ (.tail _ (.tail _ (.head _)))) fun rate _ _ =>
    .exact V _ (fun x ⟨u, v⟩ => ?_) (.curve V Scan.fade (f := 173) F (F.at _ 156 17) (w ▸ by decide +kernel) ⟨rfl, rfl⟩ (fun x u => ⟨u.1.2, hp x u.1⟩) fun q hq =>
      .pure trivial fun x u => (((hq x u).mul ((ho x u.1).pick (fun j => if j % 36 = 0 then 0 else 2 ^ (j - 1)) fun j => by split <;> simp)).add
        ((full x u.1).mul (Is.ofNat.mul (Is.two (k := 48))))).congr fun _ _ _ => ?_))
  · simp [Bf16.among, Spec.Lin.pick, Spec.Lin.val_weighed, sum_range_succ]
  · exact ((u.1.equals.add ((Equals.sum _ (v.equals (ixs := Nemotron.each (scan.heads' ++ [Bf16.piece])) (.one (by simp) (.one (by simp) (.one (.head _) .nil))))
      (Dict.valid _)).mul .two)).sub (Forms.spelled (c := Scan.fade) (f := .pick 0 36 (· - 31) - .number 36 8 + .number 44 8) (hp x u)
      (((((ho x u).pick (· - 31)).sub (u.2.field F _ 36 8)).add (u.2.field F _ 44 8)).congr fun _ _ _ => by simp) (u.2.field F _ _ _)).equals).congr
      fun _ _ _ => by simp [exactOfSteps, Scan.worded, Bf16.exactly, Scan.summed]; rfl
  · have this β : (Spec.Lin.pick 0 36 fun j => if j % 36 = 0 then 0 else 2 ^ (j - 1)).val β =
        (Spec.Lin.pick 0 36 fun j => if j = 0 ∨ j = 36 then 0 else 2 ^ (j - 1)).val β := by
      simp only [Spec.Lin.pick, Spec.Lin.val_add, Spec.Lin.val_weighed]
      exact congrArg _ (sum_congr rfl fun k m => by rw [if_congr (Q := k + 1 = 0 ∨ k + 1 = 36) (by have := mem_range.1 m; omega) rfl rfl]; rfl)
    simp [this, Scan.decay, Bf16.Mix.never_val, Never.val, mul_comm]
theorem Yields.steps (point : z.point = 133) (b : ∀ q ∈ stepGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => (Based (Bf16.longData Z batch) x.W ∧ Based (scan.data batch) x.W) ∧ n.Is i "norm1" "gain1" z x) (steps.V name n) (fun _ => True)
      (stepNames i) (Paced i z) fun w x => w.Is i x := by
  have V : headDict.Valid := Dict.valid _
  have laid : Covers headGroups (tokens ++ scanHeads ++ []) := covers_of (by simp [tokens, position_eq, scanHeads])
  have ne : mark ≠ [] := by unfold mark; dsimp only; split <;> nofun
  have cut : mark.dropLast ++ [mark.getLast!] = mark := by rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast ne), List.dropLast_append_getLast]
  have e : scanHeads ++ edge :: mark.dropLast ++ [mark.getLast!] = scanHeads ++ edge :: mark := by rw [List.append_assoc, List.cons_append, cut]
  let c key : Spec.Cell := ⟨⟨.cell, i, key⟩, Nemotron.tok batch scan.heads'⟩; have p key : Spells headDict (c key).ixs headGroups := spells_heads fun _ => id
  refine .mono (.bitTable (c "scan_steps") V (p _) laid Names.bare fun s F _ => .bitTable (c "scan_curves") V (p _) laid Names.bare fun k G _ =>
    .bitTable (c "scan_state") V (p _) laid Names.bare fun d I _ => .bitTable (scan.marks batch i) (D := markDict) (g := headGroups ++ [[edge], mark]) (Dict.valid _)
      ((spells_heads (by amid)).append (.one (by simp) (.one (.head _) .nil))) (by rw [List.append_assoc tokens, e]; exact covers_of (by simp [tokens, position_eq, scanHeads]))
      (e ▸ Names.bare) fun marks J _ => .bind (.stepLog F point b) (fun x h => ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, Sits.onto_left h.1.1.1.2 F.width⟩) fun log _ =>
    .bind (.decay (z := z) G b) (fun x h => ⟨h.2, Sits.onto_left h.1.1.1.2 G.width⟩) fun decay _ =>
    .walk I J (fun x h => ⟨h.1.1.1.1.1.1.1.2, Sits.onto_right h.1.1.1.2, h.1.1.2, h.2⟩) fun y hy =>
    .statesOf V (F.at _ 183 62) F.good ⟨by decide, F.width.ge⟩ (up := 0) (down := 0) rfl (fun x h => Sits.onto_left (T := scan.steps batch i) h.1.1.1.1.1.2 F.width) fun octave _ ho =>
    .statesOf V (G.at _ 0 15) G.good ⟨by decide, G.width ▸ by decide⟩ (up := 245) (down := 0) rfl (fun x h => Sits.onto_right (T := scan.steps batch i) h.1.1.1.1.2) fun piece _ hp =>
    .rule V ((scan.walkRules batch i).getD 4 0) (fun x h => ?_)
    (.curve V Scan.up (f := 31) G (G.at _ 15 16) (G.width ▸ by decide +kernel) ⟨rfl, rfl⟩ (fun x h => ⟨Sits.onto_right h.1.1.1.1.2, hp x h⟩) fun up hu =>
    .curve V Scan.down (f := 64) G (G.at _ 15 16) (G.width ▸ by decide +kernel) ⟨rfl, rfl⟩ (fun x h => ⟨Sits.onto_right h.1.1.1.1.2, hp x h⟩) fun down hd =>
    .pure trivial fun x h => ?_)) (by simp [stepNames, c, Scan.marks]) fun x _ => ?_
  · exact ((h.1.2.add (hy x h).1).sub (Forms.spelled (c := Scan.up) (hp x h) ((ho x h).pick (· - 40))
      ((Sits.onto_right (T := scan.steps batch i) h.1.1.1.1.2).field G _ _ _))).congr fun _ _ _ => by simp [Scan.walkRules, Scan.raised]
  · have u {a f T} (n : ℕ) (q : Forms x headDict T a f) : Equals x headDict (Tensor.scaled.V (1 / 2 ^ n) a) (Spec.Dy.val x.W · ⟨f.on T, n⟩) :=
      have d : Dyad (1 / 2 ^ n) := by simpa using Dyad.two_zpow (-n)
      .of (q.has.scaled d) fun η e m => by rw [map_mul, Dya.rat_cast d, q.2 η e m, map_intCast, Spec.Dy.val, Bf16.Mix.ex_val]; ring
    refine ⟨u _ ?_, u _ ((ho x h).pick _), u _ (hu x h), u _ (hd x h), (hy x h).2⟩
    exact I.at "u" 96 20 ▸ (Sits.onto_right (T := scan.state batch i) h.1.1.1.2).run rfl (by
      rw [I.width]; simp [Mixed.curveFields, Scan.asking, List.range_succ]; omega)
  · have w : ((stateFields positions.size).map (·.2)).sum = (scan.state batch i).width := by
      simp [stateFields, Mixed.curveFields, Scan.asking, List.range_succ, ageBits_eq.1, Scan.state]; omega
    have l (t : Bf16.Mix.Spliced) r : (Scan.laid t r).Hold x.W ↔ (∀ a ∈ r, x.Zero (a.on t)) ∧ x.Bits (⟨t.a, t.ixs⟩, t.first + t.cut) ∧ x.Bits (⟨t.b, t.ixs⟩, t.width) := by
      simp [x.exact_iff, x.hold_iff, Scan.laid]
    have plain r : (Scan.plainly r).Hold x.W ↔ ∀ a ∈ r, x.Zero a := by simp [x.exact_iff, x.hold_iff, Scan.plainly]
    have marks : Spec.Both.Hold { plain := { bits := [(scan.marks batch i, 2)] } } x.W ↔ x.Bits (scan.marks batch i, 2) := by simp [x.exact_iff, x.hold_iff]
    unfold stateFields at w; rw [w]
    simp only [Paced, Walked, Logarithmic, Faded, Summed, Firms, exactOfSteps, Scan.worded, Scan.stepRules, Scan.stateRules, Scan.walkRules, l, plain, marks, rules_iff, exactly_iff,
      List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff, implies_true, and_true, Option.not_mem_none, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    exact ⟨fun ⟨a, b, c, d, ⟨e, f, g, h, k, ⟨l, m⟩, n, o⟩, ⟨p, q, r, s, t⟩, u, v, w, y, z, a', b', c', d', e', f', g', h', k', l'⟩ =>
      ⟨⟨⟨⟨f, g, h, k, f', g', o, k', l'⟩, a, b⟩, ⟨⟨p, q, r, u, v, w, z, t, y⟩, b, c⟩, d, ⟨a', c', d', e', h', b'⟩, ⟨e, l⟩, n, s⟩, m⟩,
      fun ⟨⟨⟨⟨f, g, h, k, f', g', o, k', l'⟩, a, b⟩, ⟨⟨p, q, r, u, v, w, z, t, y⟩, _, c⟩, d, ⟨a', c', d', e', h', b'⟩, ⟨e, l⟩, n, s⟩, m⟩ =>
      ⟨a, b, c, d, ⟨e, f, g, h, k, ⟨l, m⟩, n, o⟩, ⟨p, q, r, s, t⟩, u, v, w, y, z, a', b', c', d', e', f', g', h', k', l'⟩⟩
end Readable.Direct.Dy
