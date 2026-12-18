-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The heads of the family ints on requests of several chunks (KL.Reach.Int). -/
import Direct.MenuFarJoin
import Direct.MenuFarSums
import Direct.MenuInts
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open KL.Reach (Deal room atTop farLayer seg)
open KL.Reach.Int (halving)
open Nemotron (tok each earlier Axis.key Axis.keyspan)
open Llama (pA cA)
open KL.Sized (gA hA)
open KL.Menu (Depth)
@[reducible] def farReach : Menu.Reach := { Spec.Reach.far with }
attribute [local instance] IntsCut.cut farReach
variable [Setting] [Booked] [Depth] [O : Orderly] [M : Outline] [S : Classy room] [Deal] {L : Starts} {y : Both} {layer : String} {i l : ℕ} {C : Cells}
  {η : Place} {e : Env} {D : Dict}
instance : Name Menu.Far.heat "heat" := ⟨rfl, rfl, rfl⟩
instance : Name Far.segment "seg" := ⟨rfl, rfl, rfl⟩
instance : Stands Reach.heat [Menu.Far.heat] 203 := stands
instance : Stands seg [Far.segment] 214 := stands
instance {Z} [KindZone Z] : Z.Marks [Far.segment] := KindZone.marks _
include S in
theorem index_row (m : Match D η e) (s : (room.span, [span]) ∈ D ∧ (Spec.pos, [Model.pos]) ∈ D) : index position η = Nemotron.row room e ∧ Nemotron.row room e < 8192 :=
  ⟨by simp [S.position, index, m.axis _ _ s.1, m.axis _ _ s.2, Nemotron.row, show Model.pos.size = 32 from rfl], (Reach.place m.ok).2.2⟩
theorem chunk_seat (m : Match D η e) (s : onSlot ∈ D ∧ onCard ∈ D) : Far.chunk (index Far.seat η) = Deal.chunk (e room.card) (e room.slot) := by
  rw [Far.chunk, (index_seat' m s).1, (index_seat' m s).2]
omit S in
theorem Formless.sum {a A} (h : Formless a) : Formless (Tensor.summed.V a A) :=
  let ⟨s, m, k⟩ := h; ⟨_, List.mem_map_of_mem m, by simp [TermOf.spread.V, TermOf.confined.V, TermOf.renamed.V]; omega⟩
omit S in
theorem Formless.scaled {a b} (h : Formless b) (r : Tensor.reads.V a = []) : Tensor.form?.V (a * b) = none := by
  by_cases c : a.terms = []; swap; · exact (h.times c r).1.no.1
  refine Option.eq_none_iff_forall_ne_some.2 fun ⟨_, _⟩ k => ?_
  obtain ⟨_, -, z⟩ := form?_some k
  obtain ⟨_, _, _, ⟨x, y⟩ | ⟨x, y⟩, -⟩ | e := mul_cases a b; iterate 2 simp_all [h.no]
  have := congrArg (·.terms) (z.symm.trans e); simp [united, c] at this
theorem makes_warmth (ok : Deal.ok) : Makes Far.warmth.V fun a => ((Tensor.reads.V a = [] ∧ Formless a) ∧ a.axes ≠ []) ∧ ∀ y, Based Deal.data y.W →
    y.Reads ⟨.weight, 0, "words/warm"⟩ (.flat "model/ints/warm" [32]) →
    Is y (Seats.dict room) a ((Reach.byNext (Ints.weight 0 "words/warm" (each [Reach.heat]))).val y.W) := by
  unfold Far.warmth.V; simp only [bind_assoc, pure_bind]
  refine (showsOn_told (A := [Menu.Far.heat]) (Bare.sized Names.bare)).bind fun w hw => ?_
  have b : Bare (Far.seat ++ [Menu.Far.heat]) := Names.bare
  refine (makes_farMarks Names.bare).bind fun u0 p0 => (makes_farMap b).bind fun v0 q0 => (makes_farMarks Names.bare).bind fun u1 p1 => (makes_farMap b).bind fun v1 q1 => ?_
  have by' {v : Atom.V} {k} (le : k ≤ 1) (q : ∀ x D g, (∀ η e, Match D η e → g e = if index [Menu.Far.heat] η =
        ((List.range (Readable.volume Far.seat)).map (Far.chunk · + k)).getD (index Far.seat η) 0 then 1 else 0) → Is x D v g) y
      (r : y.Reads ⟨.weight, 0, "words/warm"⟩ (.flat "model/ints/warm" [32])) : Is y (Seats.dict room) (Tensor.summed.V (↑v * ↑w) [Menu.Far.heat]) fun e =>
        y.W ⟨.weight, 0, "words/warm"⟩ [Deal.chunk (e room.card) (e room.slot) + k] := by
    have t : Is y ((Reach.heat, [Menu.Far.heat]) :: Seats.dict room) w _ := (Zoned.told (Z := .everywhere) hw.2 r (.one (.head _) .nil) ⟨rfl, fun _ _ => rfl⟩
      fun _ _ _ k => ((Bare.unmasked Names.bare).bounds k).elim).1.is (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) ((hw.2.shows Names.bare).2 0).1.plain
    refine (((q y _ (fun e => if e Reach.heat = Deal.chunk (e room.card) (e room.slot) + k then 1 else 0) fun η e m => ?_).mul t).sum _ (Dict.valid _)).congr fun _ e m => ?_
    · rw [List.getD_eq_getElem _ _ (by simpa using index_lt m.range (by simp [Far.seat, far_axes])), List.getElem_map, List.getElem_range,
        chunk_seat m ⟨.tail _ (.head _), .tail _ (.tail _ (.head _))⟩, index_one, m.axis Reach.heat Menu.Far.heat]
    · have := Deal.chunk_lt (a := e room.card) (s := e room.slot) ok
      simp (disch := decide) only [Nemotron.update_other]; simp [show Deal.chunk (e room.card) (e room.slot) + k < 32 by omega]
  have s : (room.span, [span]) ∈ Seats.dict room ∧ (Spec.pos, [Model.pos]) ∈ Seats.dict room := ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩
  have all y r := ((p0.2 y _ (fun e => if Nemotron.row room e + 1 ≠ 8192 then 1 else 0) fun η e m => by simp [(index_row m s).1, far_axes]).mul (by' (by omega) q0.2 y r)).add
    ((p1.2 y _ (fun e => if Nemotron.row room e + 1 = 8192 then 1 else 0) fun η e m => by simp [(index_row m s).1, far_axes]).mul (by' le_rfl q1.2 y r))
  refine .pure ⟨?_, fun y d r => (all y r).congr fun η e m => ?_⟩
  · have ax : w.axes ≠ [] := by rw [hw.2.1.1.1.1]; nofun
    have part {u v : Atom.V} (p : u.reads = [] ∧ u.axes = position) (q : v.reads = [] ∧ v.axes = Far.seat ++ [Menu.Far.heat]) :=
      have f : Formless (Tensor.summed.V (↑v * ↑w) [Menu.Far.heat]) := .sum (.mul (.inr (Eqs.no_number ax)) (.inr (Eqs.no_number (q.2 ▸ nofun)))
        ⟨_, .head _, nofun⟩ rfl rfl ⟨_, .head _, nofun⟩)
      And.intro (public_mul (public_atom p.1) (public_summed (public_mul (public_atom q.1) (public_atom hw.2.1.2) ⟨.inr (Eqs.no_number ax),
        .inr (Eqs.no_number (q.2 ▸ nofun))⟩)) ⟨.inr f.no.2, .inl f.no.1⟩) (f.times (a := u) nofun (public_atom p.1)).1
    have a := part p0.1 q0.1; have b := part p1.1 q1.1
    exact ⟨⟨public_add a.1 b.1 ⟨.inl a.2.no.1, .inl b.2.no.1⟩, b.2.add.1⟩, List.ne_nil_of_mem (a := Model.pos)
      (mem_add.2 (.inl (mem_mul.2 (.inl (by show _ ∈ u0.axes; simp [p0.1.2, position])))))⟩
  have := (index_row m s).2; have := Deal.chunk_lt (a := e room.card) (s := e room.slot) ok
  rw [Deal.val_byNext ok d m.ok]; unfold Deal.time
  by_cases c : Nemotron.row room e + 1 = 8192
  · rw [show _ / 8192 % 32 = Deal.chunk (e room.card) (e room.slot) + 1 by omega]; simp [c, Ints.weight]
  · rw [show _ / 8192 % 32 = Deal.chunk (e room.card) (e room.slot) by omega]; simp [c, Ints.weight]
def farStored (n : Nm) : Bool := n.kind = .cell ∧ n.key ∈ Sized.stores ++ Reach.Int.joinStores
abbrev farMasks (i : ℕ) : Masks := Reach.Int.beneath Reach.Int.farMasks (Sized.switch i "far")
def nearKeys := ["row_top", "near/tops", "near/top", "scores", "coarse", "fine", "P", "near/total", "near/mix"]
def pieceKeys := ["far/tops", "far/top", "far/k", "far/v", "far/scores", "far/coarse", "far/fine", "far/P", "far/total", "far/mix"]
def farHeads (C : Cells) : HeadRules where
  stored := farStored
  names i := (["q/sum", "k/sum", "queries", "keys", "q", "k", "v", "heads"] ++ nearKeys).map (⟨.cell, i, ·⟩) ++
    (((List.range Deal.pieces).flatMap fun l => pieceKeys.map (⟨.cell, farLayer i l, ·⟩)) ++ ["mix", "o", "o/value", "o/rest"].map (⟨.cell, i, ·⟩))
  tabs i := IntsCut.farTables i C
  rules i := IntsCut.farRules i C
  more i := [(farMasks i, Reach.Int.farTables C i, Reach.Int.farAll C i)]
  usual _ _ m := decide_eq_true ⟨rfl, List.mem_append_left _ m⟩
theorem farHeads_kinds : (farHeads C).kinds room = (IntsCut.farKinds · C) := rfl
/-- What far heads read. -/
structure FarReads (L : Starts) (y : Both) : Prop where
  (words : IntsWording y) (tiles : HasTiles room L y) (deal : Based Deal.data y.W)
/-- These variables have no mask, or are among us. -/
def unmaskedBut (K : Masks) (vs us : List Var) : Bool := vs.all fun v => (K.find v).isNone || us.contains v
theorem unmaskedBut_iff {K vs us} : unmaskedBut K vs us ↔ ∀ v ∈ vs, K.find v = none ∨ v ∈ us := by simp [unmaskedBut]
theorem Exactly.eval {K vs} (h : (unmaskedBut K vs D.vars && unmaskedBut K D.vars vs) = true) : Exactly K D vs := fun v n =>
  have := Bool.and_eq_true_iff.1 h; ⟨fun m => (unmaskedBut_iff.1 this.1 v m).resolve_left n, fun m => (unmaskedBut_iff.1 this.2 v m).resolve_left n⟩
theorem Exactly.more {K us vs ws} (h : Exactly K D us) (h' : Exactly K D ws) (s : vs ⊆ ws) : Exactly K D (us ++ vs) := fun v n =>
  List.mem_append.trans ⟨fun m => m.elim (h v n).1 fun m => (h' v n).1 (s m), fun m => .inl ((h v n).2 m)⟩
theorem Fit'.wider {K Z E vs names} [KindZone Z] (h : Fit' K Z y E) (G : Dict) [x : Listed G vs names] (no : G.vars.all fun v => (K.find v).isNone)
    (free : ∀ s ∈ limited, stem s ∉ names.map stem := by decide +kernel) : Fit' K Z y (E ++ G) := have := x.names
  ⟨h.1, List.forall_mem_append.2 ⟨h.2, fun q m => by
    rw [Masks.masked_none (by simpa using List.all_eq_true.1 no _ (List.mem_map_of_mem m))]
    exact Gate.free fun u k => KindZone.all G.axes free u (List.mem_flatMap.2 ⟨q, m, k⟩)⟩⟩
theorem Dict.off (D : Dict) {vs names k} [x : Listed D vs names] (B) [Names B k] (h : ((names ++ k).map stem).Nodup := by decide +kernel) : ∀ u ∈ D.axes, u ∉ B :=
  have := x.names; Names.disjoint _ B h
/-- By computation. -/
macro "evals" : tactic => `(tactic| first | computes | exact of_decide_eq_true (by computes))
abbrev blockMasks (i : ℕ) : Masks := wholeBy farStored (i + 1)
instance : Usual (blockMasks i) := usual_whole (fun _ _ m => decide_eq_true ⟨rfl, List.mem_append_left _ m⟩) _
instance : Usual (farMasks i) := { lacks := by unfold Masks.Lacks; evals, closed := rfl, stored _ _ m := decide_eq_true ⟨rfl, List.mem_append_left _ m⟩ }
variable {H : Known} {x : Site.V} {q k v top part seen : Atom.V} {boost : Tensor.V}
/-- What the segments read. -/
structure JoinReads (L : Starts) (i : ℕ) (A : Axes) (x : Site.V) (q k v top : Atom.V) (boost : Tensor.V) (y : Both) : Prop where
  reads : FarReads L y
  q : NamedOn y ⟨.cell, i, "q"⟩ (entryGroups room intsQueries) (A ++ x.toAxles.queries) q
  k : NamedOn y ⟨.cell, i, "k"⟩ (entryGroups room intsKeys) (A ++ x.toAxles.keys) k
  v : NamedOn y ⟨.cell, i, "v"⟩ (entryGroups room intsKeys) (A ++ x.toAxles.keys) v
  top : NamedOn y ⟨.cell, i, "row_top"⟩ (Seats.groups room ++ intsQueries.map (·.2)) (A ++ x.toAxles.query :: x.toAxles.heads) top
  boost : Is y [] boost ((Ints.wordOf i "words/boost").val y.W)
def Totals' (Z : Zone) (r : Tensor.V × Tensor.V × Tensor.V) (a b c : Spec.Ex) (y : Both) : Prop :=
  Eqs Z y (headsOn room intsQueries) r.1 (a.val y.W) ∧ Eqs Z y (headsOn room intsQueries) r.2.1 (b.val y.W) ∧ Eqs Z y (entriesOn room intsQueries) r.2.2 (c.val y.W)
def Axed (r : Tensor.V × Tensor.V × Tensor.V) : Prop := r.1.axes ≠ [] ∧ r.2.1.axes ≠ [] ∧ r.2.2.axes ≠ []
abbrev keyed : Dict := (Axis.keyspan room, [keySpan]) :: (Axis.key, [Model.key]) :: onSlot :: onCard :: (intsKeys ++ inOneHead)
abbrev offSlot : Dict := [onCard, (room.span, [span]), (Spec.pos, [Model.pos])]
abbrev farRest : Dict := onSlot :: onCard :: (Spec.pos, [Model.pos]) :: intsQueries
abbrev farSeats : Dict := (room.span, [row]) :: farRest
theorem seats_room : Seats.dict room = tokDict room := rfl
macro "in_dicts" : tactic => `(tactic| (intro _ m; simp +zetaDelta only [seats_room, tokDict, tilesOn, headsOn, entriesOn, scoreSeats, keyed, intsQueries, intsKeys, inOneHead, FarPieced.keysOn,
  inPiece, onSlot, onCard, farSeats, farRest, offSlot, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m ⊢; clear * - m; tauto))
instance {Z : Zone} {A : Axles} [KindZone Z] [Z.Marks A.heads] : Z.Marks A.keys := by unfold Axles.keys; infer_instance
instance {Z : Zone} {A : Axles} [KindZone Z] [Z.Marks [A.query]] [Z.Marks A.heads] : Z.Marks A.queries := by unfold Axles.queries; infer_instance
theorem FieldsOn.placed {Z : Zone} {m t fields h A g} [Kinded Z m] [Z.Marks A] (F : FieldsOn t fields h) (p : (Grid.sized.V t).Perm A) (s : m.slot ∈ A)
    (q : (Readable.bare A).Perm D.axes) (r : D.axes.Perm (List.flatten g)) : Z.Spans D (Grid.sized.V t) ∧ Covers g (Grid.axes.V t) :=
  have : Z.Marks (Grid.sized.V t) := .sub p.subset; have e := (F.axes ▸ p.map _ : (Grid.axes.V t).Perm _).trans (q.trans r)
  ⟨Zone.spans_perm ((Kinded.switched (m := m)).mono (by simpa using p.symm.subset s)) ((p.map _).trans q),
    e.nodup_iff.1 F.fair.axes.1, e.symm.subset, fun _ k _ => e.subset k⟩
macro "by_count" : tactic => `(tactic| (simp +zetaDelta [Dict.axes, List.perm_iff_count, List.count_cons]; try omega))
theorem last_gap' {t G h} (F : FieldsOn t (cellFields C G) h) (p : 0 < G) : (Tensor.bits.V (Grid.field.V t "gap")).getLast! = t.run (G - 1) 1 ∧ G ≤ t.table.width := by
  have w : G ≤ t.table.width := by simp [F.width, cellFields]
  obtain ⟨j, rfl⟩ : ∃ j, G = j + 1 := ⟨G - 1, by omega⟩
  rw [show Grid.field.V t "gap" = t.run 0 (j + 1) from F.field _, bits_run (by omega), List.range_succ, List.map_append, List.map_singleton,
    List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some]; simpa
theorem fair_cells (fair : Reach.Int.fair C) : C.ok 36 ∧ C.ok 35 ∧ C.cell ≤ 30 := by
  obtain ⟨-, -, a, b, -⟩ := of_decide_eq_true fair
  exact ⟨(of_decide_eq_true (Reach.Int.fair_ok fair).1.1).1, (of_decide_eq_true a).1, b⟩
variable [Y : LayerNo layer i]
local notation "ZB" => intsZone layer "block"
local notation "KB" => blockMasks i
theorem zoned_asKey {n} {T} [Zone.Marks ZB (T ++ x.toAxles.keys)] [u : HeadVars ZB KB x.toAxles intsQueries intsKeys] (t : Readable.bare T = tokens)
    (h : NamedOn y n (entryGroups room intsKeys) (T ++ x.toAxles.keys) k) :
    Zoned ZB y keyed (Tensor.rename.V k position [keySpan, Model.key]) ((Spec.Ex.leaf n (earlier room [hA, pA, cA])).val y.W) := by
  have sp : Spells ([(Axis.keyspan room, [span]), (Axis.key, [Model.pos])] ++ onSlot :: onCard :: (intsKeys ++ inOneHead)) (earlier room [hA, pA, cA])
      (entryGroups room intsKeys) :=
    .append (g := [[card], [slot], position]) (S.position ▸ .one (by simp) (.one (by simp) (.two (A := [span]) (B := [Model.pos]) (by simp) (by simp) .nil)))
      (spells_each (intsKeys ++ inOneHead) rfl (by in_dict))
  have := Names.nodup [span, Model.pos]
  rw [S.position]
  refine (h.on sp (Zone.lights fun w m => .inl ?_)).renameTo (G' := [_, _]) (by simp [far_axes, Model.pos, Model.key, axis]) (Dict.off _ _) ?_
  · rw [bare_append, t, tokens, S.position] at m; have := u.given.perm.subset (a := w); simp [Dict.axes, Axles.keys] at m this ⊢; tauto
  · simp at this; simp [newName, List.lookup_cons, beq_false_of_ne (Ne.symm this)]
theorem Does.nearPiece [Kinded ZB x.m] [u : HeadVars ZB KB x.toAxles intsQueries intsKeys] (fair : Reach.Int.fair C)
    (few : C.rule.length ≤ C.size + C.pins ∧ C.coarse ≠ [] ∧ C.high ≠ []) (P : Commons room L x.toCommon)
    (known : ∀ y, H y → JoinReads L (i + 1) x.m.tokens x q k v top boost y ∧
      Is y [onSlot, onCard, (Axis.keyspan room, [keySpan]), (seg, [Far.segment])] part (Reach.keyPart.val y.W) ∧
      Is y [onSlot, onCard, (room.span, [span]), (seg, [Far.segment])] seen (Reach.rowSees.val y.W)) :
    let asKey a := Tensor.rename.V a position [keySpan, Model.key]; let parted := x.toCommon.tiles * part; let t := Reach.Int.nearTops (i + 1)
    Does (Far.joined.V x C ⟨"near", id, (Tensor.summed.V · [Far.segment]), id⟩ [Far.segment] seen top (Pure.pure (asKey k, asKey v))
      (Site.scoreTable.V x "scores" fold (Integer.cellFields C 36)) (fun top k t gap =>
        let under := Tensor.summed.V (parted * top) [span, keySpan, Far.segment]; let last := (Tensor.bits.V (Grid.field.V t "gap")).getLast!
        Grid.rule.V t (under - x.toCommon.later * under - boost * Tensor.summed.V (x.toCommon.tiles * q * k) (span :: keySpan :: pair :: coordinate) -
          (gap - (2 ^ 35 + Site.bound.V + 2 ^ C.cell * ↑C.units.length + 1) * last)) >>= fun _ => Grid.rule.V t (last - x.toCommon.later))
      fun a => Tensor.summed.V (parted * a) [row, fold, keySpan, Model.key]) fun r l => ((∀ v ∈ l, v.Inside) ∧ Axed r) ∧
      Tells H l (nearKeys.tail.map (⟨.cell, i + 1, ·⟩)) (fun y => Dimmed KB y (Reach.Int.nearTable C (i + 1)).own ∧ Dimmed KB y (Reach.Int.nearRules C (i + 1)))
        [Masks.tab KB (Reach.Int.nearTable C (i + 1))] (Totals' ZB r (.sum seg (atTop halving (Reach.Int.past C) t))
          (.sum seg (Reach.weighed halving t * held (i + 1) "near/total" Reach.Int.parted))
          (.sum seg (Reach.weighed halving t * held (i + 1) "near/mix" (Reach.Int.parted [pA, cA])))) := by
  intro asKey parted t
  let n key : Nm := ⟨.cell, i + 1, key⟩; let c := Reach.Int.nearCell (i + 1); let F := KL.Menu.fold room
  let E : Dict := (seg, [Far.segment]) :: intsQueries; let D := tilesOn room intsQueries
  let under := (Spec.triangle room * (Reach.keyPart * held (i + 1) "near/top" Reach.Int.parted)).sums [room.span, Axis.keyspan room, seg]
  have ex : Exactly KB D (Spec.varsOf c.ixs) := .eval (by evals)
  have sp : Spells D c.ixs (scoreGroups intsQueries) := by repeat first | exact .nil | refine .one (by simp [D]) ?_
  have tiles y (h : H y) := (P.tiles.2 y (known y h).1.reads.tiles).on (Z := ZB)
  have later y (h : H y) := ((P.later.2 y (known y h).1.reads.tiles).on (Z := ZB)).mono (E := D) (by in_dicts)
  have parts y (h : H y) := (known y h).2.1.on (Z := ZB)
  have fit y (h : H y) : Fit' KB ZB y intsQueries := (fit_intsWhole (known y h).1.reads.words).mono (by in_dicts)
  have tok : Readable.bare x.m.tokens = tokens := Inner.tokens (Z := ZB)
  refine (Does.joined ZB KB x E (D := D) (H := H) (R' := fun _ => True) (names' := [])
    (zs := [under - Spec.later room * under - Sized.scoreOf room (i + 1) - (C.argument 36 c - .num (Reach.Int.near C).ceiling * c.plane 35), c.plane 35 - Spec.later room])
    (known := fun r y => Zoned ZB y keyed r.1 ((held (i + 1) "k" (earlier room [hA, pA, cA])).val y.W) ∧ Zoned ZB y keyed r.2 ((held (i + 1) "v" (earlier room [hA, pA, cA])).val y.W))
    ⟨n "near/tops", n "near/top", n "near/total", n "near/mix", n "coarse", n "fine", n "P", c⟩ Reach.Int.inPart (Reach.Int.rowTop (i + 1)) Reach.rowSees
    (held (i + 1) "v" (earlier room [hA, pA, cA])) ⟨(fair_cells fair).1, (fair_cells fair).2.2⟩ few ⟨Dict.valid _, Dict.valid _, Dict.valid _⟩ (by unfold Masks.Lacks; evals)
    (by rw [bare_append, ← u.axes.1]; rfl) (by evals) (by evals) sp ⟨ex, by evals⟩ (by evals) (by evals) rfl ?_ (fun y h => ⟨?_, ?_, ?_, ?_⟩)
    (.pure ⟨nofun, .nil fun y h => ⟨zoned_asKey tok (known y h).1.k, zoned_asKey tok (known y h).1.v⟩⟩)
    ((Does.scoreTableOn room ZB KB x _ _).mono fun t l ⟨a, b, p⟩ => ⟨a, b, b.placed (m := x.m) p (by simp) ?_ (by by_count)⟩) (fun a r t gap T => ?_) fun y a z h w s => ⟨?_, fun r o => ?_⟩).mono ?_
  · exact List.forall_mem_cons.2 ⟨⟨.sub rfl, .more (.eval (by evals)) ex (Planar.free (c := c) (z := _ - _ * _) (by simp [Planar.cells]))⟩,
      List.forall_mem_singleton.2 ⟨.sub (by evals), .eval (by evals)⟩⟩
  · exact ((fit y h).wider ((seg, [Far.segment]) :: Seats.dict room) (by evals)).mono (by in_dicts)
  · exact (fit y h).wider (scoreSeats room) (by evals)
  · exact (known y h).2.2.on.mono (by in_dicts)
  · exact (known y h).1.top.on (spells_with intsQueries rfl (by in_dicts)) (lights_tokens fun w m => .inl (by rw [← u.axes.1] at m; simp [E, Dict.axes] at m ⊢; tauto))
  · refine .one .own fun _ _ => .last (.one .own fun _ _ => .pure ⟨[_, _], rfl, .cons (fun y h o p s g => ?_) (.cons (fun y h o p s g => ?_) .nil)⟩) <;>
      rw [(last_gap' T (by omega)).1] <;> have last := Zoned.ofPlane s (k := 35) (last_gap' T (by omega)).2 <;> have := later y h
    · have U := (((tiles y h).mono (by in_dicts)).mul ((parts y h).mono (by in_dicts)) |>.mul (p.mono (by in_dicts))).sumFree
        [(room.span, [span]), (Axis.keyspan room, [keySpan]), (seg, [Far.segment])] (D := D) (A := [span, keySpan, Far.segment]) (Dict.valid _)
      have Q := (known y h).1.q.on (Z := ZB) (spells_with (intsQueries ++ inOneHead) rfl fun _ => id) (lights_tokens fun w m => .inl
        (Dict.axes_mono (List.subset_append_left ..) (u.asks.perm.subset m)))
      have W := (((tiles y h).mono (by in_dicts)).mul (Q.mono (by in_dicts)) |>.mul (o.1.mono (by in_dicts))).sumFree
        [(room.span, [span]), (Axis.keyspan room, [keySpan]), (pA, [pair]), (cA, coordinate)] (D := D) (A := span :: keySpan :: pair :: coordinate) (Dict.valid _) (by simp [Dict.axes])
      replace U := U.congr (g := under.val y.W) fun _ _ _ _ => by simp only [under, Spec.val_sums, mul_assoc]; rfl
      have B := ((known y h).1.boost.on (Z := ZB)).mono (E := D) (List.nil_subset _)
      unfold Site.bound.V
      refine (Zoned.congr (by lit) fun _ e _ _ => ?_).1
      rw [show Masks.sums KB _ = under - Spec.later room * under - Sized.scoreOf room (i + 1) - (Masks.sums KB (C.argument 36 c) -
        .num (Reach.Int.near C).ceiling * c.plane 35) by computes, Planar.cells.1.sums]
      simp only [Sized.scoreOf, Ex.val_sub, Ex.val_mul, Spec.val_sums]
      refine congrArg₂ (· - ·) rfl ?_
      simp [Reach.Int.near, Llama.soft]
    · rw [show Masks.sums KB _ = c.plane 35 - Spec.later room by computes]; exact ((last.sub this).congr fun _ _ _ _ => (Ex.val_sub ..).symm).1
  · refine ((((tiles y h).mono (by in_dicts)).mul ((parts y h).mono (by in_dicts)) |>.mul (w.mono (by in_dicts))).sumFree
      [(tileVar room, [row, fold]), (Axis.keyspan room, [keySpan]), (Axis.key, [Model.key])] (Dict.valid _)).congr fun _ e _ _ => ?_
    rw [show Masks.sums KB _ = Reach.Int.inPart (Masks.sums KB z) by computes, s]; simp only [Reach.Int.inPart, Spec.val_sums, mul_assoc]; rfl
  · refine ((((tiles y h).mono (by in_dicts)).mul ((parts y h).mono (by in_dicts)) |>.mul ((w.mono (by in_dicts)).mul (o.2.mono (by in_dicts)))).sumFree
      [(tileVar room, [row, fold]), (Axis.keyspan room, [keySpan]), (Axis.key, [Model.key])] (Dict.valid _)).congr fun _ e _ _ => ?_
    rw [show Masks.sums KB _ = Reach.Int.inPart (Masks.sums KB z * _) by computes, s]; simp only [Reach.Int.inPart, Spec.val_sums, mul_assoc]; rfl
  · rintro _ l ⟨ins, a, a', a'', rfl, ⟨-, ax⟩, T⟩
    have ne b (m : b ∈ [a, a', a'']) : (Tensor.summed.V b [Far.segment]).axes ≠ [] :=
      List.ne_nil_of_mem ((mem_summed Names.bare).2 ⟨ax b m, Names.disjoint [card] _ (by decide +kernel) _ (.head _)⟩)
    refine ⟨⟨ins, ne _ (by simp), ne _ (by simp), ne _ (by simp)⟩, ⟨T.1.mono (fun _ => id) .rfl (fun _ _ => and_iff_right trivial) fun _ => id, fun y h => ?_⟩⟩
    obtain ⟨p, q, r⟩ := T.2 y h
    exact ⟨(p.1.sumFree [_] (D := headsOn room intsQueries) (Dict.valid _)).1, (q.1.sumFree [_] (D := headsOn room intsQueries) (Dict.valid _)).1,
      (r.1.sumFree [_] (D := entriesOn room intsQueries) (Dict.valid _)).1⟩
  · rw [show ∀ A, card :: x.m.slot :: row :: fold :: Model.pos :: Model.key :: A = ([card] ++ [x.m.slot] ++ [row, fold, Model.pos, Model.key]) ++ A from fun _ => rfl,
      bare_append, ← u.axes.1, bare_append, bare_append, bare_eq (A := [card]) Names.bare, bare_eq (A := [row, fold, Model.pos, Model.key]) Names.bare,
      show Readable.bare [x.m.slot] = [slot] from congrArg (· :: []) (Inner.bare ZB)]
    by_count
local notation "ZF" => intsZone layer "far"
local notation "KF" => farMasks (i + 1)
omit Y in
theorem Does.gatheredOn {Z : Zone} {p : Far.Piece.V} {m a A} (n g) [Z.Marks ([card, m.slot, Far.farFold, Model.key] ++ A)] :
    Does (StateT.lift (Far.Piece.gathered.V p m a A)) fun b l => ∃ u : Atom.V, b = u ∧ l = [.kept u n g] ∧
      Stores u ([card, m.slot, Far.farFold, Model.key] ++ A) (p.keys (Tensor.rename.V a [Model.pos] [Model.key])) :=
  (Does.storedOn n g (Zone.Marks.sized Z).1.1).bind (k := fun u : Atom.V => Pure.pure (u : Tensor.V)) fun u _ h => .pure ⟨u, rfl, (List.append_nil _).trans h.1, h.2⟩
theorem Does.farPiece {m p} [Kinded ZF x.m] [Inner ZF m] [u : HeadVars ZF KF x.toAxles intsQueries intsKeys] (fair : Reach.Int.fair C) (far : Depth.far)
    (few : C.rule.length ≤ C.size + C.pins ∧ C.coarse ≠ [] ∧ C.high ≠ []) (ok : Deal.ok) (lt : l < Deal.pieces) (P : FarPieced l p) (nest : Zone.up ZF → Zone.up ZB)
    (known : ∀ y, H y → JoinReads L (i + 1) m.tokens x q k v top boost y) :
    let j := farLayer (i + 1) l; let t := Reach.Int.farTops (i + 1) l; let by' z := Sized.switch (i + 1) "far" * Reach.given l z
    Does (Far.joined.V x C p [] 1 top (StateT.lift (Far.Piece.gathered.V p x.m k x.toAxles.keys) >>= fun a =>
        StateT.lift (Far.Piece.gathered.V p x.m v x.toAxles.keys) >>= fun b => Pure.pure (a, b))
      (Site.scoreTable.V x s!"{p.name}/scores" Far.farFold (Integer.cellFields C 35)) (fun top k t gap =>
        Grid.rule.V t (Far.down.V top - boost * Tensor.summed.V (Far.down.V (p.asked q) * k) (pair :: coordinate) - gap)) Far.up.V)
      fun r log => ((∀ v ∈ log, v.Inside) ∧ Axed r ∧ Formless r.1) ∧
      Tells H log (pieceKeys.map (⟨.cell, j, ·⟩)) (fun y => Dimmed KF y (Reach.Int.farRules C (i + 1) l)) [Masks.tab KF (Reach.Int.farTable C (i + 1) l)]
        (Totals' ZB r (by' (atTop halving (Reach.Int.past C) t)) (by' (Reach.weighed halving t * held j "far/total" Reach.Int.laced))
          (by' (Reach.weighed halving t * held j "far/mix" (Reach.Int.laced [pA, cA])))) := by
  intro j t by'
  let n key : Nm := ⟨.cell, j, key⟩; let c := Reach.Int.farCell (i + 1) l; let D := inPiece ++ farSeats
  let G := FarPieced.keysOn (intsKeys ++ inOneHead); let A := [card, x.m.slot, Far.farFold, Model.key] ++ x.toAxles.keys
  let g : List Axes := [[card], [slot], [row], [Far.farFold], [Model.pos], Readable.bare [boundedOf "query" 16], Readable.bare Direct.intsHeads, [Model.key]]
  let g' : List Axes := [[card], [slot], [Far.farFold], [Model.key], Readable.bare Direct.intsHeads, [pair], coordinate]
  let ixs := each [room.card, room.slot, Reach.fold, Axis.key, hA, pA, cA]
  let N : Segment := ⟨n "far/tops", n "far/top", n "far/total", n "far/mix", n "far/coarse", n "far/fine", n "far/P", c⟩
  have ex : Exactly KF D (Spec.varsOf c.ixs) := .eval (by evals)
  have sp : Spells D c.ixs g := by repeat first | exact .nil | refine .one (by simp [D]) ?_
  have sp' : Spells G ixs g' := by repeat first | exact .nil | refine .one (by simp [G]) ?_
  have sw y (h : H y) e : (Sized.switch (i + 1) "far").val y.W e = if Up layer "ints" "far" then 1 else 0 := by
    simpa [Sized.switch, KL.Menu.word, Ints.weight] using (known y h).reads.words.switch (layer := layer) (family := "ints") (kind := "far") e
      ⟨_, .tail _ (.head _), rfl, by simp [far]⟩
  have fit y (h : H y) : Fit' KF ZF y intsQueries :=
    (Fit'.cons ⟨fun e _ => sw y h e, fun _ m => absurd m List.not_mem_nil⟩ (known y h).reads.words.gate_heads.masked).cons (known y h).reads.words.gate_query.masked
  have tok : Readable.bare m.tokens = tokens := Inner.tokens (Z := ZF)
  have sl : Readable.bare [x.m.slot] = [slot] := congrArg (· :: []) (Inner.bare ZF)
  have bA : (Readable.bare A).Perm G.axes := by
    rw [show A = [card] ++ [x.m.slot] ++ [Far.farFold, Model.key] ++ x.toAxles.keys from rfl, bare_append, bare_append, bare_append, sl, bare_eq (A := [card]) Names.bare,
      bare_eq (A := [Far.farFold, Model.key]) Names.bare]
    exact (List.Perm.swap ..).trans (.cons _ (.cons _ (.cons _ (.cons _ u.given.perm))))
  have spA : Zone.Spans ZF G A := Zone.spans_perm ((Kinded.switched (m := x.m)).mono (by simp [A])) bA
  have VG : G.Valid := Dict.valid _
  have laid : Covers g' (Readable.bare A) := have e : (Readable.bare A).Perm g'.flatten := bA.trans (by by_count)
    ⟨e.nodup_iff.1 (bA.nodup_iff.2 VG.nodup), e.symm.subset, fun _ k _ => e.subset k⟩
  have copy {key} {w : Atom.V} {a H' l' names R tabs post} (st : Stores a A (p.keys (Tensor.rename.V w [Model.pos] [Model.key]))) (o : Masks.stored KF (n ("far/" ++ key)))
      (s : ∀ y, H' y → H y ∧ NamedOn y ⟨.cell, i + 1, key⟩ (entryGroups room intsKeys) (m.tokens ++ x.toAxles.keys) w) :=
    Tells.keptK (H := H') (l := l') (names := names) (S := R) (tabs := tabs) (post := post) VG (Reach.fetched l ⟨.cell, i + 1, key⟩ [hA, pA, cA]) sp' st laid spA
      ⟨o, .eval (by evals), by evals⟩ fun y h => ⟨((fit y (s y h).1).wider (FarPieced.keysOn inOneHead) (by evals)).mono (by in_dicts),
        (P.fetch (E := intsKeys ++ inOneHead) (known y (s y h).1).reads.deal ok lt (s y h).2 tok u.given.perm.subset (by evals) (Dict.valid _)
          fun k => Dict.off (intsKeys ++ inOneHead) [Model.pos] (by decide +kernel) _ k (.head _)).1⟩
  have asked {a z E} y (h : H y) (V : Dict.Valid (onSlot :: E)) (c : onCard ∈ E) (w : Zoned ZF y (onSlot :: E) a (Spec.Ex.val y.W z)) := P.asked (known y h).reads.deal w V c
  refine (Does.joined ZF KF x intsQueries (parts := []) (D := D) (H := H) (names' := [n "far/k", n "far/v"])
    (R' := fun y => ∀ key ∈ ["k", "v"], y.Zero (Masks.rule KF (Reach.Int.copy (i + 1) l key - Reach.fetched l ⟨.cell, i + 1, key⟩ [hA, pA, cA])))
    (zs := [held j "far/top" Reach.Int.laced - Reach.Int.farScore (i + 1) l - C.argument 35 c])
    (known := fun r y => Zoned ZF y G r.1 ((Reach.Int.copy (i + 1) l "k").val y.W) ∧ Zoned ZF y G r.2 ((Reach.Int.copy (i + 1) l "v").val y.W))
    N (·.sums [Reach.fold, Axis.key])
    (Reach.asked l (Reach.Int.rowTop (i + 1))) 1 (Reach.Int.copy (i + 1) l "v") ⟨(fair_cells fair).2.1, (fair_cells fair).2.2⟩ few
    ⟨Dict.valid _, Dict.valid _, Dict.valid _⟩ (by unfold Masks.Lacks; evals) (.of_eq u.axes.1.symm) (by evals) (by evals) sp ⟨ex, by evals⟩ (by evals) (by evals) rfl
    (List.forall_mem_singleton.2 ⟨.sub rfl, .more (.eval (by evals)) ex Planar.cells.1.free⟩) (fun y h => ⟨?_, ?_, .ofNat, ?_⟩) ?_
    ((Does.scoreTableOn room ZF KF x _ _).mono fun t l ⟨a, b, p⟩ => ⟨a, b, b.placed (m := x.m) p (by simp) ?_ (by by_count)⟩) (fun a r t gap T => ?_)
    fun y a z h w s => ⟨?_, fun r o => ?_⟩).mono ?_
  · exact (fit y h).wider (Seats.dict room) (by evals)
  · exact ((fit y h).wider (inPiece ++ [(room.span, [row]), onSlot, onCard, (Spec.pos, [Model.pos])]) (by evals)).mono (by in_dicts)
  · have := (known y h).top.on (Z := ZF) (spells_with intsQueries rfl fun _ => id) (lights_tokens fun w m => .inl (Dict.axes_mono (List.subset_append_left ..) (u.axes.1 ▸ m)))
    exact (asked (E := intsQueries ++ offSlot) y h (Dict.valid _) (by simp) (this.mono (by in_dicts))).mono (by in_dicts)
  · refine (Does.gatheredOn (Z := ZF) (n "far/k") g').bind fun _ _ ⟨a, e, e', st⟩ => (Does.gatheredOn (Z := ZF) (n "far/v") g').bind fun _ _ ⟨b, f, f', st'⟩ => .pure ?_
    subst e e' f f'
    exact ⟨by simp [Event.Inside], (copy (key := "k") st (by evals) (fun y h => ⟨h, (known y h).k⟩) (copy (key := "v") st' (by evals) (fun y h => ⟨h.1, (known y h.1).v⟩)
      (.nil fun y h => ⟨h.1.2.on sp' spA.1, h.2.on sp' spA.1⟩))).mono (fun _ => id) .rfl (fun _ _ => by simp [Reach.Int.copy, held]; rfl) fun _ => id⟩
  · refine .last (.one .own fun _ _ => .pure ⟨[_], rfl, .cons (fun y h o p s g => ?_) .nil⟩)
    have Q := (known y h).q.on (Z := ZF) (spells_with (intsQueries ++ inOneHead) rfl fun _ => id) (lights_tokens fun w m => .inl
      (Dict.axes_mono (List.subset_append_left ..) (u.asks.perm.subset m)))
    have Q := asked (E := (room.span, [span]) :: onCard :: (Spec.pos, [Model.pos]) :: (intsQueries ++ inOneHead)) y h (Dict.valid _) (by simp) (Q.mono (by in_dicts))
    have W := (((Q.down fun k => Dict.off _ [span] (by decide +kernel) _ k (.head _)).mono (by in_dicts)).mul (o.1.mono (by in_dicts))).sumFree inOneHead (D := D)
      (A := pair :: coordinate) (Dict.valid _) (by simp [Dict.axes])
    have U := ((p.mono (E := (room.span, [span]) :: farRest) (by in_dicts)).down fun k => Dict.off _ [span] (by decide +kernel) _ k (.head _)).mono (E := D) (by in_dicts)
    have B := ((known y h).boost.on (Z := ZF)).mono (E := D) (List.nil_subset _)
    rw [show Masks.sums KF _ = held j "far/top" Reach.Int.laced - Reach.Int.farScore (i + 1) l - Masks.sums KF (C.argument 35 c) by computes, Planar.cells.1.sums]
    exact (((U.sub (B.mul W)).sub g).congr fun _ _ _ _ => by simp only [Ex.val_sub]; rfl).1
  · rw [show Masks.sums KF _ = (Masks.sums KF z).sums [Reach.fold, Axis.key] by computes, s]
    exact (w.up (Dict.valid _)).mono (by in_dicts)
  · rw [show Masks.sums KF _ = (Masks.sums KF z * _).sums [Reach.fold, Axis.key] by computes, s]
    exact (Zoned.up (z := z * _) (D := farRest ++ inOneHead) ((w.mono (by in_dicts)).mul (o.2.mono (by in_dicts))) (Dict.valid _)).mono (by in_dicts)
  · rintro _ log ⟨ins, a, a', a'', rfl, ⟨⟨s, form⟩, ax⟩, T⟩
    refine ⟨⟨ins, ⟨P.back_axes, P.back_axes, P.back_axes⟩, ?_⟩, ⟨T.1.mono (fun _ => id) .rfl (fun y _ => ?_) fun _ => id, fun y h => ?_⟩⟩
    · obtain ⟨w, -, e, -, b⟩ := P.asks
      exact b a ▸ .summed form ⟨by simp [e, Far.seat], List.ne_nil_of_mem ((mem_summed Names.bare).2 ⟨ax a (by simp), Names.disjoint [card] _ (by decide +kernel) _ (.head _)⟩)⟩
    · rw [show Reach.Int.farRules C (i + 1) l = .all [(Reach.Int.farTable C (i + 1) l).own, N.rules C 35 (Nemotron.tok room intsQueries.vars) (Nemotron.tok room intsQueries.entries)
        (·.sums [Reach.fold, Axis.key]) (Reach.asked l (Reach.Int.rowTop (i + 1))) 1 (Reach.Int.copy (i + 1) l "v") ++ ⟨["k", "v"].map fun key =>
          Reach.Int.copy (i + 1) l key - Reach.fetched l ⟨.cell, i + 1, key⟩ [hA, pA, cA], [], []⟩] by computes, masked_all, List.forall_mem_cons (l := [_]) (p := Dimmed KF y),
        List.forall_mem_singleton, masked_append, masked_iff (R := ⟨_, [], []⟩)]
      exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, List.forall_mem_map.2 a, nofun, nofun⟩, fun ⟨b, c, a, _⟩ => ⟨(List.forall_mem_map (P := fun z => y.Zero (Masks.rule KF z))).1 a, b, c⟩⟩
    obtain ⟨p, q, r⟩ := T.2 y h
    have back {a z D E} (s : Share ZF y D a z) (V : Dict.Valid (onSlot :: E)) (c : onCard ∈ E) (e : D ⊆ onSlot :: E ∧ onSlot :: E ⊆ D) :
        Eqs ZB y D (_root_.Readable.Menu.Far.Piece.V.back _ a) ((by' z).val y.W) :=
      have d := (known y h.1).reads.deal
      .switched (p := Up layer "ints" "far") (((P.back d (s.1.mono e.1) V c).mono e.2).1.inside (zoneAt_inside And.right)) (P.back_off d s.2) fun e _ => sw y h.1 e
    exact ⟨back p (E := intsQueries ++ offSlot) (Dict.valid _) (by simp) ⟨by in_dicts, by in_dicts⟩,
      back q (E := intsQueries ++ offSlot) (Dict.valid _) (by simp) ⟨by in_dicts, by in_dicts⟩,
      back r (E := intsQueries ++ inOneHead ++ offSlot) (Dict.valid _) (by simp) ⟨by in_dicts, by in_dicts⟩⟩
  · rw [show ∀ A, card :: x.m.slot :: row :: Far.farFold :: Model.pos :: Model.key :: A = ([card] ++ [x.m.slot] ++ [row, Far.farFold, Model.pos, Model.key]) ++ A from fun _ => rfl,
      bare_append, ← u.axes.1, bare_append, bare_append, bare_eq (A := [card]) Names.bare, bare_eq (A := [row, Far.farFold, Model.pos, Model.key]) Names.bare, sl]
    by_count
end Readable.Direct
