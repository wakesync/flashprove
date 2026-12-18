-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The heads of the family ints, and what the family wide shares with them. -/
import Direct.MenuProject
import Direct.MenuAttend
import Direct.MenuViewRules
import Direct.Twins.MenuInteger
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open Nemotron (tok each earlier Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA)
open KL.Menu (channel)
open KL.Spec.Reach (more)
open KL.Menu (Depth)
variable [Setting] [Depth] [Orderly] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts) (i : ℕ) {Z : Zone} {K : Masks} {x : Site.V}
  {H : Known} {layer : String} {p : Prop}
section
attribute [local instance] IntsCut.cut
abbrev intsKeys : Dict := [(KL.Sized.hA, Readable.bare intsHeads)]
abbrev intsQueries : Dict := (KL.Sized.gA, Readable.bare [boundedOf "query" 16]) :: intsKeys
end
section
attribute [local instance] Broad.aimed
abbrev wideKeys : Dict := [(Broad.hA, Readable.bare [boundedOf "wide_head0" 32, axis "head1" 2]), (Wide.yA, [axis "head2" 2])]
abbrev wideAsks : Dict := [(Broad.hA, Readable.bare [axis "one_query" 1, boundedOf "wide_head0" 32, axis "head1" 2]), (Wide.yA, [axis "head2" 2])]
end
theorem Listed.wider {D us vs l k} [x : Listed D us l] (h : us.Sublist vs ∧ l.Sublist k := by decide +kernel) : Listed D vs k :=
  ⟨x.vars.trans h.1, have := x.names; .wider h.2, x.size⟩
variable (lacks : K.Lacks [4, 5, 13, 14, 19, 35, 36]) (scores : ∀ i, ¬K.stored ⟨.cell, i, "scores"⟩)
include lacks scores in
theorem headed_ints : HeadVars (zoneAt layer p) K intsAxles intsQueries intsKeys := by
  let _ := IntsCut.cut
  have : Stands KL.Sized.gA (Readable.bare [boundedOf "query" 16]) 11 := stands
  have : Stands KL.Sized.hA (Readable.bare intsHeads) 12 := stands
  have : Names (Readable.bare intsHeads) ["head0", "head1", "head2"] := by unfold intsHeads; infer_instance
  exact ⟨.wider, .wider, ⟨rfl, rfl⟩, ⟨List.subset_cons_self .., fun _ _ m => m.mono (List.subset_cons_self ..)⟩,
    inferInstanceAs ((zoneAt layer p).Marks [boundedOf "query" 16]), by unfold intsAxles intsHeads; infer_instance, ⟨_, .head _, nofun⟩, lacks, scores⟩
include lacks scores in
theorem headed_wide : HeadVars (zoneAt layer p) K wideAxles wideAsks wideKeys := by
  let _ := Broad.aimed
  have : Stands Broad.hA (Readable.bare [boundedOf "wide_head0" 32, axis "head1" 2]) 170 := stands
  have : Stands Broad.hA (Readable.bare [axis "one_query" 1, boundedOf "wide_head0" 32, axis "head1" 2]) 170 := stands
  have : Stands Wide.yA [axis "head2" 2] 20 := stands
  refine ⟨.wider, .wider, ⟨rfl, rfl⟩, ⟨fun _ => id, fun η e m => ⟨m.range, m.ok, List.forall_mem_cons.2 ⟨⟨?_, rfl⟩, fun q k => m.same q (.tail _ k)⟩⟩⟩,
    inferInstanceAs ((zoneAt layer p).Marks [axis "one_query" 1]), by unfold wideAxles; infer_instance, ⟨_, .head _, nofun⟩, lacks, scores⟩
  have := m.range (axis "one_query" 1) Nat.one_pos
  rw [m.get (.head _), bare_axis, index, Nat.lt_one_iff.1 this]; simp
omit [Depth] [Orderly] [Booked] M [Menu.Reach] S in
theorem zero_self {c : Spec.Cell} {k} {y : Both} (h : ¬K.stored c.table) : y.Zero (K.rule (c.plane k - c.plane k)) := fun e _ => by
  have z vs : (List.foldr K.masked (K.sums (c.plane k - c.plane k)) vs).val y.W e = 0 := by
    induction vs with
    | nil => simp
    | cons v vs ih => rw [List.foldr_cons, Masks.masked]; cases K.find v; exacts [ih, by rw [Option.elim_some, Ex.val_mul, ih, mul_zero]]
  rw [(Loose.sub (Masks.head_plane h)).rule, Masks.live, Ex.val_mul, z]; simp
/-- The curve in cells. -/
def cellExp (C : Cells) (G : ℕ) (c : Spec.Cell) : Exp :=
  ⟨C.argument G c, C.stepOf G c, C.factorOf G c, c.plane (G + C.size), G - 1, C.rules G c, [], fun _ => True⟩
theorem powered_cells {C : Cells} {G D g c} (ok : C.ok G) (few : C.rule.length ≤ C.size + C.pins ∧ C.coarse ≠ [] ∧ C.high ≠ []) :
    Powered Z K D g c (Integer.cellFields C G) (fun t => cells.V t C >>= fun r =>
      pure ⟨r.1, r.2.1, r.2.2, Grid.field.V t "top", (Tensor.bits.V (Grid.field.V t "gap")).getLast!⟩) (cellExp C G c) := by
  have p : 0 < G := by have := (of_decide_eq_true ok).1.2.1; omega
  refine ⟨entry_cells ok, ⟨⟨Planar.cells.1, (Touches.number p).left.1.left.1⟩, Planar.cells.2.1, Planar.cells.2.2, fun _ => id⟩, fun t F u laid => ?_⟩
  have w : t.table.width = G + (C.size + (1 + C.gates.length)) := by simp [F.width, Integer.cellFields]
  have last : (Tensor.bits.V (Grid.field.V t "gap")).getLast! = t.run (G - 1) 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, G = k + 1 := ⟨G - 1, by omega⟩
    rw [show Grid.field.V t "gap" = t.run 0 (k + 1) from F.field _, bits_run (by omega), List.range_succ]; simp
  rw [last, show Grid.field.V t "top" = t.run (G + C.size) 1 from F.field _]
  obtain ⟨_, _, _, s'⟩ := sitsOn_nowhere F.fair
  exact (Does.cellsOn F ok few.1).bind fun r l ⟨N, form, he⟩ => .pure ⟨⟨⟨form.2.1 few.2.1, form.2.2 few.2.2⟩, (he _ _ _ _ s').2.1.fair, (he _ _ _ _ s').2.2.fair⟩,
    fun y k => ⟨(he _ _ _ _ k).1, (he _ _ _ _ k).2.1, (he _ _ _ _ k).2.2, .ofPlane (k := G - 1) k (by omega)⟩, _, l, [], rfl, ⟨N, rfl⟩, nofun,
    .nil fun y k => .ofPlane k.2 (by omega)⟩
/-- The curve of the family wide, which stores its mark. -/
def curveExp (K : Masks) (c : Spec.Cell) : Exp := let P : Ints.Placed := ⟨Ints.exp, 0, 14, 0⟩; let top := held i "at_top" c.ixs
  ⟨P.argument c, P.form c Ints.coarse, P.form c Ints.fine, top, 37, P.rules c ++ [c.plane 23 * (pow2 22 - 1 - c.number 0 22)], [⟨.cell, i, "at_top"⟩],
    fun y => y.Zero (K.rule (top - c.plane 23))⟩
theorem powered_curve [Usual K] {D g c} (V : Dict.Valid D) (s : Spells D c.ixs g) (e : Exactly K D (cellVars c)) :
    Powered Z K D g c (curveFields Ints.exp 14 0) (fun t => curveRules.V t Ints.exp "" >>= fun r =>
      Grid.zeroProduct.V t (Grid.field.V t "below") (2 ^ 22 - 1 - Grid.field.V t "low") >>= fun _ =>
      StateT.lift (stored.V "at_top" (Grid.field.V t "below") (Tensor.sized.V (Grid.field.V t "below") false)) >>= fun a =>
      pure ⟨r.1, r.2 Ints.coarse, r.2 Ints.fine, a, Tensor.plane.V (Grid.field.V t "over") 13⟩) (curveExp i K c) := by
  refine ⟨List.forall_mem_append.2 ⟨entry_curve, List.forall_mem_singleton.2 (.mul (by simp) Touches.plane.left.2.1)⟩,
    ⟨⟨.argument, (Touches.number (by decide)).left.1.left.2.2⟩, .curve, .curve, fun _ => id⟩, fun t F u laid => ?_⟩
  obtain ⟨A, w⟩ := F.curve
  replace w : t.table.width = 57 := w
  have e1 : Grid.field.V t "below" = t.run 23 1 := A.below
  have e2 : Grid.field.V t "low" = t.run 0 22 := A.low
  have e3 : Grid.field.V t "over" = t.run 24 14 := A.far
  rw [e1, e2, e3, plane_run (by omega) (by omega)]
  have G : (t.run 23 1).Fair := .run F.fair
  obtain ⟨P, -⟩ := sized_form Z u laid G .run
  obtain ⟨_, _, _, s'⟩ := sitsOn_nowhere F.fair
  have r1 : Ints.coarse.reads 22 19 = true := by decide
  have r2 : Ints.fine.reads 22 19 = true := by decide
  refine (Does.curveOn A exp_ok).bind fun r l ⟨N, form, he⟩ => .one .zeroProduct fun _ _ => .one (.storedOn ⟨.cell, i, "at_top"⟩ g G.fitted) fun a ha =>
    .pure ⟨⟨⟨form.2 _ (by decide), form.2 _ (by decide)⟩, ((he _ _ _ _ s').2 _ r1).fair, ((he _ _ _ _ s').2 _ r2).fair⟩,
      fun y k => ⟨(he _ _ _ _ k).1, (he _ _ _ _ k).2 _ r1, (he _ _ _ _ k).2 _ r2, .ofPlane (k := 37) k (by omega)⟩, _, l ++ [_], [_], by simp,
      ⟨N.append (.product (z := fun c => c.plane 23 * (pow2 22 - 1 - c.number 0 22)) fun Z y D c k => ⟨_, _, .ofPlane (k := 23) k (by omega),
        (((Zoned.ofNat (k := 2)).pow (k := 22)).sub (.ofNat (k := 1))).sub (.run k (first := 0) (k := 22) (by omega)), by simp⟩), rfl⟩, by simp [Event.Inside],
      (Tells.keptK V (c.plane 23) s ha P.2 P.1 ⟨Usual.stored i _ (by decide), e, fun _ => id⟩ (fun y k => ⟨k.1, (Zoned.ofPlane (k := 23) k.2 (by omega)).1⟩)
        (.nil fun y k => k.2.on s P.1.1)).mono (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id⟩
/-- **Attention of the family wide**, given its scores. -/
theorem Does.attendCurve [Usual K] [Kinded Z x.m] {E F} [HeadVars Z K x.toAxles E F] {q k v : Atom.V} {exp scored} (score : Spec.Ex)
    (C : Commons B L x.toCommon) (seats : KL.Menu.seats B) (known : ∀ y, H y → AttendReads B L i Z K x E F q k v y)
    (power : let c := cell i "scores" (tiledBy B E); Powered Z K (tilesOn B E) (scoreGroups E) c (curveFields Ints.exp 14 0) exp (curveExp i K c))
    (scores : ∀ a, Does (scored a) fun b l => l = [] ∧ ∀ y, H y → Zoned Z y (tilesOn B E) a ((productsBy B i E F).val y.W) →
      Zoned Z y (tilesOn B E) b ((K.sums score).val y.W)) (under : MaskedIn K E score) : letI := KL.Menu.fold B
    Does (Site.attend.V x (↑q, ↑k, ↑v) (curveFields Ints.exp 14 0) (2 ^ 22) exp scored) fun r l =>
      ((∀ v ∈ l, v.Inside) ∧ ∀ u, u ∈ r.axes ↔ u ∈ tokens ++ Readable.bare x.toAxles.queries) ∧
      Tells H l (["heads", "scores", "coarse", "fine", "P", "mix", "o", "o/value", "o/rest", "at_top"].map (⟨.cell, i, ·⟩))
        (Dimmed K · (Ints.attention B i E.vars [pA, cA] F.entries score)) [K.tab (Ints.scoreTable B i E.vars score), K.tab (outputRest B i E.vars [pA, cA])]
        fun y => Zoned Z y (entriesOn B E) r ((held i "o/value" (tok B E.entries) + 128).val y.W) := by
  let _ := KL.Menu.fold B
  have tb : topBits i = 35 := if_pos (.inr rfl)
  have e1 : tab (cell i "scores" (tiledBy B E)) ((curveFields Ints.exp 14 0).map (·.2)).sum [] (Ints.scoreTable B i E.vars score).own.zero = Ints.scoreTable B i E.vars score := by
    simp only [Ints.scoreTable, tb]; rfl
  have e2 : outputBy B i E.entries (40 + more) ((cell i "heads" (tok B E.vars)).number (35 + tieBits B) (19 + more)) = outputRest B i E.vars [pA, cA] := by
    rw [outputBy, outputRest, tb, Dict.entries_eq, show 40 + more - 1 = 39 + more by omega]; rfl
  have := Does.attendOn B L i Z K x (window := 2 ^ 22) score _ (Ints.scoreTable B i E.vars score).own.zero C seats known power (by decide) scores under fun z => by
    simp only [Ints.scoreTable, scoreRulesBy, curveExp, tb, tab, expAt, Ints.heads, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    norm_num; tauto
  rw [e1, e2] at this
  refine this.mono fun r l h => ⟨h.1, h.2.mono (fun _ => id) .rfl (fun y _ => ?_) fun _ => id⟩
  simp only [Ints.attention, masked_all, List.forall_mem_cons, rowRulesBy, curveExp, tb, masked_iff (R := ⟨_ :: _, _, _⟩), Dict.entries_eq E, expAt, Ints.heads, cell,
    show 35 + tieBits B + (87 + 3 * more) = 35 + tieBits B + (19 + more) + (34 + more) + (34 + more) by omega]
  generalize Dimmed K y (Ints.scoreTable B i E.vars score).own = a, Dimmed K y (outputRest B i E.vars [pA, cA]).own = b
  same_parts
/-- The tables of angles, by the position in a slot. -/
def AnglesAt (y : Both) : Prop := ∀ key ∈ ["cos", "sin"], y.Reads ⟨.weight, 0, "words/" ++ key⟩ (.flat ("model/ints/" ++ key) [32 * Spec.Reach.spans, 64])
theorem makes_turning (P : Placed' B L x (allSpans :: Model.pos :: coordinate)) (seats : KL.Menu.seats B) (e : x.toAxles.family = "ints") :
    let u := Ints.wordOf i "words/turns"; let angle key := u * Ints.weight 0 key [.on [B.span, Spec.pos], .on [cA]]; let D : Dict := (cA, coordinate) :: Seats.dict B
    Makes (Integer.turning.V x) fun r => ((∀ a ∈ [r.1, r.2.1], (Tensor.reads.V a = [] ∧ Tensor.form?.V a = none) ∧ ∀ w, w ∈ a.axes ↔ w ∈ span :: Model.pos :: coordinate) ∧
      Tensor.reads.V r.2.2 = [] ∧ r.2.2.axes = []) ∧
      ∀ y, SiteWords intsLayer x.layer i y → AnglesAt y →
        Is y D r.1 ((angle "words/cos").val y.W) ∧ Is y D r.2.1 ((angle "words/sin").val y.W) ∧ Is y [] r.2.2 ((1 - u).val y.W) := by
  intro u angle D
  obtain ⟨c, hc, rc, sc⟩ := P.cos; obtain ⟨s, hs, rs, ss⟩ := P.sin
  have n : span ∉ Model.pos :: coordinate ∧ Model.pos :: coordinate ≠ [] := ⟨fun m => Names.disjoint _ [span] (by decide +kernel) _ m (.head _), by simp⟩
  have V : D.Valid := Dict.valid _
  have one {a : Atom.V} {b : Tensor.V} {key} {w : Atom.V} (m : key ∈ ["cos", "sin"]) (hw : Single' w) (p : (Tensor.reads.V b = [] ∧ ∀ w, w ∈ b.axes ↔ w ∈ span :: Model.pos :: coordinate) ∧
      ∀ θ, Has b θ fun η => wordOf ("model/" ++ x.toAxles.family ++ ("/" ++ key)) (index (allSpans :: Model.pos :: coordinate) (update η allSpans (η span)))) :
      ((Tensor.reads.V (w * b) = [] ∧ Tensor.form?.V (w * b) = none) ∧ ∀ v, v ∈ (w * b : Tensor.V).axes ↔ v ∈ span :: Model.pos :: coordinate) ∧
      ∀ y, Is y D w (u.val y.W) → AnglesAt y → Is y D (w * b) ((angle ("words/" ++ key)).val y.W) := by
    have k := (p.1.2 span).2 (.head _)
    refine ⟨⟨⟨reads_mul ⟨.inr (Eqs.no_number (List.ne_nil_of_mem k)), .inr hw.2.2.1⟩ hw.2.1 p.1.1, no_form k (by rw [show w.axes = [] from hw.1]; nofun)⟩,
      fun v => mem_mul.trans ((or_iff_right (by rw [hw.1]; nofun)).trans (p.1.2 v))⟩, fun y t A => t.mul (.of (p.2 _) fun η e' z => ?_)⟩
    have l1 : e' B.span < Spec.Reach.spans := by
      have : e' B.span ≤ B.spans - 1 := z.ok _; have := (seats_tiled seats).2.2.2; have := S.spans; omega
    have l2 : e' Spec.pos ≤ 31 := z.ok _; have l3 : e' cA ≤ 63 := z.ok _
    have far : allSpans ∉ Model.pos :: coordinate := (List.nodup_cons.1 sc.proper.1).1
    rw [index, update_self, index_congr (ξ := η) fun a m => update_of_ne (by rintro rfl; exact far m) .., index, ← z.get (v := cA) (.head _), z.tok (v := B.span) (by simp [D, Seats.dict]),
      z.tok (v := Spec.pos) (by simp [D, Seats.dict]), volume_cons, Stands.size (v := cA), e]
    have := A key m [32 * e' B.span + e' Spec.pos, e' cA] (.cons (by omega) (.cons (by omega) .nil))
    simp only [Ints.weight, Ex.val_leaf, vals_cons, vals_nil, Nemotron.val_two, Ix.val_one, show Spec.pos.top + 1 = 32 from rfl, this]
    congr 1; simp [digits.V, swapped, Model.pos, axis]; ring
  unfold Integer.turning.V Site.word.V
  rw [if_neg (by decide +kernel), hc, hs]
  refine (makes_words sized_nil le_rfl).bind ?_
  rintro _ ⟨w, rfl, hw⟩
  have hw := single_told hw
  have val y D (k : SiteWords intsLayer x.layer i y) : Is y D w (u.val y.W) :=
    .of (hw.2 _) fun _ _ _ => .trans (by simp [e]; rfl) (val_wordOf (k.short "turns" (by decide)))
  refine (makes_inSlot' seats rc sc n).bind fun a ha => (makes_inSlot' seats rs ss n).bind fun b hb => ?_
  have p := one (a := c) (key := "cos") (by simp) hw.1 ha; have q := one (a := c) (key := "sin") (by simp) hw.1 hb
  have ax : (-(w : Tensor.V)).axes = [] := List.eq_nil_iff_forall_not_mem.2 fun _ m => absurd (hw.1.1 ▸ mem_neg.1 m) List.not_mem_nil
  exact .pure ⟨⟨List.forall_mem_cons.2 ⟨p.1, List.forall_mem_singleton.2 q.1⟩, reads_add ⟨rfl, formless ax⟩ rfl (reads_mul ⟨.inl (formless hw.1.1), .inl rfl⟩ hw.1.2.1 rfl),
    List.eq_nil_iff_forall_not_mem.2 fun _ m => (mem_add.1 m).elim nofun (by simp [ax])⟩,
    fun y k A => ⟨p.2 y (val y _ k) A, q.2 y (val y _ k) A, (Is.ofNat.sub (val y _ k)).congr fun _ _ _ => by simp⟩⟩
def intsHeadKeys := ["q/sum", "k/sum", "queries", "keys", "q", "k", "v", "heads", "scores", "coarse", "fine", "P", "mix", "o", "o/value", "o/rest"]
/-- What the heads read. -/
structure HeadsRead (Z : Zone) (K : Masks) (x : Site.V) (input : Tensor.V) (y : Both) : Prop where
  fit : Fit' K Z y ((channel, Readable.bare channels) :: intsQueries)
  input : Zoned Z y ((Ints.three, [Menu.byte codeFinest]) :: onChannels B) input ((held (i - 1) "stream/features" (tok B [Ints.three, channel])).val y.W)
  (words : SiteWords intsLayer x.layer i y) (angles : AnglesAt y) (tiles : HasTiles B L y)
attribute [local instance] IntsCut.cut in
/-- **The heads.** -/
theorem Does.intsHeads [Usual K] [Kinded Z x.m] [Z.Marks channels] [HeadVars Z K x.toAxles intsQueries intsKeys] {C : Cells} {input} (ok : C.ok 36)
    (P : Placed' B L x (allSpans :: Model.pos :: coordinate)) (seats : KL.Menu.seats B) (e : x.toAxles.family = "ints")
    (booked : HeadsBooked' i intsQueries x intsKeys) (known : ∀ y, H y → HeadsRead B L i Z K x input y) : letI : Llama.Dial := ⟨some C⟩
    Does (Integer.heads.V C x input) fun r l => ((∀ v ∈ l, v.Inside) ∧ ∀ u, u ∈ r.axes ↔ u ∈ tokens ++ Readable.bare x.toAxles.queries) ∧
      Tells H l (intsHeadKeys.map (⟨.cell, i, ·⟩)) (fun y => (∀ R ∈ IntsCut.headRules B i, Dimmed K y R) ∧
          (y.honest → y.Within (honest ⟨.cell, i, "q"⟩ (tok B intsQueries.entries) 15) ∧ y.Within (honest ⟨.cell, i, "k"⟩ (tok B intsKeys.entries) 15)))
        ((IntsCut.headTables B i).map K.tab) fun y => Zoned Z y (entriesOn B intsQueries) r ((held i "o/value" (tok B intsQueries.entries) + 128).val y.W) := by
  let _ : Llama.Dial := ⟨some C⟩; let _ := KL.Menu.fold B
  have X := ‹HeadVars Z K x.toAxles intsQueries intsKeys›; have us : K.Lacks [0, 1, 2, 3, 7, 8, 9] := Usual.lacks; have ul := X.lacks
  have := X.queries; have := X.keys
  let u := Ints.wordOf i "words/turns"; let c := cell i "scores" (tiledBy B intsQueries)
  have su key : K.sums (Ints.wordOf i key) = Ints.wordOf i key := by simp [Ints.wordOf, Masks.masked_none (us.find (v := eight))]
  have fu key : (Ints.wordOf i key).free = [] := rfl
  have sp (v) (k : v = B.own ∨ v = B.listed) (f : Var → Spec.Ex) (h : ∀ w, K.sums (f w) = f w) : K.sums (Spec.byPosition B v f) = Spec.byPosition B v f := by
    have : K.find v = none := by rcases k with rfl | rfl <;> exact ul.find (by simp [Batch.own, Batch.listed])
    unfold Spec.byPosition; split <;> simp [Batch.reads, h, Masks.masked_none this]
  have fp (v) (f : Var → Spec.Ex) (vs) (h : ∀ w, (f w).free ⊆ w :: Spec.pos :: vs) : (Spec.byPosition B v f).free ⊆ varsOf B.token ++ vs := by
    have a := h v; have b := h B.span
    unfold Spec.byPosition Batch.reads; split <;> free_simp [Free.token] at a b ⊢ <;> grind
  unfold Integer.heads.V
  refine .require fun r => .made (makes_turning B L i P seats e) fun ⟨cos, sin, still⟩ ⟨⟨pub, r3, a3⟩, val⟩ => ?_
  obtain ⟨r1, a1⟩ : (Tensor.reads.V cos = [] ∧ _) ∧ ∀ w, w ∈ cos.axes ↔ _ := pub _ (.head _)
  obtain ⟨r2, a2⟩ : (Tensor.reads.V sin = [] ∧ _) ∧ ∀ w, w ∈ sin.axes ↔ _ := pub _ (.tail _ (.head _))
  replace a3 : still.axes = [] := a3
  obtain ⟨direct, few⟩ : C.direct = true ∧ C.rule.length ≤ C.size + C.pins ∧ C.coarse ≠ [] ∧ C.high ≠ [] := by simpa using r
  have far {a : Tensor.V} (h : ∀ w ∈ a.axes, w ∈ span :: Model.pos :: coordinate) : ∀ w ∈ a.axes, stem w.name ≠ stem "listed_span" := fun w m e =>
    absurd ((Names.sub (A := span :: Model.pos :: coordinate)).subset (List.mem_map.2 ⟨w, h w m, e⟩)) (by decide +kernel)
  have f1 := far (a := cos + still) fun w m => (a1 w).1 ((mem_add.1 m).resolve_right (by simp [a3])); have f2 := far fun w => (a2 w).1
  have angle y (k : H y) key e (o : Ok e) : (u * Ints.weight 0 key [.on [B.span, Spec.pos], .on [cA]]).val y.W (update e B.span (fromFirst B L e)) =
      (u * Llama.angle B 0 key [cA]).val y.W e := by
    rw [Ex.val_mul, Ex.val_mul, Llama.angle, val_byPosition' (known y k).tiles.2 o seats (.inl rfl) (φ := fun j => y.W ⟨.weight, 0, key⟩ [32 * j + e Spec.pos, e cA]),
      Ex.val_free u (e' := e) nofun]
    · simp [Ints.weight, Batch.span, Spec.pos]
    · rintro v (rfl | rfl) j <;> simp [Ints.weight, Batch.span, Batch.own, Spec.pos]
  have sa key : K.sums (Llama.angle B 0 key [cA]) = Llama.angle B 0 key [cA] := sp _ (.inl rfl) _ fun _ => rfl
  have ss : K.sums (KL.Sized.still B) = KL.Sized.still B := sp _ (.inl rfl) _ fun _ => rfl
  have s1 : K.sums (Llama.atStart B) = Llama.atStart B := sp _ (.inr rfl) _ fun _ => rfl
  have s2 : K.sums (Llama.pastStart B) = Llama.pastStart B := sp _ (.inr rfl) _ fun _ => rfl
  have turning E [Listed E [11, 12, 170, 20] ["query", "one_query", "head0", "wide_head0", "head1", "head2"]] :
      Turning B E Z K x H (cos + still) (u * Llama.angle B 0 "words/cos" [cA] + (1 - u) * KL.Sized.still B) ∧
      Turning B E Z K x H sin (u * Llama.angle B 0 "words/sin" [cA]) := by
    have fa key : (Llama.angle B 0 key [cA]).free ⊆ varsOf (tok B E.entries) := List.Subset.trans (fp B.own (fun v => Ints.weight 0 key (.on [v, Spec.pos] :: each [cA])) [cA] fun _ => by frees []) (by rw [Dict.entries_eq]; frees [])
    have fs : (KL.Sized.still B).free ⊆ varsOf (tok B E.entries) := List.Subset.trans (fp B.own (fun _ => 1) [] fun _ => List.nil_subset _) (by frees [])
    have V : (entriesOn B E).Valid := Dict.valid _
    refine ⟨⟨⟨(P.axes _ f1).2.2 (reads_add ⟨r1.2, formless a3⟩ r1.1 r3), List.append_subset.2 ⟨fa _, fs⟩⟩, fun y k => ?_⟩,
      ⟨(P.axes _ f2).2.2 r2.1, fa _⟩, fun y k => ?_⟩ <;> obtain ⟨p, q, s⟩ := val y (known y k).words (known y k).angles
    · refine (P.byPosition ((p.mono (by inside)).add (s.mono (by simp))) V (by inside) f1).on.1.congr fun _ e m _ => ?_
      rw [angle y k _ e m.ok, Ex.val_free (1 - u) (e' := e) nofun]
      have : (KL.Sized.still B).val y.W e = 1 := val_byPosition' (known y k).tiles.2 m.ok seats (.inl rfl) (φ := fun _ => 1) fun _ _ _ => rfl
      simp [u, su, sa, ss, this]
    · refine (P.byPosition (q.mono (by inside)) V (by inside) f2).on.1.congr fun _ e m _ => ?_
      rw [angle y k _ e m.ok]; simp [u, su, sa]
  have words y (k : H y) E key more q (m : q ∈ intsLayer.arrays) (s : q.1 = E.map (Readable.volume ·.2) ++ more) (j : key ∈ q.2) : HeadWords i E x key more y := by
    rw [HeadWords, e, ← s]; exact (known y k).words.arrays q m key j
  have tq := turning intsQueries; have tk := @turning intsKeys X.given.listed
  refine (Does.projectOn B i Z K x (roots := []) (Llama.atStart B) (Llama.pastStart B) _ _ _ _ .none .none booked (fun y k => ?_) ?_ (by omega) (by omega) P.swap tk tq
    (normed_none B i Z K x X.asks) (normed_none B i Z K x X.given)).bind ?_
  · have n := known y k
    exact ⟨⟨n.fit.mono (by inside), n.fit.mono (by inside), n.fit.mono (by inside)⟩, n.input,
      ⟨words y k _ "q" [64] _ (.head _) rfl (.head _), words y k _ "k" [64] _ (.tail _ (.head _)) rfl (.head _)⟩,
      s1.symm ▸ (P.first.2 y n.tiles).on, s2.symm ▸ (P.notFirst.2 y n.tiles).on⟩
  · exact List.append_subset.2 ⟨List.append_nil (varsOf B.token) ▸ fp _ _ [] fun _ => by frees [], List.append_nil (varsOf B.token) ▸ fp _ _ [] fun _ => by frees []⟩
  rintro _ l ⟨q, k, v, _, _, ⟨ins, rfl, -⟩, -, T⟩
  have sc : K.sums (productsBy B i intsQueries intsKeys) = productsBy B i intsQueries intsKeys := by
    rw [productsBy, Masks.sums_sums (by simp only [List.forall_mem_cons]; exact ⟨us.find, ul.find, ul.find, ul.find, nofun⟩)]; rfl
  have tb : topBits i = 35 := if_pos (.inr rfl)
  let A := Llama.soft C 35; let Q := [KL.Sized.gA, KL.Sized.hA]
  have e1 : tab (cell i "scores" (tiledBy B intsQueries)) ((Integer.cellFields C 36).map (·.2)).sum [] (scoreRulesBy B i intsQueries (2 ^ C.cell * C.units.length)
      (Ints.wordOf i "words/boost" * productsBy B i intsQueries intsKeys) (cellExp C 36 c)) = A.scores B i Q (KL.Sized.scoreOf B i) := by
    rw [show ((Integer.cellFields C 36).map (·.2)).sum = C.width 36 by simp [Integer.cellFields, Cells.width, add_assoc], scoreRulesBy, Nat.cast_mul, Nat.cast_pow]; rfl
  have e2 : outputRest B i Q [pA, cA] = A.output B i Q [pA, cA] := by rw [outputRest, tb, show 39 + more = 40 + more - 1 by omega]; rfl
  have e3 : KL.Sized.scores B i = A.scores B i Q (KL.Sized.scoreOf B i) := by rw [KL.Sized.scores, tb]; rfl
  refine (Does.attendOn B L i Z K x (H := fun y => H y ∧ _) (Ints.wordOf i "words/boost" * productsBy B i intsQueries intsKeys) (cellExp C 36 c) _ P.toCommons seats
    (fun y n => ⟨(known y n.1).fit.mono (by inside), (known y n.1).tiles,
      words y n.1 _ "o" [] _ (.tail _ (.tail _ (.head _))) rfl (.head _), n.2.1.1, n.2.1.2.1, n.2.1.2.2⟩)
    (powered_cells ok few) (by simp [Integer.cellFields]) (fun a => .made (makes_siteShort (w := intsLayer) (by decide) e.symm (by decide +kernel)) fun b hb =>
      .pure ⟨rfl, fun y n p => ((hb.2 y _ i (known y n.1).words).on.mul p).congr fun _ _ _ _ => by simp [su, sc]⟩) ?_ fun _ => .rfl).mono
    fun r l' ⟨⟨ins', ax⟩, T'⟩ => ⟨⟨List.forall_mem_append.2 ⟨ins, ins'⟩, ax⟩, (T.append (fun _ => id) ?_ (T'.mono (fun _ => id) .rfl (fun _ _ => .rfl) ?_)).mono
      (fun _ => id) .rfl (fun y _ => ?_) fun _ => id⟩
  · refine MaskedIn.mul.2 ⟨nofun, fun w m => ?_⟩
    have f5 : K.find (tileVar B) = none := ul.find; have f6 : K.find Axis.key = none := ul.find
    have f7 : K.find B.card = none := us.find; have f8 : K.find B.slot = none := us.find; have f9 : K.find Spec.pos = none := us.find
    simp only [productsBy, Nemotron.earlier, Dict.entries_eq] at m; free_simp [free_triangle, Free.token, Dict.vars, List.map_cons, List.map_nil] at m ⊢
    grind
  · exact fun _ m => List.mem_append_left [_, _] m
  · rw [e1, ← e3]; exact fun _ m => List.mem_append_right [_, _] (by rw [e2]; exact m)
  · have d : A.direct = true := direct
    have : Dimmed K y (KL.Sized.attends B i) ↔ Dimmed K y (A.scores B i Q (KL.Sized.scoreOf B i)).own ∧ Dimmed K y (A.output B i Q [pA, cA]).own ∧
        Dimmed K y (rowRulesBy B i intsQueries intsKeys (cellExp C 36 c)) := by
      rw [KL.Sized.attends, tb]
      show Dimmed K y (A.attention ..) ↔ _
      simp only [Ten.Soft.attention, Ten.Soft.marked, d, if_true, masked_all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine and_congr_right' (and_congr_right' ?_)
      simp only [masked_iff, rowRulesBy, List.forall_mem_cons, zero_self (K := K) (c := cell i "scores" (tiled B [KL.Sized.gA, KL.Sized.hA])) (X.scores i), true_and]; rfl
    rw [e1]
    simp only [IntsCut.headRules, List.forall_mem_cons, this, Norming.none, cellExp, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, e⟩ => ⟨⟨a, b, c, e⟩, d⟩, fun ⟨⟨a, b, c, e⟩, d⟩ => ⟨⟨⟨a, b, c⟩, d⟩, e⟩⟩
end Readable.Direct
