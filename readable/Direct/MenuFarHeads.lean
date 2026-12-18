-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The heads of the family ints join their segments (KL.Reach.Int.attends). -/
import Direct.MenuFarInts
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open KL.Reach (Deal room atTop farLayer seg gathered)
open KL.Reach.Int (halving)
open Nemotron (tok each earlier Axis.key Axis.keyspan)
open Llama (pA cA)
open KL.Sized (gA hA)
open KL.Menu (Depth)
attribute [local instance] IntsCut.cut farReach
variable [Setting] [Booked]
theorem Does.mapRel {α β γ} {R : α → β → Prop} {ks ps} {f : β → RV γ} {S : α → γ → Log → Prop} (h : List.Forall₂ R ks ps) (g : ∀ k ∈ ks, ∀ p, R k p → Does (f p) (S k)) :
    Does (ps.mapM f) fun zs log => ∃ all : List (γ × Log), zs = all.map (·.1) ∧ log = all.flatMap (·.2) ∧ List.Forall₂ (fun k z => S k z.1 z.2) ks all := by
  induction h with
  | nil => exact .pure ⟨[], rfl, rfl, .nil⟩
  | cons p _ ih =>
    rw [List.mapM_cons]
    exact (g _ (by simp) _ p).bind fun z a p => (ih fun y m => g y (by simp [m])).bind fun _ _ ⟨all, u, w, q⟩ => .pure ⟨(z, a) :: all, by simp [u], by simp [w], .cons p q⟩
theorem Tells.each {α γ} {H ks} {all : List (γ × Log)} {names : α → List Nm} {R : α → Known} {tab : α → List Tab} {post : α → γ → Known}
    (h : List.Forall₂ (fun k z => Tells H z.2 (names k) (R k) (tab k) (post k z.1)) ks all) :
    Tells H (all.flatMap (·.2)) (ks.flatMap names) (fun y => ∀ k ∈ ks, R k y) (ks.flatMap tab) fun y => List.Forall₂ (fun k z => post k z.1 y) ks all := by
  induction h with
  | nil => exact (Tells.nil fun _ _ => .nil).mono (fun _ => id) .rfl (by simp) fun _ => id
  | cons p _ ih =>
    exact (p.append (fun _ => id) (List.subset_append_left ..) ⟨ih.1.mono (fun _ => And.left) .rfl (fun _ _ => .rfl) (List.subset_append_right ..),
      fun y k => .cons k.1.2 (ih.2 y ⟨k.1.1, k.2⟩)⟩).mono (fun _ => id) .rfl (by simp) fun _ => id
theorem makes_marked [Outline] {A p} (b : Bare A) : Makes (marking.V A p >>= fun a => Pure.pure (a : Tensor.V)) fun a => ∃ y : Atom.V, a = y ∧ (y.reads = [] ∧ (y : Tensor.V).Good) ∧ ∀ x D g,
    (∀ η e, Match D η e → g e = if p (index A η) then 1 else 0) → Is x D y g := 
  (showsOn_marking b.sized).bind fun y h => .pure ⟨y, rfl, ⟨h.1.2, ((h.shows b).2 0).1⟩, fun _ _ _ s => .shows (h.shows b) fun η e m => by
    rw [s η e m, bare_eq b]; split <;> simp⟩
variable [Depth] [O : Orderly] [M : Outline] [S : Classy room] [Deal] {L : Starts} {y : Both} {layer : String} {i : ℕ} {C : Cells} {η : Place} {e : Env} {D : Dict}
omit O in
theorem reach_far (far : Depth.far) : Depth.reach = Spec.Reach.far := by
  unfold Depth.far at far; unfold Depth.reach; split at far
  · simp only [*]
  · cases far
include S in
theorem cut_far {v a} (m : Match D η e) (s : (onSlot ∈ D ∧ onCard ∈ D) ∧ (v, [a]) ∈ D) (size : a.size = 256) : let j := index (Far.seat ++ [a]) η
    (if Far.chunk (j / M.spans) = 0 then 0 else j % M.spans / Far.farFold.size) = Deal.cutAt (e room.card) (e room.slot) (e v) := by
  have : η a < 256 := size ▸ m.range a (by omega)
  simp only [index_append, index_one, volume_cons, volume_nil, size, deal_sizes.2.2, far_axes]
  rw [show _ / 256 = index Far.seat η by omega, show _ % 256 = η a by omega, chunk_seat m s.1, m.axis _ _ s.2]; rfl
theorem split_seg {A} (m : Match D η e) (s : (seg, [Far.segment]) ∈ D) : index (A ++ [Far.segment]) η / 4 = index A η ∧ index (A ++ [Far.segment]) η % 4 = e seg := by
  have : e seg ≤ 3 := m.ok _
  simp only [index_append, index_one, volume_cons, volume_nil, m.axis _ _ s, show Far.segment.size = 4 from rfl]; omega
theorem starts_iff (m : Match (Seats.dict room) η e) : Far.chunk (index tokens η / positions) = 0 ∧ index tokens η % positions = 0 ↔
    Deal.time (e room.card) (e room.slot) (Nemotron.row room e) = 0 := by
  have r := index_row m ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩
  rw [show tokens = Far.seat ++ position from rfl, index_append, ← positions, far_axes.2.2.2.2.2.2, r.1, show _ / 8192 = index Far.seat η by omega,
    chunk_seat m ⟨.head _, .tail _ (.head _)⟩, Deal.time]; omega
theorem free_gathered {up own f vs} (h : up.free ++ own.free ⊆ vs) (g : ∀ l, (Reach.given l (f l)).free ⊆ vs) : (gathered up own f).free ⊆ vs :=
  have := List.append_subset.1 h
  List.append_subset.2 ⟨this.2, List.append_subset.2 ⟨this.1, fun _ m => let ⟨_, a, b⟩ := Free.total.1 m; let ⟨l, _, e⟩ := List.mem_map.1 a; g l (e ▸ b)⟩⟩
theorem sums_gathered {k a f} (h : (blockMasks i).sums a = a) (g : ∀ l, (blockMasks i).sums (f l) = f l) :
    (blockMasks i).sums (gathered (Sized.switch k "far") (.sum seg a) f) = gathered (Sized.switch k "far") (.sum seg a) f := by
  have s l z : (blockMasks i).sums (Reach.given l z) = Reach.given l ((blockMasks i).sums z) := by computes
  simp only [gathered, Masks.sums_add, Masks.sums_mul, Masks.sums_total, List.map_map, comp_def, s, g, Masks.sums_sum, h]; rfl
theorem Eqs.gathered {Z a up own f} {l : List Tensor.V} (h : Eqs Z y D a (own.val y.W)) (ne : a.axes ≠ [] ∧ ∀ b ∈ l, b.axes ≠ [])
    (g : List.Forall₂ (fun k b => Eqs Z y D b ((up * Reach.given k (f k)).val y.W)) (List.range Deal.pieces) l) :
    Eqs Z y D (added.V (a :: l)) ((gathered up own f).val y.W) :=
  (Eqs.added (.cons h (List.forall₂_map_right_iff.2 g.flip)) (List.forall_mem_cons.2 ne)).congr fun _ _ _ _ => by
    simp [Reach.gathered, comp_def, List.sum_map_mul_left]
variable [Fact Sane] {P : Menu.Common.V} {ps : List Far.Piece.V}
set_option maxHeartbeats 800000 in
theorem makes_farHeads (far : Depth.far) (ok : Deal.ok) (fair : Reach.Int.fair C) (alone : P.layout = alone.V) (p : List.Forall₂ FarPieced (List.range Deal.pieces) ps) :
    Makes (Far.heads.V C ps) fun heads => IntsHeaded room L P heads (farHeads C) (FarReads L) := by
  unfold Far.heads.V
  refine .bind .require fun _ few => (makes_marked Names.bare).bind fun _ ⟨opening, e0, r0, v0⟩ => (makes_marked Names.bare).bind fun _ ⟨past, e1, r1, v1⟩ =>
    (makes_warmth ok).bind fun warm ⟨rw, vw⟩ => (makes_marked Names.bare).bind fun _ ⟨part, e2, r2, v2⟩ => (makes_marked Names.bare).bind fun _ ⟨seen, e3, r3, v3⟩ =>
    (makes_marked Names.bare).bind fun _ ⟨more, e4, ⟨r4, g4⟩, v4⟩ => (makes_marked Names.bare).bind fun _ ⟨late, e5, ⟨r5, g5⟩, v5⟩ => .pure fun x layer i Y site booked input => ?_
  subst e0 e1 e2 e3 e4 e5
  replace few := (of_decide_eq_true few).2
  obtain ⟨A, P', first, rest, swap, cos, sin, last, _, _⟩ := x
  obtain ⟨site, rfl, rfl, -⟩ := site
  let Z := intsZone layer "block"; let K := blockMasks i; let Z' := intsZone layer "far"; let E := intsQueries
  have : Switch layer "ints" "far" := O.switches ⟨_, .tail _ (.head _), rfl, by simp [far]⟩
  have nest : Up layer "ints" "far" → Up layer "ints" "block" := fun h => (O.two (a := "near") (by simp [nesting, far])).1.2 (.inr h)
  have u : HeadVars Z K intsAxles E intsKeys := headed_ints (by unfold Masks.Lacks; evals) fun _ => by evals
  have u' : HeadVars Z' (farMasks (i + 1)) intsAxles E intsKeys := headed_ints (by unfold Masks.Lacks; evals) fun _ => by evals
  have inner : Inner Z' (kindView layer "ints" "block") := inner_view nest
  have seats : KL.Menu.seats room := by decide
  unfold blockOf
  refine .made (makes_turning room L (i + 1) site.moved seats rfl) fun r ⟨pub, turn⟩ => .made makes_kind ?_
  rintro _ rfl
  refine .made (makes_siteShort (w := intsLayer) (by decide) rfl (by decide +kernel)) fun boost ⟨_, vb⟩ => ?_
  let H y := FarReads L y ∧ Zoned Z y ((Ints.three, [Menu.byte codeFinest]) :: onChannels room) input ((held i "stream/features" (tok room [Ints.three, Menu.channel])).val y.W)
  let x : Site.V := ⟨intsAxles, P', first, rest, swap, cos, sin, last, layer, kindView layer "ints" "block"⟩
  let x' : Site.V := { x with first := opening, notFirst := past }; let z : Site.V := { x with m := kindView layer "ints" "far" }
  have : Kinded Z x.m := inferInstanceAs (Kinded Z (kindView ..)); have : Kinded Z' z.m := inferInstanceAs (Kinded Z' (kindView ..))
  have words y (k : H y) : SiteWords intsLayer layer (i + 1) y := k.1.words.intsLayer
  have hw y (k : H y) E key more q (m : q ∈ intsLayer.arrays) (s : q.1 = E.map (Readable.volume ·.2) ++ more) (j : key ∈ q.2) : HeadWords (i + 1) E x key more y :=
    by rw [HeadWords, ← s]; exact (words y k).arrays q m key j
  have angles y (k : H y) : AnglesAt y := fun key m => by
    have := k.1.words.intsTurns m; rwa [Menu.longest, reach_far far] at this
  have fit y (k : H y) := fit_intsWhole (B := room) (layer := layer) (σ := farStored) k.1.words
  obtain ⟨⟨⟨r6, a6⟩, ⟨r7, a7⟩, -⟩, r8, a8⟩ := (and_congr_left' (by simp only [List.forall_mem_cons]; rfl)).1 pub
  let t := Ints.wordOf (i + 1) "words/turns"; let angle key := Llama.angle room 0 key [cA]; let w := Reach.Int.words (i + 1)
  let warmth := Reach.byNext (Ints.weight 0 "words/warm" (each [Reach.heat]))
  have nn {a : Tensor.V} (h : ∀ w, w ∈ a.axes ↔ w ∈ span :: Model.pos :: coordinate) : Tensor.number?.V a = none := Eqs.no_number (List.ne_nil_of_mem ((h _).2 (.head _)))
  have by' (a) : x'.toCommon.layout.byPosition a = a := by rw [show x'.toCommon.layout = _ from alone]; rfl
  have big {a} (r : (Tensor.reads.V a = [] ∧ _) ∧ _) : Tensor.reads.V (2 ^ 11 * a) = [] := public_mul public_pow r.1.1 ⟨.inr (nn r.2), .inl r.1.2⟩
  have tk : Turning room intsKeys Z K x' H (r.1 + r.2.2) (t * angle "words/cos" + (1 - t)) ∧ Turning room intsKeys Z K x' H r.2.1 (t * angle "words/sin") := by
    refine ⟨⟨⟨by' _ ▸ reads_add ⟨r6.2, formless a8⟩ r6.1 r8, by evals⟩, fun y k => by' _ ▸ ?_⟩, ⟨by' _ ▸ r7.1, by evals⟩, fun y k => by' _ ▸ ?_⟩ <;>
      obtain ⟨p, q, s⟩ := turn y (words y k) (angles y k)
    exacts [((p.mono (by in_dicts)).add (s.mono (List.nil_subset _))).on.1, (q.mono (by in_dicts)).on.1]
  have tq : Turning room E Z K x' H (2 ^ 11 * r.1 + r.2.2 * warm) (pow2 11 * t * angle "words/cos" + (1 - t) * warmth) ∧
      Turning room E Z K x' H (2 ^ 11 * r.2.1) (pow2 11 * t * angle "words/sin") := by
    refine ⟨⟨⟨by' _ ▸ ?_, by evals⟩, fun y k => by' _ ▸ ?_⟩, ⟨by' _ ▸ big ⟨r7, a7⟩, by evals⟩, fun y k => by' _ ▸ ?_⟩
    · have n := And.intro (rw.1.2.scaled r8) (Eqs.no_number (a := r.2.2 * warm) (let ⟨_, m⟩ := List.exists_mem_of_ne_nil _ rw.2; List.ne_nil_of_mem (mem_mul.2 (.inr m))))
      exact public_add (big ⟨r6, a6⟩) (public_mul r8 rw.1.1 ⟨.inl (formless a8), .inl rw.1.2.no.1⟩) ⟨.inr n, .inl n.1⟩
    all_goals obtain ⟨p, q, s⟩ := turn y (words y k) (angles y k)
    · rw [show K.sums _ = pow2 11 * t * angle "words/cos" + (1 - t) * warmth by computes]
      exact ((((Is.ofNat (k := 2)).pow.mul (p.mono (by in_dicts))).add ((s.mono (List.nil_subset _)).mul ((vw y k.1.deal (k.1.words.warm far)).mono (by in_dicts)))).congr
        fun _ _ _ => by simp only [Ex.val_add, Ex.val_mul, mul_assoc]; rfl).on.1
    · rw [show K.sums _ = pow2 11 * t * angle "words/sin" by computes]
      exact (((Is.ofNat (k := 2)).pow.mul (q.mono (by in_dicts))).congr fun _ _ _ => by simp only [Ex.val_mul, mul_assoc]; rfl).on.1
  refine (Does.projectOn room (i + 1) Z K x' (roots := []) Reach.opening (1 - Reach.opening) _ _ _ _ .none .none (.of (i + 1) E x' _ booked rfl ⟨rfl, rfl⟩) (fun y k => ?_) (by evals)
    (by omega) (by omega) site.swap tk tq (normed_none room (i + 1) Z K x' u.asks) (normed_none room (i + 1) Z K x' u.given)).bind ?_
  · refine ⟨⟨(fit y k).mono (by in_dicts), (fit y k).mono (by in_dicts), (fit y k).mono (by in_dicts)⟩, k.2,
      ⟨hw y k _ "q" [64] _ (.head _) rfl (.head _), hw y k _ "k" [64] _ (.tail _ (.head _)) rfl (.head _)⟩,
      (v0 y _ _ fun η e m => ?_).on, (v1 y _ _ fun η e m => ?_).on⟩
    · simp only [decide_eq_true_eq, starts_iff m]; exact Deal.val_opening k.1.deal m.ok
    · simp only [decide_eq_true_eq, starts_iff m]; show 1 + -1 * Reach.opening.val y.W e = _
      rw [Deal.val_opening k.1.deal m.ok]; split <;> simp [*]
  rintro _ l₁ ⟨q, k, v, _, _, ⟨i₁, rfl, -⟩, -, T₁⟩
  rw [show Deal.n * positions = 8192 * Deal.n by rw [far_axes.2.2.2.2.2.2, mul_comm]]
  refine (Does.rowWordsOn room (i + 1) Z K x).bind fun s l₂ ⟨⟨i₂, tb⟩, T₂⟩ => .one (.siteStore Z x ⟨.cell, i + 1, "row_top"⟩ (Seats.groups room ++ E.map (·.2))) fun top st => ?_
  let H' y := H y ∧ JoinReads L (i + 1) x.m.tokens x q k v top boost y
  refine (Does.nearPiece (layer := layer) (H := H') (x := x) fair few site.toCommons fun y h => ⟨h.2, v2 y _ _ fun η e m => ?_, v3 y _ _ fun η e m => ?_⟩).bind fun a l₃ ⟨⟨i₃, a₃⟩, T₃⟩ =>
    (Does.mapRel p fun j m q P => Does.farPiece (layer := layer) (H := H') (x := z) (m := x.m) fair far few ok (List.mem_range.1 m) P nest fun y h => { h.2 with }).bind
    fun _ _ ⟨all, e₁, e₂, T₄⟩ => ?_
  · have := split_seg (A := Far.seat ++ [keySpan]) m (by simp)
    rw [List.append_assoc] at this
    simp only [List.cons_append, List.nil_append] at this
    simp only [this, cut_far (v := Axis.keyspan room) m ⟨by simp, by simp⟩ far_axes.2.2.2.2.1, decide_eq_true_eq]; exact Deal.val_part h.1.1.deal m.ok
  · have := split_seg (A := Far.seat ++ [span]) m (by simp)
    simp only [show [card, slot, span, Far.segment] = Far.seat ++ [span] ++ [Far.segment] from rfl, this, cut_far (v := room.span) m ⟨by simp, by simp⟩ far_axes.2.2.1, decide_eq_true_eq]
    exact Deal.val_seen h.1.1.deal m.ok
  subst e₁ e₂
  let up := Sized.switch (i + 1) "far"; let j := farLayer (i + 1); let tops := Reach.Int.farTops (i + 1); let n := 35 + Reach.Int.ties
  let marks := gathered up (.sum seg (atTop halving (Reach.Int.past C) (Reach.Int.nearTops (i + 1)))) fun l => atTop halving (Reach.Int.past C) (tops l)
  have sw y (h : H y) e : up.val y.W e = if Up layer "ints" "far" then 1 else 0 := by
    simpa [up, Sized.switch, KL.Menu.word, Ints.weight] using h.1.words.switch (layer := layer) (family := "ints") (kind := "far") e ⟨_, .tail _ (.head _), rfl, by simp [far]⟩
  have vl y (h : H y) := v5 y (headsOn room E) (Reach.late.val y.W) fun η e m => by
    simp only [chunk_seat m ⟨by simp [seats_room], by simp [seats_room]⟩, decide_eq_true_eq, Deal.val_late h.1.deal m.ok, gt_iff_lt, pos_iff_ne_zero, ite_not]
  have vb' y (h : H y) := v4 y (headsOn room E) (Reach.rowBeyond.val y.W) fun η e m => by
    simp only [show [card, slot, span] = Far.seat ++ [span] from rfl, cut_far (v := room.span) m ⟨by simp [seats_room], by simp [seats_room]⟩ far_axes.2.2.1, decide_eq_true_eq]
    exact Deal.val_beyond h.1.deal m.ok
  have ex : Exactly K E (Spec.varsOf (tok room [gA, hA])) := .eval (by evals)
  have each' : ∀ z ∈ all, (∀ v ∈ z.2, v.Inside) ∧ Axed z.1 ∧ Formless z.1.1 := ((List.forall₂_and_left ..).1 T₄.flip).1
  have many : 0 < Deal.n ∧ 0 < Deal.pieces := by unfold Deal.ok at ok; unfold Deal.pieces; omega
  have ties : 0 < Reach.Int.ties := Nat.size_pos.2 (by omega)
  refine (Does.averageOn room (i + 1) Z K x marks (Reach.Int.factor (i + 1) * Reach.Int.joinedOf (i + 1) "total" []) (Reach.Int.joinedOf (i + 1) "mix" [pA, cA])
    (pow2 27 * Ints.weight (i + 1) "words/o" (each [gA, hA])) (Reach.Int.factor (i + 1) * w.number n 27) tb ⟨ties, by decide, by decide⟩
    (coarse_by (Y := Z') (B := room) (m := z.m) ⟨r5, r4⟩ ⟨g5, g4⟩) ?_ (free_gathered (by evals) fun _ => by evals) (by evals)).mono fun o l₅ ⟨⟨i₅, _⟩, T₅⟩ => ⟨?_, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨.of ex (free_gathered (by evals) fun _ => by evals), .of ex (List.append_subset.2 ⟨by evals, free_gathered (by evals) fun _ => by evals⟩),
      .of ex (by evals), .of ex (by evals), nofun⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap]
    exact ⟨i₁, i₂, trivial, i₃, fun z m => (each' z m).1, i₅⟩
  have ax : ∀ b ∈ all.map (·.1), Axed b := List.forall_mem_map.2 fun z m => (each' z m).2.1
  have join {y D own f} {π : Tensor.V × Tensor.V × Tensor.V → Tensor.V} (ne : ∀ b, Axed b → (π b).axes ≠ []) (h : Eqs Z y D (π a) (Spec.Ex.val y.W own))
      (g : List.Forall₂ (fun k z => Eqs Z y D (π z.1) ((up * Reach.given k (f k)).val y.W)) (List.range Deal.pieces) all) :
      Eqs Z y D (added.V ((a :: all.map (·.1)).map π)) ((gathered up own f).val y.W) :=
    Eqs.gathered h ⟨ne _ a₃, List.forall_mem_map.2 fun b m => ne b (ax b m)⟩ (by rw [List.map_map]; exact List.forall₂_map_right_iff.2 g)
  have form : Tensor.form?.V (added.V ((a :: all.map (·.1)).map (·.1))) = none := by
    obtain rfl | ⟨init, z, rfl⟩ := all.eq_nil_or_concat
    · have := T₄.length_eq; simp at this; omega
    simpa [comp_def] using (each' z (by simp)).2.2.added (l := a.1 :: init.map (·.1.1))
  have T₄ := Tells.each (H := H') (names := fun k => pieceKeys.map (⟨.cell, j k, ·⟩)) (R := fun k y => Dimmed (farMasks (i + 1)) y (Reach.Int.farRules C (i + 1) k))
    (tab := fun k => [(farMasks (i + 1)).tab (Reach.Int.farTable C (i + 1) k)]) (post := fun k z => Totals' Z z _ _ _) (T₄.imp fun _ _ h => h.2)
  refine (T₁.append (fun _ => id) (by simp [HeadRules.own, Kinds.tabs, farHeads, IntsCut.farTables]; exact ⟨.inl rfl, .inr (.inl rfl)⟩)
    (T₂.append (fun y h => (fit y h.1).mono (by in_dicts)) (List.nil_subset _)
    (.stored Z E (Dict.valid _) (.of_eq u.axes.1.symm) (w.number 0 35 - .num (Reach.Int.near C).bound) st ⟨by evals, by evals⟩
      (fun y h => ⟨(fit y h.1.1).mono (by in_dicts), ?_⟩)
    (T₃.append (fun y h => ⟨h.1.1.1, h.1.1.1.1, h.1.1.2.1.1, h.1.1.2.1.2.1, h.1.1.2.1.2.2, h.2, vb y _ _ (words y h.1.1.1)⟩)
      (by simp [HeadRules.own, Kinds.tabs, farHeads, IntsCut.farTables])
    (T₄.append (fun y h => have h := h.1; ⟨h.1.1.1, h.1.1.1.1, h.1.1.2.1.1, h.1.1.2.1.2.1, h.1.1.2.1.2.2, h.2, vb y _ _ (words y h.1.1.1)⟩)
      (fun t m => ?_) (T₅.mono (fun y h => ?_) .rfl (fun _ _ => .rfl) (by simp [HeadRules.own, Kinds.tabs, farHeads, IntsCut.farTables]; exact .inr (.inr (.inr (.inl rfl)))))))))).mono
    (fun _ => id) .rfl (fun y _ => ?_) fun _ => id
  · have := Zoned.run (first := 0) (k := 35) h.2 (by simp [tb.width])
    rw [show Grid.field.V s "top" = s.run 0 35 from tb.field _, Site.bound.V]
    exact (Zoned.congr (by lit) fun _ _ _ _ => by simp [Reach.Int.near, Llama.soft, w, Reach.Int.words]; rfl).1
  · obtain ⟨l, m, e⟩ := List.mem_flatMap.1 m
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map_of_mem m, (List.mem_singleton.1 e).symm⟩))
  · obtain ⟨⟨⟨⟨⟨h, -⟩, s⟩, -⟩, p⟩, q⟩ := h
    refine ⟨⟨(fit y h).mono (by in_dicts), s, hw y h _ "o" [] _ (.tail _ (.tail _ (.head _))) rfl (.head _)⟩, ?_,
      ⟨_, _, Eqs.coarserBy (Y := Z') (B := room) (m := z.m) ⟨r5, r4⟩ (vl y h) (vb' y h) fun e _ => sw y h e, join (fun _ => (·.2.1)) p.2.1 (q.imp fun _ _ h => h.2.1), fun e => ?_⟩,
      fun _ => rfl, ?_⟩
    · rw [Masks.sums_sub, show K.sums marks = marks from sums_gathered Masks.sums_number fun _ => Masks.sums_number]
      exact ((join (fun _ => (·.1)) p.1 (q.imp fun _ _ h => h.1)).sub_one form).congr fun _ _ _ _ => (Ex.val_sub marks 1).symm
    · rw [Masks.sums_mul, Masks.sums_mul, show K.sums (Reach.Int.factor _) = Reach.Int.factor (i + 1) by computes, Reach.Int.joinedOf,
        sums_gathered (by computes) fun _ => by computes, Masks.sums_number]
      constructor <;> rw [Ex.val_mul] <;> congr 1 <;> simp [Reach.Int.factor, Reach.coarser, up, pow2]
    · rw [Reach.Int.joinedOf, sums_gathered (by computes) fun _ => by computes]
      exact join (fun _ => (·.2.2)) p.2.2 (q.imp fun _ _ h => h.2.2)
  · rw [Kinds.known, show (farHeads C).own (i + 1) = [(K, _, .all (IntsCut.farRules (i + 1) C)), (farMasks (i + 1), _, Reach.Int.farAll C (i + 1))] from rfl]
    simp only [IntsCut.farRules, Reach.Int.attends, Reach.Int.farAll, masked_all, List.forall_mem_cons, List.forall_mem_map, Norming.none, keptHeads,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Reach.Int.rowRules, masked_iff (R := ⟨_ :: _ :: _ :: _ :: _, _ :: _, _⟩), masked_iff (R := ⟨[], _, _⟩)]
    exact ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, e, f, ⟨g, h⟩, k, m, ⟨n, o, p, q, r⟩, s⟩ => ⟨⟨⟨a, b, c, g, m, h, ⟨n, o, p, q, r, f⟩, e, s⟩, k⟩, fun u => List.forall_mem_cons.2
        ⟨(d u).1, List.forall_mem_singleton.2 (d u).2⟩⟩,
      fun ⟨⟨⟨a, b, c, g, m, h, ⟨n, o, p, q, r, f⟩, e, s⟩, k⟩, d⟩ => ⟨⟨⟨a, b, c⟩, fun u => ⟨d u _ (.head _), d u _ (.tail _ (.head _))⟩⟩, e, f, ⟨g, h⟩, k, m, ⟨n, o, p, q, r⟩, s⟩⟩
end Readable.Direct
