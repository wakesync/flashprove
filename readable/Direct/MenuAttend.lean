-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The heads' output, for the families ints and wide. -/
import Direct.MenuAverage
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open Nemotron (tok each earlier Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA)
open KL.Menu (channel)
open KL.Spec.Reach (more)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts) (i : ℕ) (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m]
  {E F : Dict} [X : HeadVars Z K x.toAxles E F] {H : Known}
/-- What attention reads. -/
structure AttendReads (E F : Dict) (q k v : Atom.V) (y : Both) : Prop where
  (fit : Fit' K Z y E) (tiled : HasTiles B L y) (words : HeadWords i E x "o" [] y)
  q : NamedOn y ⟨.cell, i, "q"⟩ (entryGroups B E) (x.m.tokens ++ x.toAxles.queries) q
  k : NamedOn y ⟨.cell, i, "k"⟩ (entryGroups B F) (x.m.tokens ++ x.toAxles.keys) k
  v : NamedOn y ⟨.cell, i, "v"⟩ (entryGroups B F) (x.m.tokens ++ x.toAxles.keys) v
section
omit S
variable (E F)
def productsBy : Spec.Ex := letI := KL.Menu.fold B
  (Spec.triangle B * held i "q" (tok B E.entries) * held i "k" (earlier B F.entries)).sums [B.span, Axis.keyspan B, pA, cA]
/-- The own rules of the scores. -/
def scoreRulesBy (window : ℕ) (score : Spec.Ex) (P : Exp) : List Spec.Ex := letI := KL.Menu.fold B
  let ceiling := Spec.Ex.num (2 ^ 35 + (2 ^ 34 - 256) + window + 1)
  let top := Spec.Ex.sum B.span (inRow B * ((cell i "heads" (tok B E.vars)).number 0 35 - .num (2 ^ 34 - 256) - ceiling))
  (ceiling + top - later B * top - score - P.gap) :: ((cell i "scores" (tiledBy B E)).plane P.late - later B) :: P.entry
def rowRulesBy (P : Exp) : Rules := letI := KL.Menu.fold B
  let w := cell i "heads" (tok B E.vars); let n := 35 + tieBits B; let sto key := held i key (tiledBy B E); let o := cell i "o" (tok B E.entries)
  let twice := w.number (n + (19 + more)) (34 + more) + w.number (n + (19 + more) + (34 + more)) (34 + more) + 1
  let seen := [Axis.tile B, Axis.keyspan B, Axis.key]
  { bits := [(w, n + (19 + more) + (34 + more) + (34 + more)), (o, 16)]
    zero := [sto "coarse" - P.coarse, sto "fine" - P.fine, sto "P" - sto "coarse" * sto "fine",
      (inRow B * P.top).sums [Axis.tile B, Axis.key] - 1 - w.number 35 (tieBits B), 2 * (Spec.triangle B * sto "P").sums seen - twice,
      (2 * w.number n (19 + more) - 1) * twice + 2 * w.number (n + (19 + more)) (34 + more) - 4 * Ints.weight i "words/o" (each E.vars),
      held i "mix" o.ixs - (Spec.triangle B * sto "P" * held i "v" (earlier B F.entries)).sums seen,
      held i "o/value" o.ixs - (o.number 0 16 - pow2 15 - 128)] }
end
section
omit X
variable {B i Z K x} {A : Axes} {y : Both}
theorem longest_eq (seats : KL.Menu.seats B) : B.longest = B.spans := by
  unfold Batch.longest; rcases seats with h | ⟨-, h | h⟩ <;> simp [h]
theorem ties_eq (seats : KL.Menu.seats B) : (positions - 1).size = tieBits B ∧ 0 < tieBits B := by
  have := S.spans
  rw [tieBits, longest_eq seats, positions, S.position, this.1]
  exact ⟨by simp [span, axis, Model.pos, mul_comm], Nat.size_pos.2 (by omega)⟩
/-- A key's tensor, read at the keys of a tile. -/
theorem HeadAxes.asKey (h : HeadAxes F Z K A) {n} {a : Atom.V} (p : NamedOn y n (entryGroups B F) (x.m.tokens ++ (A ++ pair :: coordinate)) a) :
    Zoned Z y (F ++ (inOneHead ++ [(B.card, [card]), (B.slot, [slot]), (Axis.keyspan B, [keySpan]), (Axis.key, [Model.key])]))
      (Tensor.rename.V a position [keySpan, Model.key]) ((Spec.Ex.leaf n (earlier B F.entries)).val y.W) := by
  have := h.marks; have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone; have := h.listed
  let D : Dict := (F ++ inOneHead) ++ [(B.card, [card]), (B.slot, [slot]), (Axis.keyspan B, [span]), (Axis.key, [Model.pos])]
  have s : Spells D (earlier B F.entries) ([card] :: [slot] :: ([span] ++ [Model.pos]) :: (F ++ inOneHead).map (·.2)) :=
    .one (by simp [D]) (.one (by simp [D]) (.two (by simp [D]) (by simp [D]) (spells_each _ rfl (List.subset_append_left ..))))
  have V : Dict.Valid ((B.span, [span]) :: (Spec.pos, [Model.pos]) :: ((F ++ inOneHead) ++ [(B.card, [card]), (B.slot, [slot])])) := Dict.valid _
  have ne : Model.pos ≠ span := fun e => (List.nodup_cons.1 V.nodup).1 (e ▸ .head _)
  have b : Readable.bare position = [span, Model.pos] ∧ Readable.bare [keySpan, Model.key] = [keySpan, Model.key] := ⟨by rw [S.position]; rfl, rfl⟩
  refine (p.on (D := D) (by simp only [entryGroups, Seats.groups, S.position]; exact s)
    (lights_tokens fun _ k => .inl (Dict.axes_mono (List.subset_append_left ..) (h.perm.subset k)))).rename (b.1 ▸ Names.bare) (b.2 ▸ Names.bare)
    (by simp [S.position]; exact ⟨rfl, rfl⟩) (fun q m => ?_) fun q m i _ => KindZone.all [span, Model.pos] (by decide +kernel) _ (b.1 ▸ (List.of_mem_zip m).1) i
  have off q (m : q ∈ (F ++ inOneHead) ++ [(B.card, [card]), (B.slot, [slot])]) : q.2.map (newName [span, Model.pos] [keySpan, Model.key]) = q.2 :=
    map_newName_apart fun u k z => (List.nodup_append.1 (show ([span, Model.pos] ++ _).Nodup from V.nodup)).2.2 u z u (List.mem_flatMap.2 ⟨q, m, k⟩) rfl
  rw [b.1, b.2]
  simp only [D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | rfl | rfl | rfl | rfl
  · rw [off q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, m, true_or])]; revert q; simp only [List.mem_append, List.mem_cons]; tauto
  · rw [off _ (by simp)]; simp
  · rw [off _ (by simp)]; simp
  · simp [newName]
  · simp [newName, List.lookup_cons, beq_false_of_ne ne]
omit S in
theorem free_triangle {v} : v ∈ (@Spec.triangle _ (KL.Menu.fold B) B).free ↔ v = tileVar B ∨ v = B.span ∨ v = Axis.keyspan B := by
  unfold Spec.triangle; split <;> free_simp []
omit S in
theorem sums_later (h : K.Lacks [4, 5, 13, 14, 19, 35, 36]) : letI := KL.Menu.fold B
    K.sums (later B) = later B ∧ ∀ v ∈ (later B).free, K.find v = none := by
  have u : K.Lacks [0, 1, 2, 3, 7, 8, 9] := Usual.lacks
  have a : K.find B.span = none := u.find; have b : K.find (Axis.keyspan B) = none := h.find; have c : K.find B.listed = none := h.find (by simp [Batch.listed])
  have f5 : K.find (tileVar B) = none := h.find; have f6 : K.find Axis.key = none := h.find
  have f7 : K.find B.card = none := u.find; have f8 : K.find B.slot = none := u.find; have f9 : K.find Spec.pos = none := u.find
  refine ⟨?_, fun v m => ?_⟩
  · unfold later; split <;> simp [Spec.ahead, show @Fold.on (KL.Menu.fold B) = true from rfl, foreign, datum, Batch.reads, Spec.triangle, Spec.Ex.sums, Masks.masked_none, a, b, c]
  · unfold later at m
    split at m <;> simp only [Spec.ahead, show @Fold.on (KL.Menu.fold B) = true from rfl, if_true, foreign, datum, Batch.reads] at m <;> free_simp [free_triangle] at m <;> grind
end
include X in
/-- **Attention.** zs are the rules of the scores, in any order. -/
theorem Does.attendOn {q k v : Atom.V} {fields window exp scored} (score : Spec.Ex) (P : Exp) (zs : List Spec.Ex)
    (C : Commons B L x.toCommon) (seats : KL.Menu.seats B) (known : ∀ y, H y → AttendReads B L i Z K x E F q k v y)
    (power : Powered Z K (tilesOn B E) (scoreGroups E) (cell i "scores" (tiledBy B E)) fields exp P) (pos : 0 < (fields.map (·.2)).sum)
    (scores : ∀ a, Does (scored a) fun b l => l = [] ∧ ∀ y, H y → Zoned Z y (tilesOn B E) a ((productsBy B i E F).val y.W) →
      Zoned Z y (tilesOn B E) b ((K.sums score).val y.W)) (under : MaskedIn K E score) (same : ∀ z, z ∈ zs ↔ z ∈ scoreRulesBy B i E window score P) :
    let b := tab (cell i "scores" (tiledBy B E)) (fields.map (·.2)).sum [] zs
    let out := outputBy B i E.entries (40 + more) ((cell i "heads" (tok B E.vars)).number (35 + tieBits B) (19 + more))
    Does (Site.attend.V x (↑q, ↑k, ↑v) fields window exp scored) fun r l => ((∀ v ∈ l, v.Inside) ∧ ∀ u, u ∈ r.axes ↔ u ∈ tokens ++ Readable.bare x.toAxles.queries) ∧
      Tells H l (["heads", "scores", "coarse", "fine", "P", "mix", "o", "o/value", "o/rest"].map (⟨.cell, i, ·⟩) ++ P.names)
        (fun y => (Dimmed K y b.own ∧ Dimmed K y out.own ∧ Dimmed K y (rowRulesBy B i E F P)) ∧ P.rules y) [K.tab b, K.tab out]
        fun y => Zoned Z y (entriesOn B E) r ((held i "o/value" (tok B E.entries) + 128).val y.W) := by
  let _ := KL.Menu.fold B
  intro b out
  have hq := X.asks; have hk := X.given; have := X.queries; have := hq.marks
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone
  have : Z.Marks x.toAxles.queries := inferInstanceAs (Z.Marks ((x.toAxles.query :: x.toAxles.heads) ++ pair :: coordinate))
  have us : K.Lacks [0, 1, 2, 3, 7, 8, 9] := Usual.lacks; have ul := X.lacks
  have f1 : K.find B.span = none := us.find; have f2 : K.find (Axis.keyspan B) = none := ul.find; have f3 : K.find pA = none := ul.find
  have f4 : K.find cA = none := ul.find; have f5 : K.find (tileVar B) = none := ul.find; have f6 : K.find Axis.key = none := ul.find
  have f7 : K.find B.card = none := us.find; have f8 : K.find B.slot = none := us.find; have f9 : K.find Spec.pos = none := us.find
  have V : (tilesOn B E).Valid := Dict.valid _
  let c := cell i "scores" (tiledBy B E); let w := cell i "heads" (tok B E.vars)
  have sp : Spells (tilesOn B E) c.ixs (scoreGroups E) := by
    have := spells_each (D := tilesOn B E) ([(B.card, [card]), (B.slot, [slot]), (tileVar B, [row, fold]), (Spec.pos, [Model.pos])] ++ E ++ [(Axis.key, [Model.key])])
      (vs := B.card :: B.slot :: tileVar B :: Spec.pos :: E.vars ++ [Axis.key]) (by simp [Dict.vars]) (by inside)
    simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at this; exact this
  have ex : Exactly K (tilesOn B E) (cellVars c) := fun v n => by
    have : v ≠ B.span := by rintro rfl; exact n f1
    simp [c, cellVars, Free.plane, cell, tiled, Free.each, Dict.vars]; tauto
  have fit y (k : H y) : Fit' K Z y (tilesOn B E) := have f := (known y k).fit
    f.append ((((((⟨f.1, nofun⟩ : Fit' K Z y []).free f6 (KindZone.all _)).free f9 (KindZone.all _)).free f5 (KindZone.all _)).free f7 (KindZone.all _)).free f8 (KindZone.all _))
  obtain ⟨ties, tp⟩ := ties_eq seats
  have la := sums_later (B := B) ul
  unfold Site.attend.V
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine (Does.rowWordsOn B i Z K x).bind fun sums l₀ ⟨⟨i₀, R⟩, T₀⟩ => .one (.scoreTableOn B Z K x c.table (scoreGroups E)) fun t ⟨G, ts⟩ => ?_
  rw [ties] at R T₀
  have ta : (Grid.axes.V t).Perm (tilesOn B E).axes := by
    have e : Readable.bare (card :: x.m.slot :: row :: fold :: Model.pos :: Model.key :: x.toAxles.query :: x.toAxles.heads) =
        card :: slot :: row :: fold :: Model.pos :: Model.key :: E.axes :=
      X.axes.1 ▸ congrArg (card :: · :: row :: fold :: Model.pos :: Model.key :: _) (inferInstance : Inner Z x.m).bare
    rw [← G.axes]; refine (ts.map _).trans (.trans (.of_eq e) (List.perm_iff_count.2 fun _ => ?_))
    simp only [Dict.axes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.count_append, List.count_cons, List.count_nil]; omega
  have : Z.Marks (Grid.sized.V t) := Zone.Marks.sub ts.subset
  have u : Z.Spans (tilesOn B E) (Grid.sized.V t) := Zone.spans_perm ((inferInstance : Kinded Z x.m).switched.mono fun _ k => ts.symm.subset (by simp_all)) (G.axes ▸ ta)
  have laid : Covers (scoreGroups E) (Grid.axes.V t) := by
    have q : (scoreGroups E).flatten.Perm (Grid.axes.V t) := .trans (List.perm_iff_count.2 fun _ => by
      simp only [Dict.axes, List.flatMap_def, List.flatten_append, List.flatten_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_nil,
        List.count_append, List.count_cons, List.count_nil]; omega) ta.symm
    exact ⟨q.nodup_iff.2 G.fair.axes.1, q.subset, fun _ m _ => q.symm.subset m⟩
  refine (power.does t G u laid).bind fun e _ ⟨form, he, r, l₁, l₂, el, ⟨N, er⟩, i₂, T₂⟩ => (scores _).bind fun sc _ ⟨en, hs⟩ =>
    .one .own fun _ _ => .one .own fun _ _ => ?_
  subst el en
  have se : Seats.dict B = tokDict B := rfl
  have n1 : ∀ v ∈ (Seats.dict B).vars, K.find v = none := by simp [Dict.vars, *]
  have n2 : ∀ v ∈ (scoreSeats B).vars, K.find v = none := by simp [Dict.vars, *]
  have tri : ∀ v ∈ (Spec.triangle B).free, K.find v = none := fun v m => by rcases free_triangle.1 m with rfl | rfl | rfl <;> assumption
  have row' : ∀ v ∈ (inRow B).free, K.find v = none := by simp [inRow, datum, Free.leaf, Free.each, *]
  have hw f k : MaskedIn K E (w.number f k) := (MaskedIn.planar (c := w) (Usual.exact K E) .number).left n1
  have hp key : MaskedIn K E (held i key (tiledBy B E)) := (MaskedIn.of ex fun _ => id).left n2
  let seen := [Axis.tile B, Axis.keyspan B, Axis.key]; let p := Spec.triangle B * held i "P" (tiledBy B E)
  refine Does.weightsOn Z K ⟨.cell, i, "coarse"⟩ ⟨.cell, i, "fine"⟩ ⟨.cell, i, "P"⟩ P.coarse P.fine G.fair V sp u laid form.1 form.2
    ⟨⟨Usual.stored i _ (by decide), Usual.stored i _ (by decide), Usual.stored i _ (by decide)⟩, ex,
      List.append_subset.2 ⟨power.planar.2.1.free, power.planar.2.2.1.free⟩⟩ fun a l₃ i₃ T₃ =>
    (Does.averageOn B i Z K x ((inRow B * P.top).sums [Axis.tile B, Axis.key]) (p.sums seen) ((p * held i "v" (earlier B F.entries)).sums seen)
      (Ints.weight i "words/o" (each E.vars)) (w.number (35 + tieBits B) (19 + more)) R ⟨tp, by omega, by omega⟩ coarse_one ?_ ?_ rfl).mono
    fun o l₄ ⟨⟨i₄, ax⟩, T₄⟩ => ⟨⟨?_, ax⟩, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨(MaskedIn.mul.2 ⟨.plain row', (MaskedIn.of ex power.planar.2.2.2).left n2⟩).sums, (MaskedIn.mul.2 ⟨.plain tri, hp _⟩).sums,
      fun v m => .inr (Free.each (vs := E.vars) ▸ show v ∈ varsOf (each E.vars) from m), hw _ _, nofun⟩
  · have := X.refines.1
    simp only [p, seen, Dict.entries_eq, tiled, Nemotron.earlier]; free_simp [free_triangle, Free.token]; grind
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    exact ⟨i₀, trivial, ⟨N.inside, i₂⟩, nofun, trivial, trivial, fun v m => (i₃ v m).1, i₄⟩
  have e0 : Grid.field.V sums "top" = sums.run 0 35 := R.field _
  have ws : 35 ≤ sums.table.width := by simp [R.width]
  have lq : Z.Lights (entriesOn B E) (Bounds' (x.m.tokens ++ x.toAxles.queries)) := (spans_kind _ hq.perm .rfl).1
  let z₁ := (scoreRulesBy B i E window score P).headD 0; let z₂ := c.plane P.late - later B
  have m₁ : MaskedIn K (tilesOn B E) z₁ := by
    have := (MaskedIn.mul.2 ⟨.plain row', MaskedIn.sub.2 ⟨MaskedIn.sub.2 ⟨hw 0 35, .num (j := 2 ^ 34 - 256)⟩,
      .num (j := 2 ^ 35 + (2 ^ 34 - 256) + window + 1)⟩⟩).inSum (v := B.span) |>.mono (E := tilesOn B E) (List.subset_append_left ..)
    exact MaskedIn.sub.2 ⟨MaskedIn.sub.2 ⟨MaskedIn.sub.2 ⟨MaskedIn.add.2 ⟨.num, this⟩, MaskedIn.mul.2 ⟨.plain la.2, this⟩⟩, under.mono (List.subset_append_left ..)⟩,
      .planar ex power.planar.1.1⟩
  have m₂ : MaskedIn K (tilesOn B E) z₂ := MaskedIn.sub.2 ⟨.planar ex .plane, .plain la.2⟩
  rw [e0]
  generalize hA : _ - sc - e.gap = A₁
  have own y (k : H y) (s : SitsOn Z y (headsOn B E) sums w) (s' : SitsOn Z y (tilesOn B E) t c) :
      Zoned Z y (tilesOn B E) A₁ ((K.sums z₁).val y.W) ∧ Zoned Z y (tilesOn B E) (e.last - x.toCommon.later) ((K.sums z₂).val y.W) := by
    have d := (known y k).tiled; obtain ⟨g, -, -, la'⟩ := he y s'
    have s := s.mono (E := [(B.span, [span])] ++ tilesOn B E) (by simp only [headsOn, se]; inside)
    have r := ((C.rows.2 y d).on (Z := Z)).mono (E := [(B.span, [span])] ++ tilesOn B E) (by inside)
    have l := ((C.later.2 y d).on (Z := Z)).mono (E := tilesOn B E) (by inside)
    have top := Zoned.sums' (A := [span]) [(B.span, [span])] (a := x.toCommon.rows * (sums.run 0 35 - Site.bound.V - (2 ^ 35 + Site.bound.V + window + 1)))
      (by unfold Site.bound.V; lit) (show Dict.Valid ((B.span, [span]) :: tilesOn B E) from Dict.valid _) .rfl (KindZone.all [span])
    have := hs y k ((Zoned.sums' (A := span :: keySpan :: pair :: coordinate) [(B.span, [span]), (Axis.keyspan B, [keySpan]), (pA, [pair]), (cA, coordinate)]
      (((((C.tiles.2 y d).on (Z := Z)).mono (by inside)).mul ((((known y k).q.on (spells_with _ rfl fun _ => id) lq)).mono (by simp only [se]; inside))).mul
        (X.pull (hk.asKey (known y k).k) (by inside) (by inside))) (Dict.valid _)
      (.of_eq (by rw [bare_eq (A := span :: keySpan :: pair :: coordinate) Names.bare]; simp [Dict.axes]))
      (by simpa [Dict.axes] using KindZone.all (span :: keySpan :: pair :: coordinate))).congr fun _ _ _ _ => by rw [productsBy, val_sums]; rfl)
    subst hA
    refine ⟨Zoned.congr (by unfold Site.bound.V at top ⊢; lit) fun _ _ _ _ => ?_, Zoned.congr (by lit) fun _ _ _ _ => by simp [z₂, la.1, c]⟩
    simp [z₁, scoreRulesBy, la.1, power.planar.1.1.sums, Masks.masked_none f1, inRow, datum, Dict.vars, Spec.summed, Ex.val_sum, w]
  let G₃ : Dict := [(tileVar B, [row, fold]), (Axis.keyspan B, [keySpan]), (Axis.key, [Model.key])]
  rw [List.nil_append, List.append_assoc]
  refine (T₀.append (fun y k => (known y k).fit) (by simp) (.tableK V sp G.fair u laid ⟨G.width, pos⟩ ⟨ex, fun v m => ?_⟩ (fun y k => fit y k.1)
    (.entries V N u (er ▸ power.entry) ex (fun y k => ⟨fit y k.1.1, k.2.2⟩) (T₂.append (fun y k => ⟨fit y k.1.1, k.2.2⟩) (by simp)
    (.ownK V z₁ ⟨.sub rfl, m₁.exactly ex power.planar.1.2.right.2.2⟩ G.fair u (fun y k => ⟨fit y k.1.1.1, (own y k.1.1.1 k.1.1.2 k.1.2.2).1.1⟩)
    (.ownK V z₂ ⟨.sub (Masks.head_plane (X.scores i)), m₂.exactly ex Touches.plane.left.2.2⟩ G.fair u (fun y k => ⟨fit y k.1.1.1, (own y k.1.1.1 k.1.1.2 k.1.2.2).2.1⟩)
    (T₃.append (fun y k => ⟨fit y k.1.1.1, (power.planar.2.1.sums K).symm ▸ (he y k.1.2.2).2.1, (power.planar.2.2.1.sums K).symm ▸ (he y k.1.2.2).2.2.1⟩) (by simp)
    (T₄.mono (fun y k => ?_) .rfl (fun _ _ => .rfl) (by simp [out, w])))))))
    fun _ => .masked (q := b) (.head _) V G.fair u ⟨rfl, G.width.symm⟩ sp (List.forall_mem_cons.2 ⟨ex.sub fun _ => id, fun z m => ?_⟩)
      fun y k => ⟨fit y k.1.1, fun _ η e m j ow => ?_⟩)).mono (fun _ => id) ?_ (fun y _ => ?_) fun _ => id
  · simp only [Usual.closed, List.append_nil, c, cell, tiled, Free.plane, Free.each, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with (rfl | rfl | rfl | rfl | m) | rfl; exacts [nofun, nofun, nofun, nofun, hq.fresh v (List.map_subset _ (List.subset_append_left ..) m), nofun]
  · obtain ⟨⟨⟨⟨k, s⟩, -, s'⟩, top⟩, pw⟩ := k; have d := (known y k).tiled
    have tw : Zoned Z y (G₃ ++ headsOn B E) (x.toCommon.tiles * a) (p.val y.W) :=
      (((C.tiles.2 y d).on (Z := Z)).mono (by simp only [headsOn, se]; unfold G₃; inside)).mul (pw.mono (by simp only [headsOn, se]; unfold G₃; inside))
    have free : ∀ u ∈ G₃.axes, ∀ j, Z.live u j := KindZone.all [row, fold, keySpan, Model.key]
    have sn : ∀ v ∈ seen, K.find v = none := by simp [seen, *]
    refine ⟨⟨(known y k).fit, s, (known y k).words⟩, (((Zoned.sums' (A := [row, fold, Model.key]) [(tileVar B, [row, fold]), (Axis.key, [Model.key])]
      ((((C.rows.2 y d).on (Z := Z)).mono (by simp only [headsOn, se]; inside)).mul (top.mono (by simp only [headsOn, se]; inside))) (Dict.valid _) .rfl
      (KindZone.all [row, fold, Model.key])).sub (.ofNat (k := 1))).congr fun _ _ _ _ => ?_).1,
      ⟨_, _, (Zoned.ofNat (k := 1)).1, (tw.sums' (A := [row, fold, keySpan, Model.key]) G₃ (Dict.valid _) .rfl free).1, fun e => ⟨?_, by simp [w]⟩⟩, by simp,
      ((Zoned.sums' (A := [row, fold, keySpan, Model.key]) G₃ ((tw.mono (by inside)).mul (X.pull (hk.asKey (known y k).v)
        (by simp only [entriesOn, se]; unfold G₃; inside) (by inside))) (Dict.valid _) .rfl free).congr fun _ _ _ _ => ?_).1⟩
    · rw [Masks.sums_sub, Masks.sums_sums (by simp [*]), Ex.val_sub, val_sums]; rfl
    · rw [Masks.sums_sums sn, val_sums, Nat.cast_one, one_mul]; rfl
    · rw [Masks.sums_sums sn, val_sums]; rfl
  · rcases List.mem_cons.1 ((same z).1 m) with rfl | m; · exact m₁
    rcases List.mem_cons.1 m with rfl | m; exacts [m₂, MaskedIn.planar ex (power.entry z m).planar]
  · have s : SitsOn Z y _ t c := Spread.on (k.2 _ (.head _)) G.fair sp u.1
    have o := own y k.1.1 k.1.2 s
    refine ⟨List.forall_mem_map.2 fun z r => ?_, List.forall_mem_singleton.2 (G.width ▸ (s.bits_at m j).1 (ow _ (.head _) rfl)), nofun⟩
    rcases List.mem_cons.1 ((same z).1 r) with rfl | r; · exact (o.1.1.zero_at m j).1 (ow (.own t _) (by simp) rfl)
    rcases List.mem_cons.1 r with rfl | r; · exact (o.2.1.zero_at m j).1 (ow (.own t _) (by simp) rfl)
    exact ((power.entry z r).planar.sums K).symm ▸ N.own s m j (fun v u => ow v (by simp [u])) z (er ▸ r)
  · exact List.perm_iff_count.2 fun _ => by simp only [cell, List.count_append, List.count_cons, List.count_nil, List.map_cons, List.map_nil]; omega
  · rw [show r c = P.entry from er]
    simp only [masked_iff, b, out, same, z₁, z₂, c, w, p, seen, scoreRulesBy, rowRulesBy, tab, List.forall_mem_cons, List.headD_cons, Nat.add_zero, cell, held,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, Dict.entries]
    constructor <;> (rintro h; casesm* _ ∧ _; and_intros <;> with_reducible assumption)
end Readable.Direct
