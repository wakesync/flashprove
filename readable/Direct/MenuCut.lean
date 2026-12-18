-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables, products with weights, codes and cuts of the hybrid family are those of KL.Super.Hybrid. -/
import Direct.MenuPieces
import Direct.MenuSuperSpec
import Direct.MenuSite
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid
open KL.Super.Hybrid (Source d)
open KL.Super.Axis (eighth)
open KL.Nemotron (tok)
variable [Setting] {K : Masks} {Z : Zone} {D : Dict} {x : Both} {a b : Tensor.V} {z ε : Spec.Ex} {A : Axes} {p : Part.V} {t : Grid.V} {n : Nm} {g : List Axes}
  {ixs : List Spec.Ix} {fields : List (String × ℕ)} {hashed : Bool} {name : String} {k : ℕ} {H R post : Known} {names : List Nm} {tabs : List Tab}

theorem axes_added {l : List Tensor.V} {v} : v ∈ (added.V l).axes ↔ ∃ a ∈ l, v ∈ a.axes := by
  have (s : Tensor.V) : v ∈ (l.foldl (· + ·) s).axes ↔ v ∈ s.axes ∨ ∃ a ∈ l, v ∈ a.axes := by
    induction l generalizing s <;> simp [mem_add, or_assoc, *]
  exact (this 0).trans (or_iff_right List.not_mem_nil)

/-! ## Products with weights -/
theorem mem_times {u} (G : b.Fair) : u ∈ (times.V a b).axes ↔ (u ∈ a.axes ∨ u ∈ b.axes) ∧ ¬(u ∈ a.axes ∧ u ∈ b.axes) := by
  rw [times.V, mem_summed fun v m => G.axes.2.1 v (List.mem_filter.1 m).1, mem_mul]; simp [and_comm]
/-- The sum over the common axes, which are E's. -/
theorem _root_.Readable.Direct.Zoned.times (E : Dict) {z'} (h : Zoned Z x (E ++ D) a ((K.sums z).val x.W)) (h' : Zoned Z x (E ++ D) b ((K.sums z').val x.W))
    (V : Dict.Valid (E ++ D)) (f : Fit' K Z x E) (e : ∀ u, u ∈ E.axes ↔ u ∈ a.axes ∧ u ∈ b.axes) (o : Dark Z x (a * b) E.axes) :
    Zoned Z x D (times.V a b) ((K.sums ((z * z').sums E.vars)).val x.W) := by
  have p := h'.fair.axes
  refine Zoned.sumsK E ((h.mul h').congr fun _ _ _ _ => by simp) V ?_ o f
  rw [bare_eq fun v m => p.2.1 v (List.mem_filter.1 m).1]
  exact (List.perm_ext_iff_of_nodup (p.1.filter _) (V.sub (List.sublist_append_left ..)).nodup).2 fun v => by simp [e, and_comm]
theorem Weighs.times (E : Dict) (w : Weighs Z x n g b) (h : Zoned Z x (E ++ D) a ((K.sums z).val x.W)) (s : Spells (E ++ D) ixs g) (u : g.flatten ⊆ (E ++ D).axes)
    (V : Dict.Valid (E ++ D)) (f : Fit' K Z x E) (e : ∀ u, u ∈ E.axes ↔ u ∈ a.axes ∧ u ∈ g.flatten) :
    Zoned Z x D (times.V a b) ((K.sums ((z * .leaf n ixs).sums E.vars)).val x.W) := by
  exact h.times E (w.on _ _ s u) V f (w.axes.1 ▸ e) (.right h.fair (w.dark.sub fun v m => ((e v).1 m).2))
/-- It is 0 where the weight is, on the axes that stay. -/
theorem Weighs.dark_times (w : Weighs Z x n g b) (G : a.Fair) (s : ∀ u ∈ A, u ∈ g.flatten ∧ u ∉ a.axes) : Dark Z x (times.V a b) A := by
  have p := w.dark.1.axes; have b : Bare (b.axes.filter (· ∈ a.axes)) := fun v m => p.2.1 v (List.mem_filter.1 m).1
  refine Dark.summed (.right G (w.dark.sub fun v m => (s v m).1)) ?_ ?_ <;> rw [bare_eq b]
  · exact ⟨p.1.filter _, b, fun v m => p.2.2 v (List.mem_filter.1 m).1⟩
  · exact fun v m k => (s v m).2 (by simpa using (List.mem_filter.1 k).2)

/-! ## Tables -/
/-- The planes that fill up an entry. -/
def spareOf (axes : Axes) (width : ℕ) : ℕ := let ways := [firstSlot axes (roundUp width 4), firstSlot axes width]
  roundUp width (4 / (volume (axes.drop ((ways.find? fun i => volume (axes.drop i) * width % 4 = 0).getD ways.head!))).gcd 4) - width
omit [Setting] in
theorem spareOf_nil : spareOf [] k = (4 - k % 4) % 4 := by
  simp [spareOf, firstSlot, roundUp, ceilDiv, volume, List.find?_cons]; omega
def widthOf (fields : List (String × ℕ)) : ℕ := (fields.map (·.2)).sum
def spareRules (c : Spec.Cell) (width spare : ℕ) : Rules := { zero := if spare = 0 then [] else [c.number width spare] }
/-- A table with these fields and spare planes, on the axes A. -/
structure Lain (p : Part.V) (A : Axes) (fields : List (String × ℕ)) (spare : ℕ) (hashed : Bool) : Prop where
  (on : FieldsOn p.grid (fields ++ [("spare", spare)]) hashed) (fielded : Fielded p fields 0) (sized : Grid.sized.V p.grid = A)
  (width : p.grid.table.width = widthOf fields + spare) (plain : p.start = "" ∧ p.latest = none)
variable [Booked]
/-- The table, and the constraint on its spare planes. -/
def Lies (p : Part.V) (n : Nm) (g : List Axes) (width spare : ℕ) (l : Log) : Prop := ∃ l', l = .table p.grid n g :: l' ∧
  ∀ K Z D c (S : Berth K Z D p.grid c g) H, Tends S H l' [] (spareRules c width spare) {} fun _ => True
variable [M : Outline] {m : Menu.View}
theorem Does.laid (n g) {tokens lane} (u : Fitted (tokens ++ A) ∧ lane.masks = []) (no : "spare" ∉ fields.map (·.1)) :
    Does (laid.V m name tokens A lane fields hashed) fun p l => Lies p n g (widthOf fields) (spareOf A (widthOf fields)) l ∧
      Lain p (card :: tokens ++ A ++ [lane]) fields (spareOf A (widthOf fields)) hashed := by
  unfold Hybrid.laid.V; simp only [List.splitAt_eq]
  refine .one (.tableOn n g (by simpa using u.1) (by simpa [Unmasked] using u.2)) fun t ⟨F, e, _⟩ => ?_
  change FieldsOn t (fields ++ [("spare", spareOf A (widthOf fields))]) hashed at F
  show Does (if spareOf A (widthOf fields) > 0 then _ else _) _
  generalize spareOf A (widthOf fields) = spare at *
  have w : t.table.width = widthOf fields + spare := by simp [F.width, widthOf]
  have L : Lain ⟨t, "", none⟩ (card :: tokens ++ A ++ [lane]) fields spare hashed := ⟨F, (Fielded.of F).left, by simpa using e, w, rfl, rfl⟩
  refine .ite (fun pos => .one .zeroProduct fun _ _ => .pure ⟨⟨_, rfl, fun K Z D c S H => ?_⟩, L⟩) fun z => .pure ⟨⟨_, rfl, fun K Z D c S H => ?_⟩, L⟩
  · rw [spareRules, if_neg pos.ne', F.field, offset_append (by simp), if_neg no]
    exact .product ⟨.number S.plain, fun _ => by simp [Free.number, pos]⟩ fun x u _ => ⟨_, _, .run u.2 (by simp [offset, w, widthOf]), .ofNat, by simp [offset, widthOf]⟩
  · rw [spareRules, if_pos (by omega)]; exact .nil fun _ _ _ => trivial
variable {B : Batch} [S : Classy B]
include S in
theorem wordAxes_perm : (wordAxes m A).Perm (m.tokens ++ A) := by
  simpa [wordAxes, Menu.View.tokens, S.position] using List.perm_append_singleton Model.pos A
variable (Z)
include S in
theorem Does.byToken [Inner Z m] [Z.Marks A] (n g) (spare) (ne : A ≠ [] ∧ A.getLast!.masks = []) (e : spareOf A.dropLast (widthOf fields) = spare)
    (no : "spare" ∉ fields.map (·.1) := by decide +kernel) :
    Does (byToken.V m name A fields hashed) fun p l => Lies p n g (widthOf fields) spare l ∧ Lain p (m.tokens ++ A) fields spare hashed := by
  have k : card :: m.tokens.tail ++ A.dropLast ++ [A.getLast!] = m.tokens ++ A := by
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast ne.1)]; conv_rhs => rw [← List.dropLast_concat_getLast ne.1]
    simp [Menu.View.tokens]
  exact e ▸ k ▸ Does.laid n g ⟨(Inner.fitted Z (m := m) (on := A)).sub fun a j => k ▸ List.mem_append_left _ (List.mem_cons_of_mem _ j), ne.2⟩ no
include S in
theorem Does.words [Inner Z m] [Z.Marks A] (n g) (spare) (e : spareOf A (widthOf fields) = spare) (no : "spare" ∉ fields.map (·.1) := by decide +kernel) :
    Does (words.V m name A fields hashed) fun p l => Lies p n g (widthOf fields) spare l ∧ Lain p (wordAxes m A) fields spare hashed := by
  have k : card :: [m.slot, span] ++ A ++ [Model.pos] = wordAxes m A := by simp [wordAxes, Menu.View.tokens, S.position]
  exact e ▸ k ▸ Does.laid n g ⟨(Inner.fitted Z (m := m) (on := A)).sub fun a j => wordAxes_perm.subset (k ▸ List.mem_append_left _ (List.mem_cons_of_mem _ j)), rfl⟩ no
/-- Masks as the kinds of the family have them. -/
structure Plainly' (K : Masks) : Prop where
  (lacks : K.Lacks [0, 1, 2, 3, 33]) (closed : K.switch.free = [])
variable {Z} [Kinded Z m] [Z.Marks A]
/-- A table of the kind, on tokens and the axes of E. -/
theorem Berth.kind (E : Dict) {more ixs} (G : t.Fair) (q : (Grid.sized.V t).Perm (m.tokens ++ A)) (V : (E ++ Seats.dict B).Valid) (u : (Readable.bare A).Perm E.axes)
    (s : Spells (E ++ Seats.dict B) ixs more ∧ (Readable.bare A).Perm more.flatten ∧ ∀ v, v ∈ varsOf ixs ↔ v ∈ E.vars)
    (P : Plainly' K) (o : ¬K.stored n) (fresh : ∀ v ∈ E.vars, v.name ≠ 94) : Berth K Z (E ++ Seats.dict B) t ⟨n, tok B [] ++ ixs⟩ (Seats.groups B ++ more) := by
  have e : (Grid.axes.V t).Perm (tokens ++ Readable.bare A) := by
    rw [← bare_masked.trans G.axes.2.1.unmasked.bare, ← Inner.bare_with Z (m := m)]; exact q.map _
  refine ⟨V, G, spans_kind E u q, ?_, covers_tok G.axes.1 (e.trans (s.2.1.append_left _)), ?_, o, fun v k => ?_⟩
  · simpa using (spells_with (B := B) (vs := []) [] rfl (List.subset_append_right E _)).append s.1
  · exact (Exactly.tok (fun q j k => P.lacks q j (by simp at k ⊢; omega)) E fun _ => .rfl).congr (by simp [Free.append, Free.tok, s.2.2])
  · simp only [P.closed, Free.append, Free.tok, Free.token, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, s.2.2] at k
    rcases k with (rfl | rfl | rfl | rfl) | k; exacts [nofun, nofun, nofun, nofun, fresh v k]
/-- With a variable of E for each index past the token. -/
theorem Berth.each (E : Dict) (G : t.Fair) (q : (Grid.sized.V t).Perm (m.tokens ++ A)) (V : (E ++ Seats.dict B).Valid) (u : (Readable.bare A).Perm E.axes)
    (P : Plainly' K) (o : ¬K.stored n) (fresh : ∀ v ∈ E.vars, v.name ≠ 94) : Berth K Z (E ++ Seats.dict B) t ⟨n, tok B E.vars⟩ (Seats.groups B ++ E.map (·.2)) := by
  simpa [tok, Nemotron.each] using Berth.kind (n := n) E G q V u ⟨spells_each E rfl (List.subset_append_left ..), by rwa [← List.flatMap_def], fun _ => by rw [Free.each]⟩ P o fresh

omit [Z.Marks A] in
theorem Berth.words (G : t.Fair) (q : Grid.sized.V t = wordAxes m []) (P : Plainly' K) (o : ¬K.stored n) : Berth K Z (Seats.dict B) t ⟨n, tok B []⟩ (Seats.groups B) :=
  Berth.each (A := []) [] G (q ▸ wordAxes_perm) (Dict.valid _) .nil P o nofun

/-! ## Codes -/
omit [Kinded Z m] [Z.Marks A] M [Booked] in
theorem _root_.Readable.Direct.SitsOn.picked {c first} (h : SitsOn Z x D t c) {cs : List ℤ} (w : first + k ≤ t.table.width) (l : cs.length ≤ k) :
    Zoned Z x D (pick.V ((List.range k).map fun i => t.run (first + i) 1) cs) ((c.form first cs).val x.W) := by
  refine (Zoned.pick (fs := (List.range k).map fun i e => c.bits x.W e (first + i)) ?_).congr fun _ e _ _ => ?_
  · simpa [List.forall₂_same] using fun i hi => (Zoned.run (first := first + i) (k := 1) h (by omega)).congr fun _ _ _ _ => by simp
  · rw [Cell.val_form]; clear w
    induction cs generalizing k first with
    | nil => rfl
    | cons z cs ih =>
      obtain _ | k := k; · cases l
      have := ih (k := k) (first := first + 1) (by simpa using l)
      simpa [List.range_succ_eq_map, weigh, Function.comp_def, add_assoc, add_comm 1] using this
omit [Kinded Z m] [Z.Marks A] M in
theorem Does.coded (C : KL.Super.Code) {byte : Axis} (s : Sized [byte]) (w : k ≤ t.table.width ∧ ∀ q ∈ C.forms, C.first + q.2.length ≤ k) (ne : C.forms ≠ [] ∧ ∀ q ∈ C.forms, ∃ j ∈ q.2, j ≠ 0) :
    Does (coded.V C (t.run 0 k) byte) fun y l => (l = [] ∧ (∀ u, u ∈ y.axes ↔ u ∈ Readable.bare [byte] ∨ u ∈ Grid.axes.V t) ∧ ∀ x, t.Fair → Off x y (¬t.live ·)) ∧ ∀ Z x D c v, SitsOn Z x D t c →
      (v, Readable.bare [byte]) ∈ D → Z.Lights D (Bounds' [byte]) → Zoned Z x D y ((KL.Super.Hybrid.forms C c v).val x.W) := by
  have b : Tensor.bits.V (Tensor.from.V (t.run 0 k) C.first) = (List.range (k - C.first)).map fun i => t.run (C.first + i) 1 := by
    obtain ⟨q, j⟩ := List.exists_mem_of_ne_nil _ ne.1; have := w.2 q j
    rw [from_run (by omega), bits_run (by omega), zero_add]
  unfold Hybrid.coded.V; rw [b]
  generalize hl : (List.range (k - C.first)).map (fun i => t.run (C.first + i) 1) = L
  refine (Does.mapIdxM (S := fun q y l => l = [] ∧ ∃ u : Atom.V, ShowsOn u [byte] (fun η => if index (Readable.bare [byte]) η = q.2 then 1 else 0) ∧
    y = u * (q.1.1 + pick.V L q.1.2)) fun q _ => .ite (fun _ => .made (showsOn_mapOf (A := []) s) fun u k => .pure ⟨rfl, u, by simpa [show Readable.bare [] = [] from rfl, index] using k.1, rfl⟩)
      fun _ => .made (showsOn_marking s) fun u k => .pure ⟨rfl, u, by simpa using k, rfl⟩).bind ?_
  rintro _ _ ⟨all, rfl, rfl, h⟩
  have each y (m : y ∈ all) : ∃ q ∈ C.forms.zipIdx, y.2 = [] ∧ ∃ u : Atom.V, ShowsOn u [byte] (fun η => if index (Readable.bare [byte]) η = q.2 then 1 else 0) ∧
      y.1 = u * (q.1.1 + pick.V L q.1.2) := by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.getElem_mem (h.length_eq ▸ lt), h.get (h.length_eq ▸ lt) lt⟩
  have form q (m : q ∈ C.forms) : FormOn t (q.1 + pick.V L q.2) := by
    obtain ⟨j, a, b⟩ := ne.2 q m; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem a; have := w.2 q m
    refine .number_add .intCast (.pick (hl ▸ List.forall_mem_map.2 fun _ _ => .run) ⟨(q.2[i], L[i]'(by simp [← hl]; omega)), ?_, b⟩)
    exact List.mem_iff_getElem.2 ⟨i, by simp [← hl]; omega, by simp⟩
  refine .pure ⟨⟨by simpa using fun _ _ m => (each _ m).choose_spec.2.1, fun u => ?_, fun x G => .added (List.forall_mem_map.2 fun y m => ?_)⟩, fun Z x D c v r j o => ?_⟩
  · have one y (m : y ∈ all) : u ∈ y.1.axes ↔ u ∈ Readable.bare [byte] ∨ u ∈ Grid.axes.V t := by
      obtain ⟨q, j, -, y, p, e⟩ := each y m
      rw [e, mem_mul, (form _ (List.fst_mem_of_mem_zipIdx j)).axes.1, show (y : Tensor.V).axes = _ from p.1.1.1.1]
    obtain ⟨y, m⟩ := List.exists_mem_of_length_pos (l := all) (by rw [← h.length_eq]; simpa [List.length_pos_iff] using ne.1)
    rw [axes_added]; exact ⟨fun ⟨_, i, k⟩ => let ⟨y, i, e⟩ := List.mem_map.1 i; (one y i).1 (e ▸ k), fun k => ⟨_, List.mem_map_of_mem m, (one y m).2 k⟩⟩
  · obtain ⟨q, j, -, u, p, e⟩ := each y m
    refine e ▸ .right (.shows p) ((form _ (List.fst_mem_of_mem_zipIdx j)).off (.add .intCast (.added (List.forall_mem_map.2 fun a i => .mul .intCast ?_))))
    obtain ⟨_, _, e⟩ := List.mem_map.1 (hl ▸ (List.of_mem_zip (List.mem_filter.1 i).1).2); exact e ▸ .run G
  · refine (Zoned.added' (fs := C.forms.zipIdx.map fun q e => (if e v = q.2 then 1 else 0) * (q.1.1 + (c.form C.first q.1.2).val x.W e)) ?_).congr fun _ e _ _ => ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine (List.forall₂_iff_zip.2 ⟨h.length_eq, fun {q y} m => ?_⟩).flip
      obtain ⟨-, u, p, e⟩ := (List.forall₂_iff_zip.1 h).2 m; have := w.2 _ (List.fst_mem_of_mem_zipIdx (List.of_mem_zip m).1)
      show Zoned Z x D y.1 _; rw [e]
      exact (Zoned.shows p o fun η e m _ => by rw [← m.get j]; simp).mul (Zoned.intCast.add (hl ▸ r.picked (by omega) (by omega)))
    · simp only [KL.Super.Hybrid.forms, Ex.val_upTo, Ex.val_mul, Ex.val_add, Ex.val_tie, Ex.val_num, val_var, val_num, List.map_map, ← sum_map_range]
      exact congrArg List.sum (List.ext_getElem (by simp) fun i a _ => by simp at a; simp [KL.Super.Code.form, a])
omit [Kinded Z m] [Z.Marks A] in
theorem Does.forms (w : 14 ≤ t.table.width) : Does (forms.V (t.run 0 14)) fun y l => (l = [] ∧ FormOn t y.1 ∧ (∀ u, u ∈ y.2.axes ↔ u = three ∨ u ∈ Grid.axes.V t) ∧ ∀ x, t.Fair → Off x y.2 (¬t.live ·)) ∧
    ∀ Z x D c, SitsOn Z x D t c → Zoned Z x D y.1 ((c.number 0 14 - 8194 : Spec.Ex).val x.W) ∧
      ∀ v, (v, [three]) ∈ D → Zoned Z x D y.2 ((KL.Super.Hybrid.forms KL.Super.streamCode c v).val x.W) := by
  have b : Bare [three] := by simp [Bare, three, axis]
  refine (Does.coded (k := 14) KL.Super.streamCode b.sized ⟨w, by decide⟩ (by decide)).bind fun y _ ⟨⟨e, a, o⟩, h⟩ =>
    .pure ⟨⟨by simp [e], by form_on, by simpa [bare_eq b] using a, o⟩, fun Z x D c s => ⟨?_, fun v j => h Z x D c v s (by rwa [bare_eq b]) fun _ _ _ k => (b.unmasked.bounds k).elim⟩⟩
  exact ((Zoned.run s (by omega)).sub .intCast).congr fun _ _ _ _ => by simp [KL.Super.streamBox]

/-! ## Cuts -/
omit [Kinded Z m] [Z.Marks A] M in
theorem Tends.quiet {c l O P} {S : Berth K Z D t c g} (h : Tends S H l [] O P post) : ∀ v ∈ l, v.Kept x := fun v j => by
  have q n (e : v.name = some n) : False := List.not_mem_nil ((h.tell []).names.subset (List.mem_filterMap.2 ⟨v, j, e⟩))
  cases v <;> first | trivial | exact (q _ rfl).elim
omit [Kinded Z m] [Z.Marks A] M in
theorem _root_.Readable.Direct.Tells.also {l post'} (h : Tells H l names R tabs post) (s : ∀ x, H x → post x → post' x) : Tells H l names R tabs post' :=
  ⟨h.1, fun x k => s x k.1 (h.2 x k)⟩
variable (s : KL.Super.Hybrid.Site)
abbrev cutDict (B : Batch) [Classy B] (A : Axes) : Dict := (s.axis, Readable.bare A) :: Seats.dict B
abbrev cutNames : List Nm := ["rest", "sums", "root", "factor"].map s.name
/-- The cut s suits the text's C on the axes A, under K. -/
structure Suits (B : Batch) [Classy B] (K : Masks) (C : KL.Super.Cut) (A : Axes) : Prop where
  (cut : C = { s.C with width := C.width }) (pos : (0 < C.top ∧ 0 < C.grain ∧ 0 < C.shift) ∧ 1 < s.X.held ∧ 0 < s.X.excess)
  (valid : (cutDict s B A).Valid) (last : A ≠ [] ∧ A.getLast!.masks = []) (spare : spareOf A.dropLast (C.shift + (s.X.held + s.X.excess)) = 0)
  (plain : Plainly' K) (stored : K.stored (s.name "sums") ∧ ∀ key ∈ ["rest", "root", "factor"], ¬K.stored (s.name key)) (fresh : s.axis.name ≠ 94)
  grain : s.grain.free ⊆ varsOf (tok B [])
/-- The table of the step. -/
structure Rooted (B : Batch) [Classy B] (Z : Zone) (m : Menu.View) (p : Part.V) (x : Both) : Prop where
  (sits : SitsOn Z x (Seats.dict B) p.grid (s.words B "root")) (spread : Spread x (s.name "root") (Seats.groups B) p.grid ∧ Unlit x (s.name "root") (Seats.groups B) p.grid)
  (sized : Grid.sized.V p.grid = wordAxes m []) (step : Grid.field.V p.grid (p.start ++ "step") = p.grid.run 0 (s.C.cap + 1) ∧ s.C.cap + 1 ≤ p.grid.table.width)
variable {s} {C : KL.Super.Cut}
omit [Kinded Z m] [Z.Marks A] S in
theorem Tending.rest {α} {S : Berth K Z D p.grid (s.left B) g} {v : Grid.V} {code out sums q ex} {r : α} (F : Fielded p (("rest", s.C.shift) :: boxFields s.X) 0)
    (pos : (0 < s.C.top ∧ 0 < s.C.grain ∧ 0 < s.C.shift) ∧ 1 < s.X.held ∧ 0 < s.X.excess) (e : code = v.run 0 (s.X.low + s.X.held)) (w : s.X.low + s.X.held ≤ v.table.width)
    (h : ∀ x, S.Has x → H x → SitsOn Z x D v (s.value B) ∧ Zoned Z x D out ((s.x B).val x.W) ∧ Zoned Z x D sums ((Spec.Ex.leaf (s.name "sums") (s.left B).ixs).val x.W) ∧
      Zoned Z x D q (((s.words B "factor").number 0 (s.C.top + 1)).val x.W) ∧
      Zoned Z x D ex ((.num (2 ^ s.X.low) * KL.Super.taken (s.left B) s.C.shift s.X.held s.X.excess : Spec.Ex).val x.W)) :
    Does (do Part.rule.V p (Grid.field.V p.grid (p.start ++ "top") - Tensor.from.V code s.X.low)
             Part.rule.V p (2 ^ s.C.shift * out + (Grid.field.V p.grid (p.start ++ "rest") + 2 ^ s.C.shift * ex) - (sums * q + 2 ^ (s.C.shift - 1)))
             Pure.pure r) fun y l => Tends S H l [] { zero := (s.rest B).own.zero.tail } {} (fun _ => True) ∧ y = r := by
  obtain ⟨j, hj⟩ : ∃ j, s.C.shift = j + 1 := ⟨s.C.shift - 1, by omega⟩
  subst e; laid_out F [boxFields, zero_add]
  simp only [KL.Super.Hybrid.Site.rest, Nemotron.prescribed, Nemotron.laid, if_true, List.nil_append, List.tail_cons]
  refine Does.bind (Tending.rule (S := S) (H := H) rfl _ ?_ ?_) fun _ _ a => Does.bind (Tending.rule (S := S) (H := H) rfl _ ?_ ?_) fun _ _ b =>
    .pure ⟨(List.append_nil _).symm ▸ a.append (R' := { zero := [_] }) (b.mono (fun _ _ => And.left) (fun _ _ _ => id) .rfl .rfl .rfl), rfl⟩
  · clear h; ruly [KL.Super.Hybrid.Site.value, KL.Super.Hybrid.Site.left]
  · intro x u k; obtain ⟨_, -⟩ := h x u k; obtain ⟨-, _⟩ := u; exact ⟨by worth [add_zero], by wears⟩
  · clear h; ruly [KL.Super.Hybrid.Site.x, KL.Super.Hybrid.Site.left, KL.Super.Hybrid.Site.sums, KL.Super.Hybrid.Site.words, KL.Super.taken]
  · intro x u k; obtain ⟨-, _, _, _, _⟩ := h x u k; obtain ⟨-, _⟩ := u
    exact ⟨by worth [hj, pow_succ, KL.Super.Hybrid.Site.x, KL.Super.Hybrid.Site.left, KL.Super.Hybrid.Site.sums, KL.Super.taken], by wears⟩
/-- **A cut.** result gives the code, a run of the table v, and x, the only tensor that it stores. -/
theorem Does.cutWith (Q : Tensor.V → Prop) {sums count least result} {U : Tensor.V × Atom.V → Known} (ok : Suits s B K C A) (free : z.free ⊆ varsOf (tok B [s.axis]) ∧ ε.free ⊆ varsOf (tok B []))
    (tab : K.tab (s.rest B) ∈ tabs)
    (h : ∀ x, H x → Fit' K Z x (cutDict s B A) ∧ Eqs Z x (cutDict s B A) sums ((K.sums z).val x.W) ∧
      Zoned Z x (Seats.dict B) (C.grain * count) ((K.sums s.grain).val x.W) ∧ Zoned Z x (Seats.dict B) least ((K.sums ε).val x.W))
    (r : Does result fun y l => ((∀ v ∈ l, v.Inside) ∧ ∀ a n g, .kept a n g ∈ l → a.reads = y.2.reads) ∧ ∃ v : Grid.V,
      ((y.1 = v.run 0 (s.X.low + s.X.held) ∧ s.X.low + s.X.held ≤ v.table.width) ∧ Q y.1) ∧ Tells H l names R tabs fun x =>
        (SitsOn Z x (cutDict s B A) v (s.value B) ∧ Zoned Z x (cutDict s B A) y.2 ((s.x B).val x.W)) ∧ U y x) :
    Does (cut.V m C s.X A sums count least result) fun y l => ((∀ v ∈ l, v.Inside) ∧ Q y.2) ∧
      Tells H l (cutNames s ++ names) (fun x => Dimmed K x (s.rules B z ε) ∧ R x) tabs fun x => Rooted s B Z m y.1 x ∧ ∃ u, U (y.2, u) x := by
  obtain ⟨e, pos, V, last, spare, P, st, fresh, gr⟩ := ok
  obtain ⟨width, rfl⟩ : ∃ w, C = ⟨s.C.point, s.C.grain, s.C.top, s.C.shift, s.C.cap, w⟩ := ⟨_, e⟩
  clear e; dsimp only at pos spare h
  simp only [List.forall_mem_cons] at st
  have sub : Seats.dict B ⊆ cutDict s B A := List.subset_cons_self ..
  have fit x (k : H x) : Fit' K Z x (Seats.dict B) := (h x k).1.mono sub
  unfold Hybrid.cut.V
  refine (Does.byToken Z (s.name "rest") (Seats.groups B ++ [Readable.bare A]) 0 last (by simpa [widthOf, boxFields] using spare) (by simp [boxFields])).bind ?_
  rintro t _ ⟨⟨l0, rfl, L0⟩, T⟩
  have S0 : Berth K Z (cutDict s B A) t.grid (s.left B) (Seats.groups B ++ [Readable.bare A]) :=
    Berth.each [(s.axis, Readable.bare A)] T.on.fair (.of_eq T.sized) V (by simp [Dict.axes]) P st.2.1 (by simpa [Dict.vars])
  refine (Does.storedOn (s.name "sums") (Seats.groups B ++ [Readable.bare A]) S0.fair.masks).bind ?_
  rintro y _ ⟨rfl, sy⟩
  have one : Tends S0 H [.kept y (s.name "sums") _] [s.name "sums"] { zero := [s.sums B - z] } {} (S0.Named · (s.name "sums") y) :=
    .kept (fun _ => .keptK V z S0.spells sy (S0.sized ▸ S0.covers) S0.spans ⟨st.1, S0.exact, free.1⟩ (fun x k => ⟨k.1.1, (h x k.2).2.1⟩) (.nil fun _ => And.right))
      (List.append_subset.2 ⟨fun _ => id, free.1⟩)
  let w1 := s.C.cap + 1 + s.C.top + s.C.room + s.C.room; let w2 := s.C.top + 1 + s.C.top + s.C.top
  have e1 : widthOf (stepFields ⟨s.C.point, s.C.grain, s.C.top, s.C.shift, s.C.cap, width⟩) = w1 := by simp [widthOf, stepFields, w1, KL.Super.Cut.room, clog_eq pos.1.2.1]; omega
  have e2 : widthOf (divideFields (s.C.top + 1) s.C.top) = w2 := by simp [widthOf, divideFields, w2]; omega
  refine (Does.words Z (s.name "root") (Seats.groups B) ((4 - w1 % 4) % 4) (e1 ▸ spareOf_nil) (by simp [stepFields])).bind ?_
  rintro ρ _ ⟨⟨l2, rfl, L2⟩, T1⟩
  have S1 : Berth K Z (Seats.dict B) ρ.grid (s.words B "root") (Seats.groups B) := Berth.words T1.on.fair T1.sized P st.2.2.1
  let H1 : Known := fun x => H x ∧ S0.Named x (s.name "sums") y
  refine Does.bind (Tending.stepped (p := { ρ with latest := some t.grid }) (S := S1) (H := H1) (z' := .sum s.axis (s.sums B * s.sums B) + ε) ⟨T1.fielded.1, T1.fielded.2⟩ ⟨pos.1.1, pos.1.2.1⟩
    ⟨gr, fun x _ k => (h x k.1).2.2.1⟩ ⟨by have := free.2; frees [KL.Super.Hybrid.Site.sums, KL.Super.Hybrid.Site.words], fun x _ k => ?_⟩) fun u l3 L3 => ?_
  · have q := k.2.brief
    exact (Zoned.sumK s.axis (q.on.mul q.on) V (.left (Off.dark (T.sized ▸ q.named.off) fun _ j => .inl (bare_append ▸ List.mem_append_right _ j)) q.on.fair) (h x k.1).1).add (h x k.1).2.2.2
  refine (Does.words Z (s.name "factor") (Seats.groups B) ((4 - w2 % 4) % 4) (e2 ▸ spareOf_nil) (by simp [divideFields])).bind ?_
  rintro φ _ ⟨⟨l4, rfl, L4⟩, T2⟩
  have S2 : Berth K Z (Seats.dict B) φ.grid (s.words B "factor") (Seats.groups B) := Berth.words T2.on.fair T2.sized P st.2.2.2.1
  let full := s.C.full (s.words B "root")
  refine Does.bind (Tending.divide (S := S2) (H := fun x => Zoned Z x (Seats.dict B) u (full.val x.W)) (z := .num (2 ^ s.C.top)) (z' := full) T2.fielded pos.1.1 T2.on.hashed
    ⟨List.nil_subset _, fun x _ _ => (Zoned.ofNat.pow).congr fun _ _ _ _ => by simp⟩
    ⟨by frees [full, KL.Super.Cut.full, KL.Super.Hybrid.Site.words], fun x _ k => by simpa [full, KL.Super.Cut.full] using k⟩) fun q l5 L5 => r.bind ?_
  rintro Y l6 ⟨⟨calm, only⟩, v, ⟨⟨ev, wv⟩, hQ⟩, T6⟩
  let H4 : Known := fun x => (SitsOn Z x (cutDict s B A) v (s.value B) ∧ Zoned Z x (cutDict s B A) Y.2 ((s.x B).val x.W)) ∧ S0.Named x (s.name "sums") y ∧
    Zoned Z x (cutDict s B A) q (((s.words B "factor").number 0 (s.C.top + 1)).val x.W)
  have F := T.fielded; have wf : s.C.top + 1 ≤ φ.grid.table.width := by have := T2.fielded.width; simp [divideFields] at this; omega
  refine Does.bind (Tending.box (S := S0) (H := H4) ((F.right (fields := [("rest", s.C.shift)]) (by simp)).at (k := s.C.shift) (by simp)) pos.2) fun ex l7 L7 =>
    .require fun apart => ?_
  refine Does.mono (Tending.rest (S := S0) (H := fun x => H4 x ∧ Zoned Z x (cutDict s B A) ex ((.num (2 ^ s.X.low) * KL.Super.taken (s.left B) s.C.shift s.X.held s.X.excess : Spec.Ex).val x.W) ∧
    FormOn t.grid ex) F pos ev wv fun x _ k => ⟨k.1.1.1, k.1.1.2, k.1.2.1.brief.on, k.1.2.2, k.2.1⟩) fun r l8 ⟨L8, er⟩ => ?_
  subst er
  have L := L7.append L8
  rw [e1] at L2; rw [e2] at L4
  have L0 := L0 _ _ _ _ S0 H; have L2 := L2 _ _ _ _ S1 H; have L4 := L4 _ _ _ _ S2 H
  have ap : t.grid.table.id ∉ y.reads ∧ t.grid.table.id ∉ Y.2.reads := by simpa [mem_reads] using apart
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  refine ⟨⟨?_, hQ⟩, (S0.table (w := s.C.shift + s.X.held + s.X.excess) ⟨by simp [T.width, widthOf, boxFields, add_assoc], by omega⟩ (fun x k => (h x k).1)
    (L0.ahead (fun x k => ⟨k.2.2, k.1⟩) <| one.ahead (l := [_]) (fun x k => ⟨k.1.2.2, k.1.1⟩) <|
      S1.table (w := w1 + (4 - w1 % 4) % 4) ⟨e1 ▸ T1.width, by omega⟩ (fun x k => fit x k.1.1.1)
      (L2.ahead (fun x k => ⟨k.2.2, k.1.1.1.1⟩) <| L3.ahead (fun x k => ⟨k.1.2.2, k.1.1.1.1.1, k.1.1.2⟩) <|
        S2.table (w := w2 + (4 - w2 % 4) % 4) ⟨e2 ▸ T2.width, by omega⟩ (fun x k => fit x k.1.1.1.1.1.1)
        (L4.ahead (fun x k => ⟨k.2.2, k.1.1.1.1.1.1.1⟩) <| L5.ahead (fun x k => ⟨k.1.2.2, k.1.1.2.1⟩) <| T6.append (fun x k => k.1.1.1.1.1.1.1.1.1) (fun _ => id) <|
          Tells.also (Tells.mono L.tells (fun x k => ⟨k.1.1.1.1.1.1.1.1.1.2.2, k.2.1, k.1.1.1.1.1.1.1.2, k.1.2 ▸ .run (k.1.1.1.2.2.2.mono sub) (by simpa)⟩) .rfl (fun _ _ => .rfl) fun _ => id) ?_)
        (by simp [T2.on.hashed])) (by simp [T1.on.hashed]))
    fun un => S0.pins tab ⟨rfl, by simp [T.width, widthOf, boxFields, add_assoc, KL.Super.Hybrid.Site.rest, Nemotron.prescribed]⟩ _ ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩ L.free
      (fun x k => (h x k).1) fun x k given has c η e i j o => (L.pin un (fun _ i => by simp [List.mem_append.1 i]) (List.nil_subset _) has ⟨?_, ?_, ?_⟩ c i j o).2).mono (fun _ => id) (by simp [cutNames, KL.Super.Hybrid.Site.left, KL.Super.Hybrid.Site.words])
      (fun x _ => ?_) fun _ => id⟩
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    exact ⟨trivial, L0.calm, trivial, trivial, L2.calm, L3.calm, trivial, L4.calm, L5.calm, calm, L7.calm, L8.calm⟩
  · rintro x k -; have F := T1.fielded; have w := F.width; have e := F.field "step" (by simp [stepFields]); simp [stepFields, offset] at w e
    exact ⟨⟨k.1.1.1.1.1.1.2.2.2, k.1.1.1.1.1.1.2.1, T1.sized, e, by dsimp only; omega⟩, Y.2, k.2.2⟩
  · refine (T6.2 x ⟨k, fun v i => given v (by simp [i]), fun v i => ?_⟩).1
    have q n (e : v.name = some n) := c v (by simp [i]) n e
    cases v <;> first | trivial | exact q _ rfl (.inr trivial) | exact q _ rfl (.inr (only _ _ _ i ▸ ap.2 :))
  · exact one.post x has k (List.forall_mem_singleton.2 (c _ (by simp) _ rfl (.inr ap.1)))
  · have a := Spread.on (given (.table φ.grid (s.name "factor") _) (by simp [KL.Super.Hybrid.Site.words])) S2.fair S2.spells S2.spans.1
    have b := Spread.on (given (.table ρ.grid (s.name "root") _) (by simp [KL.Super.Hybrid.Site.words])) S1.fair S1.spells S1.spans.1
    have n := one.post x has k (List.forall_mem_singleton.2 (c _ (by simp) _ rfl (.inr ap.1)))
    exact L5.post x ⟨fit x k, a⟩ (L3.post x ⟨fit x k, b⟩ ⟨k, n⟩ L3.quiet).1 L5.quiet ▸ .run (a.mono sub) (by simpa)
  · simp only [known_iff, masked_iff, KL.Super.Hybrid.Site.rules, KL.Super.Hybrid.Site.others, KL.Super.Hybrid.Site.root, KL.Super.Cut.factor, KL.Super.padded, Rules.all,
      KL.Super.Hybrid.Site.rest, Nemotron.prescribed, Nemotron.laid, spareRules, stepRules, rules_append, List.flatMap_cons, List.flatMap_nil, List.forall_mem_append, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, if_true, List.nil_append, List.tail_cons, and_true, true_and, add_zero, w1, w2, full, KL.Super.Cut.full, KL.Super.Cut.room]
    constructor <;> intro h <;> casesm* _ ∧ _ <;> (repeat' apply And.intro) <;> with_reducible assumption
theorem Does.cut' {sums count least result} {U : Tensor.V × Atom.V → Known} (ok : Suits s B K C A) (free : z.free ⊆ varsOf (tok B [s.axis]) ∧ ε.free ⊆ varsOf (tok B []))
    (tab : K.tab (s.rest B) ∈ tabs)
    (h : ∀ x, H x → Fit' K Z x (cutDict s B A) ∧ Eqs Z x (cutDict s B A) sums ((K.sums z).val x.W) ∧
      Zoned Z x (Seats.dict B) (C.grain * count) ((K.sums s.grain).val x.W) ∧ Zoned Z x (Seats.dict B) least ((K.sums ε).val x.W))
    (r : Does result fun y l => ((∀ v ∈ l, v.Inside) ∧ ∀ a n g, .kept a n g ∈ l → a.reads = y.2.reads) ∧ ∃ v : Grid.V,
      (y.1 = v.run 0 (s.X.low + s.X.held) ∧ s.X.low + s.X.held ≤ v.table.width) ∧ Tells H l names R tabs fun x =>
        (SitsOn Z x (cutDict s B A) v (s.value B) ∧ Zoned Z x (cutDict s B A) y.2 ((s.x B).val x.W)) ∧ U y x) :
    Does (cut.V m C s.X A sums count least result) fun y l => ((∀ v ∈ l, v.Inside) ∧ ∃ v : Grid.V, y.2 = v.run 0 (s.X.low + s.X.held) ∧ s.X.low + s.X.held ≤ v.table.width) ∧
      Tells H l (cutNames s ++ names) (fun x => Dimmed K x (s.rules B z ε) ∧ R x) tabs fun x => Rooted s B Z m y.1 x ∧ ∃ u, U (y.2, u) x :=
  cutWith (fun a => ∃ v : Grid.V, a = v.run 0 (s.X.low + s.X.held) ∧ s.X.low + s.X.held ≤ v.table.width) ok free tab h (r.mono fun _ _ ⟨a, v, b, c⟩ => ⟨a, v, ⟨b, v, b⟩, c⟩)
theorem Does.cut {sums count least result} {U : Tensor.V × Atom.V → Known} (ok : Suits s B K C A) (free : z.free ⊆ varsOf (tok B [s.axis]) ∧ ε.free ⊆ varsOf (tok B []))
    (tab : K.tab (s.rest B) ∈ tabs)
    (h : ∀ x, H x → Fit' K Z x (cutDict s B A) ∧ Eqs Z x (cutDict s B A) sums ((K.sums z).val x.W) ∧
      Zoned Z x (Seats.dict B) (C.grain * count) ((K.sums s.grain).val x.W) ∧ Zoned Z x (Seats.dict B) least ((K.sums ε).val x.W))
    (r : Does result fun y l => ((∀ v ∈ l, v.Inside) ∧ ∀ a n g, .kept a n g ∈ l → a.reads = y.2.reads) ∧ ∃ v : Grid.V,
      (y.1 = v.run 0 (s.X.low + s.X.held) ∧ s.X.low + s.X.held ≤ v.table.width) ∧ Tells H l names R tabs fun x =>
        (SitsOn Z x (cutDict s B A) v (s.value B) ∧ Zoned Z x (cutDict s B A) y.2 ((s.x B).val x.W)) ∧ U y x) :
    Does (cut.V m C s.X A sums count least result) fun y l => (∀ v ∈ l, v.Inside) ∧
      Tells H l (cutNames s ++ names) (fun x => Dimmed K x (s.rules B z ε) ∧ R x) tabs fun x => Rooted s B Z m y.1 x ∧ ∃ u, U (y.2, u) x :=
  (cut' ok free tab h r).mono fun _ _ k => ⟨k.1.1, k.2⟩
omit [Z.Marks A]
variable [KL.Super.Hybrid.Shape] [Z.Marks channels] {into : Menu.Stream.V} {j : ℕ} {scope : String} {code out : Nm} {T : Axes}
/-- What a cut of the stream needs. -/
structure Streams (B : Batch) [Classy B] (K : Masks) (Z : Zone) (into : Menu.Stream.V) (code out : Nm) (x : Both) : Prop where
  (fit : Fit' K Z x (rowDict B)) (target : Target B into code out x)
  count : x.Reads ⟨.weight, 0, "model/super/start_count"⟩ (.flat "model/super/start_count" [1])
local notation "s" => KL.Super.Hybrid.site j scope C code out
theorem newStream {sums least} (ok : Suits s B K C channels) (c : Coded into.table T) [Z.Marks T] (sub : Readable.bare T = tokens)
    (free : z.free ⊆ varsOf (tok B [d]) ∧ ε.free ⊆ varsOf (tok B []))
    (h : ∀ x, H x → Streams B K Z into code out x ∧ Eqs Z x (rowDict B) sums ((K.sums z).val x.W) ∧ Zoned Z x (Seats.dict B) least ((K.sums ε).val x.W)) :
    Ends B into H (newStream.V m C sums least into) (cutNames s) (Dimmed K · ((s).rules B z ε)) [K.tab ((s).rest B)] (K.switch * (s).step B) (K.switch * (s).marker B) := by
  have sp : Spells (rowDict B) (tok B [d]) (rowGroups B) := spells_with [(d, _)] rfl fun _ => id
  have in_row u (j : u ∈ tokens ++ Readable.bare channels) : u ∈ (rowDict B).axes := by
    rw [Dict.axes, List.flatMap_cons]; exact List.mem_append.2 ((List.mem_append.1 j).symm.imp_right (tok_axes.symm.subset ·))
  unfold Ends Hybrid.newStream.V
  refine .made (makes_short (by decide)) fun count ⟨_, hc⟩ => (Does.cut (Z := Z) (tabs := [_]) (U := fun _ _ => True) (names := []) (R := fun _ => True) (H := H) ok free (.head _) (fun x k => ?_)
    (.made (makes_own' (Z := Z)) fun u own => .pure ⟨⟨nofun, nofun⟩, into.table, ⟨c.field "code", c.width.ge⟩, .nil fun x k => ⟨⟨?_, ?_⟩, trivial⟩⟩)).bind fun y l ⟨calm, told⟩ =>
      .pure ⟨⟨by simpa using calm, ⟨rfl, rfl, rfl⟩, fun | 0, _, _ | 2, _, _ => rfl | 1, _, h => (h rfl).elim⟩, ?_⟩
  · exact ⟨(h x k).1.fit, (h x k).2.1, Zoned.natCast.mul ((hc x _ 0 _).2 (h x k).1.count).on, (h x k).2.2⟩
  · exact (h x k).1.target.code.1.on c.fair sp (c.sized ▸ Zone.lights (A := T ++ channels) fun u j => .inl (in_row u (by rwa [bare_append, sub] at j)))
  · obtain ⟨T', a, b⟩ := (h x k).1.target.value
    exact ((b.eqs sp).stores (own T' _ b.bounded b.fair a fun v j => not_slot v (.tail _ j)) (lights_tokens (Z := Z) (A := channels) fun _ j => .inl (in_row _ (List.mem_append_right _ j))) :)
  rw [List.append_nil]
  refine (told.mono (fun _ => id) (by simp) (fun _ _ => and_iff_left trivial) fun _ => id).also fun x k ⟨ρ, _⟩ => ?_
  have G := ρ.sits.fair
  have ax : (Grid.axes.V y.1.grid).Perm tokens := by
    rw [← bare_masked.trans G.axes.2.1.unmasked.bare, ← Inner.tokens (Z := Z) (m := m)]; exact (ρ.sized ▸ wordAxes_perm.trans (.of_eq (List.append_nil _))).map _
  have grow {f n} (w : f + n ≤ y.1.grid.table.width) {a φ} (u : Tallies B x a φ) :
      Tallies B x (a + y.1.grid.run f n) fun e => φ e + (K.switch * ((s).words B "root").number f n).val x.W e :=
    have := u.1.add' (((ρ.spread.2.run (Z := Zone.everywhere.and Z.up) ρ.spread.1 G (spells_with [] rfl fun _ => id) w).switched
      ((Off.run G w).shut' (ρ.sized ▸ (Kinded.switched (m := m)).mono (by simp [wordAxes, Menu.View.tokens, S.position]))) (h x k).1.fit.switch))
      ⟨u.2.2, fun _ i => by rw [Eqs.no_number fun e => by simpa [tokens, ← axes_run (first := f) (n := n), e] using ax] at i; cases i⟩
    ⟨this.1, fun v j => (mem_add.1 j).elim (u.2.1 ·) (ax.subset ·), this.2⟩
  have e := ρ.step
  refine ⟨fun φ ⟨u, b⟩ => ?_, fun φ => ⟨fun u => ?_, fun u => by simpa using u⟩⟩ <;> dsimp only <;> rw [e.1]
  · refine ⟨grow (by omega) u, ⟨(grow (by omega) u).2.1, fun v q j => ((bears_add u.1.1 (.run G)).1 j).elim (b.1.2 v q) fun j => ?_⟩, .inr (mem_add.2 (.inr (ax.symm.subset (by simp [tokens]))))⟩
    obtain ⟨w, i, rfl, o⟩ := (bears_form G.axes).1 j
    simp only [ρ.sized, wordAxes, Menu.View.tokens, S.position] at i; simp at i
    rcases i with rfl | rfl | rfl | rfl <;> first | exact Inner.bare Z | cases o
  · rw [Tensor.top.V, bits_run (by omega), from_run (by omega)]
    simpa [KL.Super.Hybrid.Site.marker] using grow (f := (s).C.cap) (n := 1) e.2 u
theorem ended {w : String → Tensor.V} {key old update} {r : Source} {i} (ok : Suits s B K C channels) (c : Coded into.table T) [Z.Marks T] (sub : Readable.bare T = tokens)
    (free : z.free ⊆ varsOf (tok B [d]) ∧ r.step.free ⊆ varsOf (tok B [])) (plain : K.sums r.step = r.step) (V : Dict.Valid ((eighth, [axis "eighth" 8]) :: rowDict B))
    (h : ∀ x, H x → Streams B K Z into code out x ∧ Entered B Z m old r x ∧ Zoned Z x (rowDict B) update ((K.sums z).val x.W) ∧
      ∀ k ∈ ["_keep", "_least"], Weighs Z x ⟨.weight, i, key ++ k⟩ [[axis "eighth" 8]] (w (key ++ k))) :
    Ends B into H (ended.V m w key C old update into) (cutNames s) (Dimmed K · ((s).rules B (KL.Super.Hybrid.added B i key r z) (KL.Super.Hybrid.least C i key)))
      [K.tab ((s).rest B)] (K.switch * (s).step B) (K.switch * (s).marker B) := by
  have no : K.find eighth = none := ok.plain.lacks.find
  have fr : ∀ u ∈ [axis "eighth" 8], ∀ i, Z.live u i := KindZone.all _
  have low : Seats.dict B ⊆ rowDict B := List.subset_cons_self ..
  refine newStream (Z := Z) ok c sub ⟨by have a := free.1; have b := free.2; free_simp [add_zero] at a b; frees [KL.Super.Hybrid.added, Source.x], by frees [KL.Super.Hybrid.least]⟩ fun x k => ?_
  obtain ⟨a, b, u, w⟩ := h x k; simp only [List.forall_mem_cons] at w; obtain ⟨p, q, -⟩ := w
  refine ⟨a, ?_, ?_⟩
  · have := p.sized; have e : Readable.bare (Tensor.sized.V (w (key ++ "_keep")) false) = [axis "eighth" 8] := p.dark.1.bare.trans p.axes.1
    refine Eqs.congr (And.left (((Zoned.fix (k := 0) eighth (e ▸ p.on _ (Nemotron.each [eighth]) (.one (.head _) .nil) (by simp [Dict.axes])) (e ▸ V) (Nat.zero_le _) (.free (e ▸ fr))).mul
      ((b.step.1.mono low).mul b.value.on)).add u)) fun _ _ _ _ => by simp [KL.Super.Hybrid.added, plain, Source.x, Nemotron.weights, Nemotron.each]
  · rw [q.axes.1]
    refine ((Zoned.ofNat.pow).mul (Zoned.sums' [(eighth, [axis "eighth" 8])] (q.on _ (Nemotron.each [eighth]) (.one (.head _) .nil) (by simp [Dict.axes]))
      (V.sub ((List.sublist_cons_self ..).cons_cons _)) .rfl fr)).congr fun _ _ _ _ => ?_
    simp [KL.Super.Hybrid.least, Masks.masked_none no, Spec.summed, Dict.vars, Nemotron.weights]
end Readable.Direct.Super
