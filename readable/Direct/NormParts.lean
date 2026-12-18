-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables by token, clamps, curves and norms are those of KL.Ten. -/
import Direct.Tells
import Direct.Twins.Norm
import Direct.NormSlots
import Direct.Clamped
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model
set_option linter.unusedSectionVars false
variable [Setting] [Booked] [M : Model]
/-- The tensor's values, built from those of its parts, are the rule's. -/
macro "agree " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply Is.congr; (· values); intro _ _ _; simp [Ints.pow2, $l,*]; try ring_nf))
/-- Fields by their planes. -/
macro "fields " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$l,*, offset, List.cons_append, List.nil_append,
  String.reduceEq, List.map, List.mem_cons, if_true, if_false, true_or, or_true, add_zero])
macro "runs" : tactic => `(tactic| simp (disch := omega) only [from_run, slice_run, bits_run, plane_run])
/-- A table as byToken lays it. -/
structure ByToken (t : Grid.V) (axes : Axes) (fields : List (String × ℕ)) (back : ℕ) (hashed : Bool) : Prop extends Fields t fields hashed where
  (card : t.card = card) (j1 : t.j1 = []) (along : t.along = tokens.tail) (lanes : t.lanes = [axes.getLast!])
  (j2 : t.j2 = (slotsAmong axes.dropLast fields back).2) (slots : t.slots = (slotsAmong axes.dropLast fields back).1)
  axes : (Grid.axes.V t).Perm (tokens ++ axes)
theorem Does.byToken (n g) {name axes fields back hashed} (p : Bare (tokens ++ axes)) (ne : axes ≠ []) :
    Does (byToken.V name axes fields back hashed) fun t l => l = [.table t n g] ∧ ByToken t axes fields back hashed := by
  have q := slotsAmong_perm axes.dropLast fields back
  have u : (card :: ([] ++ tokens.tail ++ (slotsAmong axes.dropLast fields back).2 ++ (slotsAmong axes.dropLast fields back).1 ++ [axes.getLast!])).Perm
      (tokens ++ axes) := by
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast ne)]; conv_rhs => rw [← List.dropLast_concat_getLast ne]
    simpa [tokens] using (q.append_right [axes.getLast ne]).append_left position
  unfold Model.byToken.V
  refine (Does.table n g fun a m => p a (u.subset (List.mem_cons_of_mem _ m))).mono fun t l ⟨e, f, a, b, c, d, s, k⟩ =>
    ⟨e, f, a, b, c, k, d, s, ?_⟩
  simpa only [Grid.axes.V, Grid.place.V, a, b, c, d, s, k, List.cons_append] using u
theorem Does.words (n g) {name axes fields} (p : Bare (tokens ++ axes)) :
    Does (words.V name axes fields) fun t l => l = [.table t n g] ∧ Fields t fields true ∧ (Grid.axes.V t).Perm (tokens ++ axes) := by
  have u : (card :: ([] ++ slot :: M.spanAxes ++ (slotsAmong axes fields 1).2 ++ (slotsAmong axes fields 1).1 ++ [Model.pos])).Perm (tokens ++ axes) := by
    simpa [tokens, position, Outline.spanAxes] using
      (List.perm_append_comm.trans ((slotsAmong_perm axes fields 1).append_left [Model.pos])).append_left M.spanAxes
  unfold Model.words.V
  refine (Does.table n g fun a m => p a (u.subset (List.mem_cons_of_mem _ m))).mono fun t l ⟨e, f, a, b, c, d, s, k⟩ => ⟨e, f, ?_⟩
  simpa only [Grid.axes.V, Grid.place.V, a, b, c, d, s, k, List.cons_append] using u
theorem Seats.covers (B) [Seats B] {more : List Axes} {A} (n : A.Nodup) (p : A.Perm (tokens ++ more.flatten)) :
    Covers (Seats.groups B ++ more) A := by
  have q : (Seats.groups B ++ more).flatten.Perm A := by rw [List.flatten_append]; exact (Seats.axes.append_right _).trans p.symm
  exact ⟨q.nodup_iff.2 n, q.subset, fun _ m _ => q.symm.subset m⟩

/-- The planes of the excess that tell whether the clamp halves a number. Its top lies at top, and the excess at first. -/
def planesOf (N : Ten.Norm) (t : Grid.V) (top first : ℕ) : List Tensor.V := (List.range (N.base - 1)).map fun j =>
  t.run (first + (N.top - 1 + j)) 1 - if N.unsigned then 1 - t.run (top + (N.top - 1)) 1 else t.run (first + N.excess) 1
def clampOf (N : Ten.Norm) (t : Grid.V) (top first : ℕ) : List (ℕ × List Tensor.V) :=
  if N.base = 1 then [] else [(t.table.id, planesOf N t top first)]
/-- The clamp of a value is that of this norm. -/
def valueNorm (v : Ten.Value) : Ten.Norm := { (default : Ten.Norm) with top := v.top, excess := v.excess, unsigned := false }
variable {N : Ten.Norm} {t : Grid.V} {top first : ℕ}
theorem is_planesOf {x D c} (s : Sits x D t c) (w : 0 < N.top ∧ top + N.top ≤ t.table.width ∧ first + N.excess + 1 ≤ t.table.width) :
    Is x D (added.V (planesOf N t top first)) ((N.counting c top first).val x.W) := by
  unfold planesOf Ten.Norm.counting Ten.Norm.base; cases N.unsigned
  all_goals
    refine (Is.added fun j m => (Is.run s (by simp at m; omega)).sub (by first | exact .run s (by omega) | exact Is.ofNat.sub (.run s (by omega)))).congr ?_
    simp [Ints.counted, sum_map_range]
theorem axes_sub {a b : Tensor.V} (h : a.Good) (h' : b.Good) : (a - b).Good ∧ ∀ v, v ∈ (a - b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes :=
  have n := Has.number (θ := 0) (c := -1) (by simp); have m := (Has.self h').mul n
  ⟨((Has.self h).add m).1, fun v => (mem_axes_add h m.1).trans (or_congr_right ((mem_axes_mul h' n.1).trans (or_iff_left List.not_mem_nil)))⟩
theorem mem_axes_added {l : List Tensor.V} {A : Axes} (ne : l ≠ []) (h : ∀ a ∈ l, a.Good ∧ ∀ v, v ∈ a.axes ↔ v ∈ A) (v) :
    v ∈ (added.V l).axes ↔ v ∈ A := by
  have (l : List Tensor.V) (s : Tensor.V) (g : s.Good) (h : ∀ a ∈ l, a.Good) : v ∈ (l.foldl (· + ·) s).axes ↔ v ∈ s.axes ∨ ∃ a ∈ l, v ∈ a.axes := by
    induction l generalizing s with
    | nil => simp
    | cons a l ih =>
      have u := h a (by simp)
      rw [List.foldl_cons, ih _ ((Has.self (θ := 0) g).add (.self u)).1 fun b m => h b (by simp [m]), mem_axes_add g u]; simp [or_assoc]
  obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil l ne
  exact (this l 0 (Has.number (θ := 0) (by simp)).1 fun a m => (h a m).1).trans ((or_iff_right List.not_mem_nil).trans
    ⟨fun ⟨b, k, u⟩ => ((h b k).2 v).1 u, fun u => ⟨a, m, ((h a m).2 v).2 u⟩⟩)
theorem ByToken.clamped {axes fields} (h : ByToken t axes fields 1 false)
    (w : 0 < N.top ∧ top + N.top ≤ t.table.width ∧ first + N.excess + 1 ≤ t.table.width) :
    Clamped t axes N.base (N.counting · top first) (clampOf N t top first) := by
  refine ⟨h.good, ⟨fields, h.width.symm, h.card, h.j1, h.along, by rw [h.slots, h.j2], h.lanes⟩, ?_⟩
  unfold clampOf; split; · rfl
  have : 1 < N.base := by unfold Ten.Norm.base at *; omega
  refine ⟨_, rfl, by simp [planesOf]; omega, mem_axes_added (by simp [planesOf]; omega) fun a m => ?_, fun _ _ _ s => is_planesOf s w⟩
  obtain ⟨j, m, rfl⟩ := List.mem_map.1 (id m); clear ‹_ ∈ planesOf ..›; obtain ⟨x, c, s⟩ := sits_zero h.good
  have r {f} (u : f + 1 ≤ t.table.width) := (Is.run s u).1; have o := (Is.ofNat (x := x) (D := []) (k := 1)).1
  have := r (f := first + (N.top - 1 + j)) (by simp [Ten.Norm.base] at m; split at m <;> omega)
  split
  · have u := axes_sub o (r (f := top + (N.top - 1)) (by omega))
    exact ⟨(axes_sub this u.1).1, fun v => by rw [(axes_sub this u.1).2, u.2]; simp [axes_run, show (1 : Tensor.V).axes = [] from rfl]⟩
  · have u := axes_sub this (r (f := first + N.excess) (by omega)); exact ⟨u.1, fun v => by simp [u.2, axes_run]⟩
theorem Does.clamp (N : Ten.Norm) (e : Grid.field.V t "excess" = t.run first (N.excess + 1))
    (w : top + N.top ≤ t.table.width ∧ first + N.excess + 1 ≤ t.table.width) :
    Does (clamp.V t (t.run top N.top) N.unsigned) fun y l => Enters t l (N.clamps · top first) ∧ (0 < N.top ∧ Clamps l (clampOf N t top first)) ∧
      ∀ x D c, Sits x D t c → Is x D y ((N.past c top first).val x.W) := by
  unfold Model.clamp.V
  simp only [e, bits_run w.1, bits_run (k := N.excess + 1) w.2, List.length_map, List.length_range]
  refine .require fun h => ?_
  obtain ⟨k, hk⟩ : ∃ k, N.top = k + 1 := ⟨N.top - 1, by simp at h; omega⟩
  have last (f : ℕ → Tensor.V) (n) : ((List.range (n + 1)).map f).getLast! = f n := by simp [List.range_succ]
  have drop (f : ℕ → Tensor.V) (n) : ((List.range (n + 1)).map f).dropLast = (List.range n).map f := by simp [List.range_succ]
  have cut (f : ℕ → Tensor.V) (n) : ((List.range n).map f).drop k = (List.range (n - k)).map fun j => f (k + j) :=
    List.ext_getElem (by simp) (by simp)
  have main {m : RV Tensor.V} {c : Prop} [Decidable c] {p} (a : c → clampOf N t top first = [p]) (b : ¬c → clampOf N t top first = [])
      (h : Does m fun y l => Enters t l (N.clamps · top first) ∧ Clamps l [] ∧ ∀ x D c, Sits x D t c → Is x D y ((N.past c top first).val x.W)) :
      Does (if c then (StateT.modifyGet fun r => ((), { r with clamps := p :: r.clamps })) >>= fun _ => m else m) fun y l =>
        Enters t l (N.clamps · top first) ∧ (0 < N.top ∧ Clamps l (clampOf N t top first)) ∧
          ∀ x D c, Sits x D t c → Is x D y ((N.past c top first).val x.W) :=
    .ite (fun u => (Does.setClamps (p :: ·)).bind fun _ _ ⟨_, z⟩ => h.mono fun _ _ q => z ▸
      ⟨Enters.clamps.append q.1, ⟨by omega, [p], [], rfl, q.2.1, a u⟩, q.2.2⟩) fun u => h.mono fun _ _ q => ⟨q.1, ⟨by omega, b u ▸ q.2.1⟩, q.2.2⟩
  refine main ?_ ?_ ?_
  iterate 2 cases u : N.unsigned <;> simp [clampOf, planesOf, Ten.Norm.base, u, hk, last, drop, cut, -List.getLast!_eq_getLast?_getD, Function.comp_def] <;> (try omega)
  cases u : N.unsigned <;> simp only [Ten.Norm.clamps, Ten.Norm.past, u, hk, last, drop, List.map_map, Bool.false_eq_true, if_true, if_false]
  · refine .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ => .pure ⟨(Enters.product fun x D c s => ?_).append (.product fun x D c s => ?_), rfl, fun x D c s => ?_⟩
    · exact ⟨_, _, .run s (by omega), .run s (by omega), by simp⟩
    · runs; exact ⟨_, _, .run s (by omega), ((((Is.ofNat.pow).sub .ofNat).mul (Is.ofNat.sub (.run s (by omega)))).sub (.run s (by omega))), fun e => by simp; left; ring⟩
    · agree [Ints.beyond]
  · refine .one .zeroProduct fun _ _ => .pure ⟨.product fun x D c s => ?_, rfl, fun x D c s => by agree []⟩
    have up := Is.ofNat (k := 1).sub (.run (first := top + k) (k := 1) s (by omega))
    exact ⟨_, _, .added fun j m => (Is.run s (by simp at m; omega)).sub up, .added fun j m => (Is.ofNat.sub up).sub (.run s (by simp at m; omega)),
      fun e => by simp [sum_map_range, sub_sub_eq_add_sub]⟩
theorem Does.gates {α} {L : List α} {form : α → Tensor.V} {f : α → Spec.Cell → Spec.Ex} {field} (d : α)
    (e : Grid.field.V t field = t.run first L.length) (w : first + L.length ≤ t.table.width)
    (h : ∀ y ∈ L, ∀ x D c, Sits x D t c → Is x D (form y) ((f y c).val x.W)) :
    Does (Model.gates.V t (L.map form) field) fun _ l => Clamps l [] ∧ Enters t l fun c =>
      (List.range L.length).map fun i => let z := f (L.getD i d) c - 2 * c.plane (first + i); z * (z - 1) := by
  have z : (L.map form).zip (Tensor.bits.V (Grid.field.V t field)) = (List.range L.length).map fun i => (form (L.getD i d), t.run (first + i) 1) := by
    rw [e, bits_run w]; exact List.ext_getElem (by simp) fun i a _ => by simp at a; simp [a]
  unfold Model.gates.V; rw [z]
  refine (Does.forM fun _ _ => Does.bit.mono fun _ _ => And.left).mono ?_
  rintro _ _ rfl
  rw [List.flatMap_map]; simp only [List.map_eq_flatMap]
  have := Enters.flatMap (L := List.range L.length) fun i m => Enters.product (t := t) (a := form (L.getD i d) - 2 * t.run (first + i) 1)
    (z := fun c => let z := f (L.getD i d) c - 2 * c.plane (first + i); z * (z - 1)) fun x D c s =>
      have i := (h (L.getD i d) (by simp at m; simp [m]) x D c s).sub (Is.ofNat (k := 2).mul (.run (first := first + i) (k := 1) s (by simp at m; omega)))
      ⟨_, _, i, i.sub (.ofNat (k := 1)), by simp⟩
  refine ⟨?_, this⟩
  induction List.range L.length <;> simp_all [Clamps]

theorem Does.curveRules (c : Ints.Placed) (z : c.first = 0) {h} (F : Fields t (curveFields c.toCurve c.far c.under) h) (ok : c.toCurve.ok) :
    Does (curveRules.V t c.toCurve "") fun y l => (Clamps l [] ∧ Enters t l c.rules) ∧ ∀ x D s, Sits x D t s →
      Is x D y.1 ((c.argument s).val x.W) ∧ ∀ f : Ints.Form, f.reads c.low c.gates.length → Is x D (y.2 f) ((c.form s f).val x.W) := by
  have w := F.width; have e := F.field
  simp only [curveFields, List.map, Prod.map, String.empty_append, id, List.sum_cons, List.sum_nil] at w e
  unfold Model.curveRules.V
  extract_lets g form
  have forms x D s (u : Sits x D t s) (f : Ints.Form) {n} (le : n ≤ c.gates.length) (r : f.reads c.low n) : Is x D (form f) ((c.form s f).val x.W) := by
    refine (Is.intCast.add (.weighed (fs := f.2.map fun q => (s.plane (c.place q.1)).val x.W) ?_)).congr fun _ _ _ => by
      simp [Ints.Placed.form, List.zipWith_map, Function.comp_def]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro ⟨p, _⟩ m; have r := List.all_eq_true.1 r _ m
    cases p <;> simp [Ints.Plane.under] at r <;> simp [g, e, offset] <;> (try runs) <;> agree [Ints.Placed.place, z]
  have flag {a b p q n} {y : ForInStep PUnit} (ha : g a = t.run p 1) (hb : g b = t.run q n) (le : p < t.table.width ∧ q + n ≤ t.table.width) :
      Does (if (Tensor.bits.V (g b)).isEmpty then Pure.pure y else Grid.zeroProduct.V t (1 - g a) (g b) >>= fun _ => Pure.pure y)
        fun r l => r = y ∧ Clamps l [] ∧ Enters t l fun s => [(1 - s.plane p) * s.number q n] := by
    rw [ha, hb]; exact .ite (fun u => .pure ⟨rfl, rfl, Enters.nil.congr (by rw [bits_run le.2] at u; simp at u; simp [u])⟩) fun _ => .one .zeroProduct fun _ _ =>
      .pure ⟨rfl, rfl, .product fun x D s u => ⟨_, _, Is.ofNat.sub (.run u le.1), .run u le.2, by simp⟩⟩
  have above : g "above" = t.run c.low 1 := by simp [g, e, offset]
  have below : g "below" = t.run (c.low + 1) 1 := by simp [g, e, offset]
  have far : g "over" = t.run (c.low + 2) c.far := by simp [g, e, offset]
  have under : g "under" = t.run (c.low + 2 + c.far) c.under := by simp [g, e, offset]; ring_nf
  simp only [List.forIn_cons, List.forIn_nil]
  refine .one .zeroProduct fun _ _ => .assoc ((flag above far (by omega)).bind ?_)
  rintro _ _ ⟨rfl, a, A⟩
  refine .assoc ((flag below under (by omega)).bind ?_)
  rintro _ _ ⟨rfl, b, B⟩
  refine .pure_bind ((Does.gates (first := c.low + 2 + c.far + c.under) (f := fun f s => c.form s f) default (by simp [e, offset]; ring_nf) (by omega)
    fun f m x D s u => ?_).bind fun _ _ ⟨k, G⟩ => .pure ⟨⟨a.append (c' := []) (b.append (c' := []) (by simpa using k)), ?_⟩, fun x D s u => ⟨?_, fun f => forms x D s u f le_rfl⟩⟩)
  · obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m
    exact forms x D s u _ lt.le (by simpa [lt] using (of_decide_eq_true ok n lt).1)
  · rw [above, below]
    refine ((Enters.product (z := fun s => s.plane c.low * s.plane (c.low + 1)) fun x D s u => ⟨_, _, Is.run u (by omega), Is.run u (by omega), by simp⟩).append
      (A.append (B.append (G.append .nil)))).congr fun s W e => ?_
    by_cases u : c.under = 0 <;> simp [Ints.Placed.rules, Ints.Placed.place, Ints.Placed.overOf, Ints.Placed.underOf, z, u, or_imp, forall_and]
  · rw [above, below, far, under, show g "low" = t.run 0 c.low by simp [g, e, offset]]
    agree [Ints.Placed.argument, Ints.Placed.place, Ints.Placed.overOf, Ints.Placed.underOf, z]
variable (B : Batch) [Seats B] (i : ℕ)
abbrev cellName (key : String) : Nm := ⟨.cell, i, key⟩
theorem spells_tok : Spells (Seats.dict B) (Nemotron.tok B []) (Seats.groups B) := by simpa [Nemotron.tok, Nemotron.each] using Seats.spells
theorem Seats.covers_tok {A : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ [])) : Covers (Seats.groups B) A :=
  List.append_nil (Seats.groups B) ▸ Seats.covers B n p
theorem Seats.covers_one {A C : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ C)) : Covers (Seats.groups B ++ [C]) A :=
  Seats.covers B n (by simpa using p)
theorem spells_one {v A} : Spells ((v, A) :: Seats.dict B) (Nemotron.tok B [v]) (Seats.groups B ++ [A]) :=
  (Seats.spells.mono (List.subset_cons_self ..)).append (.one List.mem_cons_self .nil)
theorem spells_features {K} : Spells (onFeatures K (Seats.dict B)) (B.token ++ [.on [K.axis, K.column]]) (Seats.groups B ++ [features K]) :=
  (Seats.spells.mono fun _ m => by simp [m]).append (.two (A := (features K).take 1) (B := (features K).drop 1) (by simp) (by simp) .nil)
theorem Does.encoded {name} (K : Ten.Coding) (key table : String) (G : t.Good) (w : first + K.bits ≤ t.table.width) :
    Does (encoded.V name K (t.run first K.bits)) fun y l => Clamps l [] ∧ Tells (Spread · (cellName i table) (Seats.groups B ++ [channels]) t) l
      [cellName i key] (·.Zero (Ten.features B i K key table first)) [] (Named · (cellName i key) (Seats.groups B ++ [features K]) y) := by
  let D : Dict := (K.part, parts K) :: onFeatures K (Seats.dict B); let c := Ints.cell i table (B.token ++ [.on [K.part, K.column]])
  refine (Does.mapM (S := fun q z l => l = [] ∧ ∀ x, Sits x D t c → Is x D z fun e =>
    (if (K.axis.top + 1) * e K.part + e K.axis = q.2 then 1 else 0) * (weigh (c.bits x.W e) first q.1.2 + q.1.1)) ?_).bind ?_
  · rintro ⟨⟨one, coefs⟩, k⟩ m
    refine .made (makes_mapOf (A := []) (B := parts K ++ (features K).take 1) Names.bare rfl) fun y s => .pure ⟨rfl, fun x u => ?_⟩
    refine ((Is.shows s fun η e m => ?_).mul ((u.weighed w (code_length K _ (List.fst_mem_of_mem_zipIdx m))).add .intCast)).congr fun _ _ _ => by rw [Cell.val_form]
    rw [index_append, ← m.get List.mem_cons_self, ← m.get (v := K.axis) (by simp [D]), Stands.size (v := K.axis)]; simp
  rintro _ _ ⟨all, rfl, rfl, h⟩
  have nil : all.flatMap (·.2) = [] := List.flatMap_eq_nil_iff.2 fun z m => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; exact (h.get (h.length_eq ▸ lt) lt).1
  rw [nil]
  refine (Does.store (cellName i key) (Seats.groups B ++ [features K]) (Seats.bare_with B _)).mono ?_
  rintro y _ ⟨rfl, ⟨a, p⟩, q⟩
  refine ⟨rfl, (Tells.kept (Dict.valid _) (spells_features B) (Seats.covers B (a ▸ p.1) (by simp [a])) (.sum K.part (.upTo K.parts.length fun n =>
    Ints.is K.part n * Ints.Code.rule (K.parts.getD n []) K.axis c first)) (fun x s => ?_) (.nil fun _ => And.right)).mono
    (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id⟩
  have u : Sits x D t c := s.sits G ((Seats.spells.mono fun _ m => by simp [D, m]).append (parts_append K ▸ .two (by simp [D]) (by simp [D]) .nil))
  refine .of_has (.sum K.part (.congr (.added' (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ k => k.2 x u).flip)))
    fun η e m => ?_) (valid_parts B K)) q
  rw [List.map_map]; exact (code_sum K (c.bits x.W e) first (m.ok _) (m.ok _)).trans (by
    simp only [Ints.Code.rule, Ints.is, Ex.val_upTo, Ex.val_mul, Ex.val_add, Ex.val_tie, Ex.val_num, Cell.val_form, val_var, val_num, c])
theorem Does.normWords {name V more} (nm key : String) (idle : ∀ s ∈ ["/length", "/scale"], nm ++ s ∉ ["stream/rest", "keys", "inner"] := by decide) :
    Does (normWords.V name V N more) fun y l => Tells (Named · (cellName i key) (Seats.groups B ++ [channels]) V) l
      [cellName i (nm ++ "/length"), cellName i (nm ++ "/scale")] (fun x => (N.words B i nm key (more.map (·.2)).sum).Hold x.W) []
      (fun x => Is x (Seats.dict B) (Grid.field.V y.1 "root") (((Ten.Norm.roots B i nm).number 0 N.root).val x.W) ∧
        Sits x (Seats.dict B) y.2 (Ten.Norm.scale B i nm)) ∧ Clamps l [] ∧ (Idle l y.1 ∧ Idle l y.2) ∧
      Fields y.2 ([("m", N.m), ("rest", N.root), ("room", N.root)] ++ more) true := by
  refine .one (.words (cellName i (nm ++ "/length")) (Seats.groups B) (Seats.bare_with B [])) fun r ⟨F, a⟩ =>
    .one (.words (cellName i (nm ++ "/scale")) (Seats.groups B) (Seats.bare_with B [])) fun s ⟨G, b⟩ => ?_
  iterate 4 refine .one .rule fun _ _ => ?_
  refine .pure ⟨?_, rfl, ⟨⟨_, _, .head _, idle _ (by simp)⟩, _, _, .tail _ (.head _), idle _ (by simp)⟩, G⟩
  have u := F.width; have w := G.width; simp at u w
  have V := Dict.valid (Seats.dict B); let z k := (N.words B i nm key (more.map (·.2)).sum).zero.getD k 0
  refine (Tells.table V (spells_tok B) F.good (Seats.covers_tok B F.good.axes.1 a) (w := 3 * N.root + 2) (by omega) (.table V (spells_tok B) G.good (Seats.covers_tok B G.good.axes.1 b)
    (w := N.m + 2 * N.root + (more.map (·.2)).sum) (by omega) (.rule V (z 0) ?_ (.rule V (z 1) ?_ (.rule V (z 2) ?_ (.rule V (z 3) ?_ (.nil ?_)))))
    (by simp [G.hashed])) (by simp [F.hashed])).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  rotate_right
  · simp [x.hold_iff, z, Ten.Norm.words, Ten.Norm.roots, Ten.Norm.scale, Ints.cell]; tauto
  all_goals rintro x ⟨⟨h, -, p⟩, -, q⟩; simp [F.field, G.field, offset]
  rotate_right; · exact ⟨.run p (by omega), q⟩
  all_goals
    have := ((h.is (spells_one B)).mul (h.is (spells_one B))).sum Ten.channel (Dict.valid _)
    agree [z, Ten.Norm.words, Ten.Norm.times, Ten.Norm.divisor, Ten.Norm.roots, Ten.Norm.scale, Ints.cell, Ints.held]
end Readable.Direct
