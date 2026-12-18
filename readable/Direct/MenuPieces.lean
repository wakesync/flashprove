-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Pieces, curves and powers of two on a part of a table are those of KL.Super. -/
import Direct.MenuGadget
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec KL.Super Readable.Menu.Hybrid
open KL.Nemotron (Pieces roundRule rounded ones)
variable [Setting] [Booked] {K : Masks} {Z : Zone} {D : Dict} {p : Part.V} {c : Spec.Cell} {g : List Axes} {S : Berth K Z D p.grid c g}
  {H : Known} {a b : Tensor.V} {z z' : Spec.Ex} {x : Both} {n : Nm} {f k : ℕ}
variable {t : Grid.V} {P : Pieces} {vs : List ℤ}
omit [Booked]
theorem _root_.Readable.Direct.Zoned.pick {l fs} (h : List.Forall₂ (Zoned Z x D) l fs) :
    Zoned Z x D (pick.V l vs) fun e => (vs.zipWith (fun c f => c * f e) fs).sum := by
  refine (Zoned.added' (fs := (((vs.zip fs).filter (·.1 ≠ 0)).map fun q e => q.1 * q.2 e)) ?_).congr fun _ e _ _ => ?_
  · induction h generalizing vs with
    | nil => simp
    | cons p _ ih => cases vs; · simp
                     rw [List.zip_cons_cons, List.zip_cons_cons, List.filter_cons, List.filter_cons]; dsimp only; split; exacts [.cons (Zoned.intCast.mul p) ih, ih]
  · clear h; induction fs generalizing vs with
    | nil => simp
    | cons φ fs ih => cases vs; · simp
                      rw [List.zip_cons_cons, List.filter_cons, List.zipWith_cons_cons, List.sum_cons, ← ih]; split <;> simp_all
theorem _root_.Readable.Direct.FormOn.added {l} (h : ∀ a ∈ l, FormOn t a) (ne : l ≠ []) : FormOn t (added.V l) := by
  obtain _ | ⟨a, l⟩ := l; · exact absurd rfl ne
  exact List.foldlRecOn l _ (.number_add .ofNat (h a (.head _))) fun _ p b m => p.add (h b (.tail _ m))
theorem _root_.Readable.Direct.FormOn.pick {l} (h : ∀ a ∈ l, FormOn t a) (ne : ∃ q ∈ vs.zip l, q.1 ≠ 0) : FormOn t (pick.V l vs) := let ⟨q, m, n⟩ := ne
  .added (List.forall_mem_map.2 fun q m => .number_mul .intCast (h _ (List.of_mem_zip (List.mem_filter.1 m).1).2))
    (List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true n⟩)))
/-- A form of t, or 0. -/
def Formal (t : Grid.V) (a : Tensor.V) : Prop := FormOn t a ∨ a = 0
theorem Formal.pick {l} (h : ∀ a ∈ l, FormOn t a) : Formal t (pick.V l vs) := or_iff_not_imp_left.2 fun n => by
  rw [Readable.Menu.Hybrid.pick.V, List.filter_eq_nil_iff.2 fun q m c => n (.pick h ⟨q, m, of_decide_eq_true c⟩)]; rfl
theorem Formal.add (h : Formal t a) (h' : FormOn t b) : FormOn t (a + b) ∧ FormOn t (b + a) ∧ FormOn t (a - b) ∧ FormOn t (b - a) := by
  obtain h | rfl := h; exacts [⟨h.add h', h'.add h, h.sub h', h'.sub h⟩, ⟨.number_add .ofNat h', .add_number .ofNat h', .number_sub .ofNat h', .sub_number .ofNat h'⟩]
theorem Formal.off (h : Formal t a) (G : a.Fair) : Off x a (¬Alive (Grid.sized.V t) ·) := h.elim (·.off G) fun e => ⟨G, fun η r _ => e ▸ by simpa using (Has.ofNat (n := 0)).2 η r⟩
theorem Formal.axes (h : Formal t a) : a.axes ⊆ Grid.axes.V t := h.elim (·.axes.1 ▸ List.Subset.refl _) fun e => e ▸ List.nil_subset _
/-- The markers of n + 1 pieces, with planes from f on. -/
def markers (t : Grid.V) (f n : ℕ) : List Tensor.V := let laid := (List.range n).map fun i => t.run (f + i) 1; (1 - added.V laid) :: laid
theorem length_markers : (markers t f k).length = k + 1 := by simp [markers]
theorem form_markers (pos : 0 < k) : ∀ a ∈ markers t f k, FormOn t a := List.forall_mem_cons.2 ⟨.number_sub .ofNat (.added (List.forall_mem_map.2 fun _ _ => .run) (by simpa using pos.ne')),
  List.forall_mem_map.2 fun _ _ => .run⟩
/-- What is listed for the marked piece. -/
theorem _root_.Readable.Direct.SitsOn.plane (s : SitsOn Z x D t c) (w : f < t.table.width) : Zoned Z x D (t.run f 1) fun e => c.bits x.W e f :=
  (Zoned.run s w).congr fun _ _ _ _ => by simp
theorem _root_.Readable.Direct.SitsOn.tally (s : SitsOn Z x D t c) (w : f + k ≤ t.table.width) :
    Zoned Z x D (added.V ((List.range k).map fun i => t.run (f + i) 1)) fun e => ∑ i ∈ Finset.range k, c.bits x.W e (f + i) :=
  (Zoned.added fun i m => s.plane (by have := List.mem_range.1 m; omega)).congr fun _ _ _ _ => rfl
theorem _root_.Readable.Direct.SitsOn.markers (s : SitsOn Z x D t c) (w : f + k ≤ t.table.width) : List.Forall₂ (Zoned Z x D) (markers t f k)
    ((fun e => 1 - ∑ i ∈ Finset.range k, c.bits x.W e (f + i)) :: (List.range k).map fun i e => c.bits x.W e (f + i)) :=
  .cons ((Zoned.ofNat (k := 1)).sub (s.tally w)) (by simpa [List.forall₂_same] using fun i lt => s.plane (by omega))
theorem _root_.Readable.Direct.SitsOn.pick (s : SitsOn Z x D t c) (w : f + P.widest + P.last ≤ t.table.width) {v : ℕ → ℤ} (e : ∀ j ≤ P.last, vs.getD j 0 = v j) :
    Zoned Z x D (pick.V (markers t (f + P.widest) P.last) vs) ((P.pick c f v).val x.W) := by
  refine (Zoned.pick (s.markers w)).congr fun _ η _ _ => ?_
  have (l : List ℤ) (n) (φ : ℕ → Env → ℤ) : (l.zipWith (fun c f => c * f η) ((List.range n).map φ)).sum = ∑ j ∈ Finset.range n, l.getD j 0 * φ j η := by
    induction n generalizing l φ with
    | zero => simp
    | succ n ih => cases l; · simp
                   rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.zipWith_cons_cons, List.sum_cons, ih, Finset.sum_range_succ', add_comm]; rfl
  have z := e 0 (Nat.zero_le _)
  have s : ∑ j ∈ Finset.range P.last, vs.tail.getD j 0 * c.bits x.W η (f + P.widest + j) = ∑ j ∈ Finset.range P.last, v (j + 1) * c.bits x.W η (f + P.widest + j) :=
    Finset.sum_congr rfl fun j m => by rw [← e _ (Finset.mem_range.1 m)]; cases vs <;> rfl
  simp only [Nemotron.Pieces.pick, Ex.val_add, Ex.val_num, Cell.val_form, weigh_range, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← s, ← z]
  cases vs; · simp
  simp only [List.zipWith_cons_cons, List.sum_cons, this, List.tail_cons, List.getD_cons_zero]; ring
theorem _root_.Readable.Direct.SitsOn.marker (s : SitsOn Z x D t c) (w : f + P.widest + P.last ≤ t.table.width) (le : k ≤ P.last) :
    Zoned Z x D (markers t (f + P.widest) P.last)[k]! ((P.pick c f fun j => if j = k then 1 else 0).val x.W) := by
  obtain _ | k := k
  · refine ((Zoned.ofNat (k := 1)).sub (s.tally w)).congr fun _ _ _ _ => ?_
    simp [Nemotron.Pieces.pick, weigh_range, sub_eq_add_neg, -List.map_const']
  · rw [show (markers t (f + P.widest) P.last)[k + 1]! = t.run (f + P.widest + k) 1 by simp [markers, show k < P.last from le]]
    exact (s.plane (by omega)).congr fun _ _ _ _ => by simp [Nemotron.Pieces.pick, weigh_range, show k < P.last from le]
/-- The text's list of widths is that of the rules. -/
def Fits (P : Pieces) : Prop := 0 < P.last ∧ P.last < P.widths.length ∧ P.last < P.starts.length ∧
  (P.widths.eraseDups.sortBy fun a b => a ≤ b).dropLast = (List.range P.widest).filter (· ∈ P.widths)
instance : Decidable (Fits P) := by unfold Fits; infer_instance
theorem below_eq : below k = upTo k := by
  have : List.zipWith (fun a b : ℤ => (b - a).toNat.log2) ((List.range (k + 1)).map (↑)) ((List.range (k + 1)).map (↑)).tail = List.replicate k 0 :=
    List.ext_getElem (by simp) fun i _ _ => by simp; rfl
  simp only [below, Menu.Hybrid.between, this, upTo, List.length_map, List.length_range]
  congr 1; · rw [List.range_succ, List.map_append]; simp
  clear this; induction k <;> simp_all [List.replicate_succ]
theorem fits_upTo (h : 1 < k) : Fits (upTo k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨by simpa [upTo] using h, by simp [upTo], by simp [upTo], ?_⟩
  rw [show (upTo (k + 1)).widths.eraseDups = [0] by simp [upTo, List.replicate_succ, List.eraseDups_cons]]; rfl
variable [Booked]
theorem does_pieces (F : Fielded p (pieceFields P) f) (ok : Fits P) : Does (pieces.V p P) fun y l => y.2 = markers p.grid (f + P.widest) P.last ∧
    Tends S H l [] { zero := P.entry c f } {} fun x => Zoned Z x D y.1 ((P.value c f).val x.W) ∧ FormOn p.grid y.1 := by
  have a : Grid.field.V p.grid (p.start ++ "offset") = p.grid.run f P.widest := F.field _ (.head _)
  have b : Grid.field.V p.grid (p.start ++ "marker") = p.grid.run (f + P.widest) P.last := F.field _ (.tail _ (.head _))
  have w : f + P.widest + P.last ≤ p.grid.table.width := by simpa [pieceFields, add_assoc] using F.width
  have pos := ok.1
  unfold pieces.V silence.V; simp only [a, b, bits_run w, bits_run (show f + P.widest ≤ p.grid.table.width by omega), ok.2.2.2]
  refine Does.bind (Tending.bit (S := S) (H := H) (Nemotron.ones c (f + P.widest) P.last) ⟨.mul, by frees [pos]⟩ fun x u _ => (u.2.tally w).congr fun _ _ _ _ => by simp)
    fun _ _ t => Does.bind (Tending.forM (S := S) (H := fun x => H x ∧ True) fun j m =>
      .product (P.pick c f (fun i => if P.width i = j then 1 else 0) * Nemotron.ones c (f + j) (P.widest - j))
      ⟨.mul, by frees [Nemotron.Pieces.pick, List.map_eq_nil_iff, List.range_eq_nil, pos.ne']⟩ fun x u _ => ?_) fun _ _ t' => .pure ⟨rfl, ?_⟩; swap
  · rw [List.append_nil]
    exact (t.append t').mono (fun _ _ => id) (fun x u _ _ => ⟨((u.2.pick w fun _ _ => rfl).add (.run u.2 (by omega))).congr fun _ _ _ _ => rfl,
      ((Formal.pick (form_markers pos)).add .run).1⟩) .rfl (by simp [Nemotron.Pieces.entry, pos.ne', Same]) (by same_rules [])
  have lt := List.mem_range.1 (List.mem_filter.1 m).1
  rw [show List.drop j _ = (List.range (P.widest - j)).map fun i => p.grid.run (f + j + i) 1 from List.ext_getElem (by simp) (by simp [add_assoc])]
  exact ⟨_, _, u.2.pick w (v := fun i => if P.width i = j then 1 else 0) fun i le => by simp [flags, Nemotron.Pieces.width, le.trans_lt ok.2.1], u.2.tally (by omega), by simp [Nemotron.Pieces.pick]⟩
theorem Tending.pieces (F : Fielded p (pieceFields P) f) (ok : Fits P) :
    Tending S H (pieces.V p P) [] { zero := P.entry c f } {} fun y x => y.2 = markers p.grid (f + P.widest) P.last ∧
      Zoned Z x D y.1 ((P.value c f).val x.W) ∧ FormOn p.grid y.1 := Does.mono (does_pieces F ok) fun _ _ h => h.2.mono (fun _ _ => id) (fun _ _ _ k => ⟨h.1, k⟩) .rfl .rfl .rfl
/-- For patterns on the markers. -/
theorem Tending.pieces' {β} {m : Tensor.V × List Tensor.V → RV β} {names R Q U} (F : Fielded p (pieceFields P) f) (ok : Fits P)
    (h : ∀ y, Tending S (fun x => H x ∧ Zoned Z x D y ((P.value c f).val x.W) ∧ FormOn p.grid y) (m (y, markers p.grid (f + P.widest) P.last)) names R Q U) :
    Tending S H (pieces.V p P >>= m) names ({ zero := P.entry c f } ++ R) Q U := Does.bind (does_pieces (S := S) (H := H) F ok) fun ⟨y, _⟩ _ ⟨e, k⟩ => by
  cases e; exact Does.mono (h y) fun _ _ b => (k.append b).mono (fun _ _ => id) (fun _ _ _ => id) .rfl .rfl (by same_rules [])
theorem Tending.curve {C : Curve} (F : Fielded p (pieceFields C.knots) f) (ok : Fits C.knots ∧ C.closer ≤ C.cut ∧ C.cut ≤ C.knots.widest) (h : Feeds S H a z) :
    Tending S H (curve.V p C a) [] { zero := C.rules c f z } {} fun y x => Zoned Z x D y ((C.out c f).val x.W) ∧ y.axes ⊆ Grid.axes.V p.grid := by
  have a : Grid.field.V p.grid (p.start ++ "offset") = p.grid.run f C.knots.widest := F.field _ (.head _)
  have w : f + C.knots.widest + C.knots.last ≤ p.grid.table.width := by simpa [pieceFields, add_assoc] using F.width
  obtain ⟨ok, le, le'⟩ := ok; have pos := ok.1; have := h.free
  refine Tending.same (R := _ ++ ({ zero := [C.knots.value c f - z] } ++ {})) (Tending.pieces' F ok fun y => ?_) .rfl (by same_rules [Curve.rules]) .rfl
  refine .step (.rule rfl _ ⟨.sub rfl, by
    frees [Nemotron.Pieces.value, Nemotron.Pieces.pick, List.map_eq_nil_iff, List.range_eq_nil, pos.ne']⟩ fun x u k =>
      ⟨(k.2.1.sub (h.on x u k.1)).congr fun _ _ _ _ => by simp [Nemotron.Pieces.value, Nemotron.Pieces.pick], (k.2.2.wears k.2.1.fair).sub_left (h.on x u k.1).fair⟩)
    (.pure fun x u _ => ?_)
  have o : f + C.knots.widest ≤ p.grid.table.width := by omega
  have q (l) := (Formal.pick (vs := l) (form_markers (t := p.grid) (f := f + C.knots.widest) pos)).axes
  simp only [a, from_run o, slice_run o, min_eq_left le', Nat.sub_sub_self le, ← Nat.add_sub_assoc le]
  refine ⟨((((u.2.pick w fun _ _ => rfl).mul (.run u.2 (by omega))).add (u.2.pick w fun _ _ => rfl)).add (g := (C.knots.pick c f (C.slopes.getD · 0 / 2 ^ C.closer) *
    c.number (f + C.cut - C.closer) C.closer).val x.W) ?_).congr fun _ _ _ _ => rfl, fun v m => ?_⟩
  · split
    · exact (Zoned.ofNat (k := 0)).congr fun _ _ _ _ => by simp [*]
    · exact (u.2.pick w fun j _ => by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases C.slopes[j]? <;> simp).mul (.run u.2 (by omega))
  · simp only [mem_add, mem_mul] at m
    rcases m with ((m | m) | m) | m; iterate 3 first | exact q _ m | exact m
    split at m; · cases m
    obtain m | m := mem_mul.1 m; exacts [q _ m, m]
/-- The parts of a power. -/
structure Powers (Z : Zone) (x : Both) (D : Dict) (t : Grid.V) (c : Spec.Cell) (f : ℕ) (E : Doubling) (y : Power.V) : Prop where
  argument : Zoned Z x D y.argument ((E.argument c f).val x.W) ∧ FormOn t y.argument
  octave : Zoned Z x D y.octave ((E.octave c f).val x.W) ∧ FormOn t y.octave
  within : Zoned Z x D y.within ((E.inside c f).val x.W) ∧ FormOn t y.within
  byOctave : ∀ v, Zoned Z x D (y.byOctave v) ((E.byOctave c f fun j => v (E.octaves.start j, j)).val x.W) ∧ Formal t (y.byOctave v)
  steps : y.steps = markers t (E.stepAt f + (upTo (2 ^ E.coarse)).widest) (upTo (2 ^ E.coarse)).last ∧ E.octaveAt f ≤ t.table.width
omit [Booked] in
theorem Powers.value {E y} (h : Powers Z x D t c f E y) : Zoned Z x D (Power.value.V y) ((E.out c f).val x.W) := (h.byOctave _).1.mul h.within.1
theorem Tending.doubling {E : Doubling} (F : Fielded p (doublingFields E) f) (ok : Fits E.octaves ∧ 0 < E.coarse ∧ E.coarse + E.read ≤ 22) (h : Feeds S H a z) :
    Tending S H (doubling.V p E a) [] { zero := E.rules c f z } {} fun y x => Powers Z x D p.grid c f E y := by
  obtain ⟨ok, pos, le⟩ := ok; have big := fits_upTo (Nat.one_lt_two_pow pos.ne'); have := h.free
  unfold doubling.V doublingFields at *; rw [below_eq] at *
  have a : Grid.field.V p.grid (p.start ++ "fine") = p.grid.run f (22 - E.coarse) := F.field _ (.head _)
  have F₁ := ((F.left.right (fields := [_]) (by simp [inField, pieceFields, toString])).part).at (k := E.stepAt f) (by simp [Doubling.stepAt])
  have F₂ := ((F.right (by simp [inField, pieceFields, toString])).part).at (k := E.octaveAt f) (by simp [inField, pieceFields, upTo, Doubling.octaveAt, Doubling.stepAt, add_assoc])
  have w₁ : E.stepAt f + (upTo (2 ^ E.coarse)).widest + (upTo (2 ^ E.coarse)).last ≤ p.grid.table.width := by simpa [pieceFields, add_assoc, Part.part.V] using F₁.width
  have w₂ : E.octaveAt f + E.octaves.widest + E.octaves.last ≤ p.grid.table.width := by simpa [pieceFields, add_assoc, Part.part.V] using F₂.width
  have w : f + (22 - E.coarse) ≤ p.grid.table.width := by unfold Doubling.stepAt at w₁; omega
  have arg {x y y'} (u : S.Has x) (k : Zoned Z x D y (((upTo (2 ^ E.coarse)).value c (E.stepAt f)).val x.W) ∧ FormOn p.grid y)
      (k' : Zoned Z x D y' ((E.octave c f).val x.W) ∧ FormOn p.grid y') : let y := p.grid.run f (22 - E.coarse) + 2 ^ (22 - E.coarse) * y + 2 ^ 22 * y'
      Zoned Z x D y ((E.argument c f).val x.W) ∧ FormOn p.grid y := by
    obtain ⟨k, _⟩ := k; obtain ⟨k', _⟩ := k'; have s := u.2
    exact ⟨by lit_at η e m i; simp [Doubling.argument], by form_on⟩
  simp only [a]
  refine Tending.same (R := _ ++ (_ ++ ({ zero := [E.argument c f - z] } ++ {}))) (Tending.pieces' (p := Part.part.V p "step") F₁ big fun y =>
    Tending.pieces' (p := Part.part.V p "octave") F₂ ok fun y' => ?_) .rfl (by same_rules [Doubling.rules]) .rfl
  refine .step (.rule rfl _ ⟨.sub rfl, by frees [Doubling.argument, Doubling.octave, Nemotron.Pieces.value, Nemotron.Pieces.pick, List.map_eq_nil_iff,
      List.range_eq_nil, ok.1.ne']⟩ fun x u k => have q := arg u k.1.2 k.2
      ⟨(q.1.sub (h.on x u k.1.1)).congr fun _ _ _ _ => by simp [Doubling.argument, Doubling.octave, Nemotron.Pieces.value, Nemotron.Pieces.pick],
        (q.2.wears q.1.fair).sub_left (h.on x u k.1.1).fair⟩)
    (.pure fun x u k => ⟨arg u k.1.2 k.2, k.2, ?_, fun v => ⟨u.2.pick w₂ fun j le => ?_, .pick (form_markers ok.1)⟩, rfl, by omega⟩)
  · simp only [Tensor.top.V, bits_run w, from_run w, List.length_map, List.length_range]
    rw [show f + (22 - E.coarse - E.read) = E.stepAt f - E.read by unfold Doubling.stepAt; omega, show 22 - E.coarse - (22 - E.coarse - E.read) = E.read by omega]
    exact ⟨(u.2.pick w₁ fun _ _ => rfl).add (.run u.2 (by unfold Doubling.stepAt at *; omega)), ((Formal.pick (form_markers big.1)).add .run).1⟩
  · simp [Nemotron.Pieces.start, le.trans_lt ok.2.2.1]
theorem Tending.shorter (F : Fielded p shorterFields 0) (h : Feeds S H a z) :
    Tending S H (shorter.V p a) [] { zero := [(upTo 48).pick c 0 Shorter.floor + c.number 97 50 - z,
        c.number 47 50 + c.number 97 50 + 1 + (upTo 48).pick c 0 Shorter.floor - (upTo 48).pick c 0 fun e => Shorter.floor (e + 1)] ++ (upTo 48).entry c 0 } {}
      fun y _ => y = (pick.V (markers p.grid 0 47) ((List.range 48).map Shorter.factor), pick.V (markers p.grid 0 47) ((List.range 48).map Shorter.exponent)) := by
  have big := fits_upTo (show 1 < 48 by omega); have := h.free
  unfold shorter.V shorterFields at *; rw [below_eq] at *
  have a : Grid.field.V p.grid (p.start ++ "under") = p.grid.run 47 50 := F.field _ (by decide +kernel)
  have b : Grid.field.V p.grid (p.start ++ "over") = p.grid.run 97 50 := F.field _ (by decide +kernel)
  have w : 147 ≤ p.grid.table.width := F.width
  have q {x} (u : S.Has x) (v : ℕ → ℤ) : Zoned Z x D (pick.V (markers p.grid 0 47) ((List.range 48).map v)) (((upTo 48).pick c 0 v).val x.W) :=
    u.2.pick (P := upTo 48) (f := 0) (le_trans (by decide) w) fun j (le : j ≤ 47) => by simp [Nat.lt_succ_of_le le]
  simp only [a, b]
  refine Tending.same (R := _ ++ ({ zero := [(upTo 48).pick c 0 Shorter.floor + c.number 97 50 - z] } ++ ({ zero := [c.number 47 50 + c.number 97 50 + 1 +
    (upTo 48).pick c 0 Shorter.floor - (upTo 48).pick c 0 fun e => Shorter.floor (e + 1)] } ++ {}))) (Tending.pieces' (p := Part.part.V p "choice") F.left.part big fun y => ?_)
    .rfl (by same_rules []) .rfl
  refine .step (.rule rfl _ ⟨.sub rfl, by frees [Nemotron.Pieces.pick]⟩ fun x u k => ?_)
    (.step (.rule rfl _ ⟨.sub rfl, by frees [Nemotron.Pieces.pick]⟩ fun x u k => ?_) (.pure fun _ _ _ => rfl))
  · have r := (q u Shorter.floor).add (.run u.2 (show 97 + 50 ≤ _ from w))
    exact ⟨(r.sub (h.on x u k.1)).congr fun _ _ _ _ => by simp [Nemotron.Pieces.pick],
      ((Wears.run S.fair).add_right (q u _).fair).sub_left (h.on x u k.1).fair⟩
  · have r := ((Zoned.run u.2 (show 47 + 50 ≤ _ by omega)).add (.run u.2 (show 97 + 50 ≤ _ from w))).add (.ofNat (k := 1))
    exact ⟨((r.add (q u _)).sub (q u _)).congr fun _ _ _ _ => by simp [Nemotron.Pieces.pick],
      (((((Wears.run S.fair).add_left (.run S.fair)).add_left .ofNat).add_left (q u _).fair).sub_left (q u _).fair)⟩
end Readable.Direct.Super
