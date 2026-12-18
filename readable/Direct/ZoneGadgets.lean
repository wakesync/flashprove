-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Clamps, gates and curves on tables with masks. -/
import Direct.Masked
import Direct.AttentionParts
import Direct.Timetable
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model
variable {c : Spec.Cell} {z y : Spec.Ex} {first k n : ℕ}

/-! ## Rules that read only the planes of a cell -/
def Planar (c : Spec.Cell) : Spec.Ex → Prop
  | .num _ => True | .leaf _ ixs => ∃ k, ixs = .num k :: c.ixs | .add a b | .mul a b => Planar c a ∧ Planar c b | _ => False
abbrev cellVars (c : Spec.Cell) : List Var := (c.plane 0).free
namespace Planar
theorem sums (K : Masks) : ∀ {z}, Planar c z → K.sums z = z
  | .num _, _ | .leaf .., _ => rfl
  | .add _ _, h | .mul _ _, h => by rw [Masks.sums, sums K h.1, sums K h.2]
theorem free : ∀ {z}, Planar c z → z.free ⊆ cellVars c
  | .num _, _ => List.nil_subset _
  | .leaf .., ⟨_, h⟩ => h ▸ List.Subset.refl _
  | .add _ _, h | .mul _ _, h => List.append_subset.2 ⟨free h.1, free h.2⟩
@[simp] theorem plane : Planar c (c.plane k) := ⟨k, rfl⟩
@[simp] theorem num {j} : Planar c (.num j) := trivial
@[simp] theorem ofNat : Planar c (no_index (OfNat.ofNat k)) := trivial
@[simp] theorem pow2 : Planar c (Ints.pow2 k) := trivial
@[simp] theorem add : Planar c (z + y) ↔ Planar c z ∧ Planar c y := .rfl
@[simp] theorem mul : Planar c (z * y) ↔ Planar c z ∧ Planar c y := .rfl
@[simp] theorem sub : Planar c (z - y) ↔ Planar c z ∧ Planar c y := and_congr_right' (and_iff_right trivial)
@[simp] theorem form : ∀ cs first, Planar c (c.form first cs) | [], _ => trivial | _ :: cs, _ => ⟨⟨trivial, plane⟩, form cs _⟩
@[simp] theorem number : Planar c (c.number first k) := form ..
@[simp] theorem total : ∀ {l}, Planar c (.total l) ↔ ∀ z ∈ l, Planar c z
  | [] => by simp [Ex.total] | _ :: _ => by rw [List.forall_mem_cons, ← total]; rfl
@[simp] theorem upTo {f} : Planar c (.upTo k f) ↔ ∀ j < k, Planar c (f j) := total.trans (by simp only [List.forall_mem_map, List.mem_range])
@[simp] theorem curve {C : Ints.Placed} {f} : Planar c (C.form c f) := ⟨trivial, total.2 (List.forall_mem_map.2 fun _ _ => ⟨trivial, plane⟩)⟩
@[simp] theorem argument {C : Ints.Placed} : Planar c (C.argument c) := by simp [Ints.Placed.argument, Ints.Placed.overOf, Ints.Placed.underOf]
@[simp] theorem beyond : Planar c (Ints.beyond c first n) := by simp [Ints.beyond]
@[simp] theorem cells {C : Ints.Cells} {G} : Planar c (C.argument G c) ∧ Planar c (C.stepOf G c) ∧ Planar c (C.factorOf G c) := by
  simp [Ints.Cells.argument, Ints.Cells.stepOf, Ints.Cells.factorOf]
end Planar
/-- z reads a plane. -/
def Touches (c : Spec.Cell) (z : Spec.Ex) : Prop := cellVars c ⊆ z.free
namespace Touches
theorem plane : Touches c (c.plane k) := List.Subset.refl _
theorem left (h : Touches c z) : Touches c (z + y) ∧ Touches c (z * y) ∧ Touches c (z - y) :=
  ⟨List.subset_append_of_subset_left _ h, List.subset_append_of_subset_left _ h, List.subset_append_of_subset_left _ h⟩
theorem right (h : Touches c z) : Touches c (y + z) ∧ Touches c (y * z) ∧ Touches c (y - z) :=
  ⟨List.subset_append_of_subset_right _ h, List.subset_append_of_subset_right _ h, List.subset_append_of_subset_right _ h⟩
theorem number (h : 0 < k) : Touches c (c.number first k) := by
  obtain _ | k := k; · cases h
  rw [Cell.number, List.range_succ_eq_map]; exact plane.right.2.1.left.1
theorem upTo {f} (h : 0 < k) (g : Touches c (f 0)) : Touches c (.upTo k f) := by
  obtain _ | k := k; · cases h
  rw [Spec.Ex.upTo, List.range_succ_eq_map]; exact g.left.1
end Touches
/-- **An entry rule** of the cell. -/
structure Entry (c : Spec.Cell) (z : Spec.Ex) : Prop where
  (planar : Planar c z) (touches : Touches c z) (loose : ∀ K, Loose K z)
theorem Entry.mul (p : Planar c (z * y)) (h : Touches c (z * y)) : Entry c (z * y) := ⟨p, h, fun _ _ _ => nofun⟩
theorem Entry.fits {K D} (h : Entry c z) (e : Exactly K D (cellVars c)) : K.sums z = z ∧ Loose K z ∧ Exactly K D z.free :=
  ⟨h.planar.sums K, h.loose K, fun v m => (e v m).symm.trans ⟨(h.touches ·), (h.planar.free ·)⟩ |>.symm⟩
theorem entry_clamp {top bits} : ∀ z ∈ Ints.clampRules c top bits first n, Entry c z := by
  simp only [Ints.clampRules, List.forall_mem_cons]
  exact ⟨.mul (by simp) Touches.plane.left.2.1, .mul (by simp) Touches.plane.right.2.1.right.2.2.right.2.1, nofun⟩
theorem entry_gate (p : Planar c z) : let f := z - 2 * c.plane k; Entry c (f * (f - 1)) :=
  .mul (by simp [p]) Touches.plane.right.2.1.right.2.2.left.2.1
theorem entry_curve {C : Ints.Placed} : ∀ z ∈ C.rules c, Entry c z := by
  simp only [Ints.Placed.rules, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨⟨.mul (by simp) Touches.plane.left.2.1, .mul (by simp [Ints.Placed.overOf]) Touches.plane.right.2.2.left.2.1, nofun⟩, ?_⟩,
    fun _ _ => entry_gate .curve⟩
  split; exacts [nofun, List.forall_mem_singleton.2 (.mul (by simp [Ints.Placed.underOf]) Touches.plane.right.2.2.left.2.1)]
theorem size_pos {C : Ints.Cells} {G} (ok : C.ok G) : 0 < C.size := by
  obtain ⟨⟨-, -, -, -, a5, -⟩, -, -, u, -⟩ := of_decide_eq_true ok
  by_contra z; obtain ⟨-, -, q, -⟩ := u 0 a5 _ (List.getElem?_eq_getElem a5)
  rw [Ints.Cells.index, show C.lengths = [] from List.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos z), weigh] at q; omega
theorem entry_cells {C : Ints.Cells} {G} (ok : C.ok G) : ∀ z ∈ C.rules G c, Entry c z := by
  have pos := size_pos ok
  simp only [Ints.Cells.rules, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨by simp, (Touches.upTo pos Touches.plane.right.2.1).left.1, fun K a b e => .inl ?_⟩, .mul (by simp) (Touches.upTo pos (by exact .plane)).left.2.1,
    .mul (by simp) Touches.plane.left.2.1, .mul (by simp; intros; split <;> simp) Touches.plane.left.2.1, fun _ _ => entry_gate (by simp)⟩
  cases e; rw [Spec.Ex.upTo]; cases List.range C.size <;> rfl

variable [Setting] [Booked] {t : Grid.V} {Z : Zone} {x : Both} {D : Dict} {a b : Tensor.V} {l : Log}
theorem EntersOn.inside {r} (h : EntersOn t l r) : ∀ v ∈ l, v.Inside := fun v m => by
  obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h.only v m <;> trivial
/-- Entry constraints, whose rules read only the cell. -/
theorem Tells.entries {K H S post l' names tabs r} (V : D.Valid) (N : EntersOn t l r) (u : Z.Spans D (Grid.sized.V t)) (o : ∀ z ∈ r c, Entry c z)
    (e : Exactly K D (cellVars c)) (s : ∀ x, H x → Fit' K Z x D ∧ SitsOn Z x D t c) (h : Tells H l' names S tabs post) :
    Tells H (l ++ l') names (fun x => (∀ z ∈ r c, x.Zero (K.rule z)) ∧ S x) tabs post := entersK V N u (fun z m => (o z m).fits e) s h
theorem Zoned.ofPlane (h : SitsOn Z x D t c) (w : k < t.table.width) : Zoned Z x D (t.run k 1) ((c.plane k).val x.W) :=
  (Zoned.run h w).congr fun _ _ _ _ => by simp
theorem EntersOn.products' {α} {L : List α} {a b : α → Tensor.V} {f g : α → Spec.Cell → Spec.Ex} {z : Spec.Cell → Spec.Ex}
    (h : ∀ y ∈ L, ∀ Z x D c, SitsOn Z x D t c → Zoned Z x D (a y) ((f y c).val x.W) ∧ Zoned Z x D (b y) ((g y c).val x.W))
    (s : ∀ c W e, (L.map fun y => (f y c).val W e * (g y c).val W e).sum = (z c).val W e) :
    EntersOn t [.entry t (L.map fun y => (a y, b y))] ([z ·]) := .products fun Z x D c u =>
  ⟨L.map fun y => ((f y c).val x.W, (g y c).val x.W), by simpa [List.forall₂_same] using (h · · Z x D c u), fun e => by rw [← s, List.map_map]; rfl⟩
/-- The tensor's values in the zone, built from those of its parts, are the rule's. -/
macro "agree_on " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply Zoned.congr; (· lit); intro _ _ _ _; simp [Ints.pow2, $l,*]; try ring_nf))
/-- A form or a number. -/
def FormOr (t : Grid.V) (a : Tensor.V) : Prop := FormOn t a ∨ Numeral a
theorem FormOr.add (h : FormOr t a) (h' : FormOr t b) : FormOr t (a + b) := by
  rcases h with h | h <;> rcases h' with h' | h'
  exacts [.inl (h.add h'), .inl (h.shift h').1, .inl (h'.shift h).2.1, .inr (h.add h')]
theorem FormOr.add' (h : FormOr t a) (h' : FormOn t b) : FormOn t (a + b) ∧ FormOn t (b + a) :=
  h.elim (fun h => ⟨h.add h', h'.add h⟩) fun h => ⟨(h'.shift h).2.1, (h'.shift h).1⟩
theorem FormOn.sub' (h : FormOn t a) (h' : FormOr t b) : FormOn t (a - b) := h'.elim h.sub fun u => (h.shift u).2.2.1
theorem formOn_added {L : List Tensor.V} (h : ∀ a ∈ L, FormOn t a) : FormOr t (added.V L) ∧ (L ≠ [] → FormOn t (added.V L)) := by
  have (s) (g : FormOr t s) : FormOr t (L.foldl (· + ·) s) ∧ (L ≠ [] ∨ FormOn t s → FormOn t (L.foldl (· + ·) s)) := by
    induction L generalizing s with
    | nil => exact ⟨g, by simp⟩
    | cons a L ih =>
      have u := (g.add' (h a (by simp))).1; have := ih (fun b m => h b (by simp [m])) _ (.inl u); exact ⟨this.1, fun _ => this.2 (.inr u)⟩
  exact (this 0 (.inr .ofNat)).imp_right fun u m => u (.inl m)
theorem formOn_weighed {cs : List ℤ} {L : List Tensor.V} (h : ∀ a ∈ L, FormOn t a) :
    FormOr t (weighed.V cs L) ∧ (cs ≠ [] → L ≠ [] → FormOn t (weighed.V cs L)) :=
  (formOn_added fun a m => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; rw [List.getElem_zipWith, List.getElem_map]
    exact ((h _ (List.getElem_mem _)).shift .intCast).2.2.2.2.2).imp_right fun u p q => u (by simp [p, q])
theorem formOn_bits (w : first + k ≤ t.table.width) : ∀ a ∈ Tensor.bits.V (t.run first k), FormOn t a :=
  bits_run w ▸ List.forall_mem_map.2 fun _ _ => .run

theorem bits_range' (w : first + k ≤ t.table.width) : Tensor.bits.V (t.run first k) = (List.range' first k).map (t.run · 1) := by
  rw [bits_run w, List.range'_eq_map_range, List.map_map]; rfl

/-- **A clamp with a sign.** Its top lies at top, and the excess at first. -/
theorem Does.clampOn {top bits} (e : Grid.field.V t "excess" = t.run first (n + 1)) (w : top + bits ≤ t.table.width ∧ first + n + 1 ≤ t.table.width) :
    Does (clamp.V t (t.run top bits) false) fun y l => EntersOn t l (Ints.clampRules · top bits first n) ∧ FormOn t y ∧
      ∀ Z x D c, SitsOn Z x D t c → Zoned Z x D y ((Ints.beyond c first n).val x.W) := by
  unfold Model.clamp.V
  simp only [e, bits_run w.1, bits_run (k := n + 1) w.2, List.length_map, List.length_range]
  refine .require fun h => ?_
  have last (f : ℕ → Tensor.V) (n) : ((List.range (n + 1)).map f).getLast! = f n := by simp [List.range_succ]
  have main {m : RV Tensor.V} {c : Prop} [Decidable c] {p} {r} {Q : Tensor.V → Prop} (h : Does m fun y l => EntersOn t l r ∧ Q y) :
      Does (if c then (StateT.modifyGet fun r => ((), { r with clamps := p :: r.clamps })) >>= fun _ => m else m) fun y l => EntersOn t l r ∧ Q y :=
    .ite (fun _ => (Does.setClamps (p :: ·)).bind fun _ _ ⟨_, z⟩ => h.mono fun _ _ q => z ▸ ⟨EntersOn.clamps.append q.1, q.2⟩) fun _ => h
  refine main ?_
  simp only [last, Bool.false_eq_true, if_false]
  refine .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ => .pure ⟨(EntersOn.product fun Z x D c s => ?_).append (.product fun Z x D c s => ?_),
    FormOn.run.sub (FormOn.run.shift Numeral.ofNat.pow).2.2.2.2.2, fun Z x D c s => ?_⟩
  · exact ⟨_, _, .run s (by omega), .run s (by omega), by simp⟩
  · runs; exact ⟨_, _, .run s (by omega), ((((Zoned.ofNat.pow).sub .ofNat).mul (Zoned.ofNat.sub (.run s (by omega)))).sub (.run s (by omega))),
      fun e => by simp; left; ring⟩
  · agree_on [Ints.beyond]
theorem Does.gatesOn {α} {L : List α} {form : α → Tensor.V} {f : α → Spec.Cell → Spec.Ex} {field} (d : α)
    (e : Grid.field.V t field = t.run first L.length) (w : first + L.length ≤ t.table.width)
    (h : ∀ y ∈ L, ∀ Z x D c, SitsOn Z x D t c → Zoned Z x D (form y) ((f y c).val x.W)) :
    Does (Model.gates.V t (L.map form) field) fun _ l => EntersOn t l fun c =>
      (List.range L.length).map fun i => let z := f (L.getD i d) c - 2 * c.plane (first + i); z * (z - 1) := by
  have z : (L.map form).zip (Tensor.bits.V (Grid.field.V t field)) = (List.range L.length).map fun i => (form (L.getD i d), t.run (first + i) 1) := by
    rw [e, bits_run w]; exact List.ext_getElem (by simp) fun i a _ => by simp at a; simp [a]
  unfold Model.gates.V; rw [z]
  refine (Does.forM fun _ _ => Does.bit.mono fun _ _ => And.left).mono ?_
  rintro _ _ rfl
  rw [List.flatMap_map]; simp only [List.map_eq_flatMap]
  exact EntersOn.flatMap (L := List.range L.length) fun i m => EntersOn.product (t := t) (a := form (L.getD i d) - 2 * t.run (first + i) 1)
    (z := fun c => let z := f (L.getD i d) c - 2 * c.plane (first + i); z * (z - 1)) fun Z x D c s =>
      have i := (h (L.getD i d) (by simp at m; simp [m]) Z x D c s).sub (Zoned.ofNat (k := 2).mul (.run (first := first + i) (k := 1) s (by simp at m; omega)))
      ⟨_, _, i, i.sub (.ofNat (k := 1)), by simp⟩

/-- The curve's fields lie where the rules have them. -/
structure CurveAt (t : Grid.V) (c : Ints.Placed) (lead : String) : Prop where
  low : Grid.field.V t (lead ++ "low") = t.run c.first c.low
  above : Grid.field.V t (lead ++ "above") = t.run (c.first + c.low) 1
  below : Grid.field.V t (lead ++ "below") = t.run (c.first + c.low + 1) 1
  far : Grid.field.V t (lead ++ "over") = t.run (c.first + c.low + 2) c.far
  under : Grid.field.V t (lead ++ "under") = t.run (c.first + c.low + 2 + c.far) c.under
  gates : Grid.field.V t (lead ++ "gates") = t.run (c.first + c.low + 2 + c.far + c.under) c.gates.length
  width : c.first + c.low + 2 + c.far + c.under + c.gates.length ≤ t.table.width
theorem FieldsOn.curve {c : Ints.Curve} {far under h} (F : FieldsOn t (curveFields c far under) h) :
    CurveAt t ⟨c, 0, far, under⟩ "" ∧ t.table.width = Ints.Placed.last ⟨c, 0, far, under⟩ := by
  have w := F.width; have e := F.field
  simp only [curveFields, List.map, Prod.map, String.empty_append, id, List.sum_cons, List.sum_nil] at w e
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega⟩, by simp only [Ints.Placed.last, Ints.Placed.place]; omega⟩ <;> simp [e, offset] <;> ring_nf
/-- Two curves and a margin. -/
theorem FieldsOn.curves {c c' : Ints.Curve} {far under far' under' h}
    (F : FieldsOn t (curveFields c far under "sigmoid_" ++ curveFields c' far' under' "exp_" ++ [("margin", n)]) h) :
    let p : Ints.Placed := ⟨c, 0, far, under⟩; let q : Ints.Placed := ⟨c', p.last, far', under'⟩
    CurveAt t p "sigmoid_" ∧ CurveAt t q "exp_" ∧ Grid.field.V t "margin" = t.run q.last n ∧ t.table.width = q.last + n := by
  have w := F.width; have e := F.field
  simp only [curveFields, List.map, Prod.map, String.reduceAppend, id, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append] at w e
  simp only [Ints.Placed.last, Ints.Placed.place]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega⟩, ?_, by omega⟩ <;> simp [e, offset] <;> ring_nf
theorem Does.curveOn {c : Ints.Placed} {lead} (A : CurveAt t c lead) (ok : c.toCurve.ok) :
    Does (curveRules.V t c.toCurve lead) fun y l => EntersOn t l c.rules ∧ (FormOn t y.1 ∧ ∀ f : Ints.Form, f.2 ≠ [] → FormOn t (y.2 f)) ∧
      ∀ Z x D s, SitsOn Z x D t s → Zoned Z x D y.1 ((c.argument s).val x.W) ∧
        ∀ f : Ints.Form, f.reads c.low c.gates.length → Zoned Z x D (y.2 f) ((c.form s f).val x.W) := by
  have w := A.width
  unfold Model.curveRules.V
  extract_lets g form
  have low : g "low" = _ := A.low; have above : g "above" = _ := A.above; have below : g "below" = _ := A.below
  have far : g "over" = _ := A.far; have under : g "under" = _ := A.under; have gates : g "gates" = _ := A.gates
  have forms Z x D s (u : SitsOn Z x D t s) (f : Ints.Form) {n} (le : n ≤ c.gates.length) (r : f.reads c.low n) :
      Zoned Z x D (form f) ((c.form s f).val x.W) := by
    refine (Zoned.intCast.add (.weighed (fs := f.2.map fun q => (s.plane (c.place q.1)).val x.W) ?_)).congr fun _ _ _ _ => by
      simp [Ints.Placed.form, List.zipWith_map, Function.comp_def]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro ⟨p, _⟩ m; have r := List.all_eq_true.1 r _ m
    cases p <;> simp [Ints.Plane.under] at r <;> simp only [low, above, below, gates, Ints.Placed.place] <;> (try runs) <;> exact .ofPlane u (by omega)
  have flag {a b p q n} {y : ForInStep PUnit} (ha : g a = t.run p 1) (hb : g b = t.run q n) (le : p < t.table.width ∧ q + n ≤ t.table.width) :
      Does (if (Tensor.bits.V (g b)).isEmpty then Pure.pure y else Grid.zeroProduct.V t (1 - g a) (g b) >>= fun _ => Pure.pure y)
        fun r l => r = y ∧ EntersOn t l fun s => [(1 - s.plane p) * s.number q n] := by
    rw [ha, hb]; exact .ite (fun u => .pure ⟨rfl, EntersOn.nil.congr (by rw [bits_run le.2] at u; simp at u; simp [u])⟩) fun _ => .one .zeroProduct fun _ _ =>
      .pure ⟨rfl, .product fun Z x D s u => ⟨_, _, Zoned.ofNat.sub (.run u le.1), .run u le.2, by simp⟩⟩
  simp only [List.forIn_cons, List.forIn_nil]
  refine .one .zeroProduct fun _ _ => .assoc ((flag above far (by omega)).bind ?_)
  rintro _ _ ⟨rfl, P⟩
  refine .assoc ((flag below under (by omega)).bind ?_)
  rintro _ _ ⟨rfl, Q⟩
  refine .pure_bind ((Does.gatesOn (f := fun f s => c.form s f) default A.gates (by omega)
    fun f m Z x D s u => ?_).bind fun _ _ G => .pure ⟨?_, ⟨?_, fun f ne => ?_⟩, fun Z x D s u => ⟨?_, fun f => forms Z x D s u f le_rfl⟩⟩)
  · obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m
    exact forms Z x D s u _ lt.le (by simpa [lt] using (of_decide_eq_true ok n lt).1)
  · rw [above, below]
    refine ((EntersOn.product (z := fun s => s.plane (c.first + c.low) * s.plane (c.first + c.low + 1)) fun Z x D s u =>
      ⟨_, _, Zoned.run u (by omega), Zoned.run u (by omega), by simp⟩).append (P.append (Q.append (G.append .nil)))).congr fun s W e => ?_
    by_cases u : c.under = 0 <;> simp [Ints.Placed.rules, Ints.Placed.place, Ints.Placed.overOf, Ints.Placed.underOf, u, or_imp, forall_and]
  · rw [above, below, far, under, low]
    exact ((FormOn.run.add ((((FormOn.run.add .run).sub .run).sub .run).shift Numeral.ofNat.pow).2.2.2.2.2).shift .intCast).2.2.1
  · refine (((formOn_weighed (List.forall_mem_map.2 ?_)).2 (by simpa) (by simpa)).shift .intCast).2.1
    rintro ⟨p, _⟩ _; cases p <;> simp only [low, above, below, gates] <;> first | exact .run | (unfold Tensor.plane.V; rw [slice_run (by omega)]; exact .run)
  · rw [above, below, far, under, low]
    agree_on [Ints.Placed.argument, Ints.Placed.place, Ints.Placed.overOf, Ints.Placed.underOf]
theorem Does.cellsOn {C : Ints.Cells} {G h} (F : FieldsOn t (cellFields C G) h) (ok : C.ok G) (few : C.rule.length ≤ C.size + C.pins) :
    Does (cells.V t C) fun r l => EntersOn t l (C.rules G ·) ∧ (FormOn t r.1 ∧ (C.coarse ≠ [] → FormOn t r.2.1) ∧ (C.high ≠ [] → FormOn t r.2.2)) ∧
      ∀ Z x D c, SitsOn Z x D t c →
        Zoned Z x D r.1 ((C.argument G c).val x.W) ∧ Zoned Z x D r.2.1 ((C.stepOf G c).val x.W) ∧ Zoned Z x D r.2.2 ((C.factorOf G c).val x.W) := by
  have pos := size_pos ok
  obtain ⟨⟨a1, a2, -, -, a5, -, -, -, a9, a10, a11, -⟩, rows, gs, -⟩ := of_decide_eq_true ok
  have w : t.table.width = G + (C.size + (1 + C.gates.length)) := by simp [F.width, cellFields]
  have e1 : Grid.field.V t "gap" = t.run 0 G := F.field _
  have e2 : Grid.field.V t "code" = t.run G C.size := F.field _
  have e3 : Grid.field.V t "top" = t.run (G + C.size) 1 := F.field _
  have e4 : Grid.field.V t "gates" = t.run (G + (C.size + 1)) C.gates.length := F.field _
  have high : Tensor.bits.V (t.run G C.size) ++ t.run (G + C.size) 1 :: Tensor.bits.V (t.run (G + (C.size + 1)) C.gates.length) =
      Tensor.bits.V (t.run G (C.size + (C.gates.length + 1))) := by
    rw [bits_range' (by omega), bits_range' (by omega), bits_range' (by omega), ← List.range'_append_1, List.range'_succ]; simp [add_assoc]
  have all : Tensor.bits.V (t.run G C.size) ++ Tensor.bits.V (t.run C.cell (G - C.cell)) =
      (List.range' G C.size ++ List.range' C.cell (G - C.cell)).map (t.run · 1) := by rw [bits_range' (by omega), bits_range' (by omega), List.map_append]
  have arg Z x D c (s : SitsOn Z x D t c) : Zoned Z x D (t.run 0 G + 1 + 2 ^ C.cell * (C.units.length - t.run (G + C.size) 1 -
      weighed.V C.lengths (Tensor.bits.V (t.run G C.size)))) ((C.argument G c).val x.W) := by
    have := s.weighed (first := G) (k := C.size) (cs := C.lengths) (by omega) le_rfl
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp [Ints.Cells.argument]
  unfold cells.V
  simp only [e1, e2, e3, e4, from_run (show 0 + G ≤ t.table.width by omega), slice_run (show 0 + G ≤ t.table.width by omega), zero_add, high, all,
    List.zip_map_left, List.filter_map, List.map_map]
  refine .one .zeroProducts fun _ _ => .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ =>
    (Does.gatesOn (f := fun g c => .num g.1 + c.form (C.cell - 6) g.2) default e4 (by omega) fun g m Z x D c s => ?_).bind
      fun _ l E => .pure ⟨?_, ?_, fun Z x D c s => ⟨arg Z x D c s, s.weighed (by omega) a9, ?_⟩⟩
  · obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
    have := (gs j lt).1; rw [List.getD_eq_getElem _ _ lt] at this
    exact Zoned.intCast.add (s.weighed (by omega) (by omega))
  · have p1 := EntersOn.products' (t := t) (L := ((List.range' G C.size ++ List.range' C.cell (G - C.cell)).zip C.rule).filter (·.2.any (· ≠ 0)))
      (a := (t.run ·.1 1)) (b := (weighed.V ·.2 (Tensor.bits.V (t.run G C.size)))) (f := fun q c => c.plane q.1) (g := fun q c => c.form G q.2)
      (z := fun c => (C.rules G c).headD 0) (fun q m Z x D c s => ?_) fun c W e => by
        simpa [Ints.Cells.rules, -List.any_eq_true] using cells_rule C (c.bits W e) few a2.le
    swap
    · obtain ⟨m, m'⟩ := List.of_mem_zip (List.mem_of_mem_filter m)
      obtain ⟨j, lt, u⟩ := List.getElem_of_mem m'
      have := rows j (by omega); rw [Ints.Cells.row, List.getD_eq_getElem _ _ lt, u] at this
      exact ⟨.ofPlane s (by simp at m; omega), s.weighed (by omega) this⟩
    have planes {Z x D c} (s : SitsOn Z x D t c) {f : ℕ → Tensor.V → Tensor.V} {g : ℕ → Spec.Ex}
        (h : ∀ j < C.size, Zoned Z x D (f j (t.run (G + j) 1)) ((g j).val x.W)) :
        Zoned Z x D (added.V ((Tensor.bits.V (t.run G C.size)).mapIdx f)) ((Spec.Ex.upTo C.size g).val x.W) := by
      have : (Tensor.bits.V (t.run G C.size)).mapIdx f = (List.range C.size).map fun j => f j (t.run (G + j) 1) := by
        rw [bits_run (by omega)]; apply List.ext_getElem <;> simp
      exact this ▸ (Zoned.added fun j m => h j (List.mem_range.1 m)).congr fun _ _ _ _ => by simp [sum_map_range]
    have p2 := EntersOn.product (t := t) (a := added.V (Tensor.bits.V (t.run G C.size))) (z := fun c => (C.rules G c).getD 1 0) fun Z x D c s =>
      ⟨_, _, by simpa [List.mapIdx_eq_zipIdx_map] using planes s (f := fun _ y => y) fun j m => .ofPlane s (by omega),
        Zoned.run s (first := C.cell + C.pins) (k := G - (C.cell + C.pins)) (by omega), fun _ => rfl⟩
    have p3 := EntersOn.product (t := t) (z := fun c => (C.rules G c).getD 3 0) fun Z x D c s =>
      ⟨_, _, Zoned.ofPlane s (k := G + C.size) (by omega), ((((Zoned.ofNat (k := 2)).pow (k := C.cell)).sub (Zoned.ofNat (k := 1))).sub
        (Zoned.run s (first := 0) (k := min C.cell G - 0) (by omega))).add (planes s (f := fun j y => if C.units.head!.1.testBit j then 1 - y else y)
          (g := fun j => if (C.code 0).testBit j then 1 - c.plane (G + j) else c.plane (G + j)) fun j m => ?_), fun _ => by
        simp [Ints.Cells.rules, min_eq_left (show C.cell ≤ G by omega)]⟩
    swap
    · have : C.code 0 = C.units.head!.1 := by
        have : (-1 / 2 ^ C.cell : ℤ).toNat = 0 := Int.toNat_of_nonpos (Int.ediv_nonpos_of_nonpos_of_neg (by omega) (two_pow_pos _))
        rw [Ints.Cells.code, Ints.Cells.unit, zero_sub, this]; cases C.units <;> rfl
      have p := Zoned.ofPlane s (k := G + j) (by omega)
      rw [this]; split
      exacts [(Zoned.ofNat.sub p).congr fun _ _ _ _ => by simp, p]
    have p4 := EntersOn.product (t := t) (z := fun c => (C.rules G c).getD 2 0) fun Z x D c s =>
      ⟨_, _, Zoned.ofPlane s (k := G + C.size) (by omega), arg Z x D c s, fun _ => rfl⟩
    rw [List.append_nil]
    refine (p1.append (p2.append (p3.append (p4.append E)))).congr fun c W e => ?_
    simp only [Ints.Cells.rules, List.cons_append, List.nil_append, List.forall_mem_cons, List.headD_cons, List.getD_cons_succ,
      List.getD_cons_zero, add_assoc]
    exact and_congr_right' (and_congr_right' and_left_comm)
  · have code := formOn_bits (t := t) (first := G) (k := C.size) (by omega)
    have ne {f k} (w : f + k ≤ t.table.width) (p : 0 < k) : Tensor.bits.V (t.run f k) ≠ [] := by rw [bits_run w]; simp; omega
    refine ⟨(FormOn.run.shift .ofNat).1.add ((((FormOn.run.shift .natCast).2.2.2.1.sub' (formOn_weighed code).1).shift Numeral.ofNat.pow).2.2.2.2.2),
      fun u => (formOn_weighed code).2 u (ne (by omega) pos), fun u => ((FormOr.add (.inr .intCast) (formOn_weighed (formOn_bits (by omega))).1).add'
        ((formOn_weighed (formOn_bits (by omega))).2 u (ne (by omega) (by omega)))).1⟩
  · exact (Zoned.intCast.add (s.weighed (by omega) (by omega))).add (s.weighed (by omega) (by omega))
end Readable.Direct
