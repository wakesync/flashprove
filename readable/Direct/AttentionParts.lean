-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rounded heads, the curve in cells and the average are those of KL.Ten. -/
import Direct.NormParts
import Direct.Twins.Attention
import Direct.AttentionTiles
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL KL.Spec KL.Ten Model
open Nemotron (tok each)
open Llama (pA cA)
variable [Setting] [Booked] [M : Model] {t : Grid.V} {x : Both} {D : Dict} {c : Spec.Cell} {first k : ℕ}
macro "inside" : tactic => `(tactic| (intro q m; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m ⊢; clear * - m; (try casesm* _ ∨ _) <;> simp only [*, true_or, or_true]))
/-- Two conjunctions have the same parts. -/
macro "same_parts" : tactic => `(tactic| (simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, imp_and]; constructor <;>
  (intro h; casesm* _ ∧ _; and_intros <;> assumption)))
theorem Is.ofPlane (h : Sits x D t c) (w : k < t.table.width) : Is x D (t.run k 1) ((c.plane k).val x.W) :=
  (Is.run h w).congr fun _ _ _ => by simp
theorem Enters.products {α} {L : List α} {a b : α → Tensor.V} {f g : α → Spec.Cell → Spec.Ex} {z : Spec.Cell → Spec.Ex}
    (h : ∀ y ∈ L, ∀ x D c, Sits x D t c → Is x D (a y) ((f y c).val x.W) ∧ Is x D (b y) ((g y c).val x.W))
    (s : ∀ c W e, (L.map fun y => (f y c).val W e * (g y c).val W e).sum = (z c).val W e) :
    Enters t [.entry t (L.map fun y => (a y, b y))] ([z ·]) := by
  refine ⟨by simp, fun G => ?_, fun x D c η e u m => ?_⟩
  · obtain ⟨x, c, u⟩ := sits_zero G
    exact List.forall_mem_singleton.2 ⟨G.fair, List.forall_mem_map.2 fun y m => (h y m x _ c u).imp (·.1.1) (·.1.1)⟩
  · have A := Is.added (a := fun y => a y * b y) fun y n => (h y n x D c u).1.mul (h y n x D c u).2
    simp only [List.forall_mem_singleton, Event.At, ← s, ← A.zero_at m, A.2 η e m, List.map_map, Int.cast_list_sum]
    rw [List.map_congr_left fun y n => ?_]
    simp [(h y n x D c u).1.2 η e m, (h y n x D c u).2.2 η e m]
theorem bits_run' (w : first + k ≤ t.table.width) : Tensor.bits.V (t.run first k) = (List.range' first k).map (t.run · 1) := by
  rw [bits_run w, List.range'_eq_map_range, List.map_map]; rfl
def cellFields (C : Ints.Cells) (G : ℕ) := [("gap", G), ("code", C.size), ("top", 1), ("gates", C.gates.length)]
theorem Does.cells {C : Ints.Cells} {G h} (F : Fields t (cellFields C G) h) (ok : C.ok G) (few : C.rule.length ≤ C.size + C.pins) :
    Does (cells.V t C) fun r l => Clamps l [] ∧ Enters t l (C.rules G ·) ∧ ∀ x D c, Sits x D t c →
      Is x D r.1 ((C.argument G c).val x.W) ∧ Is x D r.2.1 ((C.stepOf G c).val x.W) ∧ Is x D r.2.2 ((C.factorOf G c).val x.W) := by
  obtain ⟨⟨a1, a2, -, -, a5, -, -, -, a9, a10, a11, -⟩, rows, gs, -⟩ := of_decide_eq_true ok
  have w : t.table.width = G + (C.size + (1 + C.gates.length)) := by simp [F.width, cellFields]
  have e1 : Grid.field.V t "gap" = t.run 0 G := F.field _
  have e2 : Grid.field.V t "code" = t.run G C.size := F.field _
  have e3 : Grid.field.V t "top" = t.run (G + C.size) 1 := F.field _
  have e4 : Grid.field.V t "gates" = t.run (G + (C.size + 1)) C.gates.length := F.field _
  have high : Tensor.bits.V (t.run G C.size) ++ t.run (G + C.size) 1 :: Tensor.bits.V (t.run (G + (C.size + 1)) C.gates.length) =
      Tensor.bits.V (t.run G (C.size + (C.gates.length + 1))) := by
    rw [bits_run' (by omega), bits_run' (by omega), bits_run' (by omega), ← List.range'_append_1, List.range'_succ]; simp [add_assoc]
  have all : Tensor.bits.V (t.run G C.size) ++ Tensor.bits.V (t.run C.cell (G - C.cell)) =
      (List.range' G C.size ++ List.range' C.cell (G - C.cell)).map (t.run · 1) := by rw [bits_run' (by omega), bits_run' (by omega), List.map_append]
  have arg x D c (s : Sits x D t c) : Is x D (t.run 0 G + 1 + 2 ^ C.cell * (C.units.length - t.run (G + C.size) 1 -
      weighed.V C.lengths (Tensor.bits.V (t.run G C.size)))) ((C.argument G c).val x.W) := by
    have := s.weighed (first := G) (k := C.size) (cs := C.lengths) (by omega) le_rfl
    exact Is.congr (by values) fun _ _ _ => by simp [Ints.Cells.argument]
  unfold cells.V
  simp only [e1, e2, e3, e4, from_run (show 0 + G ≤ t.table.width by omega), slice_run (show 0 + G ≤ t.table.width by omega), zero_add, high, all,
    List.zip_map_left, List.filter_map, List.map_map]
  refine .one .zeroProducts fun _ _ => .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ => .one .zeroProduct fun _ _ =>
    (Does.gates (f := fun g c => .num g.1 + c.form (C.cell - 6) g.2) default e4 (by omega) fun g m x D c s => ?_).bind
      fun _ l ⟨n, E⟩ => .pure ⟨by simpa [Clamps] using n, ?_, fun x D c s => ⟨arg x D c s, s.weighed (by omega) a9, ?_⟩⟩
  · obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
    have := (gs j lt).1; rw [List.getD_eq_getElem _ _ lt] at this
    exact Is.intCast.add (s.weighed (by omega) (by omega))
  · have p1 := Enters.products (t := t) (L := ((List.range' G C.size ++ List.range' C.cell (G - C.cell)).zip C.rule).filter (·.2.any (· ≠ 0)))
      (a := (t.run ·.1 1)) (b := (weighed.V ·.2 (Tensor.bits.V (t.run G C.size)))) (f := fun q c => c.plane q.1) (g := fun q c => c.form G q.2)
      (z := fun c => (C.rules G c).headD 0) (fun q m x D c s => ?_) fun c W e => by
        simpa [Ints.Cells.rules, -List.any_eq_true] using cells_rule C (c.bits W e) few a2.le
    swap
    · obtain ⟨m, m'⟩ := List.of_mem_zip (List.mem_of_mem_filter m)
      obtain ⟨j, lt, u⟩ := List.getElem_of_mem m'
      have := rows j (by omega); rw [Ints.Cells.row, List.getD_eq_getElem _ _ lt, u] at this
      exact ⟨.ofPlane s (by simp at m; omega), s.weighed (by omega) this⟩
    have planes {x D c} (s : Sits x D t c) {f : ℕ → Tensor.V → Tensor.V} {g : ℕ → Spec.Ex}
        (h : ∀ j < C.size, Is x D (f j (t.run (G + j) 1)) ((g j).val x.W)) :
        Is x D (added.V ((Tensor.bits.V (t.run G C.size)).mapIdx f)) ((Spec.Ex.upTo C.size g).val x.W) := by
      have : (Tensor.bits.V (t.run G C.size)).mapIdx f = (List.range C.size).map fun j => f j (t.run (G + j) 1) := by
        rw [bits_run (by omega)]; apply List.ext_getElem <;> simp
      exact this ▸ (Is.added fun j m => h j (List.mem_range.1 m)).congr fun _ _ _ => by simp [sum_map_range]
    have p2 := Enters.product (t := t) (a := added.V (Tensor.bits.V (t.run G C.size))) (z := fun c => (C.rules G c).getD 1 0) fun x D c s =>
      ⟨_, _, by simpa [List.mapIdx_eq_zipIdx_map] using planes s (f := fun _ y => y) fun j m => .ofPlane s (by omega),
        Is.run s (first := C.cell + C.pins) (k := G - (C.cell + C.pins)) (by omega), fun _ => rfl⟩
    have p3 := Enters.product (t := t) (z := fun c => (C.rules G c).getD 3 0) fun x D c s =>
      ⟨_, _, Is.ofPlane s (k := G + C.size) (by omega), ((((Is.ofNat (k := 2)).pow (k := C.cell)).sub (Is.ofNat (k := 1))).sub
        (Is.run s (first := 0) (k := min C.cell G - 0) (by omega))).add (planes s (f := fun j y => if C.units.head!.1.testBit j then 1 - y else y)
          (g := fun j => if (C.code 0).testBit j then 1 - c.plane (G + j) else c.plane (G + j)) fun j m => ?_), fun _ => by
        simp [Ints.Cells.rules, min_eq_left (show C.cell ≤ G by omega)]⟩
    swap
    · have : C.code 0 = C.units.head!.1 := by
        have : (-1 / 2 ^ C.cell : ℤ).toNat = 0 := Int.toNat_of_nonpos (Int.ediv_nonpos_of_nonpos_of_neg (by omega) (two_pow_pos _))
        rw [Ints.Cells.code, Ints.Cells.unit, zero_sub, this]; cases C.units <;> rfl
      have p := Is.ofPlane s (k := G + j) (by omega)
      rw [this]; split
      exacts [(Is.ofNat.sub p).congr fun _ _ _ => by simp, p]
    have p4 := Enters.product (t := t) (z := fun c => (C.rules G c).getD 2 0) fun x D c s =>
      ⟨_, _, Is.ofPlane s (k := G + C.size) (by omega), arg x D c s, fun _ => rfl⟩
    rw [List.append_nil]
    refine (p1.append (p2.append (p3.append (p4.append E)))).congr fun c W e => ?_
    simp only [Ints.Cells.rules, List.cons_append, List.nil_append, List.forall_mem_cons, List.headD_cons, List.getD_cons_succ,
      List.getD_cons_zero, add_assoc]
    exact and_congr_right' (and_congr_right' and_left_comm)
  · exact (Is.intCast.add (s.weighed (by omega) (by omega))).add (s.weighed (by omega) (by omega))

abbrev oA : Var := ⟨1, 99⟩
abbrev keyOn (hs : Axes) (D : Dict) : Dict := (hA, hs) :: (pA, [pair]) :: (cA, coordinate) :: D
abbrev queryOn (hs : Axes) (D : Dict) : Dict := (gA, [Model.query]) :: keyOn hs D
abbrev headOn (hs : Axes) (D : Dict) : Dict := (gA, [Model.query]) :: (hA, hs) :: D
/-- How tokens and heads lie on the axes. -/
structure HeadSeats (B : Batch) (D : Dict) (gs : List Axes) (hs : Axes) : Prop where
  (valid : Dict.Valid ((oA, [other]) :: queryOn hs D)) (spells : Spells D B.token gs)
  (perm : (gs.flatten ++ hs).Perm (tokens ++ heads)) (all : allHeads = hs) (bare : Bare (tokens ++ heads))
variable {B : Batch} {gs : List Axes} {hs : Axes} (Z : HeadSeats B D gs hs) (i : ℕ)
section
include Z
theorem HeadSeats.key : Spells (keyOn hs D) (tok B [hA, pA, cA]) (gs ++ [hs, [pair], coordinate]) :=
  (Z.spells.mono (by inside)).append (.one (by simp) (.one (by simp) (.one (by simp) .nil)))
theorem HeadSeats.query : Spells (queryOn hs D) (tok B [gA, hA, pA, cA]) (gs ++ [[Model.query], hs, [pair], coordinate]) :=
  (Z.spells.mono (by inside)).append (.one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil))))
theorem HeadSeats.head : Spells (headOn hs D) (tok B [gA, hA]) (gs ++ [[Model.query], hs]) :=
  (Z.spells.mono (by inside)).append (.one (by simp) (.one (by simp) .nil))
theorem HeadSeats.valid_head : (headOn hs D).Valid := Z.valid.tail.sub (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.refl _)))))
theorem HeadSeats.covers {A : Axes} {pre more : List Axes} (n : A.Nodup) (p : A.Perm (tokens ++ (pre.flatten ++ (heads ++ more.flatten)))) :
    Covers (gs ++ (pre ++ hs :: more)) A := by
  have q : (gs ++ (pre ++ hs :: more)).flatten.Perm A := List.perm_iff_count.2 fun a => by
    have := Z.perm.count_eq a; have := p.count_eq a; simp only [List.flatten_append, List.flatten_cons, List.count_append] at *; omega
  exact ⟨q.nodup_iff.2 n, q.subset, fun _ m _ => q.symm.subset m⟩
theorem HeadSeats.bare_query : Bare (tokens ++ queryAxes) := fun a m => by
  have b : Bare (Model.query :: pair :: coordinate) := Names.bare
  have := b a; have := Z.bare a; simp only [queryAxes, keyAxes, List.mem_append, List.mem_cons] at *; tauto
theorem HeadSeats.bare_key : Bare (tokens ++ keyAxes) := fun a m => Z.bare_query a (by simp [queryAxes] at m ⊢; tauto)
theorem HeadSeats.bare_heads : Bare (Model.query :: hs ++ coordinate) := fun a m => Z.valid.bare a (by simp [Dict.axes] at m ⊢; tauto)
end
variable (L : Model.Layer)
def keyFields := [("rest", L.k.shift), ("low", L.v.shift), ("code", L.v.bits), ("excess", L.v.excess + 1)]
def scales : Data := [Ten.listed i "q" [gA.top, hA.top, 63] L.q.scale, Ten.listed i "k" [hA.top, 63] L.k.scale]
variable (B) in
def keptWhole : Rules := ⟨[], [], [honest ⟨.cell, i, "q"⟩ (tok B [gA, hA, pA, cA]) 15, honest ⟨.cell, i, "k"⟩ (tok B [hA, pA, cA]) 15]⟩
def keyClamp (t : Grid.V) := clampOf (valueNorm L.v) t (L.k.shift + L.v.shift + (L.v.bits - L.v.top)) (L.k.shift + L.v.shift + L.v.bits)
theorem Does.rounded (n g) {name y} {H : Heads} {Q : Axes} (p : Bare (tokens ++ (Q ++ keyAxes))) (q : Bare (Q ++ allHeads ++ coordinate)) (sized : H.scale.size ≠ 1)
    (e : Grid.field.V t "rest" = t.run 0 H.shift) (w : H.shift ≤ t.table.width) :
    Does (rounded.V name t y H Q) fun a l => ∃ z : Atom.V, a = z ∧ l = [.kept z (cellName i n) g, .whole t z 15] ∧
      (z.axes = tokens ++ (Q ++ keyAxes) ∧ z.axes.Nodup) ∧ z.reach = 92 ∧ ∀ x D c (s v : Spec.Ex), D.Valid → Spells D c.ixs g → Sits x D t c → Is x D y (v.val x.W) →
        (∀ η e, Match D η e → s.val x.W e = H.scale.getD (index (Q ++ allHeads ++ coordinate) η) 0) →
        a.Good ∧ (Called x (cellName i n) g a ↔ x.Zero (Ints.rounded i c n H.shift (s * v))) := by
  unfold rounded.V; rw [e]
  refine .made (makes_numbers q (by simp [sized])) fun s hs => .one (.store' (cellName i n) g p) fun z ⟨r, hz⟩ => .one .whole fun _ _ =>
    .pure ⟨z, rfl, rfl, ⟨hz.1.1, hz.1.1 ▸ hz.1.2.1⟩, r, fun x D c s' v V sp S hy h => ?_⟩
  have : Is x D s (s'.val x.W) := .shows hs fun η e m => by simp [h η e m]
  have : Is x D (s * y + 2 ^ (H.shift - 1) - t.run 0 H.shift) ((s' * v + Ints.pow2 (H.shift - 1) - c.number 0 H.shift).val x.W) :=
    Is.congr (by values) fun _ _ _ => by simp
  simpa [Both.Zero, Ints.rounded] using this.called_div V sp hz.2
theorem within_at {n ixs η e} {z : Atom.V} (h : Is x D z ((Spec.Ex.leaf n ixs).val x.W)) (m : Match D η e) (le : k ≤ 94)
    (a : (Event.whole t z k).At x η) : -2 ^ 94 ≤ x.W n (vals e ixs) ∧ x.W n (vals e ixs) ≤ 2 ^ 94 := by
  have l : (if x.honest then k else z.bound) ≤ 94 := by have := h.1.1.bound; split <;> omega
  have := (h.small_at m l).1 a; have := two_pow_le l; omega
include Z in
theorem Does.project {name q k v} (yq yk yv : Spec.Ex) (ok : L.v.ok) (sized : L.q.scale.size ≠ 1 ∧ L.k.scale.size ≠ 1) :
    let tq := Ints.queries B i [gA, hA, pA, cA] L.q.shift (Ten.given i "q" (each [gA, hA, cA]) * yq)
    let tk := Ten.keys B i [hA, pA, cA] L.k.shift L.v (Ten.given i "k" (each [hA, cA]) * yk) yv
    Does (project.V name L q k v) fun r l => Tells
      (fun x => Spec.Based (scales i L) x.W ∧ Is x (queryOn hs D) q (yq.val x.W) ∧ Is x (keyOn hs D) k (yk.val x.W) ∧ Is x (keyOn hs D) v (yv.val x.W))
      l (["queries", "keys", "q", "k", "v"].map (cellName i))
      (fun x => (tq.own.Hold x.W ∧ tk.own.Hold x.W ∧ x.Zero (Ints.held i "v" (tok B [hA, pA, cA]) -
        (tk.cell.number (L.k.shift + L.v.shift) L.v.bits - Ints.pow2 (L.v.bits - 1)))) ∧ (x.honest → (keptWhole B i).Hold x.W)) [tq, tk]
      (fun x => Named x (cellName i "q") (gs ++ [[Model.query], hs, [pair], coordinate]) r.q ∧ Named x (cellName i "k") (gs ++ [hs, [pair], coordinate]) r.k ∧ Named x (cellName i "v") (gs ++ [hs, [pair], coordinate]) r.v) ∧
      ∃ a b, r.tables = [a, b] ∧ .table a (cellName i "queries") (gs ++ [[Model.query], hs, [pair], coordinate]) ∈ l ∧ .table b (cellName i "keys") (gs ++ [hs, [pair], coordinate]) ∈ l ∧
        ByToken b keyAxes (keyFields L) 1 false ∧ 0 < L.v.top ∧ Clamps l (keyClamp L b) := by
  intro tq tk
  have top : L.v.top ≤ L.v.bits := (of_decide_eq_true ok).2.2.2.2.1
  have bq := Z.bare_query; have bk := Z.bare_key; have Vq := Z.valid.tail; have Vk := Vq.tail; have sq := Z.query; have sk := Z.key
  unfold project.V
  refine .one (.byToken (cellName i "queries") (gs ++ [[Model.query], hs, [pair], coordinate]) bq (by simp [queryAxes])) fun a A =>
    .one (.byToken (cellName i "keys") (gs ++ [hs, [pair], coordinate]) bk (by simp [keyAxes])) fun b K => ?_
  have wa : a.table.width = L.q.shift := by simp [A.width]
  have wb : b.table.width = L.k.shift + L.v.shift + L.v.bits + L.v.excess + 1 := by simp [K.width, add_assoc]
  have e2 : Grid.field.V b "low" = b.run L.k.shift L.v.shift := K.field _
  have e3 : Grid.field.V b "code" = b.run (L.k.shift + L.v.shift) L.v.bits := K.field _
  have e4 : Grid.field.V b "excess" = b.run (L.k.shift + L.v.shift + L.v.bits) (L.v.excess + 1) := by rw [add_assoc]; exact K.field _
  simp only [e2, e3, from_run (show L.k.shift + L.v.shift + L.v.bits ≤ b.table.width by omega), Nat.sub_sub_self top]
  refine (Does.clamp (valueNorm L.v) e4 (by simp only [valueNorm]; omega)).bind fun y l ⟨E, cl, hy⟩ => .one .own fun _ _ =>
    (Does.rounded i "q" (gs ++ [[Model.query], hs, [pair], coordinate]) bq (Z.all ▸ Z.bare_heads) sized.1 (A.field _) wa.ge).bind fun _ _ ⟨zq, u, u', xq, rq, hq⟩ =>
    (Does.rounded i "k" (gs ++ [hs, [pair], coordinate]) bk (Z.all ▸ fun a m => Z.bare_heads a (.tail _ m)) sized.2 (K.field _) (by omega)).bind fun _ _ ⟨zk, w, w', xk, rk, hk⟩ =>
    .one (.store (cellName i "v") (gs ++ [hs, [pair], coordinate]) bk) fun zv hv => .pure ⟨?_, a, b, rfl, by simp, by simp, K, cl.1, ?_⟩ <;> subst u u' w w'
  swap; · exact cl.2.append (c' := []) rfl
  have fq x (d : Spec.Based (scales i L) x.W) s h := hq x _ tq.cell (Ten.given i "q" (each [gA, hA, cA])) yq Vq sq s h fun η e m => by
    simpa [Dict.axes, Z.all] using listed_at (E := [(gA, [Model.query]), (hA, hs), (cA, coordinate)]) d (.head _) m (by simp)
  have fk x (d : Spec.Based (scales i L) x.W) s h := hk x _ tk.cell (Ten.given i "k" (each [hA, cA])) yk Vk sk s h fun η e m => by
    simpa [Dict.axes, Z.all] using listed_at (E := [(hA, hs), (cA, coordinate)]) d (.tail _ (.head _)) m (by simp)
  have fv x (s : Sits x (keyOn hs D) b tk.cell) (h : Is x (keyOn hs D) v (yv.val x.W)) : Is x (keyOn hs D) (v + 2 ^ (L.v.shift - 1) -
      (b.run L.k.shift L.v.shift + 2 ^ L.v.shift * (b.run (L.k.shift + L.v.shift) L.v.bits - 2 ^ (L.v.bits - 1) + 2 ^ (L.v.bits - L.v.top) * y)))
      ((tk.own.zero.getD 1 0).val x.W) := by
    have := hy x _ _ s
    exact Is.congr (by values) fun _ _ _ => by simp [tk, Ten.keys, Ints.tab, Ten.Norm.past, valueNorm]; ring
  have cq {A : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ queryAxes)) : Covers (gs ++ [[Model.query], hs, [pair], coordinate]) A := 
    Z.covers (pre := [[_]]) n (by simpa [queryAxes, keyAxes] using p)
  have ck {A : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ keyAxes)) : Covers (gs ++ [hs, [pair], coordinate]) A := Z.covers (pre := []) n (by simpa [keyAxes] using p)
  refine (Tells.table Vq sq A.good (cq A.good.axes.1 A.axes) wa (.table Vk sk K.good (ck K.good.axes.1 K.axes) wb
    (.enters E Vk (fun x h => h.2.2) (.own Vk _ (fun x h => fv x h.2.2 h.1.1.2.2.2)
    (.kept' (cq xq.2 (.of_eq xq.1)) (fun x h => fq x h.1.1.1 h.1.2.2 h.1.1.2.1) (.whole Vq (by omega) (fun x h => h.2.is sq)
    (.kept' (ck xk.2 (.of_eq xk.1)) (fun x h => fk x h.1.1.1.1 h.1.2.2 h.1.1.1.2.2.1) (.whole Vk (by omega) (fun x h => h.2.is sk)
    (.kept Vk sk (ck (hv.1.1 ▸ hv.1.2.1) (.of_eq hv.1.1)) (tk.cell.number (L.k.shift + L.v.shift) L.v.bits - Ints.pow2 (L.v.bits - 1)) (fun x h => ?_)
    (.nil fun x h => ⟨h.1.1.2, h.1.2, h.2⟩)))))))) fun _ => ⟨tk, by simp, _, Vk, ⟨rfl, wb.symm⟩, sk, fun x h n η e m o => ?_⟩)
    fun _ => ⟨tq, by simp, _, Vq, ⟨rfl, wa.symm⟩, sq, fun x h n η e m o => ?_⟩).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · have := h.1.1.2.2
    exact Is.of_has (Is.congr (by values) fun _ _ _ => by simp [tk, Ten.keys, Ints.tab, Ints.cell]) hv.2
  · have s : Sits x _ b tk.cell := Spread.sits (h.2 _ (.head _)) K.good sk
    have f := fk x h.1.1.1 s h.1.1.2.2.1; have c := n (.kept zk (cellName i "k") (gs ++ [hs, [pair], coordinate])) (by simp) _ rfl (.head _)
    refine ⟨List.forall_mem_cons.2 ⟨f.2.1 c e m.ok, List.forall_mem_cons.2 ⟨((fv x s h.1.1.2.2.2).zero_at m).1 (o (.own b _) (by simp) rfl),
      E.own s m fun v u => o v (by simp [u])⟩⟩, List.forall_mem_singleton.2 (wb ▸ (s.bits_at m).1 (o _ (.head _) rfl)),
      List.forall_mem_singleton.2 (within_at (.called f.1 c sk) m (by omega) (o (.whole b zk 15) (by simp) rfl))⟩
  · have s : Sits x _ a tq.cell := Spread.sits (h.2 _ (.head _)) A.good sq
    have f := fq x h.1.1 s h.1.2.1; have c := n (.kept zq (cellName i "q") (gs ++ [[Model.query], hs, [pair], coordinate])) (by simp) _ rfl (.head _)
    exact ⟨List.forall_mem_singleton.2 (f.2.1 c e m.ok), List.forall_mem_singleton.2 (wa ▸ (s.bits_at m).1 (o _ (.head _) rfl)),
      List.forall_mem_singleton.2 (within_at (.called f.1 c sq) m (by omega) (o (.whole a zq 15) (by simp) rfl))⟩
  · simp only [Both.hold_iff, tq, tk, Ints.queries, Ten.keys, Ints.tab, keptWhole, List.forall_mem_cons, List.getD_cons_succ, List.getD_cons_zero,
      Ten.Norm.clamps, valueNorm, Ints.whole, Spec.honest, Ints.cell, Ints.held, Bool.false_eq_true, if_false]
    same_parts
def rowFields (A : Soft) (ties : ℕ) := [("top", A.top), ("ties", ties), ("m", A.m), ("rest", A.rest), ("room", A.rest)]
include Z in
/-- The row's words have the widths of A. times and total are m and the total of the weights, times the factor. -/
theorem Does.average {name row coarser ties} {A : Soft} {T : Tensor.V × Tensor.V × Tensor.V} (marks total mix scale times : Spec.Ex)
    (F : Fields row (rowFields A ties) true) (sized : L.scale.size = dims.queries * dims.heads) :
    let w := Ints.heads B i [gA, hA]; let n := A.top + ties; let o := Ints.cell i "o" (tok B [gA, hA, pA, cA]); let s := L.soft.shift
    let twice := w.number (n + A.m) A.rest + w.number (n + A.m + A.rest) A.rest + 1; let c := Ints.cell i "o/rest" o.ixs
    let out := Ints.tab c s [] [times * Ints.held i "mix" c.ixs + Ints.pow2 (s - 1) - c.number 0 s - Ints.pow2 s * (Ints.held i "o/value" c.ixs + 128)]
    Does (average.V name L row T coarser) fun r l => Tells
      (fun x => (∀ η e, Match (headOn hs D) η e → scale.val x.W e = L.scale.getD (index (Model.query :: hs) η) 0) ∧ Sits x (headOn hs D) row w ∧
        Is x (headOn hs D) T.1 (marks.val x.W) ∧ (∃ f g, Is x (headOn hs D) coarser f ∧ Is x (headOn hs D) T.2.1 g ∧
          ∀ e, total.val x.W e = f e * g e ∧ times.val x.W e = f e * (w.number n A.m).val x.W e) ∧ Is x (queryOn hs D) T.2.2 (mix.val x.W))
      l (["o", "o/value", "mix", "o/rest"].map (cellName i))
      (fun x => out.own.Hold x.W ∧ x.Bits (o, 16) ∧ x.Zero (marks - 1 - w.number A.top ties) ∧ x.Zero (2 * total - twice) ∧
        x.Zero ((2 * w.number n A.m - .num L.soft.near) * twice + 2 * w.number (n + A.m) A.rest - 4 * scale) ∧
        x.Zero (Ints.held i "mix" o.ixs - mix) ∧ x.Zero (Ints.held i "o/value" o.ixs - (o.number 0 16 - Ints.pow2 15 - 128))) [out]
      (fun x => Is x (queryOn hs D) r.2.2 ((Ints.held i "o/value" o.ixs + 128).val x.W) ∧ Sits x (queryOn hs D) r.1 o) ∧
      (Clamps l [] ∧ Fields r.1 [("code", 16)] true) ∧ .table r.1 (cellName i "o") (gs ++ [[Model.query], hs, [pair], coordinate]) ∈ l ∧
      .table r.2.1 (cellName i "o/rest") (gs ++ [[Model.query], hs, [pair], coordinate]) ∈ l := by
  intro w n o s twice c out
  have bq := Z.bare_query; have Vq := Z.valid.tail; have Vh := Z.valid_head; have sq := Z.query
  generalize hg : gs ++ [[Model.query], hs, [pair], coordinate] = g at sq ⊢
  have cq {A : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ queryAxes)) : Covers g A := hg ▸ Z.covers (pre := [[_]]) n (by simpa [queryAxes, keyAxes] using p)
  have wr : row.table.width = n + A.m + A.rest + A.rest := by simp [F.width, rowFields, n, add_assoc]
  have e1 : Grid.field.V row "ties" = row.run A.top ties := F.field _
  have e2 : Grid.field.V row "m" = row.run n A.m := F.field _
  have e3 : Grid.field.V row "rest" = row.run (n + A.m) A.rest := by rw [add_assoc]; exact F.field _
  have e4 : Grid.field.V row "room" = row.run (n + A.m + A.rest) A.rest := by rw [add_assoc, add_assoc]; exact F.field _
  unfold average.V lowered.V
  simp only [e1, e2, e3, e4, Z.all]
  refine .one .rule fun _ _ => .one .rule fun _ _ => .made (makes_numbers (fun a m => Z.bare_heads a (List.mem_append_left _ m)) fun h => ?_) fun u hu =>
    .one .rule fun _ _ => .one (.byToken (cellName i "o") g bq (by simp [queryAxes])) fun a C => .one (.store (cellName i "o/value") g bq) fun v hv =>
    .one (.store (cellName i "mix") g bq) fun y hy => .one (.byToken (cellName i "o/rest") g bq (by simp [queryAxes])) fun b R =>
    .one .own fun _ _ => .pure ⟨?_, ⟨rfl, C.toFields⟩, by simp, by simp⟩
  · rw [volume_cons, Vh.size (hA, hs) (by simp), hA_size]; exact sized.symm.trans h
  have wa : a.table.width = 16 := by simp [C.width]
  have wb : b.table.width = s := by simp [R.width, s]
  rw [show Grid.field.V a "code" = a.run 0 16 from C.field _] at hv
  rw [show Grid.field.V b "low" = b.run 0 s from R.field _]
  have f x (r : Sits x (headOn hs D) row w) (k : ∃ f g, Is x (headOn hs D) coarser f ∧ Is x (headOn hs D) T.2.1 g ∧
      ∀ e, total.val x.W e = f e * g e ∧ times.val x.W e = f e * (w.number n A.m).val x.W e) (t : Sits x (queryOn hs D) b c)
      (p : Named x (cellName i "o/value") g v) (q : Named x (cellName i "mix") g y) :
      Is x (queryOn hs D) (coarser * row.run n A.m * y + 2 ^ (s - 1) - b.run 0 s - 2 ^ s * (v + 128)) ((out.own.zero.headD 0).val x.W) := by
    obtain ⟨_, _, k, -, z⟩ := k
    have := p.is sq; have := q.is sq; have := r.mono (E := queryOn hs D) (by inside); have := k.mono (E := queryOn hs D) (by inside)
    exact Is.congr (by values) fun _ _ _ => by simp [out, c, o, Ints.tab, Ints.cell, z]
  refine (Tells.rule Vh (marks - 1 - w.number A.top ties) (fun x ⟨_, _, _, _⟩ => Is.congr (by values) fun _ _ _ => by simp)
    (.rule Vh (2 * total - twice) (fun x ⟨_, _, _, ⟨_, _, _, _, z⟩, _⟩ => Is.congr (by values) fun _ _ _ => by simp [twice, z, mul_assoc])
    (.rule Vh ((2 * w.number n A.m - .num L.soft.near) * twice + 2 * w.number (n + A.m) A.rest - 4 * scale) (fun x h => ?_)
    (.table Vq sq C.good (cq C.good.axes.1 C.axes) wa (.kept Vq sq (cq (hv.1.1 ▸ hv.1.2.1) (.of_eq hv.1.1)) (o.number 0 16 - Ints.pow2 15 - 128) (fun x h => ?_)
    (.kept Vq sq (cq (hy.1.1 ▸ hy.1.2.1) (.of_eq hy.1.1)) mix (fun x h => h.1.1.2.2.2.2.of_has hy.2)
    (.table Vq sq R.good (cq R.good.axes.1 R.axes) wb (.own Vq _ (fun x h => f x h.1.1.1.1.2.1 h.1.1.1.1.2.2.2.1 h.2.2 h.1.1.2 h.1.2)
    (.nil fun x h => And.intro ((h.1.1.2.is sq).add .ofNat) h.1.1.1.2.2)) fun _ => ⟨out, by simp, _, Vq, ⟨rfl, wb.symm⟩, sq, fun x h _ η e m u => ?_⟩)))
    (by simp [C.hashed]))))).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · obtain ⟨d, _, -⟩ := h
    have : Is x (headOn hs D) u (scale.val x.W) := .shows hu fun η e m => by simp [d η e m]
    exact Is.congr (by values) fun _ _ _ => by simp [twice]
  · have := h.2.2
    exact Is.of_has (Is.congr (by values) fun _ _ _ => by simp [o, Ints.cell]) hv.2
  · have t : Sits x _ b c := Spread.sits (h.2 _ (.head _)) R.good sq
    exact ⟨List.forall_mem_singleton.2 (((f x h.1.1.1.1.2.1 h.1.1.1.1.2.2.2.1 t h.1.1.2 h.1.2).zero_at m).1 (u (.own b _) (by simp) rfl)),
      List.forall_mem_singleton.2 (wb ▸ (t.bits_at m).1 (u _ (.head _) rfl)), nofun⟩
  · simp only [Both.hold_iff, out, o, c, Ints.tab, List.forall_mem_cons, List.headD_cons, Ints.cell, Ints.held]
    same_parts
theorem Tells.owns {H R post : Known} {l names tabs} {as : List (Tensor.V × Spec.Ex)} (V : D.Valid) (s : ∀ q ∈ as, ∀ x, H x → Is x D q.1 (q.2.val x.W))
    (h : Tells H l names R tabs post) (G : t.Good := by good_grid) : Tells H (as.map (.own t ·.1) ++ l) names (fun x => (∀ q ∈ as, x.Zero q.2) ∧ R x) tabs post := by
  induction as with
  | nil => exact h.mono (fun _ => id) .rfl (by simp) fun _ => id
  | cons q as ih => exact (Tells.own V _ (s q (.head _)) (ih fun q m => s q (.tail _ m))).mono (fun _ => id) .rfl (by simp [and_assoc]) fun _ => id
/-- The table of scores with its stored factors, and the own constraints that follow. -/
theorem Does.scoreCells {name tile chunk C G ixs g} (pre : String) (ok : C.ok G) (few : C.rule.length ≤ C.size + C.pins) (V : D.Valid)
    (sp : Spells D ixs g) (bare : Bare (card :: slot :: tile ++ Model.pos :: Model.query :: heads ++ [Model.key]))
    (perm : g.flatten.Perm (card :: slot :: tile ++ Model.pos :: Model.query :: heads ++ [Model.key])) (cut : chunk.Sublist (tile ++ Model.pos :: heads)) :
    let c := Ints.cell i (pre ++ "scores") ixs; let kept key := Ints.held i (pre ++ key) ixs
    Does (scoreCells.V name C tile chunk G) fun r l => (Clamps l [] ∧ .table r.1 c.table g ∈ l) ∧
      (Fields r.1 (cellFields C G) false ∧ ∀ x, Sits x D r.1 c → Is x D r.2.1 ((C.argument G c).val x.W)) ∧
      ∀ (H : Known) (as : List (Tensor.V × Spec.Ex)), (∀ q ∈ as, ∀ x, H x → Sits x D r.1 c → Is x D q.1 (q.2.val x.W)) →
      let b := Ints.tab c (C.width G) [] (as.map (·.2) ++ C.rules G c)
      Tells H (l ++ as.map (.own r.1 ·.1)) (["scores", "coarse", "fine", "P"].map fun key => cellName i (pre ++ key))
        (fun x => b.own.Hold x.W ∧ x.Zero (kept "coarse" - C.stepOf G c) ∧ x.Zero (kept "fine" - C.factorOf G c) ∧
          x.Zero (kept "P" - kept "coarse" * kept "fine")) [b] fun x => Sits x D r.1 c ∧ Is x D r.2.2 ((kept "P").val x.W) := by
  intro c kept
  have q : (card :: ([slot] ++ (tile ++ Model.pos :: heads).diff chunk ++ chunk ++ [Model.query] ++ [Model.key])).Perm
      (card :: slot :: tile ++ Model.pos :: Model.query :: heads ++ [Model.key]) := List.perm_iff_count.2 fun a => by
    have := cut.count_le a; simp only [List.count_diff, List.count_append, List.count_cons, List.count_nil] at *; omega
  have cover {B : Axes} (n : B.Nodup) (h : B.Perm _) : Covers g B :=
    have h := h.trans perm.symm; ⟨h.nodup_iff.1 n, h.symm.subset, fun _ m _ => h.subset m⟩
  unfold scoreCells.V
  refine .one (.table c.table g fun a m => bare a (q.subset (.tail _ m))) fun t ⟨F, t1, t2, t3, t4, t5, t6⟩ =>
    (Does.cells F ok few).bind fun r l ⟨n, E, h⟩ => .one (.stored (cellName i (pre ++ "coarse")) g bare) fun u hu =>
    .one (.stored (cellName i (pre ++ "fine")) g bare) fun v hv => .one (.stored (cellName i (pre ++ "P")) g bare) fun w hw =>
    .pure ⟨⟨n.append (c' := []) rfl, by simp⟩, ⟨F, fun x s => (h x _ _ s).1⟩, fun H as own => ?_⟩
  intro b
  have wt : t.table.width = C.width G := by simp [F.width, Ints.Cells.width, add_assoc]
  have ax {y : Atom.V} (h : y.axes = _ ∧ Proper _) := cover (B := y.axes) (h.1 ▸ h.2.1) (.of_eq h.1)
  rw [← List.append_nil (as.map _)]
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  refine (Tells.table V sp F.good (cover F.good.axes.1 ?_) wt (.enters E V (fun x k => k.2.2)
    (.kept V sp (ax hu.1) (C.stepOf G c) (fun x k => (h x _ _ k.2.2).2.1.of_has hu.2)
    (.kept V sp (ax hv.1) (C.factorOf G c) (fun x k => (h x _ _ k.1.2.2).2.2.of_has hv.2)
    (.kept V sp (ax hw.1) (kept "coarse" * kept "fine") (fun x k => ((k.1.2.is sp).mul (k.2.is sp)).of_has hw.2)
    (.owns V (fun q m x k => own q m x k.1.1.1.1 k.1.1.1.2.2) (.nil fun x k => And.intro k.1.1.1.2.2 (k.2.is sp)))))))
    fun _ => ⟨b, by simp, _, V, ⟨rfl, wt.symm⟩, sp, fun x k _ η e m o => ?_⟩).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  · simp only [Grid.axes.V, Grid.place.V, t1, t2, t3, t4, t5, t6]; exact q
  · have s : Sits x _ t c := Spread.sits (k.2 _ (.head _)) F.good sp
    exact ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q u => ((own q u x k.1 s).zero_at m).1 (o (.own t q.1)
      (by simp only [List.mem_cons, List.mem_append, List.mem_map_of_mem u, true_or, or_true]) rfl), E.own s m fun v u => o v (by simp [u])⟩,
      List.forall_mem_singleton.2 (wt ▸ (s.bits_at m).1 (o _ (.head _) rfl)), nofun⟩
  · simp only [Both.hold_iff, b, c, kept, Ints.tab, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, Ints.cell, Ints.held]
    same_parts
theorem last_gap {C : Ints.Cells} {G h} (F : Fields t (cellFields C G) h) (p : 0 < G) : (Tensor.bits.V (Grid.field.V t "gap")).getLast! = t.run (G - 1) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, G = k + 1 := ⟨G - 1, by omega⟩
  rw [show Grid.field.V t "gap" = t.run 0 (k + 1) from F.field _, bits_run (by simp [F.width, cellFields]), List.range_succ]; simp
end Readable.Direct
