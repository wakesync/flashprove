-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tenants as further tables behind a stage's matrix. -/
import Mixed.Beside
import Mixed.Geometry
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open Direct KL Finset Sumcheck
local notation "F" => Direct.F
variable [Setting]
local notation "c" => cardCount
abbrev Direct.Claims := List (RowValues.V × ℕ)
/-- The weights of the claims with the number n. -/
def Direct.Claims.named (cl : Claims) (n a lane : ℕ) : F := (cl.map fun q => (if n = q.2 then 1 else 0) * q.1.weight a lane).sum
def Direct.Claims.under (cl : Claims) (e : ℕ → F) (a lane : ℕ) : F := (cl.map fun q => e q.2 * q.1.weight a lane).sum
theorem Direct.Claims.sum_named {cl : Claims} {n} (h : ∀ q ∈ cl, q.2 < n) (e : ℕ → F) (a lane) :
    ∑ k ∈ range n, e k * cl.named k a lane = cl.under e a lane := by
  simp only [Claims.named, ← List.sum_map_mul_left, sum_list]
  exact congrArg _ (List.map_congr_left fun q m => by simp [h q m])
def Lodging.V.house (l : Lodging.V) (t : Placed.V) : Option House.V := l.houses.find? (·.toTable.id = t.toTable.id)
def Tenant.V.behind (y : Tenant.V) (M : ℕ) : Slab := { y.toTable.slab with first := (y.id + 1) * M }
namespace House.V
variable (X : House.V) (σ : Sides) (L : Layout) (D : Wide F) (t : Slab)
/-- A tenant's entries, with the idle ones or without. -/
def seen (idle : Bool) (y : Tenant.V) : Planed := fun card j1 a j2 row lane =>
  if y.here σ then L.part D t card (page y j1 j2) (X.place y a) 0 row lane else if idle then y.toTenancy.at y.toTable row else 0
/-- The row values of number n, which tenants share. -/
def shared (cs : List Claims) (n card p row : ℕ) : F := ((X.tenants.zip cs).map fun q => ∑ j1 ∈ range q.1.toTable.J1, ∑ j2 ∈ range q.1.toTable.J2,
  if p = page q.1 j1 j2 then ∑ a ∈ range q.1.toTable.A, ∑ lane ∈ range 32, q.2.named n a lane * X.seen σ L D t true q.1 card j1 a j2 row lane else 0).sum
end House.V
namespace Stage.V
variable (x : Stage.V) (l : Lodging.V)
def Guests (t : Placed.V) (X : House.V) (y : Tenant.V) : Prop := t ∈ x.tables ∧ X ∈ l.house t ∧ y ∈ X.tenants
def room : ℕ := x.numbers + (l.all.map (·.toTable.slab.span)).sum
def guestAt (k : ℕ) : Option (Placed.V × House.V × Tenant.V) := 
  if h : ∃ q : Placed.V × House.V × Tenant.V, x.Guests l q.1 q.2.1 q.2.2 ∧ q.2.2.id = k then some h.choose else none
/-- **The matrix with the tenants behind it.** -/
def wide (σ : Sides) (D : Wide F) (idle : Bool) : Wide F := x.layout.beside (x.room l) D
  (fun k => (x.guestAt l k).elim ⟨0, 0, 0, 0, 0, 0⟩ (·.2.2.behind (x.room l))) fun k => (x.guestAt l k).elim 0 fun q => q.2.1.seen σ x.layout D q.1.slab idle q.2.2
end Stage.V
namespace Direct
/-- A table of the stage with its row values, its tenants' claims and the number of its G. -/
structure Line where
  (t : Placed.V) (chain : SecretV) (zs : List RowValues.V) (cs : List Claims) (gram : ℕ)
def lines (x : Stage.V) (read : AfterRootC.V) (zs : List (List RowValues.V)) (cs : List (List Claims)) : List Line :=
  (x.tables.zip (read.chained.zip (zs.zip (cs.zip (starts (read.grams.map (·.length))))))).map fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
structure Guest where
  (t : Placed.V) (X : House.V) (y : Tenant.V) (claims : Claims) (r : Reduced.V) (k : ℕ)
def Guest.left (g : Guest) (M : ℕ) (two : TwoRows.V) : Layout.Left F :=
  { t := g.y.behind M, onSquares := two.onSquares g.k, onTotals := two.onTotals g.k, w := g.claims.under (Reduced.eq.V g.r 1)
    onChunk card j1 j2 := Reduced.eq.V g.r 0 card * (Reduced.coef.V g.r 0 * Reduced.eq.V g.r 2 (House.V.page g.y j1 j2)) }
variable (x : Stage.V) (l : Lodging.V) (v : ℕ → ℕ → F) (two : TwoRows.V) (ps : List Line)
def Line.guests (q : Line × Reduced.V) : List Guest := (l.house q.1.t).elim [] fun X =>
  ((X.tenants.zip q.1.cs).zipIdx (q.1.gram + 1)).map fun p => ⟨q.1.t, X, p.1.1, p.1.2, q.2, p.2⟩
def guests : List Guest := (ps.zip two.onValues).flatMap (Line.guests l)
def partsOf : List (Layout.Parted F) :=
  (ps.zip two.onValues).map fun q => parted v (two.onSquares q.1.gram) (two.onTotals q.1.gram) (q.1.t, q.1.zs, q.2)
def termsIn : List (Layout.Left F) := (partsOf v two ps).map (·.toLeft) ++ (guests l two ps).map (·.left (x.room l) two)
/-- The Gram matrices and totals of a table and its tenants. -/
def gramsOf (σ : Sides) (D : Wide F) (t : Placed.V) : List ((ℕ → ℕ → F) × (ℕ → F)) := let L := x.layout
  (L.gram D t.slab, L.totals D t.slab) :: (l.house t).elim [] fun X => X.tenants.map fun y => (X.gram σ L D t.slab y, X.totals σ L D t.slab y)
def gramIn (σ : Sides) (D : Wide F) (k : ℕ) := (x.tables.flatMap (gramsOf x l σ D)).getD k 0
def Line.share (p : Line) (σ : Sides) (D : Wide F) (n card page row : ℕ) : F :=
  (l.house p.t).elim 0 (·.shared σ x.layout D p.t.slab p.cs n card page row)
def Line.valued {H} (σ : H → Sides) (D : H → Wide F) (p : Line) : Valued H :=
  (p.t, ((p.chain, v) :: p.zs.map fun z => (z.z, z.weight)).mapIdx fun n q => (q.1, fun h card j1 j2 row =>
    x.layout.values (D h) p.t.slab q.2 card j1 j2 row + p.share x l (σ h) (D h) n card j1 row))
/-- The claims have numbers of row values. -/
def Line.Ok (p : Line) : Prop := ∀ X ∈ l.house p.t, p.cs.length = X.tenants.length ∧ ∀ cl ∈ p.cs, ∀ q ∈ cl, q.2 < p.zs.length + 1
structure Guest.Ok (g : Guest) : Prop where
  (guest : x.Guests l g.t g.X g.y) (count : ∀ q ∈ g.claims, q.2 < Arr.size.V g.r.weights[1]!)

variable {x l v two ps} {n : ℕ} {σ : Sides} {D : Wide F} {t : Placed.V} {X : House.V} {y : Tenant.V} {idle : Bool}
theorem house_mem (h : X ∈ l.house t) : X ∈ l.houses ∧ X.id = t.toTable.id := ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
namespace Lodges
variable (h : Lodges l x n) (ok : x.layout.Ok)
include h ok
theorem ids : (x.tables.map (·.toTable.id)).Nodup := List.pairwise_map.2 ((List.pairwise_map.1 ok.apart).imp And.left)
theorem table (m : t ∈ x.tables) (k : X ∈ l.house t) : X.Built ∧ t.toTable = X.toTable := by
  obtain ⟨b, u, -⟩ := h.houses X (house_mem k).1; obtain ⟨s, a, e⟩ := List.mem_map.1 u
  exact ⟨b, List.inj_on_of_nodup_map (h.ids ok) m a ((house_mem k).2.symm.trans (congrArg (·.id) e).symm) ▸ e⟩
theorem housed (m : X ∈ l.houses) : ∃ t ∈ x.tables, X ∈ l.house t := by
  obtain ⟨t, a, e⟩ := List.mem_map.1 (h.houses X m).2.1
  obtain ⟨Y, k⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun Y : House.V => Y.toTable.id = t.toTable.id).2 ⟨X, m, by simp [e]⟩)
  exact ⟨t, a, List.inj_on_of_nodup_map h.once (house_mem k).1 m ((house_mem k).2.trans (congrArg (·.id) e)) ▸ k⟩
theorem unique {t' X' y'} (a : x.Guests l t X y) (b : x.Guests l t' X' y') (e : y.id = y'.id) : (t, X, y) = (t', X', y') := by
  have m := (house_mem a.2.1).1; have m' := (house_mem b.2.1).1
  obtain rfl : y = y' := List.inj_on_of_nodup_map h.apart.1 (List.mem_flatMap.2 ⟨_, m, a.2.2⟩) (List.mem_flatMap.2 ⟨_, m', b.2.2⟩) e
  obtain rfl : X = X' := by_contra fun ne => @List.Pairwise.forall _ _ _ ⟨fun _ _ => List.Disjoint.symm⟩
    (List.nodup_flatMap.1 (h.apart.1.of_map _)).2 _ m _ m' ne _ a.2.2 b.2.2
  rw [List.inj_on_of_nodup_map (h.ids ok) a.1 b.1 ((house_mem a.2.1).2.symm.trans (house_mem b.2.1).2)]
theorem has (g : x.Guests l t X y) : x.layout.Has' (x.wide l σ D idle) (y.behind (x.room l)) (X.seen σ x.layout D t.slab idle y) := by
  have e : x.guestAt l y.id = some (t, X, y) := by
    have : ∃ q : Placed.V × House.V × Tenant.V, x.Guests l q.1 q.2.1 q.2.2 ∧ q.2.2.id = y.id := ⟨(t, X, y), g, rfl⟩
    exact (dif_pos this).trans (congrArg some (h.unique ok this.choose_spec.1 g this.choose_spec.2))
  have := Layout.beside_has (L := x.layout) (M := x.room l) (D := D) (k := y.id)
    (dims := fun k => (x.guestAt l k).elim ⟨0, 0, 0, 0, 0, 0⟩ (·.2.2.behind (x.room l)))
    (V := fun k => (x.guestAt l k).elim 0 fun q => q.2.1.seen σ x.layout D q.1.slab idle q.2.2) (by rw [e]; rfl) (by
      rw [e]; exact (List.le_sum_of_mem (List.mem_map_of_mem (f := (·.toTable.slab.span))
        (List.mem_flatMap.2 ⟨_, (house_mem g.2.1).1, g.2.2⟩))).trans (Nat.le_add_left ..))
  rwa [e] at this
end Lodges
theorem wide_low (card row lane side) : ∀ n < x.layout.numbers, x.wide l σ D idle card row lane side n = D card row lane side n :=
  fun _ h => Layout.beside_low (h.trans_le (Nat.le_add_right ..))
theorem guests_ok (tables : ps.map (·.t) = x.tables) (ok : ∀ p ∈ ps, p.Ok l) (sized : ∀ q ∈ ps.zip two.onValues, q.2.weights[1]!.shape = [q.1.zs.length + 1]) :
    ∀ g ∈ guests l two ps, g.Ok x l := by
  refine List.forall_mem_flatMap.2 fun q m => ?_
  unfold Line.guests; cases e : l.house q.1.t; · exact List.forall_mem_nil _
  refine List.forall_mem_map.2 fun p u => ?_
  have u := List.of_mem_zip (List.fst_mem_of_mem_zipIdx u); have m' := (List.of_mem_zip m).1
  exact ⟨⟨tables ▸ List.mem_map_of_mem m', e, u.1⟩, by rw [Arr.size.V, sized q m, List.prod_singleton]; exact (ok _ m' _ e).2 _ u.2⟩

variable {H : Type} {σ : H → Sides} {D : H → Wide F} {W U : ArrV} {ws : List LeafV} {g t : Reduced.V} {zs : List Reduced.V} {point rounds}
theorem left_sized {tables : List (Valued H)} {rows} (hws : List.Forall₂ (fun q w => w.shape = q.shape rows) tables ws)
    (left : List.Forall₂ (fun s => IsLeft (Summand.placed.V s rounds) point) (rowSummands W U ws) (g :: t :: zs)) :
    ∀ q ∈ tables.zip zs, q.2.weights[1]!.shape = [q.1.2.length] ∧ (q.1.1.toTable.J2 = 1 → Reduced.eq.V q.2 3 0 = 1) := by
  obtain _ | ⟨-, _ | ⟨-, hz⟩⟩ := left
  rw [List.forall₂_map_left_iff] at hz
  induction hws generalizing zs with
  | nil => nofun
  | cons e _ ih =>
    obtain _ | ⟨u, hz⟩ := hz
    refine List.forall_mem_cons.2 ⟨?_, ih hz⟩
    have a := u.weights 1; have b := u.weights 3
    simp [Summand.placed.V, Summand.dense.V, stacked, e, Valued.shape, Summand.V.weight, Summand.V.eq] at a b
    exact ⟨by simpa using a.1, fun one => by dsimp only at one; simp [Reduced.eq.V, b.2 0 (one ▸ one_pos), one, log2, eqOn, KL.eqF]⟩
theorem sum_pick {n m k} (φ : ℕ → ℕ → ℕ) (lt : ∀ i < m, ∀ j < k, φ i j < n) (w : ℕ → ℕ → F) (g : ℕ → F) :
    ∑ p ∈ range n, g p * ∑ i ∈ range m, ∑ j ∈ range k, (if p = φ i j then w i j else 0) = ∑ i ∈ range m, ∑ j ∈ range k, g (φ i j) * w i j := by
  simp only [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i u => ?_
  rw [sum_comm]; exact sum_congr rfl fun j v => by simp [lt i (mem_range.1 u) j (mem_range.1 v)]
theorem shared_sum {σ D L s} {r : Reduced.V} {J1 J2 rows count} {cs : List Claims} (B : X.Built) (eq : J2 = 1 → Reduced.eq.V r 3 0 = 1) (one : J2 = 1)
    (pages : J1 = X.toTable.J1) (a : ℕ → F) (lt : ∀ cl ∈ cs, ∀ q ∈ cl, q.2 < count) (first) :
    ∑ card ∈ range c, ∑ p ∈ range J1, ∑ j ∈ range J2, ∑ i ∈ range rows, Reduced.coef.V r 0 * Reduced.eq.V r 0 card * Reduced.eq.V r 2 p *
      Reduced.eq.V r 3 j * a i * ∑ k ∈ range count, Reduced.eq.V r 1 k * X.shared σ L D s cs k card p i =
    (((X.tenants.zip cs).zipIdx first).map fun q => ∑ card ∈ range c, ∑ j1 ∈ range q.1.1.toTable.J1, ∑ j2 ∈ range q.1.1.toTable.J2, ∑ i ∈ range rows,
      Reduced.eq.V r 0 card * (Reduced.coef.V r 0 * Reduced.eq.V r 2 (House.V.page q.1.1 j1 j2)) * a i * ∑ z ∈ range q.1.1.toTable.A, ∑ lane ∈ range 32,
        q.1.2.under (Reduced.eq.V r 1) z lane * X.seen σ L D s true q.1.1 card j1 z j2 i lane).sum := by
  subst one pages
  conv_lhs => simp only [sum_range_one, eq rfl, House.V.shared, ← List.sum_map_mul_left, sum_list]; rw [← List.zipIdx_map_fst first (List.zip ..), List.map_map]
  refine congrArg _ (List.map_congr_left fun q u => sum_congr rfl fun card _ => ?_)
  have u := List.of_mem_zip (List.fst_mem_of_mem_zipIdx u)
  rw [sum_comm]; simp only [sum_comm (t := range rows)]
  refine sum_congr rfl fun i _ => Eq.trans (sum_congr rfl fun p _ => congrArg _ ?_) (Eq.trans (sum_pick (House.V.page q.1.1) (fun _ u₁ _ u₂ => B.page_lt u.1 u₁ u₂)
    (fun j1 j2 => ∑ z ∈ range q.1.1.toTable.A, ∑ lane ∈ range 32, q.1.2.under (Reduced.eq.V r 1) z lane * X.seen σ L D s true q.1.1 card j1 z j2 i lane) _)
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))
  simp only [mul_sum, sum_comm (s := range count)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split; swap; · simp
  simp only [← Claims.sum_named (lt _ u.2), sum_mul, mul_sum, mul_assoc, sum_comm (s := range count)]
/-- **What the move leaves**: b Q a + a l, with the tenants. -/
theorem rows_with (h : Lodges l x n) (ok : x.layout.Ok) (cards : x.layout.cards = c) (tables : ps.map (·.t) = x.tables) (fine : ∀ p ∈ ps, p.Ok l)
    (grams : ps.map (·.gram) = starts (x.tables.map fun t => (gramsOf x l default 0 t).length)) {k}
    (count : k = (x.tables.flatMap (gramsOf x l default 0)).length) (hW : W.shape = [k, x.rows, x.rows]) (hU : U.shape = [k, x.rows])
    (hws : List.Forall₂ (fun q w => w.shape = q.shape x.rows) (ps.map (Line.valued x l v σ D)) ws)
    (left : List.Forall₂ (fun s => IsLeft (Summand.placed.V s rounds) point) (rowSummands W U ws) (g :: t :: zs)) (i : H) :
    let ss := rowSummands W U ws; let two := twoOf g t zs; let all := termsIn x l v two ps; let L := x.layout; let X := x.wide l (σ i) (D i) true
    (two.a.shape = [x.rows] ∧ two.b.shape = [x.rows] ∧ two.onValues.length = ps.length ∧ ∀ g ∈ guests l two ps, g.Ok x l) ∧
    ∑ j ∈ range ss.length, (g :: t :: zs)[j]!.owed ss[j]! (rowOperands (fun k => (gramIn x l (σ i) (D i) k).1) (fun k => (gramIn x l (σ i) (D i) k).2)
      (ps.map (Line.valued x l v σ D)) i j) = L.Q all X (two.a [·]) (two.b [·]) + L.l all X (two.a [·]) := by
  intro ss two all L X
  obtain ⟨a, b, len, d⟩ := rows_owed hW hU hws left (fun k => (gramIn x l (σ i) (D i) k).1) (fun k => (gramIn x l (σ i) (D i) k).2) i
  rw [List.length_map] at len
  have sized := left_sized hws left
  rw [List.zip_map_left, List.forall_mem_map] at sized
  have guested := guests_ok (two := two) tables fine fun q m => by simpa [Line.valued] using (sized q m).1
  refine ⟨⟨a.1, b, len, guested⟩, d.trans ?_⟩
  have size (s : Sides) (E : Wide F) t : (gramsOf x l s E t).length = (gramsOf x l default 0 t).length := by
    unfold gramsOf; cases l.house t <;> simp
  have nest (f : ((ℕ → ℕ → F) × (ℕ → F)) × ℕ → F) : ∑ j ∈ range k, f (gramIn x l (σ i) (D i) j, j) =
      ((ps.zip zs).map fun q => (((gramsOf x l (σ i) (D i) q.1.t).zipIdx q.1.gram).map f).sum).sum := by
    unfold gramIn
    rw [count, show List.length _ = (x.tables.flatMap (gramsOf x l (σ i) (D i))).length by simp only [List.length_flatMap, size], sum_zipIdx,
      sum_nested, funext (size _ _), ← grams, ← tables, List.zip_map', List.map_map]
    conv_lhs => rw [← List.map_fst_zip len.ge, List.map_map]
    rfl
  have low := Layout.forms_congr (L := L) (X := D i) (X' := X) (A := (partsOf v two ps).map (·.toLeft)) ok (List.forall_mem_map.2 (List.forall_mem_map.2 fun q m =>
    List.mem_map_of_mem (tables ▸ List.mem_map_of_mem (List.of_mem_zip m).1))) wide_low (two.a [·]) (two.b [·])
  rw [nest fun q => two.onSquares q.2 * ∑ i ∈ range x.rows, ∑ j ∈ range x.rows, two.b [i] * two.a [j] * q.1.1 i j,
    nest fun q => two.onTotals q.2 * ∑ i ∈ range x.rows, two.a [i] * q.1.2 i, List.zipWith_map_left, ← List.map_uncurry_zip_eq_zipWith]
  rw [show all = _ ++ _ from rfl, Layout.Q_append, Layout.l_append, low.1, low.2]
  have flat {α β : Type} (l : List α) (f : α → List β) (g : β → F) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
    induction l <;> simp [*]
  simp only [Q_eq, l_eq, partsOf, guests, List.map_map, flat, show two.onValues = zs from rfl]
  simp only [← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  replace guested g (u : g ∈ Line.guests l q) := guested g (List.mem_flatMap.2 ⟨q, m, u⟩)
  have m' := (List.of_mem_zip m).1
  have own : ∑ card ∈ range c, ∑ j1 ∈ range q.1.t.toTable.J1, ∑ j2 ∈ range q.1.t.toTable.J2, ∑ r ∈ range x.rows,
      Reduced.coef.V q.2 0 * Reduced.eq.V q.2 0 card * Reduced.eq.V q.2 2 j1 * Reduced.eq.V q.2 3 j2 * two.a [r] *
        ((Line.valued x l v σ D q.1).2.mapIdx fun k z => Reduced.eq.V q.2 1 k * z.2 i card j1 j2 r).sum =
      ∑ card ∈ range c, ∑ j1 ∈ range q.1.t.toTable.J1, ∑ j2 ∈ range q.1.t.toTable.J2, ∑ r ∈ range x.rows,
      Reduced.coef.V q.2 0 * Reduced.eq.V q.2 0 card * Reduced.eq.V q.2 2 j1 * Reduced.eq.V q.2 3 j2 * two.a [r] *
        (L.values (D i) q.1.t.slab (parted v 0 0 (q.1.t, q.1.zs, q.2)).w card j1 j2 r +
          ∑ k ∈ range (q.1.zs.length + 1), Reduced.eq.V q.2 1 k * q.1.share x l (σ i) (D i) k card j1 r) := by
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    refine congrArg _ ?_
    simp only [Line.valued, List.mapIdx_mapIdx, Function.comp_def, mul_add]
    simp only [List.mapIdx_eq_zipIdx_map, List.sum_map_add]
    refine congrArg₂ _ ?_ ?_
    · simp only [parted, Layout.values, add_mul, sum_add_distrib, mul_sum, mul_assoc, List.mapIdx_eq_zipIdx_map, List.zipIdx_cons', List.zipIdx_map, List.map_map,
        Function.comp_def, Prod.map, id, ← List.sum_map_mul_right, sum_list, add_comm 1, List.map_cons, List.sum_cons, L]
    · rw [← sum_zipIdx _ (q.1.chain, v)]; simp
  refine (congrArg (_ + ·) own).trans ?_
  simp only [Function.comp, parted, gramsOf, Line.share, Line.guests, List.zipIdx_cons, List.map_cons, List.sum_cons, mul_add, sum_add_distrib] at guested ⊢
  have sym (G : ℕ → ℕ → F) (h : ∀ i j, G i j = G j i) : ∑ i ∈ range x.rows, ∑ j ∈ range x.rows, two.b [i] * two.a [j] * G i j =
      ∑ i ∈ range L.rows, ∑ j ∈ range L.rows, two.a [i] * two.b [j] * G i j :=
    sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [h, mul_comm (two.b _)])
  rw [sym _ fun i j => by simp only [gram_eq, mul_comm], show L.cards = c from cards]
  cases e : l.house q.1.t
  · simp only [Option.elim, List.zipIdx_nil, List.map_nil, List.sum_nil, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, add_assoc]; rfl
  rename_i Y
  simp only [e, Option.elim, List.forall_mem_map, List.map_map] at guested ⊢
  obtain ⟨B, same⟩ := h.table ok (tables ▸ List.mem_map_of_mem m') e
  have has p (u : p ∈ _) := h.has (σ := σ i) (D := D i) (idle := true) ok (guested p u).guest
  have one : q.1.t.toTable.J2 = 1 := same ▸ B.sizes.1
  rw [← List.map_fst_zip (l₁ := Y.tenants) (fine _ m' _ e).1.ge, List.map_map, List.zipIdx_map, List.map_map, List.map_fst_zip (fine _ m' _ e).1.ge,
    shared_sum (r := q.2) (J2 := q.1.t.toTable.J2) B (sized q m).2 one (congrArg _ same) (two.a [·]) (fine _ m' _ e).2 (q.1.gram + 1)]
  simp only [List.sum_map_add, Function.comp_def, Prod.map, id]
  have swap (A T P a b s : F) : A + T + (a + b) + (P + s) = A + a + (T + P + (b + s)) := by ring
  refine (swap ..).trans (congrArg₂ _ (congrArg _ (congrArg _ (List.map_congr_left fun p u => ?_))) (congrArg₂ _ rfl
    (congrArg₂ _ (congrArg _ (List.map_congr_left fun p u => ?_)) (congrArg _ (List.map_congr_left fun p u => ?_)))))
  · simp only [Guest.left, (has p u).gram, L, X, cards]; exact congrArg _ (sym _ fun i j => by simp only [House.V.gram, mul_comm])
  · simp only [Guest.left, (has p u).totals, L, X, cards]; rfl
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ u₁ => sum_congr rfl fun _ u₂ => sum_congr rfl fun _ _ =>
      congrArg _ ((has p u).values _ _ (mem_range.1 u₁) (mem_range.1 u₂) _).symm
end Direct
end Readable
