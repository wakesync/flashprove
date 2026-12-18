-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 5 and 6 for all regions of a stage. -/
import Direct.RegionRows
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {x : Stage.V} {y : AfterRootC.V} {n : ℕ} {X : Wide F} {H : Type} {qs : List Lodger} {two : TwoRows.V} {zs : List (List RowValues.V)}
  {ps : List Summand.V} {L : Layout}
local notation "c" => cardCount
theorem forall₂_flat {α β γ} {P : α → β → γ → Prop} {G : α → List β} {l ls} (h : List.Forall₂ (fun a => List.Forall₂ (P a) (G a)) l ls) :
    List.Forall₂ (fun b g => ∃ a ∈ l, P a b g) (l.flatMap G) ls.flatten ∧ ls.map (·.length) = l.map (G · |>.length) := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons a _ ih => exact ⟨List.rel_append (a.imp fun _ _ p => ⟨_, .head _, p⟩) (ih.1.imp fun _ _ => .imp fun _ => .imp_left (.tail _)), by simp [ih.2, a.length_eq]⟩
theorem onGrams_flat {α} (G : α → List (List Slab)) (l : List α) (k) :
    onGrams two (l.flatMap G) k = (l.zip (starts (l.map (G · |>.length)) k)).flatMap fun q => onGrams two (G q.1) q.2 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simpa [onGrams, List.zipIdx_append] using ih _
theorem sum_flat {α β} (l : List α) (f : α → List β) (g : β → F) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l <;> simp [*]
theorem sum_lodged {α β} (l : List α) (o : α → Option β) (g : α → F) :
    (l.map g).sum = ((l.filter (o · |>.isNone)).map g).sum + ((l.filterMap fun a => (o a).map (a, ·)).map (g ·.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases e : o a <;> simp [e, ih, add_assoc, add_left_comm]
theorem folded_congr (ok : L.Ok) {all : List (Layout.Left F)} (each : ∀ y ∈ all, ∃ t ∈ L.tables, y.t.In t) {f g : Row F}
    (h : ∀ s < L.sides, ∀ i < L.numbers, f s i = g s i) (a b p q) : L.folded all a b p q f = L.folded all a b p q g := by
  have k y (m : y ∈ all) (e : ℕ → ℕ → ℕ → ℕ → F → F) : (L.places y.t fun s j1 j2 a => e s j1 j2 a (f s (y.t.number j1 j2 a))) =
      L.places y.t fun s j1 j2 a => e s j1 j2 a (g s (y.t.number j1 j2 a)) :=
    sum_congr rfl fun _ u => sum_congr rfl fun _ v => sum_congr rfl fun _ t => sum_congr rfl fun _ n =>
      let ⟨_, a, A, b⟩ := each y m; let ⟨_, v, _, t, b⟩ := b _ (mem_range.1 v) _ (mem_range.1 t)
      congrArg _ (h _ (mem_range.1 u) _ (b _ ▸ ok.has_lt ⟨a, v, t, A ▸ mem_range.1 n⟩))
  refine congrArg₂ (a * · + b * ·) (congrArg List.sum (List.map_congr_left fun y m => congrArg _ (k y m fun _ _ _ _ t => t * t)))
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (congrArg List.sum (List.map_congr_left fun y m => ?_)))
  exact congrArg₂ (_ * · + ·) (k y m fun _ _ _ _ t => t) (k y m fun _ _ _ _ t => _ * t)
abbrev _root_.Readable.Stage.V.grams (x : Stage.V) (y : AfterRootC.V) := x.tables.zip (starts (y.grams.map List.length))
abbrev _root_.Readable.Stage.V.paged (x : Stage.V) (y : AfterRootC.V) := (x.grams y).filterMap fun q => (Stage.region.V x q.1.toTable).map (q, ·)
abbrev _root_.Readable.Stage.V.seated (x : Stage.V) (qs : List Lodger) (two : TwoRows.V) := qs.zip (two.onValues.drop x.tables.length)
abbrev lodgedOperands (qs : List Lodger) (L : Layout) (X : Wide F) (n : ℕ) : ℕ → Values := qs[n]?.elim 0 (·.operand L X)
/-- The products of step 1. -/
def Produced (x : Stage.V) (y : AfterRootC.V) (qs : List Lodger) (ps : List Summand.V) : Prop :=
  qs.map (·.1) = x.paged y ∧ List.Forall₂ (fun q p => ∃ n, p = pageProduct n q.slab.J1 x.rows ∧ Counts q n) qs ps
namespace Lodging
variable (h : x.Lodged n)
include h
theorem region {t R} (m : t ∈ x.tables) (e : Stage.region.V x t.toTable = some R) (g) : R ∈ x.regions ∧ Rents x.layout ((t, g), R) := by
  have r := List.mem_of_find?_eq_some e; obtain ⟨a, b, -⟩ := h.each R r; obtain ⟨u, b, d⟩ := List.mem_map.1 b
  obtain rfl := List.inj_on_of_nodup_map (List.nodup_cons.1 h.apart.of_append_left).2 b m (d ▸ by simpa using List.find?_some e)
  exact ⟨r, a, d, List.mem_map_of_mem m⟩
theorem paged {q} (m : q ∈ x.paged y) : q.1.1 ∈ x.tables ∧ q.2 ∈ x.regions ∧ Rents x.layout q ∧ x.groups q.1.1 = q.2.groups q.1.1.slab := by
  obtain ⟨t, a, u⟩ := List.mem_filterMap.1 m; obtain ⟨R, e, rfl⟩ := Option.map_eq_some_iff.1 u
  have b := (List.of_mem_zip a).1
  exact ⟨b, (region h b e 0).1, (region h b e _).2, by rw [Stage.V.groups, e]; rfl⟩
theorem all (len : x.tables.length = y.grams.length) : (x.paged y).map (·.2) = x.regions := by
  rw [h.listed, ← List.map_fst_zip (l₁ := x.tables) (l₂ := starts (y.grams.map List.length)) (by simp [len])]
  simp only [List.map_filterMap, List.filterMap_map, Option.map_map, Function.comp_def, Option.map_id']
theorem apart {t} (m : t ∈ x.tables) (θ) : housed x.regions θ t.toTable.id = θ t.toTable.id := housed_off fun _ a b =>
  (List.nodup_append.1 h.apart).2.2 _ (.tail _ (List.mem_map_of_mem m)) _ (List.mem_flatMap.2 ⟨_, a, b⟩) rfl
theorem viewed {R} (m : R ∈ x.regions) (θ) : R.Viewed (housed x.regions θ) := fun i lt => by
  obtain ⟨a, b, -⟩ := h.each R m; obtain ⟨t, b, e⟩ := List.mem_map.1 b
  have once := List.nodup_flatMap.1 h.apart.of_append_right; have own := List.mem_map_of_mem (f := (·.id)) (member_mem lt)
  have : Std.Symm (Function.onFun List.Disjoint Region.V.ids) := ⟨fun _ _ => List.Disjoint.symm⟩
  rw [Region.V.id, ← e, apart h b, housed, regionOf, (find_one (p := (R.members[i]!.id ∈ ·.ids)) fun _ u _ v p q => by_contra fun ne =>
    once.2.forall u v ne (of_decide_eq_true p) (of_decide_eq_true q)).2 ⟨m, decide_eq_true own⟩, e]
  exact congrArg (R.view _) (by simpa [lt] using (once.1 R m).idxOf_getElem i (by simpa))
theorem groups {t} (m : t ∈ x.tables) : ∀ g ∈ x.groups t, ∀ s ∈ g, s.In t.slab := by
  unfold Stage.V.groups; cases e : Stage.region.V x t.toTable; · simp [Slab.In.refl]
  exact List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ p => (region h m e 0).2.page (List.mem_of_mem_filter p)
theorem diagonal (d : Diagonal (x.tables.flatMap x.groups) x.layout X) : ∀ t ∈ x.layout.tables, ∀ i < x.rows, x.layout.totals X t i = x.layout.gram X t i i :=
  List.forall_mem_map.2 fun t m i lt => by
    replace d := List.forall_mem_flatMap.1 d t m
    unfold Stage.V.groups at d; cases e : Stage.region.V x t.toTable <;> rw [e] at d
    exacts [by simpa using d _ (.head _) i lt, (region h m e 0).2.diagonal d lt]
theorem among (made : Produced x y qs ps) : ∀ z ∈ Mind.terms x y zs qs two, ∃ t ∈ x.layout.tables, z.t.In t := by
  simp only [Mind.terms, List.forall_mem_append, partedAll, onGrams, Lodger.parts, List.forall_mem_map, List.forall_mem_flatMap]
  refine ⟨⟨fun q m => ⟨_, List.mem_map_of_mem (List.of_mem_zip m).1, .refl⟩, fun g m s u => ?_⟩, fun q m p u => ?_⟩
  · obtain ⟨t, a, b⟩ := List.mem_flatMap.1 (List.fst_mem_of_mem_zipIdx m); exact ⟨_, List.mem_map_of_mem a, groups h a _ b s u⟩
  · have := (paged h (made.1 ▸ List.mem_map_of_mem (List.of_mem_zip m).1)).2.2.1; exact ⟨_, this.mem, this.page u⟩
variable (ok : x.layout.Ok) (cards : x.layout.cards = c)
include ok cards
theorem takes [Judge] [Nonempty H] {X : H → Wide F} {μ : H → Meanings} {θ θ' : H → Tabs F} {zss} {s s₀ : State} (fine : s.Fine)
    (view : ∀ k, ∀ R ∈ x.regions, R.Viewed (θ k)) (own : ∀ k, ∀ t ∈ x.tables, θ k t.toTable.id = x.layout.switch (X k) (θ' k) t.toTable.id)
    (reads : List.Forall₂ (fun q => List.Forall₂ (fun t l => ∀ z ∈ l, Over z t.slab ∧ ∀ k, z.Fine (μ k) (θ k) s₀) q.2.members) (x.paged y) zss) :
    wp (((x.paged y).zip zss).mapM fun q => Region.takeClaims.V q.1.2 q.2 x.rows) s fun bs s' => let qs := (x.paged y).zip bs.unzip.1
      Produced x y qs bs.unzip.2 ∧ TookRows μ s s' fun k => valueAll bs.unzip.2 (lodgedOperands qs x.layout (X k)) := by
  refine wp_mono (wp_takeAll (μ := μ) (fun q b => ∃ n, b.2 = pageProduct n q.1.1.1.slab.J1 x.rows ∧ Counts (q.1, b.1) n)
    (fun q b k => b.2.value (Lodger.operand (q.1, b.1) x.layout (X k))) fine fun q m s fine => ?_) fun bs s' ⟨a, b⟩ => ?_
  · obtain ⟨a, b, d, -⟩ := paged h (List.of_mem_zip m).1
    exact d.takes ok cards fine (fun k => ⟨view k _ b, by rw [Region.V.id, ← d.table]; exact own k _ a⟩) ((List.forall₂_iff_zip.1 reads).2 m)
  have len := a.length_eq; have len' := reads.length_eq
  unfold Produced; generalize x.paged y = l at *
  simp only [List.length_zip, ← len', min_self] at len
  refine ⟨⟨List.map_fst_zip (by simp [len]), List.forall₂_iff_get.2 ⟨by simp [len], fun i u v => by simpa using a.get (i := i) (by simp_all) (by simp_all)⟩⟩, b.congr fun k => ?_⟩
  rw [valueAll, sum_range, ← List.sum_ofFn]
  exact congrArg _ (List.ext_getElem (by simp [len, ← len']) fun i u v => by simp_all [lodgedOperands])
variable (made : Produced x y qs ps) (left : LeftBeside x.layout x.tables ps two)
include made left
theorem seated : (x.seated qs two).map (·.1.1) = x.paged y := by
  obtain ⟨-, -, _, -, e⟩ := left
  exact List.map_map.symm.trans ((congrArg _ (List.map_fst_zip (made.2.length_eq.trans e.length_eq).le)).trans made.1)
/-- **What twoRows leaves.** -/
theorem owed : let all := (partedAll (Mind.chained x y) two x.tables zs).map (·.toLeft) ++ onGrams two (x.tables.flatMap x.groups) 0; let L := x.layout
    (∀ X, L.Q all X (two.a [·]) (two.b [·]) + L.l all X (two.a [·]) + owedAll ps (lodgedOperands qs L X) (two.onValues.drop x.tables.length) =
      ((x.seated qs two).map fun q => (q.1.onPages q.2 q.2 two 0 0).values).sum +
        (L.Q (Mind.terms x y zs qs two) X (two.a [·]) (two.b [·]) + L.l (Mind.terms x y zs qs two) X (two.a [·]))) ∧
    ∀ (f : Folded.V) lanes a b, (∀ high < 4, ∀ low < 8, f.onLane [8 * high + low] = Reduced.eq.V lanes 0 high * Reduced.eq.V lanes 1 low) →
      ∀ q ∈ x.seated qs two, (q.1.onPages q.2 lanes two a b).Fits L f := by
  intro all L
  have rents q (m : q ∈ x.seated qs two) := (paged h (made.1 ▸ List.mem_map_of_mem (List.of_mem_zip m).1)).2.2.1
  obtain ⟨-, -, point, on, e⟩ := left
  have l1 := made.2.length_eq; have l2 := e.length_eq
  have each i (u : i < (x.seated qs two).length) : let q := (x.seated qs two)[i]; ∃ n, ps[i]! = pageProduct n q.1.slab.J1 x.rows ∧ Counts q.1 n ∧
      IsLeft (Summand.placed.V ps[i]! point.length) point q.2 := by
    have lt : i < ps.length := by simp at u; omega
    obtain ⟨n, a, b⟩ := made.2.get (l1 ▸ lt) lt
    exact ⟨n, by simpa [lt] using a, by simpa using b, by simpa [lt] using e.get lt (l2 ▸ lt)⟩
  refine ⟨fun X => ?_, fun f lanes a b k => List.forall_mem_iff_forall_getElem.2 fun i u => ?_⟩
  · simp only [Mind.terms, Q_eq, l_eq, List.map_append (l₂ := List.flatMap ..), List.sum_append, sum_flat]
    have (q : Lodger) r : L.Q (q.parts r) X (two.a [·]) (two.b [·]) = 0 := by simp [Q_eq, Lodger.parts, Function.comp_def]
    simp only [← l_eq, ← Q_eq, this, List.sum_map_zero, add_zero]
    rw [add_left_comm (List.sum _), add_left_comm (List.sum _) (L.l ..), ← add_assoc, ← List.sum_map_add, owedAll, sum_range, ← List.sum_ofFn]
    refine congrArg _ (congrArg _ (List.ext_getElem (by simp [← l2, l1]) fun i _ u => ?_))
    obtain ⟨n, a, b, d⟩ := each i (by simpa using u)
    rw [a] at d
    have := (product_owed (X := X) ok cards d on b default two 0 0).2
    have lt : i < qs.length ∧ i < (two.onValues.drop x.tables.length).length := by simpa only [List.length_map, List.length_zip, lt_min_iff] using u
    simpa only [List.getElem_ofFn, List.getElem_map, List.getElem_zip, a, lodgedOperands, getElem!_pos, lt, getElem?_pos] using! this
  · obtain ⟨n, p, b, d⟩ := each i u; have r := rents _ (List.getElem_mem u)
    rw [p] at d
    exact ⟨r.fine, r.slab ▸ r.mem, ⟨n, r.slab ▸ (product_owed (X := 0) ok cards d on b lanes two 0 0).1, b⟩, k⟩
/-- **The gains of step 6 and all masked weights** make up both terms on the fold. -/
theorem moved {f : Folded.V} {r : Row F} (lies : Lies x.layout f) (e : f.tables = x.tables) (long : f.tables.length ≤ (zs.zip two.onValues).length)
    (lens : y.grams.map (·.length) = x.tables.map (x.groups · |>.length)) (absent : x.layout.Absent r) (lanes) (ofQ ofL : F)
    (total : ∑ i ∈ range x.layout.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1) : let L := x.layout; let k := Reduced.coef.V lanes 0
    ((f.tables.zip (zs.zip two.onValues)).map fun q => L.places q.1.slab fun side j1 j2 a =>
      L.chunk k ofL (f.onCard [·]) (parted 0 0 0 q) side j1 j2 * Layout.lanes (f.onLane [·]) (parted 0 0 0 q).rest a * r side (q.1.slab.number j1 j2 a)).sum +
    (((x.grams y).filter (Stage.region.V x ·.1.toTable |>.isNone)).map fun q =>
      k * (ofQ * two.onSquares q.2) * L.wide q.1.slab (r * r) + k * (ofL * two.onTotals q.2) * L.wide q.1.slab r).sum +
    (L.dot (L.chainWeights k ofL (f.onCard [·]) (f.onLane [·]) (Mind.chained x y) (partedAll (Mind.chained x y) two f.tables zs)) r +
      (((x.seated qs two).map fun q => q.1.onPages q.2 lanes two ofQ ofL).map (·.worth L f r (r * r))).sum) =
    ((x.seated qs two).map fun q => (q.1.onPages q.2 q.2 two 0 0).values).sum + k * L.folded (Mind.terms x y zs qs two) ofQ ofL (f.onCard [·]) (f.onLane [·]) r := by
  intro L k
  have one := lies.moved (v := Mind.chained x y) long absent k ofQ ofL total.1 total.2
  have seat := seated h ok cards made left
  have of q (m : q ∈ x.seated qs two) := paged h (seat ▸ List.mem_map_of_mem m)
  let G (q : Placed.V × ℕ) := ((onGrams two (x.groups q.1) q.2).map (L.piece ofQ ofL (f.onCard [·]) (f.onLane [·]) r)).sum
  have split := sum_lodged (x.grams y) (Stage.region.V x ·.1.toTable) G
  rw [← show _ = List.filterMap .. from seat, List.map_map, Function.comp_def] at split
  simp only [folded_eq total, e] at one
  rw [List.map_map, Function.comp_def, List.map_congr_left (f := fun q => (q.1.onPages q.2 lanes two ofQ ofL).worth L f r (r * r))
    (g := fun q => (q.1.onPages q.2 q.2 two 0 0).values + (k * G q.1.1.1 + _)) fun q m => (add_assoc ..).trans
      (congrArg _ (((of q m).2.2.1.moved ok absent f q.2 lanes two).trans (by rw [← (of q m).2.2.2]))),
    List.map_congr_left (l := List.filter ..) (g := (k * G ·)) fun q m => ?_, folded_eq total, e, Mind.terms, List.map_append, List.map_append,
    List.sum_append, List.sum_append, onGrams_flat, ← lens, sum_flat, sum_flat]
  · simp only [List.sum_map_add, List.sum_map_mul_left]
    linear_combination one - k * split
  · obtain ⟨m, no⟩ := List.mem_filter.1 m; have m : q.1.slab ∈ L.tables := List.mem_map_of_mem (List.of_mem_zip m).1
    simp only [G]; rw [Stage.V.groups, Option.isNone_iff_eq_none.1 no, Layout.wide, Layout.wide, spread_cut ok absent m (fun _ _ _ _ x => x) (by simp)]
    simp only [Pi.mul_apply]
    rw [spread_cut ok absent m (fun _ _ _ _ x => x * x) (by simp)]
    simp [onGrams, Layout.piece, Layout.adds, Layout.places, mul_add, mul_assoc, L]
end Lodging
end Readable.Direct
