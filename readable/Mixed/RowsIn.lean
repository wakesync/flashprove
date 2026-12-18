-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 5 and the weights on u, in a stage with houses. -/
import Mixed.Taking
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] [Unclassed] {H : Type} {x : Stage.V} {l : Lodging.V} {n : ℕ} {s : State} {σ : H → Sides} {D : H → Wide F} {μ : H → Meanings} {v : ℕ → ℕ → F}
  {y : AfterRootC.V} {taken : List (List RowValues.V × List Claims)} {two : TwoRows.V}
local notation "c" => cardCount
/-- Totals are diagonals. -/
def DiagonalIn (x : Stage.V) (l : Lodging.V) (σ : Sides) (D : Wide F) : Prop := ∀ t ∈ x.tables, ∀ q ∈ gramsOf x l σ D t, ∀ i < x.rows, q.2 i = q.1 i i
abbrev linesOf (x : Stage.V) (y : AfterRootC.V) (taken : List (List RowValues.V × List Claims)) := lines x y taken.unzip.1 taken.unzip.2
variable (x l s σ D μ v y taken) in
structure MeansIn : Prop where
  took : List.Forall₂ (TookIn x l s σ D μ) x.tables taken
  grams : ∀ h, List.Forall₂ (fun t => Grams (σ h) l x t (D h) fun G n g => G.shape = [n, n] ∧ Boxed (μ h) G fun i => g (i.getD 0 0) (i.getD 1 0)) x.tables y.grams
  chained : List.Forall₂ (fun t z => z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ ∀ h, Boxed (μ h) z fun i =>
    x.layout.values (D h) t.slab v (i.getD 0 0) (i.getD 1 0) (i.getD 2 0) (i.getD 3 0)) x.tables y.chained
namespace MeansIn
variable [Nonempty H] (m : MeansIn x l s σ D μ v y taken)
include m
theorem sizes : taken.length = x.tables.length ∧ y.chained.length = x.tables.length ∧ y.grams.length = x.tables.length :=
  ⟨m.took.length_eq.symm, m.chained.length_eq.symm, (m.grams (Classical.arbitrary H)).length_eq.symm⟩
theorem tables : (linesOf x y taken).map (·.t) = x.tables := List.ext_getElem (by simp [lines, m.sizes]) (by simp [lines])
theorem bare : ((linesOf x y taken).map (Line.valued x l v σ D)).map Valued.bare =
    x.tables.zip (y.chained.zipWith (· :: ·.map (·.z)) taken.unzip.1) :=
  List.ext_getElem (by simp [lines, m.sizes]) fun _ _ _ => by
    simp [lines, Valued.bare, Line.valued]; exact List.ext_getElem (by simp) (by simp)
theorem each {p} (u : p ∈ linesOf x y taken) : (p.t, p.zs, p.cs) ∈ x.tables.zip taken ∧ (p.t, p.chain) ∈ x.tables.zip y.chained := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u
  simp [lines, m.sizes] at lt
  exact ⟨List.mem_iff_getElem.2 ⟨i, by simp [m.sizes, lt], by simp [lines]⟩, List.mem_iff_getElem.2 ⟨i, by simp [m.sizes, lt], by simp [lines]⟩⟩
theorem zips (rs : List Reduced.V) : x.tables.zip (taken.unzip.1.zip rs) = ((linesOf x y taken).zip rs).map (fun q => (q.1.t, q.1.zs, q.2)) ∧
    x.tables.zip (taken.unzip.2.zip (rs.zip (starts (y.grams.map (·.length))))) = ((linesOf x y taken).zip rs).map fun q => (q.1.t, q.1.cs, q.2, q.1.gram) :=
  ⟨List.ext_getElem (by simp [lines, m.sizes]) (by simp [lines]), List.ext_getElem (by simp [lines, m.sizes]; omega) (by simp [lines])⟩
theorem squares (ok : x.layout.Ok) (h : H) : List.Forall₂ (fun t Gs => List.Forall₂ (fun (q : (ℕ → ℕ → F) × (ℕ → F)) G => ∃ k ≤ x.rows, G.shape = [k, k] ∧
    Boxed (μ h) G fun i => q.1 (i.getD 0 0) (i.getD 1 0)) (gramsOf x l (σ h) (D h) t) Gs) x.tables y.grams := by
  refine List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 (m.grams h)).imp_right fun k t Gs u => ?_)
  obtain ⟨G, more, rfl, a, b⟩ := k u
  have le : t.slab.rows ≤ x.rows := (ok.each _ (List.mem_map_of_mem (List.of_mem_zip u).1)).2.2.1
  refine .cons ⟨_, le, a⟩ ?_
  change (l.house t).elim _ _ at b
  cases e : l.house t <;> rw [e] at b
  · exact b ▸ .nil
  · exact List.forall₂_map_left_iff.2 (List.Forall₂.imp (fun _ _ b => ⟨_, le, b⟩) b)
variable (h : Lodges l x n) (ok : x.layout.Ok) (cards : x.layout.cards = c)
include h ok cards
theorem wp [Judge] {s : State} (fine : s.Fine) (owed : H → F) : let ps := linesOf x y taken
    wp (weightsOnRows.V y.grams.flatten (x.tables.zip (y.chained.zipWith (· :: ·.map (·.z)) taken.unzip.1)) x.rows) s fun w s' =>
      let ss := rowSummands w.1.toArrV w.2.1 w.2.2
      let Y i := rowOperands (fun k => (gramIn x l (σ i) (D i) k).1) (fun k => (gramIn x l (σ i) (D i) k).2) (ps.map (Line.valued x l v σ D)) i
      (∃ d : H → F, TookRows μ s s' (fun h => ∑ i ∈ range ss.length, ss[i]!.value (Y h i) - d h) ∧ (∀ h, DiagonalIn x l (σ h) (D h) → d h = 0) ∧
        (Sure → (∀ h, owed h + d h = 0) → ∀ h, owed h = 0 ∧ DiagonalIn x l (σ h) (D h))) ∧
      ∀ rounds point g t zs, List.Forall₂ (fun s => IsLeft (Summand.placed.V s rounds) point) ss (g :: t :: zs) → ∀ i,
        let two := twoOf g t zs; let all := termsIn x l v two ps; let X := x.wide l (σ i) (D i) true
        (two.a.shape = [x.rows] ∧ two.b.shape = [x.rows] ∧ two.onValues.length = ps.length ∧ ∀ g ∈ guests l two ps, g.Ok x l) ∧
        ∑ j ∈ range ss.length, (g :: t :: zs)[j]!.owed ss[j]! (Y i j) = x.layout.Q all X (two.a [·]) (two.b [·]) + x.layout.l all X (two.a [·]) := by
  intro ps
  have flat i := List.rel_flatten (List.forall₂_map_left_iff.2 (m.squares ok i))
  simp only [← List.flatMap_def] at flat
  have size (s : Sides) (E : Wide F) t : (gramsOf x l s E t).length = (gramsOf x l default 0 t).length := by
    unfold gramsOf; cases l.house t <;> simp
  have i₀ := Classical.arbitrary H
  have lens : y.grams.map (·.length) = x.tables.map fun t => (gramsOf x l default 0 t).length := by
    have := m.squares ok i₀; revert this; generalize y.grams = Gs; generalize x.tables = ts; intro this
    induction this with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, List.map_cons, ih, ← a.length_eq, size]
  have diag i : (∀ k < y.grams.flatten.length, ∀ j < x.rows, (gramIn x l (σ i) (D i) k).2 j = (gramIn x l (σ i) (D i) k).1 j j) ↔ DiagonalIn x l (σ i) (D i) := by
    rw [← (flat i).length_eq, DiagonalIn, ← List.forall_mem_flatMap, List.forall_mem_iff_forall_getElem]
    exact forall₂_congr fun k lt => by rw [gramIn, List.getD_eq_getElem _ _ lt]
  rw [← m.bare]
  refine wp_mono (wp_weightsOnRows (μ := μ) (fun i k => (gramIn x l (σ i) (D i) k).1) (fun i k => (gramIn x l (σ i) (D i) k).2) owed fine ok.rows
    (List.forall_mem_map.2 fun p u => ?_) fun G u => ?_) ?_
  · obtain ⟨a, b⟩ := m.each u
    obtain ⟨-, mean, zero⟩ := (List.forall₂_iff_zip.1 m.took).2 a p.chain p.gram; obtain ⟨shape, chain⟩ := (List.forall₂_iff_zip.1 m.chained).2 b
    obtain ⟨-, -, rows, J1, -, J2, R⟩ := ok.each _ (List.mem_map_of_mem (List.of_mem_zip a).1)
    refine ⟨rows, fun z u => ?_⟩
    obtain ⟨k, lt, rfl⟩ := List.mem_mapIdx.1 u
    obtain _ | k := k
    · refine ⟨_, _, shape, .inl ⟨rfl, rfl⟩, fun i j => (chain i j).trans (if_ctx_congr .rfl (fun b => ?_) fun _ => rfl)⟩
      rw [List.getElem_cons_zero, shape] at b; obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨b, _ | _⟩⟩⟩⟩ := b
      simp [show Table.rows.V (Line.valued x l v σ D p).1.toTable = p.t.slab.rows from rfl, two_digits b, show p.share x l (σ i) (D i) 0 = 0 from zero i]
    · simpa using! (mean k _ (List.getElem?_eq_getElem (by simpa using lt))).2
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 u)
    have at' i := (flat i).get ((flat i).length_eq ▸ lt) lt
    simp only [List.get_eq_getElem, e] at at'
    obtain ⟨k, le, shape, -⟩ := at' i₀
    exact ⟨k, le, shape, fun i => by rw [gramIn, List.getD_eq_getElem _ _ ((flat i).length_eq ▸ lt)]; exact (at' i).choose_spec.2.2⟩
  rintro w s' ⟨a, b, d, e, took, f, g⟩
  simp only [diag] at f g
  refine ⟨⟨e, took.congr fun h => by rw [rows_value a b d], f, g⟩, fun _ _ _ _ _ left => rows_with h ok cards m.tables
    (fun p u => ((List.forall₂_iff_zip.1 m.took).2 (m.each u).1 p.chain p.gram).1) ?_ (by rw [List.length_flatten, List.length_flatMap, ← lens]) a b d left⟩
  exact lens ▸ List.ext_getElem (by simp [ps, lines, m.sizes]) (by simp [ps, lines])
end MeansIn
section
variable {L : Layout} {f : Folded.V} (ofQ ofL : F) (lanes : Reduced.V)
def Guest.veil (g : Guest) (L : Layout) (f : Folded.V) (two : TwoRows.V) (p u : Row F) : F :=
  Reduced.coef.V lanes 0 * g.form L f ofL (ofQ * two.onSquares g.k) (ofL * two.onTotals g.k) p u
/-- The masked term of a guest. -/
def Guest.Veils (g : Guest) (x : Stage.V) (f : Folded.V) (two : TwoRows.V) (e : Veiled.V) : Prop := e.bit = g.y.toTenancy.bit ∧ e.side = g.y.toTenancy.side ∧
  e.upTo = (x.numbers / block + g.t.first / block + Table.chunks.V g.t.toTable * Table.blocks.V g.t.toTable) * (block / c) ∧
  ∀ p u, e.form p u = g.veil ofQ ofL lanes x.layout f two (x.layout.row p) (x.layout.row u)
theorem wp_weighIn [Judge] (h : Lodges l x n) (ok : x.layout.Ok) (cards : x.layout.cards = c) (lies : Lies x.layout f) (tables : f.tables = x.tables)
    (start : ∀ y card side b i, f.u.entry y [card, side, b, i] = x.layout.start y [card, side, b, i]) (rows : f.lambda.shape = [x.rows])
    (onLane : ∀ high < 4, ∀ low < 8, f.onLane [8 * high + low] = Reduced.eq.V lanes 0 high * Reduced.eq.V lanes 1 low) (whole : l.houses ≠ [] → l.s.entry = id)
    (fine : s.Fine) {hurried : List ℕ} (qs : List (Line × Reduced.V)) (each : ∀ q ∈ qs, q.1.t ∈ x.tables ∧ ∀ g ∈ Line.guests l q, g.Ok x l) :
    wp ((qs.map fun q => (q.1.t, q.1.cs, q.2, q.1.gram)).flatMapM fun q =>
      Folded.weighGram.V f q.1 (Reduced.coef.V lanes 0 * (ofQ * two.onSquares q.2.2.2)) (Reduced.coef.V lanes 0 * (ofL * two.onTotals q.2.2.2)) >>= fun _ =>
      (l.house q.1).elim (pure []) fun X => ((X.tenants.zip q.2.1).zipIdx (q.2.2.2 + 1)).mapM fun p => V.require (decide (p.1.1.toTable.id ∉ hurried) = true) >>= fun _ =>
        House.fold.V X l.s q.1 p.1.1 p.1.2 q.2.2.1 f lanes ofL (ofQ * two.onSquares p.2) (ofL * two.onTotals p.2) >>= fun form => pure
          (⟨p.1.1.toTenancy.bit, p.1.1.toTenancy.side, (x.numbers / block + q.1.first / block + Table.chunks.V q.1.toTable * Table.blocks.V q.1.toTable) *
            (block / c), form⟩ : Veiled.V)) s fun out s' =>
      List.Forall₂ (Guest.Veils ofQ ofL lanes · x f two) (qs.flatMap (Line.guests l)) out ∧ Gains s s' fun μ => let u := x.layout.row (f.u.at μ)
        (qs.map fun q => Reduced.coef.V lanes 0 * (ofQ * two.onSquares q.1.gram) * x.layout.wide q.1.t.slab (u * u) +
          Reduced.coef.V lanes 0 * (ofL * two.onTotals q.1.gram) * x.layout.wide q.1.t.slab u).sum +
        ((qs.flatMap (Line.guests l)).map fun g => μ l.s.key [g.y.toTenancy.bit, g.y.toTenancy.other] *
          g.idle x.layout f ofL (ofQ * two.onSquares g.k) (ofL * two.onTotals g.k)).sum := by
  induction qs generalizing s with
  | nil => exact wp_pure ⟨.nil, (Gains.refl fine).congr fun _ => by simp⟩
  | cons q qs ih =>
    obtain ⟨⟨m, ok'⟩, each⟩ := List.forall_mem_cons.1 each
    rw [List.map_cons, List.flatMapM_cons]
    refine wp_bind (wp_then (wp_weighGram lies start (tables ▸ m) _ _ fine) fun _ s₁ g₁ => wp_mono (Q := fun out s₂ =>
      List.Forall₂ (Guest.Veils ofQ ofL lanes · x f two) (Line.guests l q) out ∧ Gains s₁ s₂ fun μ => ((Line.guests l q).map fun g =>
        μ l.s.key [g.y.toTenancy.bit, g.y.toTenancy.other] * g.idle x.layout f ofL (ofQ * two.onSquares g.k) (ofL * two.onTotals g.k)).sum) ?_
      fun _ s₂ ⟨a, g₂⟩ => wp_then (ih g₂.fine each) fun _ _ ⟨b, g₃⟩ => wp_pure ⟨List.rel_append a b, ((g₁.trans g₂).trans g₃).congr fun _ => by simp; ring⟩)
    unfold Line.guests at ok' ⊢
    cases e : l.house q.1.t <;> simp only [e, Option.elim] at ok' ⊢
    · exact wp_pure ⟨.nil, .refl g₁.fine⟩
    rename_i X
    obtain ⟨B, same⟩ := h.table ok m e
    have fine := g₁.fine
    generalize (X.tenants.zip q.1.cs).zipIdx _ = ps at ok' ⊢
    clear g₁
    induction ps generalizing s₁ with
    | nil => exact wp_pure ⟨.nil, .refl fine⟩
    | cons p ps ih =>
      obtain ⟨G, ok'⟩ := List.forall_mem_cons.1 ok'
      rw [List.mapM_cons]
      exact wp_bind (wp_bind (wp_require fun _ => wp_then (wp_houseFold (g := ⟨q.1.t, X, p.1.1, p.1.2, q.2, p.2⟩) fine lies cards (tables ▸ m) B G.guest.2.2 same
        G.count rows onLane (whole (List.ne_nil_of_mem (house_mem e).1)) _ _ _) fun _ s₂ ⟨a, g₂⟩ => wp_pure (wp_then (ih _ g₂.fine ok') fun _ _ ⟨b, g₃⟩ =>
          wp_pure ⟨.cons ⟨rfl, rfl, rfl, a⟩ b, (g₂.trans g₃).congr fun _ => by simp⟩)))
end
end Readable.Direct
