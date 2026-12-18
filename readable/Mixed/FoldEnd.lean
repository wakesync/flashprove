-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms on the fold, with tenants. -/
import Mixed.RowsIn
import Mixed.RootGrams
import Direct.HonestFoldParts
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] [Unclassed] {x : Stage.V} {l : Lodging.V} {n : ℕ} {σ : Sides} {D : Wide F} {v : ℕ → ℕ → F} {two : TwoRows.V} {ps : List Line} {f : Folded.V}
  {ofQ ofL : F} {lanes : Reduced.V}
local notation "c" => cardCount
theorem parts_mem (tables : ps.map (·.t) = x.tables) : ∀ y ∈ partsOf v two ps, y.t ∈ x.layout.tables :=
  List.forall_mem_map.2 fun _ m => List.mem_map_of_mem (tables ▸ List.mem_map_of_mem (List.of_mem_zip m).1)
theorem parts_tables (tables : ps.map (·.t) = x.tables) (len : two.onValues.length = ps.length) : (partsOf v two ps).map (·.t) = x.layout.tables := by
  rw [show x.layout.tables = x.tables.map (·.slab) from rfl, ← tables]
  conv_rhs => rw [← List.map_fst_zip len.ge]
  simp only [partsOf, List.map_map]; rfl
theorem parts_chunks {L : Layout} (k a : F) (p) : ((ps.zip two.onValues).map fun q => (q.1.t, q.1.zs, q.2)).map (fun q => (L.chunk k a p (parted 0 0 0 q), (parted 0 0 0 q).onChain)) =
    (partsOf v two ps).map fun y => (L.chunk k a p y, y.onChain) := by simp only [partsOf, List.map_map]; rfl
variable (h : Lodges l x n) (ok : x.layout.Ok) (cards : x.layout.cards = c) (tables : ps.map (·.t) = x.tables) (G : ∀ g ∈ guests l two ps, g.Ok x l)
include h ok cards tables G
/-- The idle parts leave ahead of the lanes. -/
theorem idle_in : let L := x.layout; let all := termsIn x l v two ps; let a := (f.lambda [·])
    ofQ * L.Q all (x.wide l σ D true) a a + ofL * L.l all (x.wide l σ D true) a = ofQ * L.Q all (x.wide l σ D false) a a + ofL * L.l all (x.wide l σ D false) a +
      ((guests l two ps).map fun g => σ.val g.y.toTenancy.bit g.y.toTenancy.other * g.idle L f ofL (ofQ * two.onSquares g.k) (ofL * two.onTotals g.k)).sum := by
  intro L all a
  have low b := Layout.forms_congr (L := L) (X := D) (X' := x.wide l σ D b) ok (List.forall_mem_map.2 (parts_mem (v := v) (two := two) tables)) wide_low a a
  simp only [all, termsIn, Layout.Q_append, Layout.l_append, (low _).1, (low _).2]
  rw [Layout.Q_sum (List.map _ (guests ..)), Layout.l_sum (List.map _ (guests ..)), Layout.Q_sum (List.map _ (guests ..)), Layout.l_sum (List.map _ (guests ..))]
  generalize guests l two ps = gs at G
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨u, G⟩ := List.forall_mem_cons.1 G
    have := u.parts (σ := σ) (D := D) (f := f) (two := two) h ok cards ofQ ofL
    simp only [List.map_cons, List.sum_cons]; linear_combination ih G + this
/-- **The terms on the fold move to u**, openly or under masks. -/
theorem moved_in {U : Row F} (absent : x.layout.Absent U) (total : ∑ i ∈ range x.layout.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1)
    (is : ∀ s < x.layout.sides, ∀ i < x.layout.numbers, U s i = f.of x.layout D s i) : let L := x.layout; let k := Reduced.coef.V lanes 0
    k * L.folded (termsIn x l v two ps) ofQ ofL (f.onCard [·]) (f.onLane [·]) (f.of L (x.wide l σ D false)) =
    (((ps.zip two.onValues).map fun q => (q.1.t, q.1.zs, q.2)).map fun q => L.places q.1.slab fun side j1 j2 a =>
      L.chunk k ofL (f.onCard [·]) (parted 0 0 0 q) side j1 j2 * Layout.lanes (f.onLane [·]) (parted 0 0 0 q).rest a * U side (q.1.slab.number j1 j2 a)).sum +
    ((ps.zip two.onValues).map fun q => k * (ofQ * two.onSquares q.1.gram) * L.wide q.1.t.slab (U * U) + k * (ofL * two.onTotals q.1.gram) * L.wide q.1.t.slab U).sum +
    L.dot (L.chainWeights k ofL (f.onCard [·]) (f.onLane [·]) v (partsOf v two ps)) U +
    ((guests l two ps).map fun g => σ.val g.y.toTenancy.bit g.y.toTenancy.side * g.veil ofQ ofL lanes L f two (U * U) U).sum := by
  intro L k
  rw [termsIn, Layout.folded_append, mul_add, folded_congr (g := U) ok (List.forall_mem_map.2 fun y m => ⟨_, parts_mem tables y m, .refl⟩) fun s a i b => .trans (by
    simp only [Folded.V.of, Layout.fold, Layout.onRows, Finset.sum_apply, Pi.smul_apply, wide_low _ _ _ _ i b]; rfl) (is s a i b).symm]
  refine congrArg₂ _ ((Layout.weighed ok k ofQ ofL absent total.1 total.2 fun y m => ⟨parts_mem tables y m, ?_⟩).symm.trans (congrArg (· + _) ?_)) ?_
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 m; exact fun _ _ _ _ => rfl
  · simp only [partsOf, List.map_map, ← List.sum_map_add]; rfl
  rw [Layout.folded_sum, List.map_map, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun g m => by rw [Function.comp, (G g m).folded h ok cards ofQ ofL total is, Guest.veil]; ring)
omit tables
variable {out : List Veiled.V} (V : List.Forall₂ (Guest.Veils ofQ ofL lanes · x f two) (guests l two ps) out)
include V
omit h ok cards G in
theorem veil_sum (lies : Lies x.layout f) (μ) {e} : Lodging.V.veil { l with onU := out.reverse, veiled := e } σ f.u μ = let U := x.layout.row (f.u.at μ)
    ((guests l two ps).map fun g => σ.val g.y.toTenancy.bit g.y.toTenancy.side * g.veil ofQ ofL lanes x.layout f two (U * U) U).sum := by
  simp only [Lodging.V.veil, List.map_reverse, List.sum_reverse, ← lies.square]
  generalize guests l two ps = gs at V
  induction V with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, ih, a.1, a.2.1, a.2.2.2]
/-- The masked terms are as the next opening needs them. -/
theorem veils_read (lies : Lies x.layout f) (sides : x.layout.sides = 2) (start : ∀ y card side b i, f.u.entry y [card, side, b, i] = x.layout.start y [card, side, b, i]) :
    ∀ e ∈ out.reverse, e.bit ∈ l.all.map (·.toTenancy.bit) ∧ e.side < 2 ∧ (IsLinearMap F fun p : Values × Values => e.form (f.u.entry p.1) (f.u.entry p.2)) ∧
    ∀ y y' z z' : Values, (∀ card < c, ∀ i < e.upTo, y [card, i] = y' [card, i]) → (∀ card < c, ∀ i < f.u.shape.tail.prod, z [card, i] = z' [card, i]) →
      e.form (f.u.entry y) (f.u.entry z) = e.form (f.u.entry y') (f.u.entry z') := by
  intro e m
  obtain ⟨g, u, bit, side, upTo, form⟩ : ∃ g ∈ guests l two ps, g.Veils ofQ ofL lanes x f two e := by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 m)
    exact ⟨_, List.getElem_mem (V.length_eq ▸ lt), V.get (V.length_eq ▸ lt) lt⟩
  obtain ⟨⟨t, X, its⟩, -⟩ := G g u; obtain ⟨B, same⟩ := h.table ok t X
  obtain ⟨φ, picks⟩ := lies.picks
  refine ⟨bit ▸ List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, (house_mem X).1, its⟩), side ▸ (B.each _ its).2.1, ?_, fun y y' z z' a b => ?_⟩
  · simp only [form, Guest.veil, Guest.form, Layout.row, picks]
    refine ⟨fun _ _ => ?_, fun _ _ => ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_sum _ _ (Reduced.coef.V _ _), mul_sum (range _) (fun _ => ∑ _ ∈ _, _), ← sum_add_distrib]
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · generalize Reduced.coef.V _ _ = k; simp only [mul_sum (range _) (fun _ => k * _), mul_sum (range _) (fun _ => ∑ _ ∈ _, _)]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [form, Guest.veil, Guest.form]
  refine congrArg _ (sum_congr rfl fun s u₀ => sum_congr rfl fun j1 u₁ => sum_congr rfl fun j2 u₂ => sum_congr rfl fun i u₃ => ?_)
  rw [mem_range] at *
  have has : x.layout.Has g.t.slab (House.V.page g.y j1 j2) 0 (g.X.place g.y i) := ⟨List.mem_map_of_mem t, (B.page_lt its u₁ u₂).trans_eq (congrArg (·.J1) same.symm),
    one_pos.trans_eq (B.sizes.1.symm.trans (congrArg (·.J2) same.symm)), (B.place_lt its u₃).trans_eq (congrArg (·.A) same.symm)⟩
  obtain ⟨_ | ⟨b₀, _ | ⟨-, _ | ⟨b₂, _ | ⟨b₃, -⟩⟩⟩⟩, -⟩ := Layout.row_box ok u₀ (ok.has_lt has)
  have lt := (Slab.number_lt has.2.1 has.2.2.1 (has.2.2.2.trans_le Slab.le_blocks)).2
  have first := (ok.each _ has.1).1
  change g.number j1 j2 i < _ at lt; change g.number j1 j2 i / 512 < _ at b₂
  simp only [Layout.row, start, Layout.start, List.getD_cons_zero, List.getD_cons_succ]
  rw [a _ (cards ▸ b₀), b _ (cards ▸ b₀)]
  · rw [lies.shape, List.tail_cons, show ∀ a b d : ℕ, [a, b, d].prod = a * b * d by simp [mul_assoc]]
    exact digits_lt (digits_lt u₀ b₂) b₃
  · rw [upTo, ← cards]
    refine digits_lt ?_ b₃
    have := Nat.mul_le_mul_left (x.layout.numbers / 512) (show s ≤ 1 by omega)
    change _ < x.layout.numbers / 512 + g.t.slab.first / 512 + g.t.slab.J1 * g.t.slab.J2 * g.t.slab.blocks
    rw [Slab.span] at lt; omega
omit h ok cards G V
/-- The number that stands for the masked terms. -/
theorem wp_veil [Judge] {s : State} (fine : s.Fine) (even : ∀ k ∈ s.pending, Even k) :
    wp ((l.houses.take 1).mapM fun _ => newSecret.V [] >>= fun x => Direct.V.claim x (· []) 1 >>= fun _ => pure x) s fun vs s' => ∃ δ, Gains s s' δ ∧
      vs.head?.elim (l.houses = [] ∧ δ = 0) fun e => l.houses ≠ [] ∧ e.Own s' [] ∧ ¬s.Fixed e.key ∧ ∀ μ, δ μ = μ e.key [] := by
  cases e : l.houses
  · exact wp_pure ⟨0, .refl fine, rfl, rfl⟩
  simp only [List.take_succ_cons, List.take_zero, List.mapM_cons, List.mapM_nil]
  refine wp_bind (wp_then (wp_newSecret fine) fun x s₁ ⟨g, shape, whole, odd, low, _⟩ => wp_then (wp_claim g.fine (by rw [whole]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
    fun _ s₂ ⟨g', fixed⟩ => wp_pure (wp_bind (wp_pure (wp_pure ⟨_, g.trans g', nofun, ⟨Nat.odd_iff.2 odd, fixed, whole, shape⟩, fun m => m.1.not_ge low, fun μ => ?_⟩))))
  simp [SecretV.at, whole]
/-- What s says at a tenant's bit. -/
theorem _root_.Readable.Lodging.V.Keys.other {μ u s g} (k : l.Keys σ μ u s) (owed : l.owed = l.all.map (·.toTenancy.bit)) (G : Guest.Ok x l g) :
    μ l.s.key [g.y.toTenancy.bit, g.y.toTenancy.other] = σ.val g.y.toTenancy.bit g.y.toTenancy.other := by
  have m : g.y.toTenancy.bit ∈ l.owed := owed ▸ List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, (house_mem G.guest.2.1).1, G.guest.2.2⟩)
  obtain ⟨own, box⟩ := k.sides (List.ne_nil_of_mem m)
  rw [box, own.2.2.2, if_pos (.cons (Nat.lt_succ_of_le (Ring.le_largest m)) (.cons (by unfold Tenancy.other; omega) .nil))]
  exact if_pos (min_le m)
end Readable.Direct
