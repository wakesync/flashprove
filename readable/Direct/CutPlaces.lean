-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Links of tables whose rows may be cut anew, in the words of the stage. -/
import Direct.CopiesPlaces
noncomputable section
namespace Readable
open Direct List
local notation "𝔽" => Direct.F
variable [Setting] {q : Queries.V} {link : Atom.V} {d : Queried.V} {t source : Grid.V} {σ : List ℕ → List ℕ} {θ ρ : Tabs 𝔽} {η : Place}
  {y z : Ruled.V} {c : Copy.V} {A : Axes} {honest : Bool}
/-- The source's j1, a and j2 at the copy's place of number x. -/
def Queries.V.under (q : Queries.V) (d : Queried.V) (card x : ℕ) : List ℕ :=
  let G := ceilDiv d.table.toTable.A q.g; let j1 := x / G / d.table.toTable.J2; let j2 := x / G % d.table.toTable.J2
  [j1, q.picked d.table (card / (Setting.parameters.cards / q.sides)) j1 j2 (x % G), j2]
open Classical in
theorem at_abreast {k} : t.at θ η k = θ t.table.id [η t.card, if t.Abreast then index t.j1 η % t.table.J1 else index t.j1 η, index t.along η,
    (if t.Abreast then t.table.width * (index t.j1 η / t.table.J1) else Table.rows.V t.table * (index (t.j2 ++ t.slots) η / t.table.slots) +
      t.table.width * (index (t.j2 ++ t.slots) η % t.table.slots)) + k, index t.lanes η] := by
  have e := flat_map (A := t.j2 ++ t.slots) (η := η) (t.lanes.map η)
  simp only [map_append, append_assoc] at e
  simp [Grid.V.at, Grid.V.bit, Grid.axes.V, Grid.place.V, flat_map, flat_map', add_comm 1, add_right_comm _ 1, ← drop_drop, e]
/-- What counts as the source's place. -/
def Grid.V.far (source : Grid.V) : Axes := Grid.place.V source ++ source.apart
/-- The source's axes are at the place that the copy's hold. -/
def Linked (q : Queries.V) (d : Queried.V) (t source : Grid.V) (η : Place) : Prop := let z := index (source.j2 ++ source.apart) η
  [index source.j1 η, index source.along η, z / source.abreast] = q.under d (η t.card) (index ((Grid.place.V t).drop source.lead) η) ∧
  index (t.j1.take source.lead) η = z % source.abreast
abbrev Grid.V.cleared (t : Grid.V) : Grid.V := { t with table.coded := [], table.aside := false }
namespace CutLinks
variable (L : CutLinks q link d t source)
include L
theorem rest : (Grid.place.V t).drop source.lead = t.j1.drop source.lead ++ t.along := by
  rw [Grid.place.V, L.same.2.2.2.1, append_nil, drop_append_of_le_length L.lead.2.le]
theorem seat : t.seat = t.card :: (t.j1.take source.lead ++ (Grid.place.V t).drop source.lead) := by
  rw [L.rest, ← append_assoc, take_append_drop, Grid.V.seat, Grid.place.V, L.same.2.2.2.1, append_nil]
theorem apart : (t.seat ++ source.far).Nodup ∧ ∀ v ∈ t.seat ++ source.far, 0 < v.size ∧ v.masks = [] :=
  have F := L.good.fine; ⟨L.axes ▸ F.nodup, fun v m => F.axes v (L.axes ▸ m)⟩
/-- **The link** leads from each seat of the copy to one place σ of the source. -/
theorem leads (g0 : 0 < q.g) (wide : d.table.toTable.A = volume source.along) : ∃ σ : List ℕ → List ℕ, (∀ x, OnAxes x t.seat → OnAxes (σ x) source.far) ∧
    (∀ θ x y, OnAxes x t.seat → OnAxes y source.far → link.val θ (x ++ y) = if y = σ x then 1 else 0) ∧
    ∀ η, InRange η → (source.far.map η = σ (t.seat.map η) ↔ Linked q d t source η) := by
  obtain ⟨n, pos⟩ := L.apart; have val := L.val; have seat := L.seat; have lead := L.lead.1
  have sized := And.intro L.sized.1 (And.intro wide L.sized.2.2)
  have flat3 : [source.j1, source.along, source.j2 ++ source.apart].flatten = source.far := by simp [Grid.place.V, Grid.V.far]
  have whole : ceilDiv d.table.toTable.A q.g = volume source.along / q.g := by
    obtain ⟨k, e⟩ := L.whole; rw [wide, e, ceilDiv, Nat.add_sub_assoc g0, Nat.mul_add_div g0, Nat.div_eq_of_lt (by omega), Nat.mul_div_cancel_left _ g0]; rfl
  have room : volume ((Grid.place.V t).drop source.lead) = _ := .trans (by rw [L.rest, volume_append, L.copy.1, L.copy.2.1]) L.copy.2.2
  unfold Linked
  generalize t.j1.take source.lead = S, (Grid.place.V t).drop source.lead = T, source.j2 ++ source.apart = Z, source.abreast = m at *
  have on {η A} (r : InRange η) (a : A ⊆ t.seat ++ source.far) : OnAxes (A.map η) A ∧ index A η < volume A :=
    have p v (m : v ∈ A) := (pos v (a m)).1; ⟨onAxes_map r p, index_lt r (volume_pos p)⟩
  have sub : S ⊆ t.seat ++ source.far ∧ T ⊆ t.seat ++ source.far ∧ source.j1 ⊆ t.seat ++ source.far ∧ source.along ⊆ t.seat ++ source.far ∧
    Z ⊆ t.seat ++ source.far := by simp +contextual [seat, ← flat3, subset_def]
  let b (x : List ℕ) := let u := q.under d (x.headD 0) (flat.V T (x.drop (S.length + 1))); [u[0]!, u[1]!, m * u[2]! + flat.V S x.tail]
  have read η : b (t.seat.map η) = let u := q.under d (η t.card) (index T η); [u[0]!, u[1]!, m * u[2]! + index S η] := by
    simp only [b, seat, map_cons, map_append, headD_cons, tail_cons, drop_succ_cons, drop_left' (length_map _), flat_map, flat_map']
  have pick x (h : OnAxes x t.seat) : ∃ ξ, InRange ξ ∧ [source.j1, source.along, Z].map (index · ξ) = b x := by
    obtain ⟨η, r, rfl⟩ := h.exists n.of_append_left
    have low := room ▸ (on r sub.2.1).2; have a := Nat.div_lt_of_lt_mul (mul_comm _ (_ / q.g) ▸ low)
    refine read η ▸ exists_indices (flat3 ▸ n.of_append_right) (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
    · exact Nat.div_lt_of_lt_mul (whole ▸ mul_comm _ d.table.toTable.J2 ▸ a)
    · exact sized.2.1 ▸ (pickIn_lt g0 (Nat.mod_lt _ (whole ▸ Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt low))) _).1
    · exact (digits_lt (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a))) (lead ▸ (on r sub.1).2)).trans_eq ((mul_comm ..).trans sized.2.2)
  choose! ξ r e using pick
  have iff η (s : InRange η) : source.far.map η = source.far.map (ξ (t.seat.map η)) ↔ [index source.j1 η, index source.along η, index Z η / m] =
      q.under d (η t.card) (index T η) ∧ index S η = index Z η % m := by
    have h := (on s (subset_append_left ..)).1
    refine .trans (b := [source.j1, source.along, Z].map (index · η) = b (t.seat.map η)) ?_ ?_
    · rw [← e _ h, map_inj_left, ← flat3]
      exact ⟨fun u => map_congr_left fun A a => index_congr fun v m => u v (mem_flatten.2 ⟨A, a, m⟩),
        indices_inj (fun v m => (pos v (mem_append_right _ (flat3 ▸ m))).1) s (r _ h)⟩
    simp only [read, Queries.V.under, map_cons, map_nil, cons.injEq, and_true, getElem!_cons_zero, getElem!_cons_succ, eq_comm (a := index Z η),
      digits_iff (lead ▸ (on s sub.1).2), eq_comm (a := index Z η / m), and_assoc, and_comm (a := index S η = _)]
  refine ⟨fun x => source.far.map (ξ x), fun x h => (on (r x h) (subset_append_right ..)).1, fun θ x w h k => ?_, iff⟩
  obtain ⟨η, s, u⟩ := OnAxes.exists (A := t.seat ++ source.far) (by rw [OnAxes, sizes, map_append]; exact rel_append h k) n
  obtain ⟨rfl, rfl⟩ := append_inj (map_append.symm.trans u) (by simpa [sizes] using h.length_eq.symm)
  have := val θ _ (s _ (pos _ (.head _)).1) _ _ _ _ _ (on s sub.1).1 (on s sub.2.1).1 (on s sub.2.2.1).1 (on s sub.2.2.2.1).1 (on s sub.2.2.2.2).1
  rw [if_congr (iff η s) rfl rfl]
  refine .trans (by simp [seat, ← flat3]) (this.trans (if_congr ?_ rfl rfl))
  have := Nat.mul_le_mul_left q.g (Nat.succ_le_of_lt (Nat.mod_lt (index T η) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (room ▸ (on s sub.2.1).2)))))
  rw [Nat.mul_div_cancel' L.whole, Nat.mul_succ] at this
  simp only [Queries.V.under, whole, cons.injEq, and_true, flat_map', L.cards, L.sides, offset_eq, Queries.V.picked, Layout.picked, pickIn,
    show d.table.slab.J2 = d.table.toTable.J2 from rfl, show d.table.slab.A = _ from sized.2.1, Nat.div_add_mod, min_eq_left (Nat.le_sub_of_add_le' this),
    Nat.mod_mod, digits_iff (Nat.div_lt_of_lt_mul (sized.2.2 ▸ (on s sub.2.2.2.2).2))]
  tauto
variable (G : source.cleared.Good)
include G
theorem bare : ∀ v ∈ Grid.axes.V t, 0 < v.size ∧ v.masks = [] := fun v m => by
  simp only [Grid.axes.V, append_assoc, mem_append, L.same.2.2.1] at m
  exact m.elim (fun m => L.apart.2 v (mem_append_left _ m)) fun m =>
    have k : v ∈ Grid.axes.V source := by simp only [Grid.axes.V, mem_append, ← L.same.2.1]; tauto
    ⟨G.axes.2.2 v k, (G.axes.2.1 v k).2⟩
variable {tables stage} (O : c.Of tables q.g stage) (table : t.table = c.whole) (its : c.source = some source.table)
include O table its
theorem slots : c.whole.slots = source.abreast * volume t.slots ∧ (source.abreast = 1 ∨ t.slots = []) := by
  have := L.same.2.1; rw [(O.own _ its).2.2.1]; unfold Grid.V.abreast Grid.V.apart at *; split at this <;> simp_all
/-- The groups of the copy's axes: card, j1, a, slot and lane. -/
def groups (t source : Grid.V) : List Axes := [[t.card], t.j1.drop source.lead, t.along, t.j1.take source.lead ++ t.slots, t.lanes]
theorem volumes : (groups t source).map volume = [Setting.parameters.cards, c.whole.J1, c.whole.A, c.whole.slots, 32] ∧
    (groups t source).flatten.Perm (Grid.axes.V t) := ⟨by simp [groups, L.cards, L.copy.1, L.copy.2.1, table, L.lead.1, (L.slots G O table its).1, L.same.2.2.1, G.lanes],
  perm_iff_count.2 fun v => by rw [show Grid.axes.V t = t.seat ++ t.slots ++ t.lanes from rfl, L.seat, L.rest]; simp [groups, count_cons]; omega⟩
theorem low (r : InRange η) : η t.card < Setting.parameters.cards ∧ index (t.j1.drop source.lead) η < c.whole.J1 ∧ index t.along η < c.whole.A ∧
    index (t.j1.take source.lead ++ t.slots) η < c.whole.slots ∧ index t.lanes η < 32 := by
  obtain ⟨v, p⟩ := L.volumes G O table its
  have (A) (m : A ∈ groups t source) := index_lt r (volume_pos fun v k => (L.bare G v (p.subset (mem_flatten.2 ⟨A, m, k⟩))).1)
  simp only [groups, map_cons, cons.injEq, forall_mem_cons] at v this; simpa only [v, index_one, not_mem_nil, false_imp_iff, implies_true, and_true] using this
theorem at_eq (r : InRange η) (k) : t.at θ η k = c.whole.slab.entry θ (η t.card) (index (t.j1.drop source.lead) η) (index t.along η) 0
    (c.whole.width * index (t.j1.take source.lead ++ t.slots) η + k) (index t.lanes η) := by
  obtain ⟨-, a, -, b, -⟩ := L.low G O table its r; obtain ⟨slots, one⟩ := L.slots G O table its
  have j1 : index t.j1 η = c.whole.J1 * index (t.j1.take source.lead) η + index (t.j1.drop source.lead) η := by
    rw [← table, ← L.copy.1, ← index_append, take_append_drop]
  have J1 : volume t.j1 = source.abreast * c.whole.J1 := by rw [← table, ← L.copy.1, ← L.lead.1, ← volume_append, take_append_drop]
  have := index_lt r (L.lead.1 ▸ Nat.pos_of_mul_pos_right (slots ▸ O.pos.2.2.1) : 0 < volume (t.j1.take source.lead))
  rw [at_abreast, j1, L.same.2.2.2.1, nil_append, table, Grid.V.Abreast, table, J1, slots]; rw [L.lead.1] at this
  by_cases e : source.abreast = 1
  · rw [index_append, show index (t.j1.take _) η = 0 by omega] at b ⊢
    simp only [e, slots, one_mul, mul_zero, zero_add] at b ⊢; simp [Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, Slab.entry, Table.V.slab]
  · simp [one.resolve_left e, e, O.pos.1, show 1 < source.abreast by omega, two_digits a, Slab.entry, Table.V.slab, Nat.mod_eq_of_lt a]
theorem onto {card j1 a slot lane is} {gs : List Axes} (h : card < Setting.parameters.cards ∧ j1 < c.whole.J1 ∧ a < c.whole.A ∧ slot < c.whole.slots ∧ lane < 32)
    (far : gs.flatten <+ source.far) (more : Forall₂ (fun A i => i < volume A) gs is) :
    ∃ η, InRange η ∧ (groups t source).map (index · η) = [card, j1, a, slot, lane] ∧ gs.map (index · η) = is := by
  obtain ⟨v, p⟩ := L.volumes G O table its
  obtain ⟨η, r, e⟩ := exists_indices (gs := groups t source ++ gs) (is := [card, j1, a, slot, lane] ++ is) (by
    rw [flatten_append]; refine (far.append_left _).nodup ((p.append_right _).nodup_iff.2 (nodup_iff_count_le_one.2 fun v => ?_))
    have a := nodup_iff_count_le_one.1 L.apart.1 v; have b := nodup_iff_count_le_one.1 L.proper.1 v; have e := nodup_iff_count_le_one.1 (show (Grid.axes.V source).Nodup from G.axes.1) v
    simp only [Grid.axes.V, Grid.V.far, Grid.V.seat, count_append, count_cons, ← L.same.2.1, L.same.2.2.1] at a b e ⊢; omega)
    (rel_append ((forall₂_map_left_iff (f := volume) (R := (· > ·))).1 (by simpa [v] using h)) more)
  exact ⟨η, r, append_inj (map_append.symm.trans e) rfl⟩
/-- What holds of all entries of the copy, in the stage's words. -/
theorem columns {Q : (ℕ → 𝔽) → Prop} : (∀ η, InRange η → Q (t.at θ η)) ↔ ∀ j1 < c.whole.J1, c.whole.liveAt j1 = 1 → ∀ a < c.whole.A, ∀ card < Setting.parameters.cards,
    ∀ lane < 32, ∀ slot < c.whole.slots, Q fun k => c.whole.slab.entry θ card j1 a 0 (c.whole.width * slot + k) lane := by
  simp only [Table.V.liveAt, O.whole.2.2.1, Option.elim, forall_const]
  refine ⟨fun h _ a _ b _ e _ f _ g => ?_, fun h η r => let ⟨a, b, e, f, g⟩ := L.low G O table its r; funext (L.at_eq G O table its r) ▸ h _ b _ e _ a _ g _ f⟩
  obtain ⟨η, r, v, -⟩ := L.onto G O table its (gs := []) ⟨e, a, b, g, f⟩ (nil_sublist _) .nil
  simp only [groups, map_cons, index_one, cons.injEq] at v; simpa only [funext (L.at_eq G O table its r), v] using h η r
theorem narrow : c.Narrow source.table θ ↔ ∀ η, InRange η →
    (∀ k < source.table.width, Bit (t.at θ η k)) ∧ ∀ rule ∈ source.table.rules, ruleAt rule source.table.width (t.at θ η) = 0 :=
  (L.columns G O table its (Q := fun x => (∀ k < source.table.width, Bit (x k)) ∧ ∀ rule ∈ source.table.rules, ruleAt rule source.table.width x = 0)).symm
/-- **The copy repeats its source** if their entries agree at linked places. With Copy.V.Of.is_iff this reads Copy.V.Is. -/
theorem repeats (g0 : 0 < q.g) (one : c.queried = [d]) : c.Repeats q θ ρ ↔
    ∀ η, InRange η → Linked q d t source η → ∀ k < source.table.width, t.at θ η k = source.at ρ η k := by
  obtain ⟨same, -, slots, -⟩ := O.own _ its
  replace same : d.table.toTable = source.table := by simpa [one] using same
  have first : d.first = 0 := by
    obtain ⟨_ | ⟨a, l⟩, -, n, e⟩ := O.queried; · cases n rfl
    rw [one, queriedOf_eq] at e; rw [(cons.inj e).1]
  have cut := (L.slots G O table its).1
  have place η : index ((Grid.place.V t).drop source.lead) η = c.whole.A * index (t.j1.drop source.lead) η + index t.along η := by
    rw [L.rest, index_append, L.copy.2.1, table]
  have at' η (r : InRange η) (h : Linked q d t source η) k : let b := q.under d (η t.card) (c.whole.A * index (t.j1.drop source.lead) η + index t.along η)
      source.at ρ η k = d.table.slab.entry ρ (η t.card) b[0]! b[1]! b[2]!
        (source.table.width * index (t.j1.take source.lead ++ t.slots) η + k) (index t.lanes η) := by
    have := (digits_iff (i := index (source.j2 ++ source.apart) η / source.abreast) (z := index (source.j2 ++ source.slots) η)
      (slots ▸ (L.low G O table its r).2.2.2.1)).1 (by
        rw [← L.same.2.1, ← append_assoc, index_append (B := t.slots), index_append (B := t.slots), h.2, ← slots, cut, ← add_assoc, mul_comm _ (volume _),
          mul_assoc, ← mul_add, Nat.div_add_mod])
    rw [← place, ← h.1, show source.at ρ η k = ρ source.table.id (source.spot η k) from (at_spot G.fair :), Grid.V.spot, ← this.1, ← this.2, ← L.same.1, ← L.same.2.2.1, Grid.V.rows, ← same]; exact rfl
  have back card {j1 j2 i} (e : j2 < d.table.toTable.J2) (f : i < ceilDiv d.table.toTable.A q.g) : q.under d card (d.place q.g j1 j2 i) =
      [j1, q.picked d.table (card / (Setting.parameters.cards / q.sides)) j1 j2 i, j2] := by
    simp only [Queries.V.under, Queried.V.place, first, zero_add, two_digits e, two_digits f]
  simp only [Copy.V.Repeats, one, forall_mem_singleton, same]
  refine ⟨fun h η r l k lt => ?_, fun h j1 b j2 e i f card a lane l slot s k lt => ?_⟩
  · obtain ⟨u, v, a, w, x⟩ := L.low G O table its r
    have n := Of.onto O (digits_lt v a)
    simp only [one, mem_singleton, exists_eq_left, Queried.V.All, not_forall, not_not] at n
    obtain ⟨j1, b, j2, e, i, f, n⟩ := n
    have := h j1 b j2 e i f _ u _ x _ (slots ▸ w) k lt
    rw [n, (two_digits a).1, (two_digits a).2] at this
    rw [L.at_eq G O table its r, at' η r l, ← n, back _ e f]; exact this
  · have x := (Of.mem O (one ▸ .head _)).2.2.2 j1 b j2 e i f
    have u : slot / volume t.slots < source.abreast := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← cut, slots])
    obtain ⟨η, r, v, w⟩ := L.onto G O table its (gs := [source.j1, source.along, source.j2 ++ source.apart])
      ⟨a, Nat.div_lt_of_lt_mul (mul_comm _ c.whole.A ▸ x), Nat.mod_lt (d.place q.g j1 j2 i) O.pos.2.1, slots ▸ s, l⟩ (by simp [Grid.V.far, Grid.place.V])
      (.cons (L.sized.1 ▸ b) <| .cons (b := q.picked d.table (card / (Setting.parameters.cards / q.sides)) j1 j2 i) ((pickIn_lt g0 f _).1.trans_eq ((congrArg (·.A) same).trans G.sizes.2.1)) <|
        .cons ((digits_lt e u).trans_eq ((mul_comm ..).trans L.sized.2.2)) .nil)
    simp only [groups, map_cons, index_one, cons.injEq] at v w
    have l : Linked q d t source η := by
      simp only [Linked, place, v, w, Nat.div_add_mod, back _ e f, two_digits u, true_and]
      exact ((digits_iff (index_lt r (Nat.pos_of_mul_pos_left (cut ▸ O.pos.2.2.1)))).1 (index_append.symm.trans v.2.2.2.1)).2
    have := h η r l k lt; rw [L.at_eq G O table its r, at' η r l] at this
    simp only [v, Nat.div_add_mod, back _ e f] at this; exact this
end CutLinks
end Readable
