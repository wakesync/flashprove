-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Links of the column queries lead from copies to their sources. -/
import Dyadic.Copied
import Dyadic.Queries
import Direct.CutPlaces
noncomputable section
namespace Readable.Direct.Dy
open List
local notation "φ" => Dya.into Direct.F
theorem Bit.toP {x} (h : Bit x) : Direct.Bit (φ x) := h.imp (by simp +contextual) (by simp +contextual)
theorem Bit.inj {x y} (h : Bit x) (g : Bit y) : φ x = φ y ↔ x = y := by
  obtain rfl | rfl := h <;> obtain rfl | rfl := g <;> simp
theorem map_ruleAt (rule w) (x : ℕ → Dya) : φ (ruleAt rule w x) = ruleAt rule w (φ ∘ x) := by
  simp [ruleAt, Form.at, map_list_sum, Function.comp_def]
theorem repeats_of_is [Setting] {q c stage s θ ρ} (O : Copy.V.Of c q.toFolded.tables q.g stage) (ok : q.Ok) (its : c.source = some s)
    (is : c.Is q θ ρ) : c.Repeats q θ ρ := fun d m j1 a j2 b i e k f lane l slot u p v => by
  obtain ⟨one, -, slots, le, -⟩ := O.own _ its
  obtain rfl : d.table.toTable = s := mem_singleton.1 (one ▸ mem_map_of_mem m)
  have fit := row_lt (le_roundUp (Nat.pos_of_mul_pos_left (ok.lies.ok.each _ (ok.lies.tables ▸ mem_map_of_mem (Of.mem O m).1)).2.2.2.2.2.2)) u v
  rw [is d m j1 a j2 b i e k f _ (row_lt (le_roundUp O.pos.2.2.2.2) (slots ▸ u) (v.trans_le le)) lane l, ok.lies.half, Copy.V.source', Copy.V.row, its]
  obtain lt | lt := le.lt_or_eq
  · simp [Option.filter, lt, two_digits (v.trans_le le), u, v]
  · simp only [Option.filter, ← lt, lt_irrefl, decide_false, Bool.false_eq_true, if_false, Option.elim]; exact if_pos fit
variable [Setting] [Bfloat] {y : Ruled.V}
theorem Links.lead_to {q link d t k tables stage} (L : Links q link d t y.toGrid) (g0 : 0 < q.g) (O : Copy.V.Of k tables q.g stage)
    (its : k.source = some y.toGrid.table) (one : k.queried = [d]) (whole : t.table = k.whole) (G : y.toGrid.Good) :
    ∃ far σ, Leads link t y.toGrid far σ ∧ ∀ θ, Tame θ → (k.Narrow y.toGrid.table (tabsP θ) ↔ ∀ η, InRange η → Narrow t y θ η) ∧ ∀ θ',
      (k.Repeats q (tabsP θ) (tabsP θ') ↔ ∀ η, Led t far σ η → ∀ j < y.toGrid.table.width, φ (t.at θ η j) = φ (y.toGrid.at θ' η j)) := by
  have G' : y.toGrid.toP.cleared.Good := { G with plain := ⟨G.plain.1, G.plain.2, rfl, rfl⟩ }
  obtain ⟨σ, range, val, iff⟩ := L.toP.leads g0 
    ((congrArg Table.V.A (show d.table.toTable = y.toGrid.table by simpa [one] using (O.own _ its).1)).trans G.sizes.2.1)
  obtain ⟨n, pos⟩ := L.toP.apart
  obtain ⟨far, e⟩ : ∃ far, far = Grid.place.V y.toGrid ++ y.toGrid.apart := ⟨_, rfl⟩
  rw [show y.toGrid.toP.far = far from e.symm, show t.toP.seat = t.seat from rfl] at range val iff n pos
  have axes : link.axes = t.seat ++ far := e ▸ L.axes
  have src : Grid.axes.V y.toGrid = t.card :: far ++ t.slots ++ t.lanes := by simp [e, Grid.axes.V, L.same.1, L.same.2.2.1, ← L.same.2.1]
  have P : Proper (t.card :: far ++ t.slots ++ t.lanes) := src ▸ G.axes
  have copy v (m : v ∈ t.seat ++ far ++ t.slots ++ t.lanes) : v ∈ Grid.place.V t ∨ v ∈ t.card :: far ++ t.slots ++ t.lanes := by
    simp only [Grid.V.seat, mem_append, mem_cons, cons_append] at m ⊢; tauto
  have own v (m : v ∈ Grid.place.V t) := pos v (mem_append_left _ (.tail _ m))
  have bare : Bare (t.seat ++ far ++ t.slots ++ t.lanes) := fun v m => (copy v m).elim (fun k => ⟨L.proper.2.2 v k, (own v k).2⟩) (P.2.1 v)
  have on {η A} (r : InRange η) (s : A ⊆ t.seat ++ far) : OnAxes (A.map η) A := onAxes_map r fun v m => (pos v (s m)).1
  refine ⟨far, σ, ⟨good_atom.2 ⟨L.good, fun v m => (bare v (by simp [← axes, m])).1⟩, axes, ⟨nodup_iff_count_le_one.2 fun v => ?_, bare,
    fun v m => (copy v m).elim (own v · |>.1) (P.2.2 v)⟩, src, L.proper.2.1, L.same.2.2.2.1, L.width, fun η r => ?_, fun θ η r => ?_⟩,
    fun θ T => ⟨(L.toP.narrow G' O whole its).trans (forall₂_congr fun η _ => ?_), fun θ' => (L.toP.repeats G' O whole its g0 one).trans
      (forall_congr' fun η => ?_)⟩⟩
  · have a := nodup_iff_count_le_one.1 n v; have b := nodup_iff_count_le_one.1 L.proper.1 v; have c := nodup_iff_count_le_one.1 P.1 v
    simp only [Grid.axes.V, Grid.V.seat, count_append, count_cons] at a b c ⊢; omega
  · obtain ⟨ξ, s, u⟩ := (range _ (on r (subset_append_left ..))).exists n.of_append_right
    refine ⟨fun v => if v ∈ far then ξ v else η v, ⟨fun v p => by dsimp only; split; exacts [s v p, r v p], ?_⟩, fun v m => if_neg m⟩
    rw [map_congr_left fun v m => if_pos m, map_congr_left fun v m => if_neg fun k => (nodup_append.1 n).2.2 v m v k rfl, u]
  · obtain ⟨_, E, kind, -⟩ := L.kind
    have hot := L.good.fine.kind; rw [kind] at hot
    have := val (tabsP θ) _ _ (on r (subset_append_left ..)) (on r (subset_append_right ..))
    rw [← map_append, ← axes, val_toP _ L.good, ← val_atom] at this
    have b : Bit ((link : Tensor.V).val θ η) := by
      have box := axes ▸ on r (Subset.refl _); rw [val_atom, atom_val_eq, kind]; exact (hot.1 _ _ box box rfl).1
    refine (b.inj (by split <;> simp [Bit])).1 (this.trans ?_)
    simp [Led, r, apply_ite φ]
  · exact (and_iff_right fun _ _ => (T _ _ rfl).toP).trans (forall₂_congr fun rule _ => by rw [Vanishes, map_ruleAt]; rfl)
  · rw [Led, and_imp]
    exact forall_congr' fun r => imp_congr (iff η r).symm .rfl
end Readable.Direct.Dy
