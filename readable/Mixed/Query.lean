-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 7 of a stage with houses. -/
import Mixed.CloseBits
import Mixed.CopyHouse
import Direct.StageQuery
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V}
local notation "c" => cardCount
theorem Ghost.Fine.ref (h : γ.Fine w) (ref) : Fine { γ with ref } w := by
  refine ⟨h.low, h.base, h.plain, h.rows, ?_⟩
  have := h.onU; revert this; show _ → w.1.onU.elim _ _; cases w.1.onU; · exact id
  exact Exists.imp fun _ => Exists.imp fun _ u => { u with }
/-- Between stages no tenant is read. -/
theorem Between.outer (h : Between (γ.inner l) w) (apart : ∀ t ∈ w.1.before.tables, ¬l.Has t.toTable.id) : Between γ w := by
  have same t (m : t ∈ w.1.before.tables) : (γ.inner l).ref t.toTable.id = γ.ref t.toTable.id := if_neg (apart t m)
  refine ⟨h.syndromes, h.rows, fun y m => ?_, h.lodged, ?_⟩
  · obtain ⟨a, of, b, d, e, f, g⟩ := h.copies y m
    refine ⟨a, of, b, d, e, f, fun d u => (g d u).imp_right (.imp_left fun k => ?_)⟩
    simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, same _ (Of.mem of u).1] using! k
  · obtain ⟨L, lies, pays⟩ := h.pays
    refine ⟨L, lies, fun k => pays fun y m => ?_⟩
    have : L.laid (γ.inner l).ref = L.laid γ.ref := by
      funext _ _ _ _ _; refine congrArg List.sum (List.map_congr_left fun t u => ?_)
      obtain ⟨t, v, rfl⟩ := List.mem_map.1 ((lies (List.ne_nil_of_mem m)).tables ▸ u)
      simp only [Slab.entry, show (γ.inner l).ref t.slab.id = γ.ref t.slab.id from same t v]
    exact this ▸ k y m
theorem wp_housedQuery {f} (fine : γ.Fine w) (h : RolledIn σ l x γ w f) (bits : l.bits.isSome) (terms : d.Fine)
    (served : ∀ n, ∀ q ∈ d.commitments n, Serves' (γ.θ n) q γ.μ γ.Ω w.2) : wp (Housed.query.V x f) (l, d, w) fun copies p => ∃ γ' houses, let w' := p.2.2
      (p.1 = { l with houses } ∨ p.1 = { l with houses, bits := none, sides := [] }) ∧ p.2.1 = d ∧ w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧
      (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine w' ∧ (γ'.Holds w' r → l.Spelled σ γ.θ → γ.Holds w r) ∧
      Between γ' w' ∧ LodgedIn σ p.1 γ' w' ∧ w'.1.before = f ∧ w'.2.d.queries.size = w.2.d.queries.size + 1 ∧ copies = p.1.returned w'.1 ∧
      w'.1.rowValues = w.1.rowValues ∧ ∀ k ∈ copies, ∀ t ∈ k.source,
        t ∈ x.tables.map (·.toTable) ∧ (∀ X ∈ l.houses, X.id ≠ t.id) ∨ t ∈ l.all.map (·.toTable) := by
  unfold Housed.query.V
  refine wp_bind (wp_lift (wp_lift (wp_mono (fine.spec spec_openColumns r) ?_)))
  rintro _ _ ⟨_, o, s, rfl, ⟨rfl, -⟩, g⟩
  simp only [Pi.zero_apply, add_zero] at g
  have R := h.rolled
  have h₁ : RolledUp x f (γ.inner l) (w.withO o s) := ⟨(R.toWithin.later (γ' := γ.inner l) (fine.ref _) g.later.low ⟨rfl, rfl, rfl⟩).1, R.fold, R.rows, R.pays⟩
  obtain ⟨before, tables, lies, -, -, -, z, onU, -⟩ := R.fold
  obtain ⟨_, _, waits⟩ := (congrArg (Option.elim · _ _) onU).mp g.fine.onU
  refine wp_bind (wp_lift (wp_lift (wp_get (wp_bind (wp_lift (wp_lift (wp_fromD (wp_mono (wp_queryColumns g.fine.low.d lies
    (before ▸ ⟨Nat.even_iff.1 waits.u.1, waits.u.2.1⟩) fun side n =>
      x.layout.row (f.u.at γ.μ) side n = f.of x.layout (x.layout.laid (γ.inner l).ref) side n) fun all _ ⟨q, s', e, after, luck⟩ => ?_))))))))
  subst e
  refine wp_then (wp_copyHouses g.fine.low.d h.toLodges tables after) ?_
  rintro out _ ⟨new, n, rfl, le, after', re⟩
  obtain ⟨a, b, -⟩ := h₁.queried (r := r) (g.fine.ref _) after' luck [x.Y]
  rw [← g.fine.bare.2.1] at a b
  obtain ⟨n₀, u₀, b₀, rfl, le₀, -, made, -⟩ := after
  have apart : (all.map (·.whole.id)).Nodup := List.pairwise_map.2 (made.apart.imp ne_of_lt)
  unfold queriesOf.V
  refine wp_bind (wp_lift (wp_lift (wp_fromD (wp_get (wp_bind (wp_lift (wp_lift (wp_fromD (wp_bind (wp_get (wp_pure (wp_bind (wp_lift (wp_lift (wp_fromP (wp_ghost
    (wp_bind (wp_lift (wp_lift (wp_fromP (wp_ghost (wp_bind (wp_lift (wp_lift (wp_modifyGet (wp_bind (wp_modifyGet ?_)))))))))))))))))))))))))))
  obtain ⟨v, e⟩ : ∃ v : All, ({ w.1 with copies := out.unzip.2, syndromes := [x.Y] }, w.2.b, w.2.d.with (q.more new), w.2.i, o, { s.at u₀ b₀ with count := n }) = v := ⟨_, rfl⟩
  replace a : (γ.inner l).Turn (w.withO o s) r (γ.inner l) v := e ▸ a
  replace b : _ → Between (γ.inner l) v := e ▸ b
  have S : v.1 = { w.1 with copies := out.unzip.2, syndromes := [x.Y] } ∧ v.2.b = w.2.b ∧ v.last = q.more new ∧ v.2.s.count = n ∧
    v.2.d.queries.size = w.2.d.queries.size + 1 := e ▸ ⟨rfl, rfl, by simp [All.last, Low.d], rfl, Array.size_push _⟩
  have f₂ : γ.Fine v := a.fine.ref γ.ref
  have low := g.later.low.trans a.low
  have between : Between γ v := (b (by simp [h.plain])).outer fun t m ⟨y, u, e⟩ => (h.apart.2 y u).2.2 t (by rwa [S.1, before, tables] at m) e.symm
  have keys := h.keys.keeps low.keeps
  have lodged : LodgedIn σ { l with houses := out.unzip.1.flatten } γ v := by
    refine ⟨S.1 ▸ { keys with unhoused := fun n => by simp [show l.bits = none from n] at bits }, fun C m => ?_, re.once apart,
      re.tenants ▸ re.fresh.1.imp ne_of_lt, fun y m => ?_⟩
    · obtain ⟨r, u, -, -, X, mX, copied⟩ := re.house m
      exact ⟨X, r.2, by simpa [S.1] using ⟨r.1, u⟩, S.2.2.1 ▸ copied, by simpa only [Refers, S.2.1] using h.refers X mX copied.plain.1⟩
    have := List.mem_map_of_mem (f := Tenant.V.id) (l := out.unzip.1.flatten.flatMap (·.tenants)) m
    obtain ⟨k, u, e⟩ := List.mem_map.1 (re.tenants ▸ this)
    obtain ⟨lo, hi⟩ : n₀ ≤ y.id ∧ y.id < n := e ▸ re.fresh.2 k u
    have count : w.2.s.count ≤ n₀ := g.later.low.count.trans le₀
    refine ⟨fine.base.lacks (count.trans lo), S.2.2.2.1 ▸ hi, fun t m => ne_of_lt (lt_of_lt_of_le ?_ lo)⟩
    rw [S.1, List.mem_append, List.mem_singleton] at m
    obtain m | rfl := m; swap; · exact R.Y.2.2.2.2.1.trans_le count
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 (show z ∈ out.map Prod.snd from List.unzip_snd ▸ mz)
    have := List.mem_map_of_mem (f := fun p : List House.V × Copy.V => p.2.whole.id) mp
    obtain ⟨k, u, e⟩ := List.mem_map.1 (re.ids ▸ this)
    exact (show k.whole.id = _ from e) ▸ (made.each k u).2.2.1
  refine (congrArg (fun v : All => wp _ (_, d, v) _) e).mpr (wp_bind (wp_lift (wp_lift (wp_mono (f₂.spec spec_openFolded r) ?_))))
  rintro _ _ ⟨_, o', s', rfl, ⟨rfl, -⟩, k⟩
  simp only [Pi.zero_apply, add_zero] at k
  have lodged' := lodged.later f₂ k.later
  refine wp_then (wp_closeBits (r := r) k.fine lodged'.keys fun n q m => (served n q m).past (low.trans k.later.low).past) ?_
  rintro _ ⟨l', _, w'⟩ ⟨closed, rfl, same, γ', taken, step, zero⟩
  have later := k.later.trans step.later; have last := lodged'.later k.fine step.later
  have S' : w'.1 = { w.1 with copies := out.unzip.2, syndromes := [x.Y] } := same.trans S.1
  refine wp_pure ⟨γ', _, closed.imp_right And.right, rfl, low.trans later.low, ⟨later.same.1, later.same.2.1, later.same.2.2.1⟩, step.fine, fun holds spelled => ?_,
    between.later f₂ later fun _ y m => .inr ⟨y, (show w'.1 = v.1 from same) ▸ m⟩, ?_, S' ▸ before, later.riders.2.2.2.trans S.2.2.2.2, ?_, by rw [S'],
    fun k m t its => re.sources (fun k m => tables ▸ (made.each k m).1) (List.mem_of_mem_filter m) its⟩
  · have := (step.holds holds).1
    rw [zero spelled, add_zero] at this
    exact (g.holds (a.holds (k.holds this).1)).1
  · obtain rfl | ⟨owed, rfl⟩ := closed; · exact last
    refine { last with keys := { last.keys with b := nofun, unhoused := fun _ => ⟨List.eq_nil_iff_forall_not_mem.2 fun C m => ?_, owed, ?_⟩ } }
    · obtain ⟨_, -, -, -, X, mX, copied⟩ := re.house m
      obtain ⟨y, u⟩ := List.exists_mem_of_ne_nil _ copied.built.1.some
      exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_flatMap.2 ⟨X, mX, u⟩)) (h.owed.symm.trans owed)
    · have := last.keys.veiled; revert this; show l.veiled.elim _ _ → l.veiled = none
      cases l.veiled; exacts [fun _ => rfl, fun k => absurd owed k.1]
  · rw [re.returned apart, Lodging.V.returned, S']
    obtain rfl | ⟨-, rfl⟩ := closed <;> rfl
end Readable.Direct
