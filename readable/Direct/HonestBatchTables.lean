-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's tables exist if a filling within the promised bounds serves the listed readers. -/
import Prover.Batch
import Direct.HonestOffer
import Direct.OutputWhole
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [Outline] [Booked] {b : Branch} {promised : Rules} {Q : Seating.V} {r : Relation.V} {n first : ℕ} {l : Log}
  {plans : List Planned.V} {Z : Leaves F → Tabs F → Prop} {σ : Leaves F} {θ : Tabs F} {w g : Tensors}
theorem Renders.fulfils {G T} (h : Renders b promised G T r n l plans)
    (hears : Hears Q G T) (k : Lodged r first w g θ) (z : ∀ θ', (∀ i < n, θ' i = θ i) → Z σ θ')
    (s : ServesBranch { b with rules := b.rules ++ promised } w g (Rolled Q (σ 14))) {a₀} (some : Rolled Q (σ 14) a₀) :
    Fulfils Q Z plans σ (tablesFor Q Z plans σ) := by
  obtain ⟨H, R, E, S, all⟩ := h; obtain ⟨W, rfl, rfl, s⟩ := s
  let x a (m : Rolled Q (σ 14) a) : Both := ⟨θ, owning W a, true, (s a m).1.small⟩
  have known a m : Rules.known b.rules promised ((x a m).laid l) := have := Rules.hold_append.1 (s a m).2; ⟨this.1, fun _ => this.2⟩
  have done a m := E.complete (all (x a m) (s a m).1 (k.worded _ rfl)).1.1 (k.has _ rfl rfl) ((all _ (s a m).1 (k.worded _ rfl)).1.2 rfl (known a m))
  refine Offer.pick_spec ⟨((x a₀ some).laid l).θ, z _ fun i lt => E.tablesOf_off fun c => ?_, fun p m η u => ?_, fun y m => ⟨?_, E.dark (S.taken.1 ▸ m)⟩,
    fun p m o u own a f v => ?_⟩
  · obtain ⟨y, u, v⟩ := mem_map.1 c; exact lt.not_ge (v ▸ E.le u)
  · have := (done a₀ some).1 η u; rw [S.taken.1, S.taken.2] at this
    exact ⟨forall_mem_flatMap.1 this.1 p m, forall_mem_flatMap.1 this.2 p m⟩
  · obtain ⟨t, tm, tb⟩ := mem_map.1 (E.closings.subset (mem_map_of_mem (S.taken.1 ▸ m))); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
    obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
    exact show ∃ P, tablesOf l _ _ y.toGrid.base.table.id = y.toGrid.base.fill P from tb ▸ ⟨_, (E.tablesOf_on vm :)⟩
  · have c := (all ((x a v).laid l) (s a v).1 (k.worded _ rfl)).2 (done a v).2; have i := mem_flatMap.2 ⟨p, m, u⟩
    have := ((hears o own (c.1 o i) f).2 _ _).2 (c.2.2 rfl (known a v) o i)
    rwa [show ((x a v).laid l).own = a from funext₂ fun _ _ => cast_owning (W := W), show ((x a v).laid l).θ = ((x a₀ some).laid l).θ from
      E.tablesOf_congr fun k c => funext fun _ => by simp [x, owning, c]] at this
end Readable.Direct
