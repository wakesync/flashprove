-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Of the open oracles, a late claim has just its masks. -/
import Modular.Twins.Sumcheck
import Modular.MoreLists
import Direct.Twins.Sheet
noncomputable section
namespace Readable.Direct.Mod
twin_structureM Pool
variable [Setting] {ω : World}
structure Oracles.V where (pool spare : Option Pool.V)
instance : Sem Oracles Oracles.V := ⟨fun ω a b => den ω a.pool b.pool ∧ den ω a.spare b.spare, fun h g => ⟨Sem.mono h g.1, Sem.mono h g.2⟩⟩
@[denM] theorem den_oracles {a b c x y x' y' d e f g h i j k l m n o} : den ω x x' → den ω y y' →
    den ω (Oracles.mk a b c x y d e f g h i j k l m n o) ⟨x', y'⟩ := And.intro
@[denM] theorem den_pool {a : Oracles} {b} : den ω a b → den ω a.pool b.pool := And.left
@[denM] theorem den_spare {a : Oracles} {b} : den ω a b → den ω a.spare b.spare := And.right
/-- Nothing follows a new sheet. -/
@[denM] theorem den_newSheet {α β} [Sem α β] {name a b} {f : Sheet → O α} : den ω (newSheet name a b >>= f) (StateT.lift V.fail) := by
  rintro _ _ _ _ _ _ _ s _ _ _ _ _ _ ⟨-, _, i⟩ run
  obtain ⟨_, _, run, -⟩ := ok_bind.1 run; obtain ⟨_, _, run, -⟩ := ok_bind.1 run
  obtain ⟨_, _, run, -⟩ := ok_bind.1 run; replace run : newPending _ s = _ := run
  ran [newPending, i.late.1, Option.isNone_some] at run
twinM masks moveAlive move
def Oracles.V.pools (o : Oracles.V) : List Pool.V := o.pool.toList ++ o.spare.toList
def Oracles.V.Fine (o : Oracles.V) : Prop := ∀ x ∈ o.pools, Lin x.masks.entry
/-- Only the counts of used masks differ. -/
def Oracles.V.Still (o o' : Oracles.V) : Prop := o'.pools.map (·.masks) = o.pools.map (·.masks)
theorem Oracles.V.Still.fine {o o' : Oracles.V} (h : o.Still o') (g : o.Fine) : o'.Fine := fun x m =>
  let ⟨y, u, e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem m :); e ▸ g y u
theorem wp_masks [Judge] {shape o} {s : State} (fine : s.Fine) : wpS (masks.V shape) o s fun x o' s' => o.Still o' ∧ Gains s s' 0 ∧
    ∃ y ∈ o.pools, x = Secret.part.V y.masks y.used shape ∧ y.used + shape.prod ≤ y.masks.shape.prod ∧
      (o.spare = none → o' = ⟨some { y with used := y.used + shape.prod }, none⟩) := by
  unfold masks.V; wp_stepsM
  refine wp_elim (fun e => wp_elim (fun _ => ?_) fun x m => ?_) fun x m => ?_
  · wp_stepsM; exact wp_ite (fun _ => wp_lift wp_fail) (absurd (congrArg _ e))
  · obtain ⟨m, fits⟩ := Option.filter_eq_some_iff.1 m
    wp_useM wp_fixed fine; rintro _ _ ⟨g, -⟩; wp_stepsM
    exact ⟨by simp [Oracles.V.Still, Oracles.V.pools, m], g, x, by simp [Oracles.V.pools, m], rfl, of_decide_eq_true fits, by simp [m]⟩
  · wp_stepsM; refine wp_ite (fun _ => wp_lift wp_fail) fun _ => ?_
    wp_stepsM; rw [m]; obtain ⟨m, fits⟩ := Option.filter_eq_some_iff.1 m
    refine wp_bind (wp_lift (wp_mono (wp_fixed fine) ?_)); rintro _ _ ⟨g, -⟩; wp_stepsM
    exact ⟨by simp [Oracles.V.Still, Oracles.V.pools, m], g, x, by simp [Oracles.V.pools, m], rfl, of_decide_eq_true fits, (· ▸ rfl)⟩
end Readable.Direct.Mod
