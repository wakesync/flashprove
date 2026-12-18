-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedServe
import Proofs.Goals.ExtraRunning
import Proofs.Pair.Core

/-! Specified provers make few queries, and a batch leaves their state as it is. -/

set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Extra.Hold
open Statements Proofs.Keys Proofs.Core Proofs.Core.Shared
variable {α β D : Type} {h : Hash}

theorem mem_then {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {y} (m : y ∈ ((a >>= f).run h).support) : ∃ x ∈ (a.run h).support, y ∈ ((f x).run h).support :=
  (PMF.mem_support_bind_iff ..).1 (RandomizedAlgorithm.run_bind .. ▸ m)
theorem mem_pure {x y : α} (m : y ∈ ((pure x : RandomizedAlgorithm α).run h).support) : y = x := (PMF.mem_support_pure_iff ..).1 m
theorem discard_bind (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) : discard (a >>= f) = a >>= fun x => discard (f x) := by
  simp only [discard, map_const, Function.comp_apply, map_bind]
theorem discard_pure (x : α) : discard (pure x : RandomizedAlgorithm α) = pure () := rfl

attribute [local irreducible] drawSalts withWorkFallback
theorem start_few {P} {H : HonestProvers P} {links} (c : Cheap H links) (x f) : (H.startBatchProver x f).QueryBound (2 ^ 50) :=
  bound_after c.tape fun _ => bound_after (bound_salts _) fun _ => bound_before (c.release _ _ none _ _ nofun) fun _ => bound_pure ..

section
variable {I : KeyedIOP D} {valid} {H : HonestProvers I.iop} {bound own}
theorem service_few {links : Prop} (c : Cheap H links) (l : links) (keys state x u) : ((I.batchProver valid H bound own).prove keys state x u).QueryBound (2 ^ 55) := by
  obtain _ | ⟨p, shown⟩ := x
  · exact bound_after c.linkTape fun _ => bound_after (bound_salts _) fun _ => bound_before (bound_mono (c.release _ _ _ _ _ fun _ => l) (by norm_num)) fun _ => bound_pure ..
  · exact bound_after (c.batchTape p) fun _ => bound_after (bound_salts _) fun _ => bound_before (bound_mono (c.batch ..) (by norm_num)) fun _ => bound_pure ..
theorem service_bound {links : Prop} (c : Cheap H links) (l : links) : (I.batchProver valid H bound own).QueryBound (2 ^ 66) (2 ^ 55) :=
  ⟨fun _ x => bound_mono (start_few c x.1 id) (by norm_num), service_few c l⟩
theorem service_stays {keys state x u y} (m : y ∈ (((I.batchProver valid H bound own).prove keys state (some x) u).run h).support) : y.2 = state := by
  obtain ⟨_, -, m⟩ := mem_then m
  obtain ⟨_, -, m⟩ := mem_then m
  obtain ⟨_, -, m⟩ := mem_then m
  cases mem_pure m; rfl
theorem service_same (keys state p a b u) : discard ((I.batchProver valid H bound own).prove keys state (some (p, a)) u) = discard ((I.batchProver valid H bound own).prove keys state (some (p, b)) u) := by
  simp only [KeyedIOP.batchProver, discard_bind, discard_pure]
end

theorem joint_can {n} {D : Fin n → Type} {I : ∀ i, KeyedIOP (D i)} {valid bound} {J : JointProvers fun i => (I i).iop} {own} {links : Fin n → Prop} (c : ∀ i, Cheap (J.provers i) (links i)) (l : ∀ i, links i)
    (draw : J.draw.QueryBound 0) (few : n ≤ 2 ^ 16) : let Z := jointBatchProver I valid bound J own
    (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧ ∀ hash keys state, ∀ x ∉ {x : Σ i, DisclosedStep (I i).iop | x.2 = none}, ∀ u proof next, (proof, next) ∈ ((Z.prove keys state x u).run hash).support → next = state) ∧
    ∀ keys state i p a b u, discard (Z.prove keys state ⟨i, some (p, a)⟩ u) = discard (Z.prove keys state ⟨i, some (p, b)⟩ u) := by
  refine ⟨⟨⟨fun _ x => bound_after draw fun _ => bound_before (bound_mono (Sites.bound_inOrder fun i => start_few (c i) ..) (by omega)) fun _ => bound_pure ..,
    fun keys state ⟨i, x⟩ u => bound_before (service_few (c i) (l i) ..) fun _ => bound_pure ..⟩, ?_⟩, fun keys state i p a b u => ?_⟩
  · rintro h keys state ⟨i, _ | x⟩ ne u proof next m; · exact (ne rfl).elim
    obtain ⟨y, s, m⟩ := mem_then m
    cases mem_pure m
    exact (congrArg (Function.update state i) (service_stays s)).trans (Function.update_eq_self ..)
  · simp only [jointBatchProver, KeyedIOP.batchProver, discard_bind, discard_pure, bind_assoc, pure_bind]

end Proofs.Extra.Hold
open Statements Proofs.Keys Proofs.Core Proofs.Core.Shared Proofs.Extra.Hold

theorem Proved.specifiedProversCanPrecompute [KL.Final.Intake] : delta% Statements.Goal.specifiedProversCanPrecompute := by
  refine ⟨fun pp own provider m => ?_, fun pp own => ?_, fun _ _ v _ b o _ => ⟨fun few => ⟨few, ?_⟩, service_same (valid := v) (bound := b) (own := o)⟩, fun z => ⟨index_few z, fun own J m => ?_⟩⟩
  · obtain ⟨x, m, rfl⟩ := m
    obtain ⟨a, b, c⟩ := Proofs.Pair.provider_few (R := tensorRelation) (read := ⟨id, id, id⟩) (s := pp.onTensors) (sep := pure (some pp.separators)) pp own x m
    refine ⟨⟨fun _ x => bound_mono (bound_bind (a ..) fun _ => bound_before (b ..) fun _ => bound_pure ..) (by norm_num), fun _ _ _ _ => c ..⟩, ?_⟩
    intro h keys state x _ u proof next m
    obtain ⟨_, -, m⟩ := mem_then m
    obtain ⟨_, -, m⟩ := mem_then m
    obtain ⟨_, -, m⟩ := mem_then m
    cases mem_pure m; rfl
  · obtain ⟨V, chose, -⟩ := reads pp.toSeparatedParameters
    have cheap : ∀ I, I = interp pp.description V pp.separators → ∀ own, ∀ x ∈ I.provers pp.proverDescription own, ∃ l : Prop, l ∧ Cheap x.1 l := by
      rintro _ rfl own _ ⟨all, same, rfl⟩
      exact ⟨_, same 0 ▸ (Proofs.Front.renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).1,
        Proofs.Framing.cheap_framed all.tables (first := fun _ => false) all.accepted all.alone all.scoresToTry _⟩
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨_, l, c⟩ := cheap _ (chose.interpret _) own x m
    refine ⟨service_bound c l, ?_⟩
    rintro h keys state (_ | x) ne u proof next m
    exacts [(ne rfl).elim, service_stays m]
  · rintro h keys state (_ | x) ne u proof next m
    exacts [(ne rfl).elim, service_stays (valid := v) (bound := b) (own := o) m]
  · obtain ⟨V, k⟩ := facts z
    have few : z.last + 1 ≤ 2 ^ 16 := by
      refine le_trans ?_ k.few
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => (z.member i).chosen.links + 1) 1 fun _ _ => Nat.le_add_left ..
    have cheap : ∀ I, I = interps z V → ∀ own, ∀ J ∈ joint z (fun i => (I i).iop) own, J.draw.QueryBound 0 ∧ ∀ i, ∃ l : Prop, l ∧ Cheap (J.provers i) l := by
      rintro _ rfl own J m
      refine ⟨((serves_at k).2 own J m).2.1, fun i => ?_⟩
      obtain ⟨tables, alone, levels, rfl, -⟩ := joint_gives k m
      exact ⟨_, (k.renews i).1, Proofs.Framing.cheap_framed (tables i) (.inr (k.planned i)) ..⟩
    obtain ⟨draw, c⟩ := cheap _ k.interpret own J ((Set.ext_iff.1 (provers_eq own) J).1 m)
    choose _ l c using c
    exact joint_can c l draw few
