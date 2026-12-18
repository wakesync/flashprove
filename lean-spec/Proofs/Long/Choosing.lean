-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Long.Relabel
import Proofs.Standard.Oracle

/-! A service that chooses the mode keeps completeness, and zero knowledge if the simulator is told the choice. -/

noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
namespace Proofs.Relabel
open Proofs.Keys (distance_le)
variable {I : Interface} {A B C : Type} {Z : Service I} {limits : Limits I.Mode} {admits : I.Mode → List ClientRequest → Prop}

def chosen (choose : I.Mode → List ClientRequest → I.Mode) (b : Batch I.Mode) : Batch I.Mode := ⟨choose b.mode (b.members.map (·.1)), b.members⟩

theorem choosing_holds {choose property} (fits : ∀ mode l, admits mode l → limits.admits (choose mode l) l) (holds : HoldsInEveryRun Z limits property) :
    HoldsInEveryRun (Z.choosing choose) { limits with admits } fun h v => property h v.asServed := by
  intro run h v k
  obtain ⟨plain, back, -, -, all⟩ := runs (I := I) (F := I.Mode × I.BatchString) (down := chosen choose) (up := fun b s => (b.mode, (s.1, s.2.1), s.2.2))
    (strip := fun s => (s.2.1.1, s.2.1.2, s.2.2)) (fun _ _ => rfl) (fun b => fits _ _) run
  have e := (all _ (Z.choosing choose).world Z.world id ⟨(id_map _).symm, rfl, fun _ _ => rfl, fun _ _ _ => (id_map _).symm,
    fun s b => ⟨Z.world.batch s (chosen choose b), ?_, (id_map _).symm, (id_map _).symm⟩⟩).1
  · refine holds plain h _ ?_
    rw [e, RandomizedAlgorithm.run_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨v, k, rfl⟩
  · exact (bind_assoc ..).trans (Eq.symm (map_bind ..))

variable (route : C → I.Mode → I.Mode)

def toldChoice (S : LateSimulator I A B) : LateSimulator I.naming (C × A) B where
  State := S.State
  start := S.start
  query := S.query
  batch s mode l told := (S.batch s (route told.1 mode) l told.2).map fun r => ((route told.1 mode, r.1), r.2)
  ask := S.ask
  corrupt s b i l told := S.corrupt s b i l told.2

section
variable (choose : I.Mode → List ClientRequest → I.Mode)
def lateDown (b : Batch I.withCorruptions.Mode) : Batch I.withCorruptions.Mode := ⟨b.mode.map (choose · (b.members.map (·.1))) id, b.members⟩
def lateUp (b : Batch I.withCorruptions.Mode) (s : Shown I.withCorruptions) : Shown I.naming.withCorruptions :=
  (b.mode, b.mode.getLeft?.bind fun mode => s.2.1.map (choose mode (b.members.map (·.1)), ·), s.2.2)
def lateStrip (s : Shown I.naming.withCorruptions) : Shown I.withCorruptions :=
  (s.1.map (fun mode => s.2.1.elim mode (·.1)) id, s.2.1.map (·.2), s.2.2)

theorem under_late {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) (batch) (corrupt corrupt')
    (e : ∀ s b, batch s b = (fun r => ((b.mode, ((chosen choose b).mode, r.1.2.1), r.1.2.2), r.2)) <$> W.batch s (chosen choose b))
    (c : ∀ s j i b, corrupt' s j i b = corrupt s j i (chosen choose b)) :
    Under (I := I.withCorruptions) (lateDown choose) (lateUp choose) lateStrip
      (World.withCorruptions (I := I.naming) { W with batch } corrupt') (W.withCorruptions corrupt) fun s => (s.1, s.2.map (chosen choose)) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp [World.withCorruptions]
  · rintro ⟨s, past⟩ x; simp [World.withCorruptions]
  · rintro ⟨s, past⟩ x a; simp only [World.withCorruptions, List.length_map]; split <;> simp
  rintro ⟨s, past⟩ ⟨mode | ⟨j, i⟩, members⟩
  · refine ⟨(fun r => ((.inl (choose mode (members.map (·.1))), some r.1.2.1, r.1.2.2), r.2, past ++ [⟨mode, members⟩])) <$> W.batch s (chosen choose ⟨mode, members⟩), ?_, ?_, ?_⟩ <;>
      simp [World.withCorruptions, e, lateUp, lateDown, lateStrip, chosen]
  · cases u : past[j]? with
    | none => refine ⟨pure ((.inr (j, i), none, []), s, past), ?_, ?_, ?_⟩ <;> simp [World.withCorruptions, u, lateUp, lateDown, lateStrip]
    | some x =>
      let y : Batch I.Mode := ⟨x.mode, x.members.mapIdx fun k member => (member.1, k = i)⟩
      have same : y.members.map (·.1) = x.members.map (·.1) := List.ext_getElem (by simp [y]) (by simp [y])
      refine ⟨(fun r => ((.inr (j, i), none, y.corrupted.zip r.1.toList), r.2, past)) <$> corrupt s j i (chosen choose y), ?_, ?_, ?_⟩
      · simp [World.withCorruptions, u, c, lateUp, y]
      · simp only [chosen, same]; simp [World.withCorruptions, u, lateDown, y, chosen, Batch.corrupted]
      · simp [lateUp, lateStrip]
end

theorem choosing_hides {S : LateSimulator I A B} {leak ε} (choice : I.Mode → List ClientRequest → C)
    (fits : ∀ mode l, admits mode l → limits.admits (route (choice mode l) mode) l) (hides : LateZeroKnowledgeBy S Z leak limits ε) :
    let choose mode l := route (choice mode l) mode
    LateZeroKnowledgeBy (toldChoice route S) (Z.choosing choose)
      (fun b => (leak (chosen choose b)).map fun r => ((choice b.mode (b.members.map (·.1)), r.1), r.2)) { limits with admits } ε := by
  intro choose k le real ideal turns run few
  obtain ⟨plain, back, -, source, all⟩ := runs (I := I.withCorruptions) (down := lateDown choose) (up := lateUp choose) (strip := lateStrip)
    (limits := { limits with batches := turns, admits := fun turn requests => ∀ mode, turn = .inl mode → limits.admits mode requests })
    (by rintro ⟨_ | _, _⟩ ⟨_, _ | _, _⟩ <;> rfl) (by rintro ⟨_ | _, _⟩ a _ ⟨⟩; exact fits _ _ (a _ rfl)) run
  obtain ⟨near, consistent⟩ := hides k le turns plain fun u c t left => by
    obtain ⟨v, rfl, b, g, rfl⟩ := source u c t
    have := few v b g (by simpa [lateDown] using left)
    simpa [forget, List.countP_map, Function.comp_def, lateStrip] using this
  have r := all _ real _ _ (under_late choose Z.keeping.world (Z.choosing choose).keeping.world.batch (fun state b i _ => pure (state.2[b]?.map (· i), state)) _
    (fun s b => by simp [Service.world, Service.keeping, Service.choosing, chosen]) fun _ _ _ _ => rfl)
  have i := all _ ideal _ _ (under_late choose (S.world leak k) (ServiceSimulator.world (toldChoice route S).toServiceSimulator _ k).batch
    (fun state b i B => do
        let (told, _) ← leak B
        let (package, next) ← S.corrupt state.1 b i B.corrupted told
        pure (package, next, state.2)) _
    (fun s b => by simp [ServiceSimulator.world, toldChoice, chosen, choose, ← PMF.monad_map_eq_map, Batch.corrupted])
    fun _ _ _ _ => PMF.bind_map ..)
  dsimp only at r i near consistent ⊢
  refine ⟨distance_le.2 fun E => ?_, fun v t => consistent (forget lateStrip v) ?_⟩
  · rw [r.2, i.2]
    simpa only [Prob, eventProbability, RandomizedAlgorithm.run_map, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] using distance_le.1 near (back ⁻¹' E)
  · rw [i.1]; exact (PMF.mem_support_map_iff ..).2 ⟨v, t, rfl⟩

end Proofs.Relabel
