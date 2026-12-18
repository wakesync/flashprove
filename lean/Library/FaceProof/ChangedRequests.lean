-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChangedRequests.lean: what holds in every run of a service holds of the service that changes its requests, by any change, and of the service that cuts its packages.
-/
import Face.Score
import FaceProof.OnRequest

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
variable {I : Interface}

section change
variable (S : Service I) (change : I.Mode → ClientRequest → ClientRequest)

/-- The batch with each request changed. -/
def Batch.changed (b : Batch I.Mode) : Batch I.Mode := ⟨b.mode, b.members.map fun m => (change b.mode m.1, m.2)⟩

/-- Each way through a run of the service that changes its requests is a way through a run of the service itself, on a fixed list of changed batches. -/
theorem onRequests_path (sch : ServiceView I → Option (Batch I.Mode)) (hash : Hash) :
    ∀ (adv : Adversary I) (n : ℕ) (v : ServiceView I) (σ : S.State) (q p k : ℕ), adv.Bounded q p k →
      ∀ view ∈ (((S.onRequests change).world.steps sch adv n v σ).run hash).support,
        ∃ (adv' : Adversary I) (L : List (Batch I.Mode)), adv'.Bounded q p k ∧ (∀ b ∈ L, ∃ u b0, sch u = some b0 ∧ b = Batch.changed change b0) ∧
          ∀ sched : ServiceView I → Option (Batch I.Mode), (∀ u i, u.batches.length = v.batches.length + i → sched u = L[i]?) →
            view.onRequests change ∈ ((S.world.steps sched adv' n (v.onRequests change) σ).run hash).support
  | .stop, _, v, _, _, _, _, _, view, hu => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    exact ⟨.stop, [], trivial, fun _ h => (nomatch h), fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | .query x next, n, v, σ, q, p, k, hb, view, hu => by
    obtain ⟨adv', L, b', hL, h⟩ := onRequests_path sch hash (next (hash x)) n { v with queryLog := v.queryLog ++ [(x, hash x)] } σ _ p k (hb.2 _) view hu
    exact ⟨.query x fun _ => adv', L, ⟨hb.1, fun _ => b'⟩, hL, h⟩
  | .sample b next, n, v, σ, q, p, k, hb, view, hu => by
    obtain ⟨d, hd0, hd⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    obtain ⟨adv', L, b', hL, h⟩ := onRequests_path sch hash (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } σ q p k (hb d) view hd
    exact ⟨.sample b fun _ => adv', L, fun _ => b', hL, fun sched hs => (PMF.mem_support_bind_iff _ _ _).2 ⟨d, hd0, h sched hs⟩⟩
  | .nextBatch next, 0, v, _, _, _, _, _, view, hu => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    exact ⟨.stop, [], trivial, fun _ h => (nomatch h), fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | .nextBatch next, n + 1, v, σ, q, p, k, hb, view, hu => by
    unfold World.steps at hu
    cases hs : sch v with
    | none =>
      rw [hs] at hu
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
      exact ⟨.stop, [], trivial, fun _ h => (nomatch h), fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
    | some b =>
      rw [hs] at hu
      have hu' : view ∈ ((((S.batch σ b.mode ((b.members.map (·.1)).map (change b.mode))).bind fun m => .done
          (((b.mode, m.1, (b.members.zipIdx.filter (·.1.2)).map fun x => (x.1.1, m.2.1 x.2)) : Shown I), m.2.2)).bind fun r =>
          (S.onRequests change).world.steps sch (next r.1) n { v with batches := v.batches ++ [r.1] } r.2).run hash).support := hu
      rw [HashCore.PartsBridge.bind_assoc, HashCore.PartsBridge.run_bind, PMF.mem_support_bind_iff] at hu'
      obtain ⟨m, hm0, hm⟩ := hu'
      obtain ⟨adv', L, b', hL, h⟩ := onRequests_path sch hash (next _) n _ m.2.2 q p (k + 1) (hb _) view hm
      refine ⟨.nextBatch fun _ => adv', Batch.changed change b :: L, fun _ => b', fun c hc => ?_, fun sched hsched => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨v, b, hs, rfl⟩
        · exact hL c hc
      · have first : sched (v.onRequests change) = some (Batch.changed change b) := hsched _ 0 (List.length_map _)
        unfold World.steps
        rw [first]
        show _ ∈ ((((S.batch σ b.mode ((Batch.changed change b).members.map (·.1))).bind fun m => .done
          (((b.mode, m.1, ((Batch.changed change b).members.zipIdx.filter (·.1.2)).map fun x => (x.1.1, m.2.1 x.2)) : Shown I), m.2.2)).bind fun r =>
          S.world.steps sched adv' n { v.onRequests change with batches := (v.onRequests change).batches ++ [r.1] } r.2).run hash).support
        rw [HashCore.PartsBridge.bind_assoc, HashCore.PartsBridge.run_bind, PMF.mem_support_bind_iff]
        refine ⟨m, by simpa only [Batch.changed, List.map_map, Function.comp_def] using hm0, ?_⟩
        have h' := h sched fun u i e => hsched u (i + 1) (by rw [e, List.length_append, List.length_singleton]; omega)
        refine Eq.mp (congrArg (fun w => _ ∈ ((S.world.steps sched adv' n w m.2.2).run hash).support) ?_) h'
        simp only [ServiceView.onRequests, Batch.changed, List.map_append, List.map_cons, List.map_nil, List.zipIdx_map, List.filter_map, List.map_map]
        rfl
  | .askPart i a next, n, v, σ, q, p, k, hb, view, hu => by
    have hu' : view ∈ (((S.part σ i a).bind fun r =>
        (S.onRequests change).world.steps sch (next r.1) n { v with parts := v.parts ++ [(i, a, r.1)] } r.2).run hash).support := hu
    rw [HashCore.PartsBridge.run_bind, PMF.mem_support_bind_iff] at hu'
    obtain ⟨m, hm0, hm⟩ := hu'
    obtain ⟨adv', L, b', hL, h⟩ := onRequests_path sch hash (next m.1) n { v with parts := v.parts ++ [(i, a, m.1)] } m.2 q _ k (hb.2.2 _) view hm
    refine ⟨.askPart i a fun _ => adv', L, ⟨hb.1, hb.2.1, fun _ => b'⟩, hL, fun sched hs => ?_⟩
    show _ ∈ (((S.part σ i a).bind fun r =>
        S.world.steps sched adv' n { v.onRequests change with parts := (v.onRequests change).parts ++ [(i, a, r.1)] } r.2).run hash).support
    rw [HashCore.PartsBridge.run_bind, PMF.mem_support_bind_iff]
    exact ⟨m, hm0, h sched hs⟩

variable {S change}

/-- **What holds in every run of a service holds of the service that changes its requests**, of the view with the requests changed. The change need not be one to one. -/
theorem HoldsInEveryRun.onRequests {limits : Limits I.Mode} {property : Hash → ServiceView I → Prop} (h : HoldsInEveryRun S limits property)
    {admits : I.Mode → List ClientRequest → Prop} (keeps : ∀ mode requests, admits mode requests → limits.admits mode (requests.map (change mode))) :
    HoldsInEveryRun (S.onRequests change) { limits with admits := admits } fun hash view => property hash (view.onRequests change) := by
  intro run hash view hu
  have hu' : view ∈ ((S.start.bind fun s => (S.onRequests change).world.steps run.scheduler (run.adversary s.1 s.2.1) run.batchCount
      { commitment := s.1, published := s.2.1 } s.2.2).run hash).support := hu
  rw [HashCore.PartsBridge.run_bind, PMF.mem_support_bind_iff] at hu'
  obtain ⟨s, hs0, hs⟩ := hu'
  obtain ⟨adv', L, b', hL, way⟩ := onRequests_path S change run.scheduler hash _ _ _ _ _ _ _ (run.bounded s.1 s.2.1) view hs
  refine h ⟨fun u => L[u.batches.length]?, fun _ _ => adv', run.batchCount, fun u b hb => ?_, fun _ _ => b', run.few⟩ hash _ ?_
  · obtain ⟨u0, b0, picked, rfl⟩ := hL b (List.mem_of_getElem? hb)
    simpa only [Batch.changed, List.map_map, Function.comp_def] using keeps _ _ (run.fits u0 b0 picked)
  · show _ ∈ ((S.start.bind fun s => S.world.steps (fun u => L[u.batches.length]?) adv' run.batchCount
      { commitment := s.1, published := s.2.1 } s.2.2).run hash).support
    rw [HashCore.PartsBridge.run_bind, PMF.mem_support_bind_iff]
    exact ⟨s, hs0, way _ fun u i e => by rw [e]; exact congrArg (L[·]?) (Nat.zero_add i)⟩

end change
end VerifiableInference
