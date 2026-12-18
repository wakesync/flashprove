-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Operating
import Proofs.Core.HandHides
import Proofs.Extra.LiftCalls

/-! The counting service, call by call, as the service with renewals. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Later
open Statements Proofs.Prover Proofs.Joint Proofs.Core Proofs.Core.Hand Proofs.Core.Shared Proofs.Front

def ended {α β : Type} (z : Option (Option α × β)) : Turn := z.elim .refused (kind ·.1)

theorem allows_iff {α β : Type} {bound : ChosenProofBound} (log : List (Option (Option α × β))) (m : Option α) :
    bound.Allows (log.map ended) m ↔ bound.Admits (log.reduceOption.map (·.1)) m := by
  obtain _ | m := m
  · refine iff_of_eq (congrArg (· < _) ?_)
    induction log with
    | nil => rfl
    | cons z l ih => obtain _ | ⟨_ | _, _⟩ := z <;> simpa [ended, kind, List.count_cons, List.countP_cons] using ih
  · refine iff_of_eq (congrArg (· < _) ?_)
    induction log using List.reverseRecOn with
    | nil => rfl
    | append_singleton l z ih => obtain _ | ⟨_ | _, _⟩ := z <;> simp_all [ended, kind, List.reduceOption_append, List.rtakeWhile_concat]

def calls (P : HolographicProtocol) : Calls (Option P.BatchLayout) ProofStrings (Commitment × ProofStrings) (BatchInstruction P) (Option (StepAnswer × Bytes)) where
  key := Prod.mk
  call := Sum.map (Option.map (·.1)) fun y => (y.1, y.2.2.1, some (Hand.ask (y.2.2.2, y.2.2.1), y.2.2.2.score), y.2.2.2.bits)
  turn _ file strings := file.bind (Sum.elim (fun f => strings.map fun s => ((s, []), f.2.take (f.2.length - s.batch.length))) fun s => some ((s, []), []))
  shown _ := Option.map fun z => ((z.1, [z.2]), [])

def requestsOf {P : HolographicProtocol} (named : ℕ → List ProofRequest) : BatchInstruction P → List ClientRequest :=
  Sum.elim (·.elim [] fun y => (named y.2).zipIdx.map Hand.ask) fun _ => []

variable {I : KeyedIOP ProverDescription} {IsValid} {H : HonestProvers I.iop} {bound own t}

theorem turns_eq {P : HolographicProtocol} (named) (earlier : List (BatchInstruction P)) :
    (calls P).turns (requestsOf named) earlier = (earlier.filterMap Sum.getLeft?).map fun y => (y.map (·.1), requestsOf named (.inl y)) := by
  rw [Calls.turns, List.map_filterMap]
  exact List.filterMap_congr fun | .inl _, _ => rfl | .inr _, _ => rfl

def Match (x : I.iop.Secrets) (named : ℕ → List ProofRequest) (z : Option (I.iop.BatchLayout × ℕ) × Logged × Option (Option I.iop.BatchLayout × StepAnswer)) : Prop :=
  ∀ p name slot r, z.1 = some (p, name) → Fair x p ([(slot, r)], []) (named name) →
    z.2.2.map (fun b => (b.2.1, b.2.2[slot]?.toList)) = z.2.1.1.map fun e => (e.1, [((z.2.1.2 slot).elim [] (·.slotString), e.2[slot]?.getD [])])

def Rel (x : I.iop.Secrets) (named : ℕ → List ProofRequest) (earlier : List (BatchInstruction I.iop)) (log : List Logged) (s : List Turn × H.State)
    (τ : (ℕ → List ProofRequest) × H.Memory × List (Option (Option I.iop.BatchLayout × StepAnswer))) : Prop :=
  ∃ l : List _, (∀ z ∈ l, Match x named z) ∧ earlier.filterMap Sum.getLeft? = l.map (·.1) ∧ log = l.map (·.2.1) ∧
    s.1 = (l.map (·.2.2)).map ended ∧ s.2.openings.length = s.1.count .batch ∧ τ = (named, (x, (s.2.ρ, s.2.salts), s.2.ρ', s.2.releases, s.2.published), l.map (·.2.2))

variable (classes : H.scoresToTry = classesOf) {x : (I.boundEnforcingProver IsValid H bound own t).Secrets}
  (fair : ∀ p s u, (I.batchProver IsValid H ⟨1, 1⟩ own).Admits x.1 [] (some (p, s)) u → Fair x.1.1 p (s, []) u)
include classes fair

attribute [local irreducible] drawSalts in
theorem acts {h} {keys : I.iop.Keys} (made : ∀ p, (keys.2 p).1 = (p, (I.iop.indexer.underOverride workFallback).evaluate h p)) :
    (calls I.iop).Acts (requestsOf x.2) (I.boundEnforcingProver IsValid H bound own t) (H.renewingService bound x.1.1) x keys h := by
  obtain ⟨x, named⟩ := x
  refine ⟨Rel x.1 named, ?_, ?_⟩
  · have e : ((I.boundEnforcingProver IsValid H bound own t).start keys (x, named)).run h = ((H.startBatchProver x.1).run h).map fun b => (b.1, named, b.2, []) :=
      RandomizedAlgorithm.run_bind ..
    rw [e]
    exact (own_start h).map_right fun a b k => ⟨k.1, [], nofun, rfl, rfl, k.2.1, k.2.2.1, by rw [k.2.2.2]; rfl⟩
  rintro earlier _ y ⟨⟩ ⟨_, ρ, salts, ρ', releases, published, opened⟩ _ - ok ⟨l, each, turns, rfl, ⟨⟩, count, rfl⟩
  dsimp only at count
  have more {y a b} {s : H.State} (k : Match x.1 named (y, a, b)) (c : s.openings.length = ((l.map (·.2.2)).map ended ++ [ended b]).count .batch) :
      Rel x.1 named (earlier ++ [.inl y]) (l.map (·.2.1) ++ [a]) ((l.map (·.2.2)).map ended ++ [ended b], s) (named, (x.1, (s.ρ, s.salts), s.ρ', s.releases, s.published), l.map (·.2.2) ++ [b]) :=
    ⟨l ++ [(y, a, b)], List.forall_mem_append.2 ⟨each, List.forall_mem_singleton.2 k⟩, by simp [turns], by simp, by simp, c, by simp⟩
  obtain y | ⟨n, p, slot, r⟩ := y
  swap
  · refine ⟨nofun, ?_⟩
    rintro _ ⟨⟩
    obtain ⟨name, at', ok⟩ := ok
    refine ⟨_, congrArg PMF.pure (Prod.ext ?_ rfl), l, each, by simpa using turns, rfl, rfl, count, rfl⟩
    rw [turns, List.getElem?_map] at at'
    obtain ⟨z, e, u⟩ := Option.map_eq_some_iff.1 at'
    have := congrArg (Option.map (·, ([] : Bytes))) (each z (List.mem_of_getElem? e) p name slot r u (fair _ _ _ ok))
    simpa [calls, lookUp, e, Function.comp_def] using this
  refine ⟨?_, nofun⟩
  rintro _ ⟨⟩
  by_cases allowed : bound.Admits ((l.map (·.2.2)).reduceOption.map (·.1)) (y.map (·.1))
  swap
  · simp only [HonestProvers.renewingService, Service.withRenewals, if_neg (mt (allows_iff ..).1 allowed), KeyedIOP.boundEnforcingProver, if_neg allowed]
    refine .pure ⟨none, ?_, by simp, rfl, more (b := none) (fun _ _ _ _ _ _ => rfl) (by simpa [ended] using count)⟩
    rw [show batchAt _ _ = none by simp [batchAt]]; rfl
  simp only [HonestProvers.renewingService, Service.withRenewals, if_pos ((allows_iff ..).2 allowed), KeyedIOP.boundEnforcingProver, if_pos allowed]
  obtain _ | ⟨p, name⟩ := y
  · simp only [KeyedIOP.batchProver, Option.map_none, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.bind_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨none, ?_, by simp, rfl, more (b := some (none, _)) (fun _ _ _ _ => nofun) (by simpa [ended, kind] using count)⟩
    rw [show batchAt _ _ = none by simp [batchAt]]; rfl
  · have k : Fair x.1 p ([], []) (named name) := fair p [] _ ok.2
    simp only [KeyedIOP.batchProver, HolographicProtocol.Keys.index, made, requestsOf, Sum.elim_inl, Option.map_some, Option.elim_some, HonestProvers.serviceWithEnvelopes, HonestProvers.service, k.scored classes,
      RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨_, bitCheck_last (bound := bound) (x := x.1) (by simp) count rfl, by simp, ?_, more (b := some (some p, _)) ?_ (by simpa [ended, kind] using count)⟩
    · simp [calls, List.mapM_map, Function.comp_def]
    · rintro _ _ slot r ⟨⟩ k
      simp [k.placed _ _ (.head _), k.shown _ _ (.head _), (k.right slot r.bits (.head _)).1]

theorem fair_calls {earlier y} (ok : (I.boundEnforcingProver IsValid H bound own t).Admits x earlier y ()) :
    (calls I.iop).Fair (requestsOf x.2) (fun _ => H.score x.1.1.1) (fun m l => m.elim (l = []) (I.iop.Admitted · l)) (Option.map I.iop.maxBatchSize)
      (fun m l => m.elim [] fun p => (List.range (I.iop.maxBatchSize p)).map (I.iop.bitsAt p x.1.1.1 x.1.1.2 (H.scored x.1.1.1 l))) t earlier y := by
  obtain ⟨x, named⟩ := x
  unfold Calls.Fair
  rw [turns_eq]
  obtain (_ | ⟨p, name⟩) | ⟨n, p, slot, r⟩ := y
  · exact ⟨(List.length_map _).trans_lt ok.1, rfl⟩
  · exact ⟨(List.length_map _).trans_lt ok.1, (fair p [] _ ok.2).admitted⟩
  obtain ⟨name, at', ok⟩ := ok
  have k := fair _ _ _ ok
  obtain ⟨lt, v⟩ := k.right slot r.bits (.head _)
  refine ⟨_, (List.getElem?_map ..).trans (congrArg _ at'), k.admitted, rfl, ?_, ?_⟩
  · simp [requestsOf, k.scored classes, lt, v]
  · rintro _ ⟨⟩
    exact ⟨by simp [requestsOf, k.placed _ _ (.head _)], score_ask classes (m := (r, slot)) (k.shown _ _ (.head _))⟩

omit classes fair
theorem true_iff {V : ParsedVerifierDescription} {s par} (meant : Says s par V) (p w g) {r : ProofRequest} (f : V.iop.WellFormed (0 :: r.prompt) r.output) :
    s.IsCorrectlyScored (weightsOf V w) (safeguardOf V g) r → V.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = V.iop.bits p w g (r.score :: r.prompt) r.output := fun k =>
  have v := meant.score w r f k.1
  ⟨v, k.2.trans (meant.bits p w g r v.1.1 f).symm⟩

/-- What the service for true requests admits is fair in the protocol. -/
theorem fair_true {files} {V : ParsedVerifierDescription} {s par} [V.Faithful] (meant : Says s par V) {x H bound own y l p shown} {u : List ProofRequest}
    (a : ((interp files V x).batchProver s.IsCorrectlyScored H bound own).Admits y l (some (p, shown)) u) : Fair (P := V.iopWith x) y.1 p (shown, []) u := by
  obtain ⟨a, b, c⟩ := a.2.2 p shown rfl
  have ok r (m : r ∈ u) (f : V.iop.WellFormed (0 :: r.prompt) r.output) := (true_iff meant p _ _ f) ((if_pos f).mp (b r m))
  have at' i r (e : u[i]? = some r) (f : V.iop.WellFormed (0 :: r.prompt) r.output) := (slot_verdict V (g := y.1.2) (p := p) (texts := u.map fun r => (r.score :: r.prompt, r.output))
    (by rw [List.map_map]; exact a) (by rw [List.getElem?_map, e]; rfl) (ok r (List.mem_of_getElem? e) f).1).imp_right (·.trans (ok r (List.mem_of_getElem? e) f).2.symm)
  refine ⟨?_, fun r m => ?_, fun i r m => (c i r m).1, fun i r m => (ok r (List.mem_of_getElem? (c i r m).1) (c i r m).2).1, fun i z m => ?_⟩
  · refine ⟨⟨(by simpa using a.1.1), fun i q m => ?_⟩, fun q m => ?_⟩
    · obtain ⟨r, e, rfl⟩ := Option.mem_map.1 (List.getElem?_map ▸ m)
      obtain ⟨r, d, rfl⟩ := Option.mem_map.1 (List.getElem?_zipIdx ▸ e)
      exact a.1.2 i ⟨r.prompt, r.output, 0⟩ (List.getElem?_map ▸ Option.mem_map_of_mem _ d)
    · obtain ⟨r, e, rfl⟩ := List.mem_map.1 m
      exact a.2 ⟨r.1.prompt, r.1.output, 0⟩ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx e))
  · by_cases f : V.iop.WellFormed (0 :: r.prompt) r.output
    exacts [.inl (ok r m f).1, .inr ⟨(if_neg f).mp (b r m), fun _ v => f ⟨Nat.succ_pos _, v.1.2⟩⟩]
  · obtain ⟨w, v, ⟨⟩⟩ := List.mem_map.1 ((List.mem_append.1 m).resolve_right nofun); exact at' _ _ (c _ _ v).1 (c _ _ v).2

end Proofs.Later
