-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.BridgeReach
import Proofs.Extra.Either
import Proofs.Extra.LaterServe
import Proofs.Extra.LiftCounting
import Proofs.Goals.ExtraSlotsLater

/-! Counting services that open slots serve and hide. -/

set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical Proofs.Conditions

namespace Proofs.Bridge
open Statements Proofs.Prover Proofs.Joint Proofs.Serves Proofs.Front Proofs.Core Proofs.Core.Serve Proofs.Core.At Proofs.Core.Hand Proofs.Core.Shared Proofs.Later Proofs.Blind.Kernel

abbrev callsIn {X Y Pf : Type} (l : List ((X ⊕ Y) × Pf)) : List (X × Pf) := l.filterMap fun (x, answer) => x.getLeft?.map (·, answer)
theorem callsIn_fst {X Y Pf : Type} (l : List ((X ⊕ Y) × Pf)) : (l.map (·.1)).filterMap Sum.getLeft? = (callsIn l).map (·.1) := by
  rw [List.filterMap_map, List.map_filterMap]; exact congrArg (List.filterMap · l) (funext fun ⟨x, _⟩ => by cases x <;> rfl)

def opening (P : HolographicProtocol) : Calls (Option P.BatchLayout) ProofStrings (Commitment × ProofStrings) (BatchInstruction P ⊕ ℕ × P.BatchLayout × ℕ × ℕ) (Option (StepAnswer × Bytes)) := let F := calls P
  ⟨F.key, Sum.elim F.call fun y => .inr (y.1, y.2.2.1, none, y.2.2.2), Sum.elim F.turn fun _ _ _ => none, Sum.elim F.shown fun _ => Option.map fun z => ((z.1, [([], z.2.2)]), [])⟩
theorem opening_turns {P} (requests l) : (opening P).turns (Sum.elim requests fun _ => []) l = (calls P).turns requests (l.filterMap Sum.getLeft?) := by
  rw [Calls.turns, Calls.turns, List.filterMap_filterMap]; exact congrArg (List.filterMap · l) (funext fun x => by cases x <;> rfl)

variable {I : KeyedIOP ProverDescription} {IsValid} {H : HonestProvers I.iop} {bound own t hash} {x : (I.boundEnforcingProver IsValid H bound own t).Secrets}

def Whole (z : Option (I.iop.BatchLayout × ℕ) × Logged × Option (Option I.iop.BatchLayout × StepAnswer)) : Prop := ∀ p name slot, z.1 = some (p, name) → slot < I.iop.maxBatchSize p →
  z.2.2.map (fun b => (b.2.1, b.2.2[slot]?.toList.map (([] : Bytes), ·.2))) = z.2.1.1.map fun e => (e.1, [([], e.2[slot]?.getD [])])
def Tied (x : I.iop.Secrets) (named : ℕ → List ProofRequest) (earlier : List (BatchInstruction I.iop)) (log : List Logged) (s : List Turn × H.State)
    (τ : (ℕ → List ProofRequest) × H.Memory × List (Option (Option I.iop.BatchLayout × StepAnswer))) : Prop :=
  ∃ l : List _, (∀ z ∈ l, Match x named z ∧ Whole z) ∧ earlier.filterMap Sum.getLeft? = l.map (·.1) ∧ log = l.map (·.2.1) ∧
    s.1 = (l.map (·.2.2)).map ended ∧ s.2.openings.length = s.1.count .batch ∧ τ = (named, (x, (s.2.ρ, s.2.salts), s.2.ρ', s.2.releases, s.2.published), l.map (·.2.2))

section
variable (classes : H.scoresToTry = classesOf) (fair : ∀ p s u, (I.batchProver IsValid H ⟨1, 1⟩ own).Admits x.1 [] (some (p, s)) u → Fair x.1.1 p (s, []) u)
include classes fair

attribute [local irreducible] drawSalts in
theorem opening_acts {h} {keys : I.iop.Keys} (made : ∀ p, (keys.2 p).1 = (p, (I.iop.indexer.underOverride workFallback).evaluate h p)) :
    (opening I.iop).Acts (Sum.elim (requestsOf x.2) fun _ => []) (I.slotOpeningProver IsValid H bound own t) (H.renewingService bound x.1.1) x keys h := by
  obtain ⟨x, named⟩ := x
  refine ⟨fun l => Tied x.1 named (l.filterMap Sum.getLeft?), ?_, ?_⟩
  · have e : ((I.slotOpeningProver IsValid H bound own t).start keys (x, named)).run h = ((H.startBatchProver x.1).run h).map fun b => (b.1, named, b.2, []) :=
      RandomizedAlgorithm.run_bind ..
    rw [e]
    exact (own_start h).map_right fun a b k => ⟨k.1, [], nofun, rfl, rfl, k.2.1, k.2.2.1, by rw [k.2.2.2]; rfl⟩
  rintro earlier _ y ⟨⟩ ⟨_, ρ, salts, ρ', releases, published, opened⟩ _ - ok ⟨l, each, turns, rfl, ⟨⟩, count, rfl⟩
  dsimp only at count
  have more {y a b} {s : H.State} (k : Match x.1 named (y, a, b) ∧ Whole (y, a, b)) (c : s.openings.length = ((l.map (·.2.2)).map ended ++ [ended b]).count .batch) :
      Tied x.1 named ((earlier ++ [Sum.inl (Sum.inl y)]).filterMap Sum.getLeft?) (l.map (·.2.1) ++ [a]) ((l.map (·.2.2)).map ended ++ [ended b], s) (named, (x.1, (s.ρ, s.salts), s.ρ', s.releases, s.published), l.map (·.2.2) ++ [b]) :=
    ⟨l ++ [(y, a, b)], List.forall_mem_append.2 ⟨each, List.forall_mem_singleton.2 k⟩, by simp [turns], by simp, by simp, c, by simp⟩
  obtain (y | ⟨n, p, slot, r⟩) | ⟨n, p, slot, _⟩ := y
  rotate_left
  · refine ⟨nofun, ?_⟩
    rintro _ ⟨⟩
    obtain ⟨name, at', ok⟩ := ok
    refine ⟨_, congrArg PMF.pure (Prod.ext ?_ rfl), l, each, by simpa using turns, rfl, rfl, count, rfl⟩
    rw [turns, List.getElem?_map] at at'
    obtain ⟨z, e, u⟩ := Option.map_eq_some_iff.1 at'
    have := congrArg (Option.map (·, ([] : Bytes))) ((each z (List.mem_of_getElem? e)).1 p name slot r u (fair _ _ _ ok))
    simpa [opening, calls, lookUp, e, Function.comp_def] using this
  · refine ⟨nofun, ?_⟩
    rintro _ ⟨⟩
    obtain ⟨name, at', -, lt, -⟩ := ok
    refine ⟨_, congrArg PMF.pure (Prod.ext ?_ rfl), l, each, by simpa using turns, rfl, rfl, count, rfl⟩
    rw [turns, List.getElem?_map] at at'
    obtain ⟨z, e, u⟩ := Option.map_eq_some_iff.1 at'
    have := congrArg (Option.map (·, ([] : Bytes))) ((each z (List.mem_of_getElem? e)).2 p name slot u lt)
    simpa [opening, lookUp, e, Function.comp_def] using this
  refine ⟨?_, nofun⟩
  rintro _ ⟨⟩
  by_cases allowed : bound.Admits ((l.map (·.2.2)).reduceOption.map (·.1)) (y.map (·.1))
  swap
  · simp only [HonestProvers.renewingService, Service.withRenewals, if_neg (mt (Later.allows_iff ..).1 allowed), KeyedIOP.slotOpeningProver, KeyedIOP.boundEnforcingProver, if_neg allowed]
    refine .pure ⟨none, ?_, by simp, rfl, more (b := none) ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (by simpa [ended] using count)⟩
    rw [show batchAt _ _ = none by simp [batchAt]]; rfl
  simp only [HonestProvers.renewingService, Service.withRenewals, if_pos ((Later.allows_iff ..).2 allowed), KeyedIOP.slotOpeningProver, KeyedIOP.boundEnforcingProver, if_pos allowed]
  obtain _ | ⟨p, name⟩ := y
  · simp only [KeyedIOP.batchProver, Option.map_none, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.bind_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨none, ?_, by simp, rfl, more (b := some (none, _)) ⟨fun _ _ _ _ => nofun, fun _ _ _ => nofun⟩ (by simpa [ended, kind] using count)⟩
    rw [show batchAt _ _ = none by simp [batchAt]]; rfl
  · have k : Fair x.1 p ([], []) (named name) := fair p [] _ ok.2
    simp only [KeyedIOP.batchProver, HolographicProtocol.Keys.index, made, requestsOf, Sum.elim_inl, Option.map_some, Option.elim_some, HonestProvers.serviceWithEnvelopes, HonestProvers.service, k.scored classes,
      RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro τ - _ - rfl
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_; rintro fresh - _ - rfl
    refine .pure ⟨_, bitCheck_last (bound := bound) (x := x.1) (by simp) count rfl, by simp, ?_, more (b := some (some p, _)) ⟨?_, by rintro _ _ slot ⟨⟩ lt; simp [lt]⟩ (by simpa [ended, kind] using count)⟩
    · simp [opening, calls, List.mapM_map, Function.comp_def]
    · rintro _ _ slot r ⟨⟩ k
      simp [k.placed _ _ (.head _), k.shown _ _ (.head _), (k.right slot r.bits (.head _)).1]

theorem opening_fair {earlier y} (ok : (I.slotOpeningProver IsValid H bound own t).Admits x earlier y ()) :
    (opening I.iop).Fair (Sum.elim (requestsOf x.2) fun _ => []) (fun _ => H.score x.1.1.1) (fun m l => m.elim (l = []) (I.iop.Admitted · l)) (Option.map I.iop.maxBatchSize) (turnBits H x.1.1) t earlier y := by
  obtain y | ⟨n, p, slot, _⟩ := y <;> rw [Calls.Fair, opening_turns]
  · exact fair_calls classes fair ok
  obtain ⟨name, at', ok, lt, rfl⟩ := ok
  have k : Fair x.1.1 p ([], []) (x.2 name) := fair p [] _ ok.2
  rw [Later.turns_eq]
  exact ⟨_, (List.getElem?_map ..).trans (congrArg _ at'), k.admitted, rfl, by simp [turnBits, requestsOf, k.scored classes, lt], nofun⟩
end

variable {keys : I.iop.Keys} (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32) (made : ∀ p, (keys.2 p).1.2 = I.iop.indexer.evaluate (ruledHash hash) p) {key}
  (inv : ∀ l s, Reach (I.boundEnforcingProver IsValid H bound own t) x keys hash key l s → Inv x.1.1 hash key bound x.2 l s)
include slots made inv

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify HonestProvers.startBatchProver in
theorem logged {l s} (r : Reach (I.slotOpeningProver IsValid H bound own t) x keys hash key l s) : Reach (I.boundEnforcingProver IsValid H bound own t) x keys hash key (callsIn l) s ∧
    (∀ p a, some (some p, a) ∈ s.2.2 → ∀ slot < I.iop.maxBatchSize p, ∃ o ∈ a.2[slot]?, slotNumber o.1 = slot ∧
      ∃ read, (decides (I.iop.checkWithoutMessages key.1 key.2.safeguardCommitment ⟨slot, read, o.2⟩ (p, keyAt hash p, a.1))).evaluate hash = true) ∧
    (∀ i p slot q a, (.inl (.inr (i, p, slot, q)), some a) ∈ l → ∃ b, s.2.2[i]? = some (some b) ∧ a.1.2 = b.2.2[slot]?.toList) ∧
    ∀ i p slot bits a, (.inr (i, p, slot, bits), a) ∈ l → (I.slotOpeningProver IsValid H bound own t).Admits x (l.map (·.1)) (.inr (i, p, slot, bits)) () ∧
      ∃ b ∈ s.2.2[i]?, a = b.map fun b => ((b.2.1, b.2.2[slot]?.toList.map ([], ·.2)), []) := by
  induction r with
  | start m => refine ⟨.start m, ?_, nofun, nofun⟩; obtain ⟨a, -, m⟩ := mem_bind.1 m; cases mem_pure.1 m; nofun
  | @step l s y u π s' _ ok m ih =>
    obtain ⟨_, memory, log⟩ := s
    obtain ⟨below, whole, shown, opened⟩ := ih
    have inv := inv _ _ below
    obtain ⟨⟩ := inv.same
    have left {α} {l : List α} {i : ℕ} {a} (e : l[i]? = some a) (l') : (l ++ l')[i]? = some a := (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
    have later {i p slot bits} (k : (I.slotOpeningProver IsValid H bound own t).Admits x (l.map (·.1)) (.inr (i, p, slot, bits)) ()) :
        (I.slotOpeningProver IsValid H bound own t).Admits x ((l ++ [(y, π)]).map (·.1)) (.inr (i, p, slot, bits)) () :=
      k.imp fun _ => And.imp_left fun e => by simp only [List.map_append, List.filterMap_append]; exact left e _
    obtain (y | ⟨n, p, slot, q⟩) | ⟨n, p, slot, bits⟩ := y
    · have next := below.step (y := Sum.inl y) (u := u) (π := π) (s' := s') (by rw [← callsIn_fst]; exact ok) (by exact m)
      suffices ∃ e, s'.2.2 = log ++ [e] ∧ ∀ p a, some (some p, a) = e → _ by
        obtain ⟨e, grown, new⟩ := this
        rw [grown]
        exact ⟨by simpa using next, fun p a m => (List.mem_append.1 m).elim (whole p a) fun m => new p a (List.mem_singleton.1 m),
          fun _ _ _ _ _ m => (shown _ _ _ _ _ (by simpa using m)).imp fun _ => And.imp_left (left · _), fun _ _ _ _ _ m => (opened _ _ _ _ _ (by simpa using m)).imp later (·.imp fun _ => And.imp_left (left · _))⟩
      by_cases allowed : bound.Admits (log.reduceOption.map (·.1)) (y.map (·.1)); swap
      · simp only [KeyedIOP.slotOpeningProver, KeyedIOP.boundEnforcingProver, if_neg allowed] at m
        cases mem_pure.1 m; exact ⟨_, rfl, nofun⟩
      simp only [KeyedIOP.slotOpeningProver, KeyedIOP.boundEnforcingProver, if_pos allowed] at m
      obtain ⟨a, ma, m⟩ := mem_bind.1 m
      obtain ⟨e, -, m⟩ := mem_bind.1 m
      cases mem_pure.1 m
      refine ⟨_, rfl, ?_⟩
      obtain _ | ⟨p, name⟩ := y <;> rintro _ _ ⟨⟩ i lt
      obtain ⟨z, ⟨ρ, salts⟩, ρ', releases, published⟩ := memory
      obtain rfl : z = x.1.1 := inv.ready.own
      obtain ⟨τ, mτ, m⟩ := mem_bind.1 ma
      obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
      obtain ⟨batch, mb, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      have pass := inv.ready.honours p ((x.2 name).map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (by rw [admittedTexts, List.map_map]; exact (ok.2.2.2 p [] rfl).1) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
      have named : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
      have seat : number (((batch.2 i).1.drop 1).take 4) = i := by rw [mem_ruled.1 mb, proveBatch_slot, number_four (lt.trans_le (slots p))]
      dsimp only [Option.elim, HolographicProtocol.Keys.index] at pass mb
      rw [made] at mb
      rw [← mem_ruled.1 mb] at pass
      obtain ⟨v, reads⟩ := Option.isSome_iff_exists.1 (pass.reads i lt)
      exact ⟨batch.2 i, by simp [lt], seat, v, Statements.checkWithoutTexts_iff.2 (read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) ((congrArg number named).trans seat) reads)⟩
    · have next := below.step (y := Sum.inr (n, p, slot, q)) (u := u) (π := π) (s' := s') (by rw [← callsIn_fst]; exact ok) (by exact m)
      cases mem_pure.1 m
      refine ⟨by simpa using next, whole, fun _ _ _ _ _ m => (List.mem_append.1 m).elim (shown _ _ _ _ _) fun m => ?_, fun _ _ _ _ _ m => (opened _ _ _ _ _ (by simpa using m)).imp_left later⟩
      obtain ⟨⟨⟩, e⟩ := Prod.mk.inj (List.mem_singleton.1 m)
      obtain ⟨b, d, rfl⟩ := Option.map_eq_some_iff.1 e.symm
      exact ⟨b, Option.join_eq_some_iff.1 d, rfl⟩
    cases mem_pure.1 m
    refine ⟨by simpa using below, whole, fun _ _ _ _ _ m => shown _ _ _ _ _ (by simpa using m), fun _ _ _ _ _ m => (List.mem_append.1 m).elim (fun m => (opened _ _ _ _ _ m).imp_left later) fun m => ?_⟩
    cases List.mem_singleton.1 m
    obtain ⟨L, turns, e, -⟩ := inv.log
    have lt := (List.getElem?_eq_some_iff.1 ok.choose_spec.1).1
    rw [callsIn_fst, callsIn_fst, List.length_map] at lt
    replace lt : n < log.length := by
      have a := congrArg List.length turns; have b := congrArg List.length e
      simp only [Later.turnsOf, List.length_filterMap_eq_countP, Option.isSome_map, List.length_map] at a b lt; exact lt.trans_eq (a.trans b.symm)
    exact ⟨later ok, log[n], List.getElem?_eq_getElem lt, by rw [List.getElem?_eq_getElem lt]; cases log[n] <;> rfl⟩

theorem opens (fair : ∀ p s u, (I.batchProver IsValid H ⟨1, 1⟩ own).Admits x.1 [] (some (p, s)) u → Fair x.1.1 p (s, []) u)
    (valid : ∀ p r, I.iop.WellFormed (0 :: r.prompt) r.output → IsValid (I.weights x.1.1.1) (I.safeguard x.1.1.2) r → r.bits = I.iop.bits p x.1.1.1 x.1.1.2 (r.score :: r.prompt) r.output)
    {proofs} (m : (key, proofs) ∈ (I.slotOpeningProver IsValid H bound own t).possibleRuns hash keys x) :
    (key, callsIn proofs) ∈ (I.boundEnforcingProver IsValid H bound own t).possibleRuns hash keys x ∧ ∀ i p slot bits answer, (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ name,
      (Later.turnsOf (callsIn proofs))[i]? = some (some (p, name), answer.map (·.1.1)) ∧ ∀ a ∈ answer, ∃ opening read, a.1.2 = [([], opening)] ∧
        (decides (I.iop.checkWithoutMessages key.1 key.2.safeguardCommitment ⟨slot, read, opening⟩ (p, keyAt hash p, a.1.1))).evaluate hash ∧
        (∀ r ∈ (x.2 name)[slot]?, I.iop.WellFormed (0 :: r.prompt) r.output → read = bits ∧ bits = r.bits) ∧
        ∀ r shown, (.inr (i, p, slot, r), some shown) ∈ callsIn proofs → ∃ client, shown.1.2 = [(client, opening)] ∧ slotNumber client = slot := by
  obtain ⟨n, k, session, e, view, m, ⟨⟩⟩ := m
  obtain ⟨-, s, r⟩ := reach_of_real session view m
  rw [e] at r
  obtain ⟨r, whole, shown, opened⟩ := logged slots made inv r
  refine ⟨let ⟨z, a, b⟩ := r.real 0 le_rfl; ⟨_, _, z, a, _, b, rfl⟩, fun i p slot bits answer m => ?_⟩
  obtain ⟨⟨name, at', ok, lt, rfl⟩, b, got, rfl⟩ := opened _ _ _ _ _ m
  obtain ⟨L, turns, logs, each⟩ := (inv _ _ r).log
  have left : ((callsIn view.proofs).map (·.1)).filterMap Sum.getLeft? = L.map (·.1) := by
    have := congrArg (List.map (·.1)) turns
    rw [List.map_map, Later.turnsOf, List.map_filterMap] at this
    rw [List.filterMap_map]
    exact (List.filterMap_congr fun | (.inl _, _), _ => rfl | (.inr _, _), _ => rfl).trans this
  rw [callsIn_fst, left, List.getElem?_map] at at'
  obtain ⟨⟨_, a⟩, z, ⟨⟩⟩ := Option.map_eq_some_iff.1 at'
  obtain rfl : a.map (some p, ·) = b := by simpa only [logs, List.getElem?_map, z, Option.map_some, Option.mem_def, Option.some.injEq] using got
  refine ⟨name, by rw [turns, List.getElem?_map, z]; cases a <;> rfl, ?_⟩
  obtain _ | a := a <;> rintro _ ⟨⟩
  obtain ⟨o, (u : _ = _), seat, read, pass⟩ := whole p a (List.mem_of_getElem? got) slot lt
  refine ⟨o.2, read, by dsimp only; rw [u]; rfl, pass, fun q placed formed => ?_, fun q c m => ?_⟩
  · obtain ⟨d, f, g⟩ := ok.2
    obtain ⟨admitted, all, -⟩ := g p [] rfl
    have k := fair p [(slot, q)] (x.2 name) ⟨d, nofun, by rintro _ _ ⟨⟩; exact ⟨admitted, all, by rintro _ _ (_ | ⟨_, ⟨⟩⟩); exact ⟨placed, formed⟩⟩⟩
    have right := (k.right slot q.bits (.head _)).2
    obtain ⟨_, u', pass', -⟩ := (each _ (List.mem_of_getElem? z) a rfl).2 p name rfl slot q placed (k.shown _ _ (.head _)) (valid p q formed ((if_pos formed).mp (all q (List.mem_of_getElem? placed))))
    cases u.symm.trans u'
    rw [Statements.checkWithoutTexts_iff] at pass pass'
    exact ⟨(Option.some.inj (pass.symm.trans pass')).trans right.symm, right⟩
  obtain ⟨⟨_ | _, _⟩, m, ⟨⟩⟩ := List.mem_filterMap.1 m
  obtain ⟨_, e, v⟩ := shown _ _ _ _ _ m
  cases got.symm.trans e
  exact ⟨o.1, by rw [v, u]; rfl, seat⟩

omit slots made inv

theorem opening_hides [KL.Final.Intake] {files data A} {V : ParsedVerifierDescription} (is : Is files V) (passes : checkProverDescription files data = some A) (x : DomainSeparators) {bound : ChosenProofBound} (covered : A.Covers bound)
    {s par} (meant : Says s par V) (test) : ∃ S, (opening (V.iopWith x)).Blind S ∧ ∀ own, ∀ y ∈ (interp files V x).provers data own, ∀ t N,
    HidesAfter ((interp files V x).slotOpeningProver s.IsCorrectlyScored y.1 bound own t) S 1 ((interp files V x).forSpec s test).index N fun n m _ => lateBound bound.links n m t := by
  obtain ⟨S, blind, zk⟩ := calls_hide' (Keys := (V.iopWith x).Keys) is passes x covered (opening (V.iopWith x)) none
  refine ⟨S, blind, ?_⟩
  rintro own _ ⟨all, same, rfl⟩ t N
  let all' : ProverSetup V own := { all with scoresToTry := classesOf }
  have := all.faithful
  exact same% (zk all' same ((interp files V x).slotOpeningProver s.IsCorrectlyScored (all'.provers.labelled x) bound own t) (·.1) (fun z => Sum.elim (requestsOf z.2) fun _ => []) ((interp files V x).forSpec s test).index N t
    (fun z h keys made => opening_acts (I := interp files V x) rfl (fun _ _ _ => fair_true meant) (Hand.keys_eq made)) fun z l y u a => opening_fair (I := interp files V x) rfl (fun _ _ _ => fair_true meant) a)

theorem _root_.Proved.boundEnforcingProversOpenSlots [KL.Final.Intake] : delta% Statements.Goal.boundEnforcingProversOpenSlots := by
  let ck := false
  refine ⟨fun pp => ?_, ?_, ?_⟩
  · obtain ⟨V, chosen, tells⟩ := reads pp.toSeparatedParameters
    suffices ∀ I, I = interp pp.description V pp.separators → ∀ p w g texts slot, I.iop.bitsAt p w g texts slot < 2 ^ pp.onTensors.bitCount from this _ (chosen.interpret pp.separators)
    rintro _ rfl; exact tells.few
  · rintro pp H secrets t ⟨join, m⟩
    obtain ⟨few, inv⟩ := counting_inv pp (if ck then pp.separatorsPass else pure true) _ rfl secrets _ m t
    refine ⟨⟨few.1, fun keys s y u => by cases y; exacts [few.2 keys s _ u, trivial]⟩, fun hash keys made held named C first proofs out => ?_⟩
    obtain ⟨a, b⟩ := inv hash keys made (held, named)
    obtain ⟨-, rfl⟩ := Honest.keys_eq (I := pp.translated) (spec := pp.onTensors) (test := pure true) made
    obtain ⟨V, chosen, tells⟩ := reads pp.toSeparatedParameters
    suffices ∀ I, I = interp pp.description V pp.separators → ∀ secrets, ∀ y ∈ I.provers pp.proverDescription secrets, ∀ x : secrets, (∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32) ∧
        (∀ p s u, (I.batchProver pp.onTensors.IsCorrectlyScored y.1 ⟨1, 1⟩ secrets).Admits x [] (some (p, s)) u → Fair x.1 p (s, []) u) ∧
        ∀ p r, I.iop.WellFormed (0 :: r.prompt) r.output → pp.onTensors.IsCorrectlyScored (I.weights x.1.1) (I.safeguard x.1.2) r → r.bits = I.iop.bits p x.1.1 x.1.2 (r.score :: r.prompt) r.output by
      obtain ⟨slots, fair, valid⟩ := this _ (chosen.interpret pp.separators) _ _ m held
      exact opens (x := (held, named)) slots (fun _ => rfl) (fun l s r => by induction r with | start m => exact a _ m | step _ ok m ih => exact b _ _ _ _ _ ok ih _ m) fair valid out
    rintro _ rfl secrets _ ⟨s, -, rfl⟩ x
    have := s.faithful
    exact ⟨fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le, fun _ _ _ => fair_true tells, fun p r f v => ((true_iff tells p _ _ f) v).2⟩
  have each (pp : BatchProverParameters flashProveChecker flashProveTranslator) : ∃ S, (opening pp.translated.iop).Blind S ∧ ∀ own, ∀ y ∈ pp.translated.provers pp.proverDescription own, ∀ t N,
      HidesAfter (pp.translated.slotOpeningProver pp.onTensors.IsCorrectlyScored y.1 pp.chosen own t) S 1 (pp.translated.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index N fun n m _ => lateBound pp.chosen.links n m t := by
    obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    rw [show pp.translated = _ from chose.interpret _]
    exact opening_hides chose.is pp.proverPasses _ pp.covered.1 meant _
  choose S blind each using each
  exact ⟨S, fun pp _ _ _ _ => blind pp _ _ _ rfl rfl rfl, fun ι pp H secrets specified => late_errors_at pp (Z := fun t i => (pp i).translated.slotOpeningProver (pp i).onTensors.IsCorrectlyScored (H i) (pp i).chosen (secrets i) t)
    _ (fun i => (Hand.indexers_few ck _).bound) fun i t N => let ⟨_, m⟩ := specified i; each (pp i) _ _ m t N⟩

end Proofs.Bridge
