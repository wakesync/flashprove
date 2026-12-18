-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Kernel
import Proofs.Core.HandFiles
import Proofs.Core.Queries
import Proofs.Goals.Batches

/-! Services hide the requests of other clients. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Core.Hand
open Statements Proofs.Front Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel

export Proofs.Serves (slot_verdict)

/-- What the service admits is fair in the protocol. -/
theorem fair_of {files} {V : ParsedVerifierDescription} {s par} [V.Faithful] (meant : Says s par V) {x test H bound own y l p shown} {u : List ProofRequest}
    (a : ((interp files V x).openService s test H bound own).Admits y l (some (p, shown)) u) : Fair (P := V.iopWith x) y.1 p shown u := by
  obtain ⟨a, b, c, d⟩ := a.2 p shown.1 shown.2 rfl
  have ok r (m : r ∈ u) (f : V.iop.WellFormed (0 :: r.prompt) r.output) := ((meant.valid p _ _ r).1 ⟨(if_pos f).mp (b r m), f⟩).2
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
  · obtain m | m := List.mem_append.1 m
    · obtain ⟨w, v, ⟨⟩⟩ := List.mem_map.1 m; exact at' _ _ (c _ _ v).1 (c _ _ v).2
    · obtain ⟨r, e, f, rfl⟩ := d i z m; exact at' _ _ e f

/-- The error at n queries in the session, m before it and k turns, without that of the rule for work. -/
def handBound (links n m k : ℕ) : ℝ≥0∞ := setBound links (n + k + m) k + Shared.opened n k

theorem handBound_mono {l l' n n' m m' j k} (a : l ≤ l') (b : n ≤ n') (b' : n + m ≤ n' + m') (c : j ≤ k) : handBound l n m j ≤ handBound l' n' m' k :=
  add_le_add (setBound_mono a (by omega) c) (by simp only [Shared.opened]; gcongr)

theorem handBound_links (t : StepCount) : handBound (2 ^ 15) (2 ^ 64) (2 ^ 54) t + (1 : ℕ) / 2 ^ 250 ≤ renewalError t + 5 * t ^ 2 / 2 ^ 183 := by
  letI := Late.lifetime t
  show handBound (2 ^ 15) (2 ^ 64) (2 ^ 54) Lifetime.turns + (1 : ℕ) / 2 ^ 250 ≤ renewalError Lifetime.turns + 5 * Lifetime.turns ^ 2 / 2 ^ 183
  simp only [handBound, setBound, Shared.opened, KL.Klv.linkBound, renewalError]; over_turns

theorem handBound_copy : handBound 0 (2 ^ 64) (2 ^ 54) (2 ^ 15) + (1 : ℕ) / 2 ^ 250 ≤ 1 / 2 ^ 146 := by
  simp only [handBound, setBound, Shared.opened, KL.Klv.linkBound]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

variable [KL.Final.Intake] {files data A} {V : ParsedVerifierDescription} {s par} (is : Is files V) (passes : checkProverDescription files data = some A) (x : DomainSeparators) {bound : ChosenProofBound} (covered : A.Covers bound)

include is passes covered in
/-- One simulator for all provers with a state that act as specified services. -/
theorem front_hides {Keys K X W Pf : Type} (F : Front (Option (V.iopWith x).BatchLayout) ProofStrings K X W Pf) : ∃ S : StatefulSimulator Keys K X Pf, ∀ {own} (all : ProverSetup V own), (∀ i, all.description i = used files data V i) →
    let H := all.provers.labelled x; ∀ Secrets State start prove Admits (secrets : Secrets → own) (index : DeterministicAlgorithm (Option Keys)) N, let Z : StatefulProver Keys K X Pf := ⟨Secrets, W, State, start, prove, Admits⟩
      (∀ z h keys k, index.evaluate h = some keys → Front.Acts (Z := Z) F (H.renewingService bound (secrets z).1) z keys (min k N) h) →
      (∀ z l y u, Admits z l y u → (F.mode y).elim ((F.batch y u).members.map (·.1) = []) ((V.iopWith x).Admitted · ((F.batch y u).members.map (·.1))) ∧
        F.Serves (fun _ => H.score (secrets z).1.1) (Option.map (V.iopWith x).maxBatchSize) (H.renewingLeak (secrets z).1) y u) →
      HidesAfter Z S 1 index N fun n m k => handBound bound.links n m (min k N) := by
  obtain ⟨D, backs⟩ := hand_service (files := V) x bound (used files data V)
  refine ⟨D.elim ⟨Unit, fun _ => pure (F.key default .empty, ()), fun _ _ => none, fun _ _ => pure (F.out (.empty, [], []), ())⟩ (F.simulator Keys), ?_⟩
  intro own all same H _ _ _ _ _ secrets index N Z acts fair n m k session keys Q short made
  have := all.faithful
  let z := secrets session.secrets
  let setup : ProverSetup V {z.1} := { all with areWitnesses := fun _ e => e ▸ all.areWitnesses _ z.2 }
  have e : H.renewingService bound z.1 = ((Own.total setup).provers.labelled x).renewingService bound z.1 := (Own.total_framed setup all.scoresToTry x).2 bound
  obtain ⟨d, ⟨⟩, near⟩ := backs (Own.total setup) z.1 (funext same) (show AllowsLinks _ (all.description 0) _ _ by rw [same]; exact renews is passes covered.1 covered.2) (n + min k N) m (min k N) Q short
  rw [← e] at near
  exact (Front.hides (Z := Z) F d near session keys le_rfl le_rfl (fun f => acts _ _ _ _ (made f)) (fair _)).mono (add_right_comm ..).le

include is passes covered in
theorem interp_hides (meant : Says s par V) (test) : ∃ S, ∀ own, ∀ y ∈ (interp files V x).provers data own, ∀ N,
    HidesAfter ((interp files V x).openService s test y.1 bound own) S 1 ((interp files V x).forSpec s test).index N fun n m k => handBound bound.links n m (min k N) := by
  obtain ⟨S, zk⟩ := front_hides (Keys := ((interp files V x).forSpec s test).Keys) is passes x covered (alone (V.iopWith x))
  refine ⟨S, ?_⟩
  rintro own _ ⟨all, same, rfl⟩ N
  let all' : ProverSetup V own := { all with scoresToTry := classesOf }
  have := all.faithful
  let Z := (interp files V x).openService s test (all'.provers.labelled x) bound own
  refine same% (zk all' same Z.Secrets Z.State Z.start Z.prove Z.Admits id ((interp files V x).forSpec s test).index N (fun z h keys k made => alone_acts (I := interp files V x) rfl made fun _ _ _ _ => fair_of meant)
    fun z l y u a => ⟨by obtain _ | ⟨p, shown⟩ := y; exacts [rfl, (congrArg ((V.iopWith x).Admitted p) members_fst).mpr (fair_of meant a).admitted],
      _, _, _, y, rfl, rfl, rfl, by cases y <;> rfl, rfl, by rintro p shown rfl; exact fair_of meant a⟩)

abbrev Service' := BatchProverParameters flashProveChecker flashProveTranslator
abbrev indexAt (pp : Service') := (pp.translated.forSpec pp.onTensors (pure true)).index

theorem services_after (pp : Service') : pp.chosen.links ≤ 2 ^ 15 ∧ ∃ S, ∀ own, ∀ y ∈ pp.translated.provers pp.proverDescription own, ∀ N,
    HidesAfter (pp.translated.openService pp.onTensors (pure true) y.1 pp.chosen own) S 1 (indexAt pp) N fun n m k => handBound pp.chosen.links n m (min k N) := by
  obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
  refine ⟨(renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).2.1.1, ?_⟩
  unfold indexAt
  rw [show pp.translated = _ from chose.interpret _]
  exact interp_hides chose.is pp.proverPasses _ pp.covered.1 meant _

/-- The two errors of the page, for any provers that hide as the services do. -/
theorem hides_rows {ι} (pp : ι → Service') {K X Pf : ι → Type} {Z : ∀ i, StatefulProver (pp i).iop.Keys (K i) (X i) (Pf i)} {S}
    (each : ∀ i N, HidesAfter (Z i) (S i) 1 (indexAt (pp i)) N fun n m k => handBound (pp i).chosen.links n m (min k N)) :
    let Hides (turns : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge (fun i => indexAt (pp i)) Z S (fun _ => turns) fun n _ => if n ≤ 2 ^ 64 then ε else 1
    (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧ ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  intro Hides
  have all (links N ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : handBound links (2 ^ 64) (2 ^ 54) N + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides N ε := by
    refine picked 1 (ε := fun n m _ => handBound links n m N) (fun i => (Honest.generate_few _).bound) (fun i => ?_) fun n m _ => ?_
    · exact fun n u k session keys Q a b => (each i N n u k session keys Q a b).mono (add_le_add (handBound_mono (le i) le_rfl le_rfl (min_le_right ..)) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (handBound_mono le_rfl (by omega) (by omega) le_rfl) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ (fun i => (services_after _).1) (handBound_links t), fun none => all 0 _ _ (fun i => (none i).le) handBound_copy⟩

end Proofs.Core.Hand
