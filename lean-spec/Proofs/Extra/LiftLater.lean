-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandHides
import Proofs.Extra.LiftShows
import Proofs.Extra.LiftStands

/-! Services that show requests and bits at later calls hide all else. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Core.Hand
open Statements Proofs.Front Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel

/-- The bits at all slots of a turn. -/
def turnBits {P : HolographicProtocol} (H : HonestProvers P) (x : P.Secrets) (m : Option P.BatchLayout) (l : List ClientRequest) : List ℕ :=
  m.elim [] fun p => (List.range (P.maxBatchSize p)).map (P.bitsAt p x.1 x.2 (H.scored x.1 l))

theorem leak_all {P : HolographicProtocol} (H : HonestProvers P) (x : P.Secrets) (m l) (a : m = none → l = []) :
    H.renewingLeak x ⟨m, l.map (·, true)⟩ = PMF.pure (l.zipIdx.map (Prod.map (H.score x.1) id), turnBits H x m l) := by
  obtain _ | p := m; · rw [a rfl]; rfl
  simp [HonestProvers.renewingLeak, HonestProvers.leakWithBits, HonestProvers.told, turnBits, List.zipIdx_map, List.filter_map, Function.comp_def]; rfl

def lateBound (links n m t : ℕ) : ℝ≥0∞ := handBound links n m t + lateError (n + t) t

theorem lateBound_mono {l l' n n' m m' t} (a : l ≤ l') (b : n ≤ n') (b' : n + m ≤ n' + m') : lateBound l n m t ≤ lateBound l' n' m' t :=
  add_le_add (handBound_mono a b b' le_rfl) (by simp only [lateError]; gcongr)

theorem lateBound_links (t : StepCount) : lateBound (2 ^ 15) (2 ^ 64) (2 ^ 54) t + (1 : ℕ) / 2 ^ 250 ≤ renewalError t + 5 * t ^ 2 / 2 ^ 183 := by
  letI := Late.lifetime t
  show lateBound (2 ^ 15) (2 ^ 64) (2 ^ 54) Lifetime.turns + (1 : ℕ) / 2 ^ 250 ≤ renewalError Lifetime.turns + 5 * Lifetime.turns ^ 2 / 2 ^ 183
  simp only [lateBound, lateError, handBound, setBound, Shared.opened, KL.Klv.linkBound, renewalError]; over_turns

theorem lateBound_copy : lateBound 0 (2 ^ 64) (2 ^ 54) (2 ^ 15) + (1 : ℕ) / 2 ^ 250 ≤ 1 / 2 ^ 146 := by
  simp only [lateBound, lateError, handBound, setBound, Shared.opened, KL.Klv.linkBound]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

section
variable [KL.Final.Intake] {files data A} {V : ParsedVerifierDescription} (is : Is files V) (passes : checkProverDescription files data = some A) (x : DomainSeparators) {bound : ChosenProofBound} (covered : A.Covers bound)

include is passes covered in
/-- One simulator for all provers with a state that act as specified services, with later showings. -/
theorem calls_hide' {Keys K X Pf : Type} (F : Calls (Option (V.iopWith x).BatchLayout) ProofStrings K X Pf) (blank : Pf) : ∃ S : StatefulSimulator Keys K X Pf, F.Blind S ∧ ∀ {own} (all : ProverSetup V own), (∀ i, all.description i = used files data V i) →
    let H := all.provers.labelled x; ∀ (Z : StatefulProver Keys K X Pf) (secrets : Z.Secrets → own) (requests : Z.Secrets → X → List ClientRequest) (index : DeterministicAlgorithm (Option Keys)) N t,
      (∀ z h keys, index.evaluate h = some keys → F.Acts (requests z) Z (H.renewingService bound (secrets z).1) z keys h) →
      (∀ z l y u, Z.Admits z l y u → F.Fair (requests z) (fun _ => H.score (secrets z).1.1) (fun m l => m.elim (l = []) ((V.iopWith x).Admitted · l)) (Option.map (V.iopWith x).maxBatchSize) (turnBits H (secrets z).1) t l y) →
      HidesAfter Z S 1 index N fun n m _ => lateBound bound.links n m t := by
  obtain ⟨D, backs⟩ := late_service (files := V) x bound (used files data V)
  refine ⟨D.elim ⟨Unit, fun _ => pure (F.key default .empty, ()), fun _ _ => none, fun _ _ => pure (blank, ())⟩ (F.simulator Keys), by cases D; exacts [fun _ _ _ _ _ _ => rfl, F.blind _], ?_⟩
  intro own all same H Z secrets requests index N t acts fair n m k session keys Q short made
  have := all.faithful
  let z := secrets session.secrets
  let setup : ProverSetup V {z.1} := { all with areWitnesses := fun _ e => e ▸ all.areWitnesses _ z.2 }
  have e : H.renewingService bound z.1 = ((Own.total setup).provers.labelled x).renewingService bound z.1 := (Own.total_framed setup all.scoresToTry x).2 bound
  obtain ⟨d, ⟨⟩, near⟩ := backs (Own.total setup) z.1 (funext same) (show AllowsLinks _ (all.description 0) _ _ by rw [same]; exact renews is passes covered.1 covered.2) (n + t) m t Q short
  rw [← e] at near
  refine (Calls.hides F _ d near session keys (fun μ l a => ⟨?_, leak_all H z.1 μ l (by rintro rfl; exact a)⟩) (fun f => acts _ _ _ (made f)) (fair _)).mono (le_of_eq ?_)
  · obtain _ | p := μ; exacts [(congrArg List.length a).trans_le (Nat.zero_le _), Late.few_requests a.1]
  simp only [lateBound, handBound]; ring

include is passes covered in
theorem calls_hide {Keys K X Pf : Type} (F : Calls (Option (V.iopWith x).BatchLayout) ProofStrings K X Pf) (blank : Pf) : ∃ S : StatefulSimulator Keys K X Pf, ∀ {own} (all : ProverSetup V own), (∀ i, all.description i = used files data V i) →
    let H := all.provers.labelled x; ∀ (Z : StatefulProver Keys K X Pf) (secrets : Z.Secrets → own) (requests : Z.Secrets → X → List ClientRequest) (index : DeterministicAlgorithm (Option Keys)) N t,
      (∀ z h keys, index.evaluate h = some keys → F.Acts (requests z) Z (H.renewingService bound (secrets z).1) z keys h) →
      (∀ z l y u, Z.Admits z l y u → F.Fair (requests z) (fun _ => H.score (secrets z).1.1) (fun m l => m.elim (l = []) ((V.iopWith x).Admitted · l)) (Option.map (V.iopWith x).maxBatchSize) (turnBits H (secrets z).1) t l y) →
      HidesAfter Z S 1 index N fun n m _ => lateBound bound.links n m t :=
  (calls_hide' is passes x covered F blank).imp fun _ k => k.2
end

/-- From these bounds to the two errors. -/
theorem late_errors {ι : Type} (pp : ι → BatchProverParameters flashProveChecker flashProveTranslator) {K X Pf : ι → Type} {Z : ℕ → ∀ i, StatefulProver (pp i).iop.Keys (K i) (X i) (Pf i)} {S : ∀ i, StatefulSimulator _ _ _ _}
    (each : ∀ i t N, HidesAfter (Z t i) (S i) 1 (oldArgument (pp i).toSeparatedParameters).index N fun n m _ => lateBound (pp i).chosen.links n m t) :
    let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ calls, StatefulProver.ZeroKnowledge (fun i => (oldArgument (pp i).toSeparatedParameters).index) (Z t) S calls fun n _ => if n ≤ 2 ^ 64 then ε else 1
    (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧ ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  intro Hides
  have few i : (pp i).chosen.links ≤ 2 ^ 15 := let ⟨_, chose, _⟩ := reads (pp i).toSeparatedParameters; (renews chose.is (pp i).proverPasses (pp i).covered.1.1 (pp i).covered.1.2).2.1.1
  have all (links t ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : lateBound links (2 ^ 64) (2 ^ 54) t + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides t ε := fun calls => by
    refine picked 1 (ε := fun n m _ => lateBound links n m t) (fun i => (Honest.indexer_few _).bound) (fun i n u k session keys Q a b => ?_) fun n m _ => ?_
    · exact (each i t _ n u k session keys Q a b).mono (add_le_add (lateBound_mono (le i) le_rfl le_rfl) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (lateBound_mono le_rfl (by omega) (by omega)) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ few (lateBound_links t), fun none => all 0 _ _ (fun i => (none i).le) lateBound_copy⟩

end Proofs.Core.Hand
