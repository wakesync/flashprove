-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.Theorems
import Proofs.Steps.Stable
import Proofs.Steps.hides
import Proofs.Tie.Few
import Proofs.Tie.Iff
import Proofs.Tie.Says
import Proofs.Tie.Wire

/-! Public parameters are read as a verifier description, and their spec says what its protocol claims. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Core
open Statements Proofs.Front

def interp (files : VerifierDescription) (V : ParsedVerifierDescription) (x : DomainSeparators) : KeyedIOP ProverDescription :=
  ⟨V.iopWith x, fun i bytes => if i ≤ V.last ∧ bytes.isSome = V.sharedSlots i then V.readBatchLayout (.ofNat _ i, bytes.getD []) else none,
    fun p => (files.raw (.ofNat _ p.1)).key (P := V.iop) p, fun p => (files.raw (.ofNat _ p.1)).commitKey (P := V.iop) p, weightsOf V, safeguardOf V,
    fun data secrets => {y | ∃ setup : ProverSetup V secrets, (∀ i, setup.description i = used files data V i) ∧
      y = ⟨setup.provers.labelled x, fun ρ ρ' ofSafeguard => if ofSafeguard then ρ' ofSafeguard else ρ ofSafeguard⟩}⟩

/-- The description that both boxes choose. It doesn't depend on the labels. -/
def Chosen [KL.Final.Intake] (files : VerifierDescription) (V : ParsedVerifierDescription) : Prop :=
  chosen (fun V : ParsedVerifierDescription => V.last = files.last ∧ ∀ i, (files.raw i).ReadAs (V.variant (.ofNat _ i))) = some V

theorem Chosen.is [KL.Final.Intake] {files V} (h : Chosen files V) : Is files V := chosen_spec h
/-- The same without labels. -/
def bare [KL.Final.Intake] (files : VerifierDescription) (V : ParsedVerifierDescription) : KeyedIOP ProverDescription :=
  ⟨V.iop, fun i bytes => if i ≤ V.last ∧ bytes.isSome = V.sharedSlots i then V.readBatchLayout (.ofNat _ i, bytes.getD []) else none,
    fun p => (files.raw (.ofNat _ p.1)).key (P := V.iop) p, fun p => (files.raw (.ofNat _ p.1)).commitKey (P := V.iop) p, weightsOf V, safeguardOf V,
    fun data secrets => {y | ∃ setup : ProverSetup V secrets, (∀ i, setup.description i = used files data V i) ∧
      y = ⟨setup.provers, fun ρ ρ' ofSafeguard => if ofSafeguard then ρ' ofSafeguard else ρ ofSafeguard⟩}⟩
theorem Chosen.bare [KL.Final.Intake] {files V} (h : Chosen files V) : translate files = bare files V := by
  unfold Statements.translate; rw [show chosen _ = some V from h]; rfl
theorem Chosen.interpret [KL.Final.Intake] {files V} (h : Chosen files V) (x) : (translate files).under x = interp files V x := by
  rw [h.bare]
  have e : ((Core.bare files V).under x).provers = (interp files V x).provers := funext₂ fun data secrets => Set.ext fun y =>
    ⟨fun ⟨_, ⟨s, a, rfl⟩, e⟩ => ⟨s, a, e⟩, fun ⟨s, a, e⟩ => ⟨_, ⟨s, a, rfl⟩, e⟩⟩
  exact congrArg (fun p => ({ interp files V x with provers := p } : KeyedIOP _)) e
theorem Chosen.tools [KL.Final.Intake] {files V} (h : Chosen files V) (x) : (flashProveTranslator.translate files).under x = interp files V x := h.interpret x

/-- **The tie**: all that the proofs need of a spec and the description that passes with it. -/
structure Says (s : SpecOnTensors) (par : BatchShapes) (V : ParsedVerifierDescription) : Prop where
  parameters : par = parOf V
  tokens : s.text.vocab = V.model.tokens ∧ s.text.start = V.model.firstToken
  model : ∀ w, s.IsModel (weightsOf V w)
  constraints : ∀ g, s.AreConstraints (safeguardOf V g)
  lists : ∀ p r, V.iop.Allows p (r.score :: r.prompt) ↔ s.Permits r
  listed : ∀ r, s.Permits r → r.score ∈ s.scores
  cold : ∀ r, r.score ∈ s.scores → (request (r.score :: r.prompt) r.output).temperature = 0 → s.Permits r
  small : ∀ c ∈ s.scores, c < 42
  formedAt : ∀ r n, s.WellFormed r n ↔ (∀ x ∈ r.prompt, x < 2 ^ 32) ∧ (request (r.score :: r.prompt) r.output).Fits V.model.tokens n V.model.firstToken
  score : ∀ w r, V.iop.WellFormed (0 :: r.prompt) r.output → s.HasScore (weightsOf V w) r → V.iop.ValidOutput w (r.score :: r.prompt) r.output
  scored : ∀ w r, s.Permits r → V.iop.ValidOutput w (r.score :: r.prompt) r.output → s.HasScore (weightsOf V w) r
  bits : ∀ p w g r, r.score < 42 → V.iop.WellFormed (0 :: r.prompt) r.output → V.iop.bits p w g (r.score :: r.prompt) r.output = s.bits (weightsOf V w) (safeguardOf V g) r
  few : ∀ p w g texts slot, V.iop.bitsAt p w g texts slot < 2 ^ s.bitCount
  committable : V.FixNothing ∨ Nonempty V.iop.Weights
  fewBits : ∀ W G r, s.bits W G r < 2 ^ s.bitCount
  validIff : ∀ w g r, s.IsValid (weightsOf V w) (safeguardOf V g) r ↔ s.MeetsScore (weightsOf V w) r ∧ r.bits = s.bits (weightsOf V w) (safeguardOf V g) r

theorem says_of [KL.Final.Intake] {s par files V} (passes : checkVerifierDescription s par files) (is : Is files V) : Says (s.onTensors tensorReaders) (shapesOf files) V := by
  have t := Tie.tokens passes is
  have few := Tie.vocab_small passes
  have zero := Tie.one_set passes 0
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := Tie.seat passes
  have bits w g (r : ProofRequest) (c : r.Carries r.decoded) := Tie.bits_same (s := s) (read := tensorReaders) (W := weightsOf V w) c (Tie.one_set passes _) (Tie.instances h (safeguardOf V g)) (Tie.nodes h)
  have formed r n : (s.record tensorReaders).WellFormed r n ↔ _ := t.1 ▸ t.2 ▸ Tie.formed_iff s _ r n
  refine ⟨par_eq is, t, fun w => Tie.record_model.1 (Tie.opened passes is w).2, fun g => Tie.record_constraints passes (Tie.constraints passes is g),
    fun p r => (Tie.lists passes is p r).trans Tie.permits_eq.symm, fun r a => Tie.scores_eq ▸ Tie.listed _ _ r (Tie.permits_eq.1 a), fun r a b => Tie.permits_eq.2 (Tie.cold _ _ r (Tie.scores_eq ▸ a) b),
    fun c a => Tie.small _ _ c (Tie.scores_eq ▸ a), fun r n => (Tie.wellFormed_eq few).trans (formed r n), fun w r f a => Tie.valid_of_score passes is w r f (Tie.hasScore_of zero a),
    fun w r a b => (Tie.hasScore_eq b.1.2.1 zero).2 (Tie.score_of_valid passes is w r (Tie.permits_eq.1 a) b),
    fun p w g r lt f => (Tie.bits passes is p w g r lt f).trans (bits w g r ?_).symm, Tie.few passes is, Tie.committable V, Tie.few_bits _, fun w g r => ?_⟩
  · have u := (formed r _).2 f.2
    exact Tie.shaped u.1 u.2.2.1 u.2.2.2.1 lt
  · rw [← Tie.record_valid passes (Tie.run_vocab passes is w)]
    refine ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨Tie.permits_eq.2 a, (Tie.hasScore_eq b.1 zero).2 c⟩, d.trans (bits w g r (Tie.shaped b.1 b.2.2.1 b.2.2.2.1 a.1)).symm⟩, fun ⟨⟨a, c⟩, d⟩ => ?_⟩
    obtain ⟨u, v⟩ := Tie.formed_of few (Tie.run_vocab passes is w) (Tie.permits_cool passes (Tie.permits_eq.1 a)) c
    exact ⟨⟨Tie.permits_eq.1 a, v, Tie.hasScore_of zero c⟩, d.trans (bits w g r u)⟩

/-- A key that is tied to a spec has one function. -/
theorem one_of_tied {F : KL.Final.Setup} {pin texts text tokens files parameters inputs} (read : F.Read pin texts (some text) tokens) (tie : KL.Dsl.tiedKey pin texts text files parameters = some inputs) : F.functions.length = 1 :=
  (of_decide_eq_true (KL.Final.tiedKey_ties F read tie).1.seated.2).1.2.1

theorem reads [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∃ V, Chosen pp.description V ∧ Says pp.onTensors pp.shapes V :=
  let ⟨V, e⟩ := chosen_some (c := Is pp.description) (description_exists pp.passes); ⟨V, e, says_of pp.passes (chosen_spec e)⟩

namespace Says
variable {s par V} (k : Says s par V)
include k

theorem lt (r) (a : s.Permits r) : r.score < 42 := k.small _ (k.listed r a)
theorem variants : par.variants = V.last + 1 := congrArg (·.variants) k.parameters
theorem longest (i : Fin (V.last + 1)) : par.longest i = (V.parameters i).longest := by rw [k.parameters, longest_eq]

theorem takes (i : Fin (V.last + 1)) (r) : s.WellFormed r (par.longest i) ↔ (V.parameters i).WellFormed (0 :: r.prompt) r.output := by
  rw [k.longest, k.formedAt]; exact ⟨fun a => ⟨Nat.succ_pos _, a⟩, fun a => a.2⟩

theorem formed (r : ProofRequest) : V.iop.WellFormed (0 :: r.prompt) r.output ↔ ∃ i < par.variants, s.WellFormed r (par.longest i) := by
  rw [k.variants, V.wellFormed_iff_some]
  exact ⟨fun ⟨i, a⟩ => ⟨i, i.2, (k.takes i r).2 a⟩, fun ⟨i, lt, a⟩ => ⟨⟨i, lt⟩, (k.takes ⟨i, lt⟩ r).1 a⟩⟩

theorem meets (w r) : s.MeetsScore (weightsOf V w) r ∧ V.iop.WellFormed (0 :: r.prompt) r.output ↔ s.Permits r ∧ V.iop.ValidOutput w (r.score :: r.prompt) r.output :=
  ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, k.score w r c b⟩, fun ⟨a, b⟩ => ⟨⟨a, k.scored w r a b⟩, Nat.succ_pos _, b.1.2⟩⟩

theorem correct (w g r) (v : s.IsValid (weightsOf V w) (safeguardOf V g) r) : s.HasScore (weightsOf V w) r ∧ r.bits = s.bits (weightsOf V w) (safeguardOf V g) r := let k := (k.validIff ..).1 v; ⟨k.1.2, k.2⟩

/-- **The spec's relation is the protocol's**, on the requests for which the length variant has room. -/
theorem valid (p w g r) :
    s.IsValid (weightsOf V w) (safeguardOf V g) r ∧ V.iop.WellFormed (0 :: r.prompt) r.output ↔ V.iop.Allows p (r.score :: r.prompt) ∧
    V.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = V.iop.bits p w g (r.score :: r.prompt) r.output := by
  rw [k.lists, ← and_assoc, ← k.meets, k.validIff]
  exact ⟨fun ⟨a, b⟩ => ⟨⟨a.1, b⟩, a.2.trans (k.bits p w g r (k.small _ (k.listed r a.1.1)) b).symm⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c.trans (k.bits p w g r (k.small _ (k.listed r a.1)) b)⟩, b⟩⟩
end Says

end Proofs.Core
