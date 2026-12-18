-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FamilyCards.lean: a parser that reaches every schedule; one proof; the statements Sound and SoundAndBinding of FlashProve. -/
import KL.Family
set_option linter.unusedSectionVars false
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-! ## Every schedule has a text -/

deriving instance Encodable for Var, Aff, Head, Term, Claim, Rw, Step, Lot, Made, Tap, Tier, Strand, Sieve, Lots, Lotted, Code, Close, Near, Word, Over, Root, Halving, Extent, Let, Ruled, Chart, FoldCode, Folded, Shelf, Ghost
set_option maxHeartbeats 800000 in
deriving instance Encodable for Luck, Debt, Props, Table, Law, Listed, Joined, Guest, Starred, Lap, Lain, Cross, Unfold, Halved
section
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
instance : Encodable Exact := .ofEquiv _ (proxy_equiv% Exact).symm
instance : Encodable Third := .ofEquiv _ (proxy_equiv% Third).symm
instance : Encodable Fact := .ofEquiv _ (proxy_equiv% Fact).symm
instance : Encodable Rule := .ofEquiv _ (proxy_equiv% Rule).symm
instance : Encodable Move := .ofEquiv _ (proxy_equiv% Move).symm
end
set_option compiler.maxRecSpecialize 256 in
deriving instance Encodable for Schedule

/-- A parser that reaches all schedules. Its texts are far too long for use; the statements hold of every parser. -/
def parseAll (text : Bytes) : Option Schedule := Encodable.decode (number text)

variable {p : ℕ} [Big p] {S : System p} (T : ServiceTypes) (proof : T.Package → ProofFiles) {round total : ℚ≥0} {Q : ℕ}

/-! ## One proof, and the model's output -/

theorem soundFor_of_each {A : ArgumentSystem} {e claim ε} (h : SoundAtEachWith A e claim (fun p => [p]) ε) : SoundForWith A e claim ε := by
  intro cq pq St com hc prover hp
  refine le_trans ?_ (h cq pq St com hc prover hp)
  refine FlashProve.Proof.prob_two_stages com.withQueryLog (fun x => prover x.1.2)
    (fun x y => (A.verify x.1.1 y.1 y.2.1 y.2.2).asExperimentStep.bind fun a => .done (e x.1.1 x.2, y.1, y.2.1, a))
    (fun x y => (A.verifyEach x.1.1 ([y.1].map (·, y.2.1, y.2.2))).bind fun a => .done (e x.1.1 x.2, a)) _ _
    (fun h x y => FlashProve.Proof.run_step h _ _) (fun h x y => FlashProve.Proof.run_verifyEach_bind A x.1.1 h _ _) _ _ ?_
  rintro h x y ⟨yes, no⟩
  exact ⟨y.1, y.2.1, List.mem_singleton.2 (congrArg (fun b => (y.1, y.2.1, b)) (Eq.symm yes)), no⟩

/-- The system that proves and checks every prompt at one class, with this model. -/
abbrev atClass (A : ArgumentSystem) (exact : Token) (model : A.Weights → List Token → Option Token) : ArgumentSystem :=
  { A with nextToken := model, prove w r prompt := A.prove w r (exact :: prompt), verify c prompt := A.verify c (exact :: prompt) }

/-! ## A yes gives the relation: the proofs of KL/Family with the client's check kept -/

namespace System
/-- The claim, of a request that the client's check reads. -/
def met (S : System p) (mode : S.Mode) (w : List ℕ → ZMod p) (prompt output : List Token) : Prop :=
  S.claim mode w prompt output ∧ S.wellFormed prompt output ∧ (S.inputs mode prompt output).isSome
end System
end KL
