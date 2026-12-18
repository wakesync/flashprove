-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveDeploymentInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Installations
import Proofs.Earlier.PickedMasters

/-! An installation as an interpreted deployment. -/

noncomputable section
open scoped Classical
namespace Proofs.Extra.Deploy
open Statements

/-- An interpretation without its IOP. -/
structure Face (P : HolographicProtocol) where
  batchLayout : ℕ → Option Bytes → Option P.BatchLayout
  key : P.BatchLayout → IndexKey
  commitKey : P.BatchLayout → Bool → IndexKey
  weights : P.Weights → Tensors
  safeguard : P.Safeguard → Tensors
  provers : ProverDescription → Set P.Secrets → Set (Σ H : HonestProvers P, H.Tape → H.Tape → H.Tape)
abbrev Face.on {P} (F : Face P) : KeyedIOP ProverDescription := { F with iop := P }
abbrev Face.of (I : KeyedIOP ProverDescription) : Face I.iop := { I with }

/-- What the parts have beyond the public part. -/
structure More {n} (K : PublicInstallation n) (S : Searches) where
  face : ∀ i, Face (K.server i).iop
  valid : Fin K.coServices.count ⊕ Fin K.judges → Tensors → Tensors → ProofRequest → Prop
  marks : Fin K.coServices.count ⊕ Fin K.judges → ℕ → Bool

variable {n : ℕ} {S : Searches}

abbrev partsOf {K : PublicInstallation n} (m : More K S) : KeyedSystem where
  batchProvers := K.coServices.count
  judges := K.judges
  commitments := K.coServices.commitments
  references := K.ties.masters
  comparisons := K.ties.count
  commitmentOf := K.coServices.commitmentOf
  batchProverOf := K.ties.setupOf
  referenceOf := K.ties.masterOf
  committing := K.ties.maker
  component i := ⟨(m.face i).on, m.valid i, (K.server i).bound, m.marks i⟩
  comparison e := (K.ties.tie e).sameWeights.iop.under (K.ties.separators e)

variable {V : Installation n} (m : More V.publicPart S) (y : V.Secrets) (c : Fin (V.coServices.last + 1))

abbrev formats (V : Installation n) : V.Server → Bool → CommitmentFormat := Sum.elim (fun i => (V.coServices.member i).verifierDescription.format) fun j => (V.judge j).judge.format

def useOf (shared : Fin n → RandomTape × Salts) : ∀ i, (V.provers y c i).Tape × Salts → (V.provers y c i).Tape × Salts
  | .inl i => withShared (V.offline (.inl i)) (formats V (.inl i)) (shared ∘ (V.server (.inl i)).commitmentOf)
  | .inr j => withShared (V.offline (.inr j)) (formats V (.inr j)) (shared ∘ (V.server (.inr j)).commitmentOf)

def proversOf : (partsOf m).Provers where
  provers := V.provers y c
  Shared := Fin n → RandomTape × Salts
  draw := inOrder fun _ => drawShared V.cells
  use := useOf y c
  Tape := RandomTape
  committer j x := let E := V.ties.tie (V.ties.maker j); do
    let offline := oneTimeProgramOf E.sameWeights.joint E.joint true false ((V.coServices.member (V.ties.setupOf (V.ties.maker j))).verifierDescription.IsWeights, ⊤)
    let ρ ← RandomTape.sample offline.lines offline.cells
    let M := arrayOf x.1
    let own := E.sameWeights.format.committer false offline (fun _ => M) (fun _ => Function.update (y.masters.masterArrays j) 5 M) ρ
    pure ({ own with }, ρ)
  onlineProver e memory x ρ := let E := V.ties.tie e; do
    let online := batchProgramOf E.sameWeights.joint E.joint
    let τ ← RandomTape.sample online.lines online.cells
    pure (E.onlineProver memory.1.1 (arrayOf x.1) (y.masters.tieArrays e) (memory.2.1.1 false) ρ τ)
  batchLayout _ := ()

def secretsOf (records : Unit) : (partsOf m).Secrets := ⟨y.own, fun j => ⟨y.masters.master j, trivial⟩⟩

/-- What ties the further data to the installation, at these secrets. -/
structure Fitted (M : S.Secrets) (records : Unit) (Fits : ∀ i, ((partsOf m).iop i).Provability) : Prop where
  valid : ∀ i p r, m.valid i ((m.face i).weights (y.own i).1) ((m.face i).safeguard (y.own i).2) r → (V.server i).iop.WellFormed (0 :: r.prompt) r.output →
    (V.server i).iop.Allows p (r.score :: r.prompt) ∧ (V.server i).iop.ValidOutput (y.own i).1 (r.score :: r.prompt) r.output ∧
      r.bits = (V.server i).iop.bits p (y.own i).1 (y.own i).2 (r.score :: r.prompt) r.output ∧ r.score < 42
  fits : ∀ i p (requests : List ProofRequest), (V.server (.inl i)).iop.Admitted p (requests.map fun r => ⟨r.prompt, r.output, 0⟩) →
    (m.marks (.inl i) ((V.server (.inl i)).iop.indexOf p) → Fits (.inl i) (y.own (.inl i)) p requests) →
    (V.coServices.member i).proverDescription.Fits (y.coServices.own i) p (requests.map fun r => (r.score :: r.prompt, r.output))
  texts : ∀ e, (V.ties.tie e).text = (.replicate 11 0, [0])
  checks : ∀ e h C M π o, (((partsOf m).comparison e).checkEquality () M C ⟨.replicate 11 0, [0], π, [o]⟩).evaluate h = true →
    (decides (((partsOf m).comparison e).checkAll C M emptyRequest ((), {}, π) o)).evaluate h = true
  search : S.count = 0

end Proofs.Extra.Deploy
