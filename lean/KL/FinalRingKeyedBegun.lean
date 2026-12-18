-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingKeyedBegun.lean: statements 4 and 5 of KL/FinalRingBegun under keys: kits, masters, roots and twins are made at any turn, and a kit makes its indexes at its first turn. -/
import KL.FinalRingKeyed
import KL.FinalKeyedShown
import KL.FinalKeyedBegun
import KL.FinalTwinGroup
import KL.FinalRingBegun
import KL.FinalRootShown
noncomputable section
namespace FlashProve.Compiler.Star
open VerifiableInference Counted
variable (S : Star ℕ) (z : S.Secrets) {masters : ℕ} {Master : Type} (master : Fin masters → RandomizedOracleAlgorithm Master) (masterOf : Fin S.n → Bool → Fin masters) {I : Interface} {M : Fin S.n → Type}
  (kit : ∀ i, Service (I.moded (M i))) (outset : ∀ i, (Bool → Master) → RandomizedOracleAlgorithm (Commitment × I.Published × (kit i).State)) (drawn : ∀ i, (kit i).State → (S.node i).T.Randomness) (route : (Σ i, M i) → List ClientRequest → Σ i, M i)
/-- As spokes, around any kits that hold the draws of their first copies. -/
def spokesOn : Spokes I M :=
  { masters, Master, master, masterOf, route, kit, outset, roots := S.m, ties := S.k, Posted, Tie := List Bytes, kitOf := S.nodeOf, rootOf := S.stockOf
    Root j := (S.stock j).Drawn × Posted × Side
    root j := (S.stock j).make (z.y j)
    posted _ root := root.2.1
    tie e state root := let B := S.bond e; let drawn := drawn _ state
      ((S.node _).sides (z.x _) drawn).asExperimentStep.bind fun a => B.own.bind fun o => (B.make (z.data e drawn root.1) o a.1 (B.order root.2.2 a.2)).asExperimentStep }
end FlashProve.Compiler.Star
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable (J : Ring)
abbrev keyedInterfaceBegun : Interface := J.keyedInterface.coming (Fin J.n ⊕ Fin J.ties.k) Files
abbrev addingAt (i) : Recast ((Ride.Linked Unit ℕ).moded (Option (J.Tagged i))) (Option (J.site i).member.Places) (List ProofFiles) (keyedTurns Unit).BatchFile := (J.site i).rooms.adding.withLinks _
abbrev PlainParts (i) := Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ
variable {J} (x : J.circle.Secrets)
abbrev keyedKit (tagged : ∀ i, J.TaggedParts i) (i) : Service (Beside.keyedFace.moded (Option (J.site i).member.Places)) := ((((tagged i).node (J.site i).budget).service (x.own i)).recast (J.addingAt i)).onRequests fun m => (Proof.labels x).tag ⟨i, m⟩
abbrev keyedOutset (tagged : ∀ i, J.TaggedParts i) (i drawn) := Recast.outset J.addingAt (i := i) (Kits.outset ((tagged i).node (J.site i).budget) (x.own i) ((J.site i).provider.troupe.written J.size drawn))
/-- As begunOn‡, with provers that hash tags, and with the indexes' openings. -/
def keyedBegunOn (tagged : ∀ i, J.TaggedParts i) (provers : ∀ i, J.PlainParts i) (held : ∀ e, (J.circle.tie e).bound.Hands) : Service J.keyedInterfaceBegun :=
  ((J.circle.wheel.star provers (J.circle.tie · |>.bound.wide) held).spokesOn (J.circle.wheel.hands _ _ _ x.own held) J.drawMaster J.master (keyedKit x tagged) (keyedOutset x tagged) (fun _ state => state.2.2.2.2.1) (Circle.route x)).service
end KL.Final.Ring
