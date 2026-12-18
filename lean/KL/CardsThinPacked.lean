-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsThinPacked.lean: the cards of KL/CardsPacked for texts with an index. -/
import KL.CardsThin
import KL.CardsPacked
namespace KL.Cards.Thin.Packed
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Cards.Packed (agrees sharedOf)
open scoped ENNReal NNRat
variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named)
def rest (_ : Unit) : Bool := fit T laid && (agrees once batch T.thin.unfed laid () && grants T.thin)
def ahead (_ : Unit) : Option Ready := let few := fit T laid; let light := T.thin
  before T (1 / 2 ^ 128) perCheck proofs fun _ => few && (agrees once batch light.unfed laid () && grants light)
/-- **The program.** -/
def verifier [SlotsRead] := packedOn T (ahead T proofs laid once batch)
/-- The checks ahead of all proofs pass. They don't read the layout. -/
def taken : Bool := (before T (1 / 2 ^ 128) perCheck proofs (rest T laid once batch)).isSome
variable (U : ServiceTypes) (proof : U.Package → ProofFiles) {Secrets : Type} {Tape : (sharedOf T laid).Mode → Type} (provers : Iop.Provers (T := (sharedOf T laid).kinds U proof) (sharedOf T laid).strings Secrets Tape)
  (draws nextToken claims) (other : OtherFiles (Iop.laidOut (T := (sharedOf T laid).kinds U proof) (sharedOf T laid).strings (sharedOf T laid).spun provers draws) Tape) (provider : U.Provider) (mode : (sharedOf T laid).Mode)
theorem checked {T proofs laid once batch} (yes : taken T proofs laid once batch) : (sharedOf T laid).Vouched (1 / 2 ^ 128) perCheck ∧ T.pair.calls ≤ 2 ^ 48 ∧ T.slots < 2 ^ 32 := by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨⟨a, b⟩, -, c, d⟩ := vouched (pairMeaning T laid) h
  obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  obtain ⟨r, g⟩ := Bool.and_eq_true_iff.1 r
  have e := shared_strings (of_decide_eq_true few).2.2 a (List.isEmpty_iff.1 r)
  exact ⟨⟨a, b, fun s => (e.1 s).1, fun s => (e.1 s).2, c, fun m => ⟨fun _ => grants_ok T g rfl _ _ (blank_under _ m.1 _), d m⟩, e.2⟩, (of_decide_eq_true few).1, (of_decide_eq_true a).2.1⟩
end KL.Cards.Thin.Packed
