-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Equality
import Statements.Code.FlashProveStoringVerifier
import Statements.Code.PartialProving
import Statements.Code.SlotsBoxes
import Statements.Code.Earlier.RustType
import FV.Lower.Note
import FV.Lower.Twin
set_option autoImplicit false
namespace Statements

/-! **The first files of the Lean verifier program.** For a name and a length variant, this is the file that has the checks of the protocol, before keys are added. -/
def firstFile (files : AuxiliaryFiles) :
    Published → (variant : ℕ) → Option ByteArray :=
  fun name i => (List.ofFn name.rooms.2)[i]?.bind fun room =>
    (room.written files FV.Note.mark FV.Note.twinMark).toOption.map (·.1)

/-! **The Lean verifier program on cache files.** This says on which inputs the Lean verifier program ends with a yes on cache files. -/
open KL.Entry in
def cachedVerifier (files : AuxiliaryFiles) : CachedVerifier where
  accepts written read name i keys layout C π requests bySlot :=
    let b := List.toByteArray
    let hash := KL.Hash.blake false
    ∃ (build : ℕ) (printed printed' : Option String) (log log' : Bool),
    ∃ first ∈ firstFile files name i,
    ∃ sealed ∈ sealingAll (toString build) (hash first) first (b keys),
      b written ∈ holding printed log C π.safeguardCommitment
        { π with batch := [] }.shared π.links
        (toString build) (hash sealed) sealed ∧
      KL.Klv.verifyHeld log' (held printed' C π.safeguardCommitment
          (toString build)
          (b (concreteHash written)) (b read))
        (b π.batch) (layout.map b)
        (requests.map fun (r, client, opening) =>
          ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩)
        (bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩) =
        (requests.map fun _ => true, bySlot.map fun _ => true)

end Statements
