-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.SlotsLater
import Proofs.Extra.SlotsDeployed
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Multi-protocol systems may open the slots of their requests later.** Let the provers of `systemsDiscloseLater` also disclose safeguard bits (`StatefulProver.disclosingBitsLater`).
Take a hash function, the indexer's keys, any number of proving steps, and the view of a real execution of a session (`StatefulProver.Session.real`). Let an instruction disclose safeguard bits at a slot of a proving step. Then this step is a batch step of a proving component, and the instruction is answered with one opening. Slot, safeguard bits and opening pass the check without prompt and output (`HolographicProtocol.checkWithoutMessages`) with the digests and the proof-string tuple in the response to the step, under the index key of its batch layout.
There is a simulator for each multi-protocol system, whose algorithm for a proving step doesn't depend on the batch number, such that the following holds. Any family of these provers for $t$ proving steps (`StepCount`) has zero knowledge (`StatefulProver.ZeroKnowledge`) for any number of instructions and up to $2^{64}$ hash queries. The bounds $N$ and $J$ and both errors are those of `systemsDiscloseLater`. -/
theorem systemsOpenSlots :
    let X := translator.systemTools
    let Systems := MultiProtocolSystem X validityChecker.compatibility
    let provers := translator.system.provers
    let Z (z : Systems) H secrets Provable :=
      (z.translated.prover H secrets Provable).disclosingBitsLater
        (fun | .prove i step => (.prove i step.read.common, step.read.items)
             | step => (step, []))
        fun (C, strings, own) => ((C, strings), own)
    (∀ z secrets Provable, ∀ H ∈ provers z secrets Provable,
      ∀ hash, ∀ keys ∈ z.translated.index.evaluate hash,
      ∀ t n k (session : (Z z H secrets Provable t).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      let steps := view.proofs.filterMap fun (instruction, common, _) =>
        instruction.getLeft?.map fun (step, _) => (step, common)
      ∀ m slot bits answer,
        (.inr (m, slot, .inr bits), answer) ∈ view.proofs →
        ∃ i p C strings opening,
          steps[m]? = some (.prove i (some (p, [])), some (C, strings)) ∧
          (let (_, own) := answer; own = [([], opening)]) ∧
          (decides ((z.translated.iop i).checkWithoutMessages C
            strings.safeguardCommitment ⟨slot, bits, opening⟩
            (p, ((keys i).indexKey p), strings))).evaluate hash) ∧
    ∃ simulator : ∀ z : Systems, StatefulSimulator
        (∀ i, (z.translated.iop i).Keys) Unit
        (z.translated.Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ)) _,
      (∀ z state step name name', let S := (simulator z).simulateProof state
        S (.inl (step, name)) = S (.inl (step, name'))) ∧
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _),
      (∀ a, H a ∈ provers (z a) (secrets a) (Provable a)) →
      ∀ (N J : ℕ) (t : StepCount),
      (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧
        (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := ∀ instructions, StatefulProver.ZeroKnowledge
        (fun a => (z a).translated.index)
        (fun a => Z (z a) (H a) (secrets a) (Provable a) t)
        (simulator <| z ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧
      ((∀ a, (z a).judges = 0) →
        Hides ((N + 1) * t / 2 ^ 156)) := by
  with_reducible_and_instances exact @Proved.systemsOpenSlots

end Statements
