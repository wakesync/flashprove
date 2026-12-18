-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Kernel

/-! A protocol that matches a sealing does so under other frames too. -/

open Lean Elab Term Meta in
/-- Leaves it to the kernel that a proof has the expected type. -/
elab "byKernel% " e:term:max : term <= expected => do
  let e ← withSynthesize (elabTerm e none)
  mkExpectedTypeHint (← instantiateMVars e) expected

noncomputable section
namespace Proofs.Keyed
open Statements FlashProve KL.Paths
open FlashProve.Compiler (Committed Modes)
variable {W G M : Type}

/-- A committed part with other frames. -/
def reframed {N S : Type} (part : Committed N S) (frame proofFrame : Bytes) : Committed N S :=
  { part with frame, configuration := proofFrame ++ frame, sampleFrame := frame }

section
variable (modes : Modes M W G ℕ) (frame frame' proofFrame proofFrame' : Bytes) (description : M → Bytes)

/-- Modes with other frames and descriptions. -/
def renamed : Modes M W G ℕ :=
  { modes with
    model := reframed modes.model frame proofFrame
    safeguard := modes.safeguard.map (reframed · frame' proofFrame')
    modelLink := ⟨modes.modelLink.label, modes.modelLink.rounds⟩
    safeguardLink := ⟨modes.safeguardLink.label, modes.safeguardLink.rounds⟩
    batch m := { modes.batch m with configuration := description m } }
end

def resealed {modes : Modes (M × KL.Tag) W G ℕ} (X : Sealing modes) (frame frame' proofFrame proofFrame' description) (take : M × KL.Tag → Bytes → Compiler.Check Unit) (make : M → VerifiableInference.DeterministicOracleAlgorithm (Indexed KL.Tag)) :
    Sealing (renamed modes frame frame' proofFrame proofFrame' description) :=
  ⟨fun m sealed => let K := X.key m sealed; ⟨K.name, K.shape, K.root, K.rounds⟩, take, make⟩

variable {Secret Secret' : Type} {S : Encoding Secret} {g : Bool} {part : Committed ℕ Secret'} (frame proofFrame : Bytes)

theorem matches_reframed (m : S.Matches g part) {f} : Encoding.Matches { S with label := frame, proofLabel := proofFrame, index := S.index.map f } g (reframed part frame proofFrame) :=
  { m with noIndex := by rw [m.noIndex]; rfl, frame := rfl, configuration := rfl, sampleFrame := rfl }

theorem linkMatches_reframed {link} (m : S.LinkMatches g link) {index} : Encoding.LinkMatches { S with label := frame, proofLabel := proofFrame, index } g link :=
  ⟨m.label, m.rounds, m.avoids⟩

theorem index_withFrames (P : HolographicProtocol) (a b c d e f p) {o} :
    (P.withSeparators a b c d e f o).index p = (P.index p).map fun I => { I with label := f (P.indexOf p) } := List.getElem?_mapIdx

theorem seals_reframed {P : HolographicProtocol} {p m} {modes : Modes (M × KL.Tag) W G ℕ} {X : Sealing modes} (k : P.Seals p m modes X) (a b c d e f)
    {description} (describes : ∀ tag, description (m, tag) = e p ++ tag.1 ++ (P.describe p).2) {take} (make)
    (takes : ∀ I ∈ P.index p, ∀ h tag sealed, Compiler.Check.at h (take (m, tag) sealed) = some () ↔
      Check.at h (PublicIndex.check { I with label := f (P.indexOf p) } (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag) :
    (P.withSeparators a b c d e f).Seals p m (renamed modes a b c d description) (resealed X a b c d description take make) := by
  obtain ⟨string, model, guard, link, link', batch, X, out, I, index, s, w, wl, g, gl, online, key, rounds, -⟩ := k
  have index' : (P.withSeparators a b c d e f).index p = some { I with label := f (P.indexOf p) } := by rw [index_withFrames, index]; rfl
  refine .mk string (reframed model a c) (reframed guard b d) link link' (fun m => { batch m with configuration := description m }) _ out _ index' s
    (matches_reframed _ _ w) (linkMatches_reframed _ _ wl) (matches_reframed _ _ g) (linkMatches_reframed _ _ gl) (fun tag => ?_) key rounds (takes I index)
  refine { online tag with configuration := (describes tag).trans (by simp [HolographicProtocol.batchHeader]), rounds := fun string options x y => ?_ }
  refine ((online tag).rounds string options x y).trans ?_
  simp only [HolographicProtocol.trueSample, HolographicProtocol.trueWord, index, index', Option.elim_some]

end Proofs.Keyed
