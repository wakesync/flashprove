-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ClientsFromBits.lean: a step to zero knowledge toward clients alone from zero knowledge toward clients, with bit checks: a part of the
published files is shown.
-/
import Face.SimulatorShowing
import FaceProof.OnRequest
import VerifiableInference.LabelledZeroKnowledgeTools
import FaceProof.CountGaps
import FaceProof.CompilerBase
import Face.CompilerService

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace VerifiableInference
variable {I : Interface}

section showing
variable {Posted : Type} (posted : I.Published → Posted)

/-- The second view is the first with less published. -/
def postedDress : Dress I { I with Published := Posted } where
  mode := id
  published := posted
  shown _ s := s
  ask a := a
  part _ p := p
  Rel full view := view.queryLog = full.queryLog
  some u := ⟨u.commitment, posted u.published, u.batches, [], u.queryLog, []⟩
  rel_some _ := rfl
  first _ _ := rfl
  query _ _ _ h := congrArg (· ++ _) h
  sample _ _ _ h := h
  batch _ _ _ _ h := h
  asked _ _ _ _ _ h := h

theorem ZeroKnowledgeBy.showing {Now Later : Type} {simulator : ServiceSimulator I Now Later} {service : Service I} {leak} {limits : Limits I.Mode} {error}
    (h : ZeroKnowledgeBy simulator service leak limits error) :
    ZeroKnowledgeBy (simulator.showing posted) (service.showing posted) leak limits error :=
  h.dress (D := postedDress posted) (fun _ _ e => e)
    (fun hash =>
      { state := id
        start := (FlashProve.Wrap.rb hash service.start fun s => .done (s.1, posted s.2.1, s.2.2)).symm
        draw := fun _ => rfl
        query := fun _ _ => PMF.map_id _
        batch := fun _ _ => PMF.map_id _
        part := fun _ _ _ => PMF.map_id _ })
    fun n =>
      { state := id
        start := (PMF.map_comp _ _ _).trans (PMF.map_comp (fun s => (s.1, posted s.2.1, s.2.2)) (simulator.start n)
          fun s => (s.1, s.2.1, s.2.2, ([] : List Later))).symm
        draw := fun _ => rfl
        query := fun _ _ => PMF.map_id _
        batch := fun _ _ => PMF.map_id _
        part := fun _ _ _ => PMF.map_id _ }

end showing

end VerifiableInference
