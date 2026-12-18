-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Setup.Facts

/-! Admission, for requests with any class. The page asks one thing more than the implementation: a batch holds no
well-formed request that is too long for its set. That matters only for several sets with runs of slots. -/

open Statements

namespace Proofs.Setup

theorem admitted_classless (F : KL.Final.PublicFiles) (m) (l : List VerifiableInference.ClientRequest) :
    F.Admitted m (l.map fun r => ⟨0, 0 :: r.prompt.tail, r.output⟩) ↔ F.Admitted m l := by
  have valid (x y : List ℕ) (Z) : (KL.Ends.request (0 :: x.tail) y).Valid Z ↔ (KL.Ends.request x y).Valid Z := by cases x <;> rfl
  have length (x y : List ℕ) : (KL.Ends.request (0 :: x.tail) y).length = (KL.Ends.request x y).length := by cases x <;> rfl
  obtain ⟨files, _, _ | _⟩ := F <;>
    simp only [KL.Final.PublicFiles.Admitted, KL.Says.Further.placed, KL.System.texts, KL.Bridge.roomy, KL.Spec.Batch.places,
      List.length_map, List.map_map, List.forall_mem_map, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp, valid, length]

end Proofs.Setup

namespace Statements.ParsedVerifierDescription
open Proofs.Setup
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope)

theorem src_admitted_iff (i p) (l : List VerifiableInference.ClientRequest) :
    (files.rooms.setup i).Admitted (files.placeEquiv i p) l ↔
      (files.parameters i).Admitted p (l.map fun r => ⟨r.prompt.tail, r.output, 0⟩) := by
  rw [admittedAt_iff, List.map_map]
  exact (admitted_classless _ _ l).symm

theorem admitted_iff_of_short (p : files.iop.BatchLayout) (requests : List ClientRequest)
    (short : ∀ r ∈ requests, (request (0 :: r.prompt) r.output).text.length ≤ (files.parameters p.1).longest) :
    files.iop.Admitted p requests ↔ (files.parameters p.1).Admitted p.2 requests :=
  and_iff_left fun r m h => ⟨h.1, h.2.1, fits_mono h.2.2 (short r m)⟩

theorem admitted_nil (p) : files.iop.Admitted p [] := ⟨⟨Nat.zero_le _, by simp⟩, by simp⟩

/-- `ProverSetup.hasRoom` against the implementation's `Seats` and `takesAnyOne`. -/
theorem TokensAgree.alone_iff {files : ParsedVerifierDescription scope} (T : files.TokensAgree) (p) {x y} (well : files.iop.WellFormed x y) :
    files.iop.Admitted p [⟨x.tail, y, 0⟩] ↔
      (files.rooms.setup p.1).WellFormed x y ∧ (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) [⟨0, x, y⟩] := by
  obtain _ | ⟨c, x⟩ := x
  · exact absurd well.2.2.2.1 (Nat.lt_irrefl 0)
  rw [src_admitted_iff, ← T.wellFormedAt_iff]
  refine ⟨fun h => ⟨(files.wellFormed_iff_at h (.head _) c).1 well, h.1⟩, fun h => (files.admitted_iff_of_short p _ ?_).2 h.2⟩
  exact List.forall_mem_singleton.2 h.1.2.2.2.2.2.1

end Statements.ParsedVerifierDescription
