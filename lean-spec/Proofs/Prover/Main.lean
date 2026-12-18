-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Main
import Proofs.Prover.Files
import Proofs.Witnesses.Forward

/-! The implementation's zero knowledge, carried over to the page's services. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Prover
open Statements
open Proofs.Witnesses (src requestsOf)

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

/-- Without weights there is nothing to hide. -/
theorem of_weights {I : Interface} {A B : Type} (published : I.Published) (file : I.BatchString) (package : I.Package)
    {Q : ServiceSimulator I A B → files.iop.Secrets → Prop} (h : Nonempty files.iop.Weights → ∃ sim, ∀ secrets, Q sim secrets) :
    ∃ sim, ∀ secrets, Q sim secrets := by
  by_cases some : Nonempty files.iop.Weights
  · exact h some
  · exact ⟨⟨Unit, fun _ => PMF.pure (default, published, ()), fun _ _ => PMF.pure default,
      fun _ _ _ _ => PMF.pure (file, fun _ => package, ()), fun _ _ _ _ => PMF.pure (none, ())⟩, fun secrets => (some ⟨secrets.1⟩).elim⟩

/-- With one set of files, the implementation's places for a placement. -/
def onlyPlaces (one : files.last = 0) (p : files.iop.BatchLayout) : (files.rooms.setup 0).Places :=
  files.placeEquiv 0 (cast (congrArg (fun i => (files.parameters i).BatchLayout) (files.room_eq_zero p.1 one)) p.2)

theorem scored_good_of {H : HonestProvers files.iop} {w} {Q : files.iop.BatchLayout → List ClientRequest → Prop}
    (blind : ∀ p requests, Q p requests → Q p (nonceless requests)) (p requests)
    (a : Q p requests) : Q p (requestsOf (H.scored w requests)) := (congrArg (Q p) (unscored H w requests)).mpr (blind _ _ a)

theorem scored_good {H : HonestProvers files.iop} {w} (p requests) (a : files.iop.Admitted p requests) :
    files.iop.Admitted p (requestsOf (H.scored w requests)) := scored_good_of (Q := files.iop.Admitted) (fun _ _ => admitted_nonceless) p requests a

theorem admitted_of_scored {H : HonestProvers files.iop} {w p requests}
    (h : files.iop.Admitted p (requestsOf (H.scored w requests))) : files.iop.Admitted p requests := by
  replace h := (congrArg (files.iop.Admitted p) (unscored H w requests)).mp h
  refine ⟨⟨(List.length_map _).ge.trans h.1.1, fun i x m => ?_⟩, fun x m => ?_⟩
  · exact h.1.2 i ⟨x.prompt, x.output, 0⟩ (List.getElem?_map.trans (congrArg (Option.map _) m))
  · exact h.2 ⟨x.prompt, x.output, 0⟩ (List.mem_map_of_mem m)

theorem staff_fits_scored [files.Faithful] {contents} {T : Tables files} {batches staff} (of : Witnesses.OfStaff contents T batches staff)
    (H : HonestProvers files.iop) (secrets p requests) (a : batches secrets p (H.scored secrets.1 requests)) :
    staff.troupe.Fits (src secrets) (files.placementEquiv p) (classed H secrets.1 requests) :=
  ⟨fun s => staff.troupe.tables s (files.placementEquiv p) (src secrets) (KL.System.texts (classed H secrets.1 requests)),
    of.met secrets p _ (by rw [KL.System.texts, texts_classed]; exact a)⟩

theorem staff_fits [files.Faithful] {contents} {T : Tables files} {staff}
    (of : Witnesses.OfStaff contents T (fun _ p texts => files.iop.Admitted p (requestsOf texts)) staff)
    (H : HonestProvers files.iop) (secrets) (blind : ∀ p requests, files.iop.Admitted p requests → files.iop.Admitted p (nonceless requests))
    (p requests) (a : files.iop.Admitted p requests) :
    staff.troupe.Fits (src secrets) (files.placementEquiv p) (classed H secrets.1 requests) :=
  staff_fits_scored of H secrets p requests (scored_good_of blind p requests a)

theorem masked (T : Tables files) (contents alone classes secrets) : Masked (T.provers contents alone classes) secrets :=
  fun _ _ _ _ _ _ _ => length_bytesOf ..

end Proofs.Prover
