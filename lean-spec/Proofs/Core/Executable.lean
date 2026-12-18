-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Labels
import Proofs.Core.Opened
import Proofs.Core.Slot
import Proofs.Core.Versions
import Proofs.Goals.CoreComplete

/-! The executable verifier runs all checks, under the labels that the description holds. -/

noncomputable section
open scoped Classical Proofs.Conditions
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest

/-- The call at any version. -/
def Proofs.Core.runAt (description : VerifierDescription) (version : String) (logging : Bool) (i : ℕ) (batchLayout : Option Bytes) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes)) (bySlot : List SlotRequest) : List Bool × List Bool := let b := List.toByteArray; let raw := description.raw (.ofNat _ i)
  KL.Entry.verifyFile version raw.statement logging C proof.safeguardCommitment proof.shared (batchLayout.map b) proof.links (raw.cached version)
    (requests.map fun (r, client, opening) => ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩) (bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩)

theorem Proofs.Core.lean_eq {V : ParsedVerifierDescription} {version raw data} (v) (i : Fin (V.last + 1)) (bytes C proof) (requests : List (ProofRequest × Bytes × Bytes)) (bySlot : List SlotRequest) : let b := List.toByteArray
    leanVerifier V i (raw i) ⟨v, C, bytes, proof, requests.map fun (r, client, opening) => ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩, bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩⟩ =
      (interp ⟨version, V.last, raw, data⟩ V (ownLabels V)).openAnswer i bytes C proof requests bySlot := by
  unfold KeyedIOP.openAnswer
  have same (p : V.iop.BatchLayout) : (⟨V.iopWith (ownLabels V), p⟩ : Σ P : HolographicProtocol, P.BatchLayout) = ⟨V.iop, p⟩ := Sigma.ext (own_iop V) HEq.rfl
  have back (x : Bytes) : x.toByteArray.toList = x := by rw [Proofs.Surface.toList_eq, Quick.Run.L_toByteArray]
  have own := (placements V).1 i bytes
  simp only [leanVerifier, interp, layoutOf, Fin.ofNat_val_eq_self, Nat.le_of_lt_succ i.2, true_and] at own ⊢
  obtain ⟨o, eo⟩ : ∃ o, (if bytes.isSome = V.sharedSlots i then V.readBatchLayout (i, bytes.getD []) else none) = o := ⟨_, rfl⟩
  erw [eo] at own ⊢
  rcases o with _ | p; · simp only [List.map_map]; rfl
  obtain rfl : p.1 = i := Fin.ext (own p rfl)
  refine (congrArg (fun s : Σ P : HolographicProtocol, P.BatchLayout => s.1.decisions C (s.2, ((raw p.1).proof (P := V.iop) p proof).2) _ _) (same p)).symm.trans ?_
  simp only [HolographicProtocol.decisions, RawVerifierDescription.proof, List.map_map, Function.comp_def, back]
  rfl

theorem Proofs.Core.atVersion (pp : SeparatedParameters flashProveChecker flashProveTranslator) (logging) (i : Fin pp.shapes.variants) {v}
    (h : ((pp.description.raw (.ofNat _ i)).cached v).isSome) (bytes C proof requests bySlot) :
    runAt pp.description v logging i bytes C proof requests bySlot = pp.published.translated.openAnswer i bytes C proof requests bySlot := by
  obtain ⟨i, lt⟩ := i
  obtain ⟨V, c, n⟩ := chosen_of pp
  obtain ⟨⟨spec, par, ⟨version, last, raw, data⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  unfold SeparatedParameters.published SeparatedParameters.translated
  dsimp only at n lt h ⊢
  rw [stored_eq read, c.interpret]
  rw [n] at lt
  lift i to Fin (V.last + 1) using lt
  have e a b := Proved.executableVerifier_eq_leanVerifier logging ⟨v, C, bytes, proof, a, b⟩ ⟨raw i, by simpa only [Fin.ofNat_val_eq_self] using h, V, i, read i⟩
  simp only [runAt, Fin.ofNat_val_eq_self]
  exact (e ..).trans (lean_eq ..)

attribute [local irreducible] KL.Entry.keep KL.Entry.keptSealedAll in
theorem Opened.executableIsTheVerifier : delta% Statements.Was.executableIsTheVerifier := by
  intro pp build logging i
  obtain ⟨_, -, -, each, -⟩ := check_gives pp.passes
  exact atVersion pp logging i (Versions.stored_at (each _).1 (fun a m => by simpa only [descriptionCacheSize, Option.mem_def.1 m, Option.elim_some] using (each (.ofNat _ i)).2.2) (Versions.digits build))
