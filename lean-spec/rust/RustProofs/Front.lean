-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import FV.Proof.Guarantee
import Proofs.Core.Executable
import RustProofs.TheoremsGoals

/-! What the Rust verifier accepts, the executable verifier accepts on the stored result. -/

open Statements KL.Entry
open KL.Klv
open Quick.Run (L)

namespace FV.Front
theorem stored_fits {raw : RawVerifierDescription} {version b} (h : raw.cached version = some b) : fits raw.statement version (noteOf b) = true := by
  simp only [RawVerifierDescription.cached, keptSealedAll, keep, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at h
  obtain ⟨a, ⟨-, kept⟩, sealed⟩ := h
  obtain ⟨-, -, -, -, -, -, -, same, -, own⟩ := sealingAll_some sealed
  simp only [KL.Entry.fits, decide_eq_true_eq] at own ⊢
  exact ⟨own.1, .inl (same.trans kept)⟩

theorem words {log o proof layout asked veiled} (yes : AllYes asked veiled (verifyKept log o proof layout asked veiled)) :
    ∀ x ∈ asked, x.client.1.headD 0 :: x.client.1.tail = x.client.1 := fun x m => by
  rw [verifyKept, verdicts_eq] at yes
  have := List.map_inj_left.1 (congrArg Prod.fst yes.1) x m
  generalize Option.bind _ _ = found at this
  rcases e : x.client.1 with _ | _; swap; · rfl
  cases found <;> simp [takes, Papers.allows, e] at this

theorem back (a : ByteArray) : (L a).toByteArray = a := by ext1; simp [L]
end FV.Front

open FV.Front in
attribute [local irreducible] verifyKept opening KL.Hash.blake keep sealingAll FV.lower FV.file in
theorem Proved.rustAcceptsOnlyBitsThatPass : delta% Statements.Goal.rustAcceptsOnlyBitsThatPass := by
  intro pp i version a b programs w g batch T keeps takes lowered accepts
  have stored : T.cached version = some b := Option.bind_eq_some_iff.2 ⟨a, keeps, takes⟩
  replace accepts : fv.verifier.verify programs w g batch = .ok () := accepts.elim id fun ⟨_, _, _, one, two, three⟩ => by
    simp [fv.verifier.verify, one, two, three]
  obtain ⟨k, -, yes⟩ := FV.Guarantee.agrees lowered (stored_fits stored) accepts
  have whole := words yes
  obtain ⟨yes, -⟩ := yes
  have same {D} (I : KeyedIOP D) : @KeyedIOP.answerWithSlots D I = I.openAnswer := rfl
  simp only [requestsOf, stringsOf, same, ← Proofs.Core.atVersion pp false i (Option.isSome_iff_exists.2 ⟨b, stored⟩)]
  refine ⟨batch.layout.map FV.file <|> if k.papers.spans = 0 then some .empty else none, by
    unfold fv.files.Batch.places; cases batch.layout <;> split <;> simp, ?_⟩
  simp only [Proofs.Core.runAt, verifyFile, show (pp.description.raw (.ofNat _ i)).cached version = _ from stored, Option.bind_some, List.map_map,
    ProofStrings.links, ProofStrings.shared, Option.map_map, Function.comp_def, back, Option.map_id'] at yes ⊢
  refine Eq.trans ?_ yes
  congr 1
  exact List.map_congr_left fun c m => congrArg (fun p => (⟨(p, _, _), _, _⟩ : Asked)) (whole _ (List.mem_map_of_mem m))

open FV.Front in
attribute [local irreducible] verifyKept opening KL.Hash.blake keep sealingAll FV.lower FV.file in
theorem Proved.rustAcceptsOnlyWhatPasses : delta% Statements.Goal.rustAcceptsOnlyWhatPasses := by
  intro pp i version a b programs w g batch T keeps takes lowered accepts
  refine ⟨(Proved.rustAcceptsOnlyBitsThatPass pp i version a b programs w g batch keeps takes lowered accepts).imp fun _ k => ⟨k.1, congrArg Prod.fst k.2⟩, ?_⟩
  replace accepts : fv.verifier.verify programs w g batch = .ok () := accepts.elim id fun ⟨_, _, _, one, two, three⟩ => by
    simp [fv.verifier.verify, one, two, three]
  obtain ⟨k, -, -, one⟩ := FV.Guarantee.agrees lowered (stored_fits (Option.bind_eq_some_iff.2 ⟨a, keeps, takes⟩ : T.cached version = some b)) accepts
  intro none; simpa [none] using one
