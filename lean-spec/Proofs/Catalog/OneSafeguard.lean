-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Catalogs
import Proofs.Formats.FormatTheorems
import Proofs.Iop.Files
import Proofs.Surface.Digests

open scoped Proofs.Conditions

open Statements in
theorem Proofs.Catalog.oneSafeguard {ι : Type} (V : ι → ParsedVerifierDescription) : GiveOneSafeguard V fun i => (V i).safeguardExtractor := by
  unfold GiveOneSafeguard; rewrite [Proofs.Surface.writtenHash_eq]
  intro _ i j frame apart
  have read := apart (.inl rfl) (.inr rfl) (KL.Bridge.tied_eq (KL.Final.Proof.tie ((V i).rooms.setup 0)) (KL.Final.Proof.tie ((V j).rooms.setup 0)) true frame)
  refine ⟨read, fun C Q g a g' b => ?_⟩
  obtain ⟨s, x, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨t, y, rfl⟩ := Option.map_eq_some_iff.1 b
  rw [ParsedVerifierDescription.arrayOf_safeguardEquiv_symm, ParsedVerifierDescription.arrayOf_safeguardEquiv_symm]
  exact KL.Final.Proof.sameVector (a := ((V i).rooms.setup 0).toPublicFiles) (b := ((V j).rooms.setup 0).toPublicFiles) read frame x y
