-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Keys
import Proofs.Core.Labels
import Proofs.Goals.CoreComplete

open Statements Proofs.Front Proofs.Core Proofs.Core.Honest

/-- The row on stored labels and keys of indexerMakesKeys. -/
theorem Proofs.Core.Honest.stored_pass (pp : SeparatedParameters flashProveChecker flashProveTranslator) : pp.published.separatorsPass.evaluate blake2bHash ∧
    (let I := pp.published.translated
    ∀ p, (I.iop.index p).isSome ∧ ∀ check ∈ [I.iop.keyPasses p (I.key p), I.iop.weights.keyPasses (I.commitKey p false),
      I.iop.safeguard.keyPasses (I.commitKey p true)], check.evaluate blake2bHash = true) := by
  obtain ⟨V, c, n⟩ := chosen_of pp
  obtain ⟨_, -, -, each, -⟩ := check_gives pp.passes
  obtain ⟨⟨spec, par, ⟨version, last, raw, data'⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  unfold SeparatedParameters.separatorsPass SeparatedParameters.published SeparatedParameters.translated
  dsimp only at n ⊢
  rw [n, stored_eq read, c.interpret]
  have same (p : V.iop.BatchLayout) : (⟨V.iopWith (ownLabels V), p⟩ : Σ P : HolographicProtocol, P.BatchLayout) = ⟨V.iop, p⟩ := Sigma.ext (own_iop V) HEq.rfl
  refine ⟨?_, fun (p : V.iop.BatchLayout) => ?_⟩
  · rw [Proofs.Hash.blake2bHash_eq]
    exact pass_of read _ c (own_ties read)
  · simp only [interp, Fin.ofNat_val_eq_self]
    exact (congrArg (fun s : Σ P : HolographicProtocol, P.BatchLayout => (s.1.index s.2).isSome ∧ ∀ check ∈ [s.1.keyPasses s.2 ((raw p.1).key p),
      s.1.weights.keyPasses ((raw p.1).commitKey p false), s.1.safeguard.keyPasses ((raw p.1).commitKey p true)], check.evaluate blake2bHash = true) (same p)).mpr
      ⟨congrArg Option.isSome (V.index_eq p), ((Proved.programChecksDescription _ version).1 (each p.1).1).2 V p (read p.1)⟩

theorem Proved.indexerMakesKeys : delta% Statements.Goal.indexerMakesKeys := by
  refine fun pp => ⟨fun h => checked_eq pp ▸ keys_pass pp h, stored_pass pp, ?_⟩
  obtain ⟨V, chosen, -⟩ := reads pp
  unfold SeparatedParameters.iop SeparatedParameters.translated
  rw [chosen.tools]
  exact fun linking draw draw' key cm π h => schemes_alone pp.separators h ..

/-- The test refuses files that are read only at a collision of BLAKE2b. -/
theorem Proofs.Core.Honest.readAlike_of {V : ParsedVerifierDescription} {version raw data'} (k : V.VariantsReadAlike raw) : readAlike ⟨version, V.last, raw, data'⟩ := by
  unfold ParsedVerifierDescription.VariantsReadAlike at k
  rewrite [Proofs.Surface.writtenHash_eq, Proofs.Surface.fingerprint_eq, Proofs.Surface.digests_eq] at k
  have part j := Picked.part_eq (F := V.rooms.setup j) (k j).1.1
  have model j := Picked.modelPart_eq (F := V.rooms.setup j) (k j).1.1
  obtain ⟨read, ⟨texts, stated⟩, -⟩ := V.rooms.keptRoomsAreRead (pin := fun i => (raw i).pin) (texts := fun i => (raw i).texts) (statement := fun i => (raw i).statement)
    (tokens := fun i => (raw i).tokens) (fun i => (k i).1.1) fun i => ⟨fun part lt => ((k i).2.1 part lt).symm, by
      rw [funext part, funext model]; exact ⟨(k i).2.2 true, (k i).2.2 false⟩⟩
  unfold readAlike
  rw [Front.parsed_of (files := ⟨version, V.last, raw, data'⟩) fun i => (k i).1, Option.all_some]
  refine List.all_eq_true.2 fun i _ => decide_eq_true ?_
  obtain ⟨a, ⟨b, c⟩, -⟩ := read.same i
  rw [texts] at a; rw [stated, part, part] at b; rw [stated, model, model] at c
  simp only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true]
  exact ⟨⟨a 0 (by decide), a 1 (by decide)⟩, c, b⟩
