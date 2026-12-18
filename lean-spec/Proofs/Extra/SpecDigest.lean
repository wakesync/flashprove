-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Goals.ExtraCalls

open Statements KL Proofs.Core Proofs.Front
open scoped Proofs.Conditions
namespace Proofs.Extra.SpecDigest
attribute [local irreducible] Dsl.Spec.text Dsl.readParts Dsl.readProtocol

theorem parts {spec parameters key text} (h : Dsl.keyText spec parameters key = .ok text) :
    ∃ own rest, spec.text = .ok own ∧ Dsl.protocolText (Dsl.atKey parameters key).fields = .ok rest ∧ text = "spec 3\n" ++ own ++ rest := by
  obtain ⟨a, x, h⟩ := Dsl.bind_ok h; obtain ⟨b, y, h⟩ := Dsl.bind_ok h; dsimp only at h; split at h <;> cases h
  exact ⟨a, b, x, y, rfl⟩

theorem states [KL.Final.Intake] {files V} (is : Is files V) (i : Fin (V.last + 1)) : (publishedSeparators files).specDigest i = (V.rooms.setup i).schedules.states := by
  unfold publishedSeparators
  rw [parsed_eq is]
  have e : Fin.ofNat (V.last + 1) (Fin.ofNat (files.last + 1) i.1).1 = i := Fin.ext (by have := is.1; have := i.2; simp only [Fin.ofNat]; rw [Nat.mod_eq_of_lt (a := i.1) (by omega), Nat.mod_eq_of_lt i.2])
  show (V.variant (.ofNat _ (Fin.ofNat (files.last + 1) i.1).1)).toPublicFiles.schedules.states = _
  rw [e]; rfl

theorem _root_.Proved.printedSpecIsTheSpec [KL.Final.Intake] : delta% Statements.Goal.printedSpecIsTheSpec := by
  intro pp i parameters
  obtain ⟨V, c, k⟩ := reads pp
  obtain ⟨i, lt⟩ := i
  replace lt : i < V.last + 1 := k.variants ▸ lt
  obtain ⟨key, -, pin, texts, text, -, tie⟩ := Tie.tied pp.passes c.is ⟨i, lt⟩
  obtain ⟨own, rest, a, b, e⟩ := parts (Dsl.ok_of tie.whole.1)
  refine ⟨own, congrArg Except.toOption a, key, tie.whole.2, rest, congrArg Except.toOption b, (and_iff_left_of_imp fun z o fit _ m => (fit _ m).trans z).2 ?_⟩
  rw [← e, Surface.fingerprint_eq, ← tie.framed.1]
  show (publishedSeparators pp.description).specDigest i = _
  exact states c.is ⟨i, lt⟩
end Proofs.Extra.SpecDigest
