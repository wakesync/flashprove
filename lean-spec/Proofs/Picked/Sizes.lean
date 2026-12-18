-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Identifiers

/-! The parts that the implementation prints for a text are the page's. -/

namespace Proofs.Picked
open Statements KL.Final

theorem part_eq {F : PublicFiles} {pin texts statement tokens} (read : F.Read pin texts statement tokens) :
    F.part statement = statement.map (partTitle F.toFiles true) := by
  cases statement; · simp only [PublicFiles.part, Option.map_none]
  exact congrArg (some <| KL.Dsl.guardText ·) (Proof.keyedText read).1.symm

theorem modelPart_eq {F : PublicFiles} {pin texts statement tokens} (read : F.Read pin texts statement tokens) :
    F.modelPart statement = statement.map (partTitle F.toFiles false) := by
  cases statement; · simp only [PublicFiles.modelPart, Option.map_none]
  exact congrArg (some <| KL.Dsl.modelText ·) (Proof.keyedText read).1.symm

end Proofs.Picked
