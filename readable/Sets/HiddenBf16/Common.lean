-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The inputs that the keys on these weights share. -/
import Protocol.Verifier
import Run.Packed
open Readable
set_option maxRecDepth 100000
namespace Sets.HiddenBf16
def ranges : Choices := choices% "Sets/HiddenBf16/choices/ranges"
def guard : Choices := choices% "Sets/HiddenBf16/choices/guard"
def link : Choices := choices% "Sets/HiddenBf16/choices/link"
def guardLink : Choices := choices% "Sets/HiddenBf16/choices/guard-link"
def twin : Choices := choices% "Sets/HiddenBf16/choices/twin"
/-- A circuit's number is the start of its name in the index's label. -/
@[reducible] def inputsOf (lineup : KL.Ends.Lineup) (terms : KL.Ends.Terms) (slots batchFile : ℕ) (proof : Choices) : Inputs :=
  { lineup, terms, slots, batchFile, guardFile := 24, modelFile := 13, packed := false, unshown := []
    scores := 2 ^ 42 - 1, hottest := 256, rowLength := 5 * 2 ^ 28, symbols := 2 ^ 32, queryWork := 23
    choices := fun | "proof" => proof | "ranges" => ranges | "guard" => guard | "guard-link" => guardLink
                   | "link" | "root" | "root-link" => link | "twin" => twin | _ => {} }
end Sets.HiddenBf16
