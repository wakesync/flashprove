-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The inputs that all keys on these weights share. -/
import Protocol.Verifier
import Run.Packed
open Readable
set_option maxRecDepth 100000
namespace Sets.Fastest
def ranges : Choices := choices% "Sets/Fastest/choices/ranges"
def guard : Choices := choices% "Sets/Fastest/choices/guard"
def link : Choices := choices% "Sets/Fastest/choices/link"
def guardLink : Choices := choices% "Sets/Fastest/choices/guard-link"
def twin : Choices := choices% "Sets/Fastest/choices/twin"
/-- A circuit's number is the start of its name in the index's label. -/
@[reducible] def inputsOf (lineup : KL.Ends.Lineup) (terms : KL.Ends.Terms) (slots batchFile : ℕ) (proof : Choices) (packed := false)
    (guard := guard) (unshown : List ℕ := []) (guardFile := 20) : Inputs :=
  { lineup, terms, slots, batchFile, guardFile, modelFile := 10, packed, unshown, scores := 2 ^ 42 - 1, hottest := 320
    rowLength := 2 ^ 28, symbols := 2 ^ 32, queryWork := 23
    choices := fun | "proof" => proof | "ranges" => ranges | "guard" => guard | "guard-link" => guardLink
                   | "link" | "root" | "root-link" => link | "twin" => twin | _ => {} }
end Sets.Fastest
