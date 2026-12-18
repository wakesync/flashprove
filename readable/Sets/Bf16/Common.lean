-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The inputs that the keys in bf16 share. -/
import Protocol.Verifier
import Run.Packed
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf16
def ranges : Choices := choices% "Sets/Bf16/choices/ranges"
def guard : Choices := choices% "Sets/Bf16/choices/guard"
def link : Choices := choices% "Sets/Bf16/choices/link"
def guardLink : Choices := choices% "Sets/Bf16/choices/guard-link"
def twin : Choices := choices% "Sets/Bf16/choices/twin"
/-- A circuit's number is the start of its name in the index's label. -/
@[reducible] def inputsOf (lineup : KL.Ends.Lineup) (terms : KL.Ends.Terms) (slots batchFile : ℕ) (proof : Choices) (packed := false)
    (guard := guard) (ranges := ranges) (guardFile := 22) (modelFile := 11) : Inputs :=
  { lineup, terms, slots, batchFile, guardFile, modelFile, packed, unshown := [], scores := 2 ^ 42 - 1, hottest := 256
    rowLength := 57 * 2 ^ 24, symbols := 2 ^ 32, queryWork := 23
    choices := fun | "proof" => proof | "ranges" => ranges | "guard" => guard | "guard-link" => guardLink
                   | "link" | "root" | "root-link" => link | "twin" => twin | _ => {} }
end Sets.Bf16
