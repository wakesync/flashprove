-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The inputs that the keys of all classes share. -/
import Protocol.Verifier
import Run.Packed
open Readable
namespace Sets.Hidden
def guard : Choices := choices% "Sets/Hidden/choices/guard"
def link : Choices := choices% "Sets/Hidden/choices/link"
def guardLink : Choices := choices% "Sets/Hidden/choices/guard-link"
def twin : Choices := choices% "Sets/Hidden/choices/twin"
@[reducible] def inputsOf (lineup : KL.Ends.Lineup) (terms : KL.Ends.Terms) (slots : ℕ) (packed : Bool) (batchFile modelFile : ℕ)
    (proof ranges words : Choices) : Inputs :=
  { lineup, terms, slots, batchFile, modelFile, guardFile := 24, packed, unshown := [], scores := 2 ^ 42 - 1, hottest := 256
    rowLength := 2 ^ 28, symbols := 2 ^ 32, queryWork := 23
    choices := fun | "proof" => proof | "ranges" => ranges | "words" => words | "guard" => guard | "guard-link" => guardLink
                   | "link" | "root" | "root-link" => link | "twin" => twin | _ => {} }
def places (guard : Bool) : ℕ × ℕ × ℕ := bif guard then (1044480, 46, 46) else (1044480, 55, 55)
end Sets.Hidden
