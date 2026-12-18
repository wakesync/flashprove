-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchScheme.lean: our schemes as schemes of KL/ArchNotion. Each is the scheme of KL/ArchRequestScheme, read through KL/ArchFromKeyed. Definitions. -/
import KL.ArchFromKeyed
import KL.ArchRequestScheme
noncomputable section
namespace KL.Arch
open KL.Final CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
open Lifetime (turns)
variable [Lifetime]
/-- One setup, one request in a batch. -/
def forASetup (planner rules placings) :=
  oneGroup (OneSetup.scheme planner rules placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp => (OneSetup.named rules placings pp).extractor) fun pp => (OneSetup.named rules placings pp).simulator
/-- The same with drawn tables, fillers and a drawn slot. -/
def forASetupAsRun (planner) {seatings} (runs : Keyed.AsRun.OneSetup.Runs seatings) (placings) :=
  oneGroup (OneSetup.schemeAsRun planner runs placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp => (OneSetup.namedAsRun runs placings pp).extractor) fun pp => (OneSetup.namedAsRun runs placings pp).simulator
/-- A key for each length. -/
def forRooms (planner rule placings) :=
  oneGroup (Rooms.scheme planner rule placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp => (Rooms.named rule placings pp).extractor) fun pp => (Rooms.named rule placings pp).simulator
def forRoomsAsRun (planner) {seatings} (runs : Keyed.AsRun.Rooms.Runs seatings) (placings) :=
  oneGroup (Rooms.schemeAsRun planner runs placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp => (Rooms.namedAsRun runs placings pp).extractor) fun pp => (Rooms.namedAsRun runs placings pp).simulator
/-- Any number of keys. -/
def forAnyKeys (planner rule placings) :=
  oneGroup (Any.scheme planner rule placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp => (Any.named rule placings pp).extractor) fun pp => (Any.named rule placings pp).simulator
def forAnyKeysAsRun (planner) {seatings} (runs : Keyed.AsRun.Any.Runs seatings) (placings) :=
  oneGroup (Any.schemeAsRun planner runs placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp => (Any.namedAsRun runs placings pp).extractor) fun pp => (Any.namedAsRun runs placings pp).simulator
variable {copies : ℕ}
/-- Kits with one count. -/
def forKits (planner) (rule : Keyed.SeveralKits.Rule copies) (placings) :=
  oneGroup (Kits.scheme planner rule placings) (·.par.requests) (·.par.links) (·.par.turns) (fun pp => (Kits.named rule placings pp).extractor) fun pp => (Kits.named rule placings pp).simulator
/-- Kits that share a commitment. Each kit is a group. -/
def forSharedCommitments {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (planner placings) (bit : Shared.Bit) :=
  byKey (Shared.scheme provider planner placings bit) (·.par.turns) (fun pp => (Shared.named provider placings pp).extractor) fun pp => (Shared.named provider placings pp).simulator
/-- The same under a pinned root. -/
def underAPinnedRoot {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) (planner placings) (bit : Rooted.Bit) :=
  byKey (Rooted.scheme provider planner placings bit) (·.par.turns) (fun pp => (Rooted.named provider placings pp).extractor) fun pp => (Rooted.named provider placings pp).simulator
/-- What the public files under a key's name state: a line in the frame of each commitment, the digest in the batch's program, and the test of score and temperature. The commit keys hold both lines, where there is an index; no key holds the digest, and nothing here reads the key. -/
structure Told where
  (model block whole : List UInt8)
  allows : List ℕ → Bool
def stated (files : PublicFiles) : Told := let cut (frame : List UInt8) := (frame.drop (frame.length - 147)).take 83
  ⟨cut (Says.modelFrame files.schedules files.layout), cut files.schedules.guard.frame, files.schedules.states, files.allows⟩
/-- The lines name the digests of the model block and of the constraints block without judges and a flag that reads them (KL/DslOuter); the program's digest is that of the canonical spec with the parameters at one of their keys; the test is the spec's decoding rule; and each file of numbers has the digest that names it. -/
def NamesDigests (spec : Dsl.Files) (parameters : String) (told : Told) : Prop := let line text := ", states ".toUTF8.toList ++ Bridge.hex (Dsl.digestOf text) ++ ", laid as ".toUTF8.toList
  ∃ read : Dsl.Inputs, (read.Prepared spec parameters ∧ read.key ∈ (read.parameters.field "keys").items) ∧
    ((∃ text, read.spec.modelAlone.text = .ok text ∧ told.model = line text) ∧ ∃ text, read.own.guardText = .ok text ∧ told.block = line text) ∧
    (∃ text, Dsl.keyText read.spec read.parameters read.key = .ok text ∧ told.whole = Says.digest text.toUTF8.toList) ∧ (∀ prompt reply, prompt ≠ [] → (told.allows prompt ↔ read.Lists (Ends.request prompt reply))) ∧ read.filed
/-- **The relation is that of the spec without its judges**, at listed scores, on requests that fit the files, at the tensors that they read off the data. -/
def HoldsAsTheSpec (spec : Dsl.Files) (parameters : String) (files : PublicFiles) {W S : Type} (model : W → files.Weights) (block : S → files.Safeguard) (Holds : W → S → Request → Prop) : Prop :=
  ∃ read : Dsl.Inputs, read.Prepared spec parameters ∧
    ∀ w s x, Holds w s x ↔ files.WellFormed x.text x.reply ∧ read.Holds (model w).tensors ((block s).tensors (model w)) x.text x.reply x.bits
end KL.Arch
