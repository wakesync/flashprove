-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWholeKits.lean: statement 6 for kits under one root, on commitments to the weights that are shared or their own, each with a twin. -/
import KL.FinalRootWholeRooms
import KL.FinalRootKits
import KL.TwinQuiet
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Counted
open scoped ENNReal Classical
/-- **A ring in which each kit has a twin to this root.** -/
structure Grove where
  (last masters : ℕ)
  site : Fin (last + 1) → Site
  master : Fin (last + 1) → Bool → Fin masters
  owner : Fin masters → Fin (last + 1) × Bool
  owns : ∀ j, master (owner j).1 (owner j).2 = j
  alike : ∀ i guard, let other := owner (master i guard); other.2 = guard ∧ (site i).stamp guard = (site other.1).stamp guard ∧ (guard → (site i).papers.index.onWord = (site other.1).papers.index.onWord)
  tables : ∀ i, (site i).member.Tables
  ties : Ties (fun i => (site i).member) tables
  root : Fin ties.m
  twinOf : Fin (last + 1) → Fin ties.k
  twins : ∀ kit, ties.memberOf (twinOf kit) = kit ∧ ties.rootOf (twinOf kit) = root ∧ ties.guard (twinOf kit) = false
namespace Grove
variable (G : Grove)
abbrev ring : Ring := { G with n := G.last + 1 }
abbrev sets (kit) := (G.site kit).rooms
abbrev Weights : Type := Sets.Weights G.sets
abbrev Files : Type := G.ring.circle.interface.Published × Commitment
def links : ℕ := ∑ kit, (G.site kit).budget.links
abbrev runBy (other : G.ring.Other) : Grove := { G with site i := (G.site i).runBy (other.provider i), tables := other.tables, ties := (G.ring.runBy other).ties }
/-- Who serves these weights: providers on the plans, safeguards, the rows of the roots, and rules to fill all tables. -/
structure Crew (weights : G.Weights) where
  other : G.ring.Other
  secrets : (G.ring.runBy other).circle.Secrets
  holds : ∀ kit, (secrets.own kit).1 = weights.1 kit
  rules : Ring.Rules secrets
variable {G}
def told (files : G.Files) : Commitment := (files.1.2.1 G.root).1
/-- A kit's own commitment, with the files that klo reads. -/
def carried (files : G.Files) (kit : Fin (G.last + 1)) : Commitment × Bond.Given := let own := files.1.1 kit; let request := (G.ties.tie (G.twinOf kit)).request
  let filed := Star.filed false own.1 (own.2.headD CodeToy.Argument.noFiles) (files.1.2.1 G.root) (files.1.2.2 (G.twinOf kit)); (own.1, request.1, request.2, (filed.2.1, none, none), [filed.2.2])
variable (under : Sets.UnderRoot G.sets) (fits : Fin (G.last + 1) → ClientRequest → Bool) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
def written (kit) (drawn : Fin G.masters → _) := (G.site kit).provider.troupe.written G.ring.size (drawn ∘ G.master kit)
/-- The kits' checks of twins are on the texts of these twins, and the root lists all tensors. -/
def Checks : Prop := ∀ kit, under.root kit = (G.ties.tie (G.twinOf kit)).root ∧ ListsAll ((G.sets kit).setup (under.room kit)) (under.root kit)
end Grove
end KL.Final
