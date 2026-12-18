-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootScheme.lean: the scheme for kits under one root whose commitment is the root's digest. Inputs, planner, rules, relation and the indexer's check are those of KL/KeyedOnceRootPlanned. Definitions. -/
import KL.KeyedGRootSystem
import KL.KeyedOnceRootTop
noncomputable section
namespace KL.Keyed.UnderRoot.Pinned
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme CheatsAtMost)
open Keyed.Top (cutAtHeads proofOfFiles)
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open OneSetup (Pinned)
open SeveralKits (Par)
open Quick.Run (L)
open scoped ENNReal Classical
/-- The error of the kit, that of the twin, and a change of what is read under the pinned digests. -/
def rootError (queries : ℕ) : ℝ≥0∞ := 2 * indexedError (queries + 1) + 2 * collisionError (queries + 2 ^ 55)
/-- What klo keep and klo seal are given for a kit's twin, and what they write. -/
structure Given where
  (pin : ByteArray) (texts : Main.Sources) (head : String) (stamp kept out : ByteArray)
/-- klo keep and klo seal say yes on the texts of room 0 and of the root, which are the root's; and the note names a function, or the root lists all tensors. -/
def Given.Yes (x : Given) (room : Pinned) (setup : Setup) (R : Bond.Root) : Prop := (∀ B, Main.papers x.texts = .ok (B, true) → Bond.rootOf B (Main.laidOf x.texts).1 R.proofs = R) ∧
  Bond.keepTold (some room.statement) room.tokens R.proofs room.pin x.pin room.texts x.texts x.head = some x.kept ∧ Bond.sealing (Hash.blake false x.kept) x.kept x.stamp = some x.out ∧
  ((Entry.noteOf x.out).endsWith ". " ∨ R.whole setup.layout)
variable [Lifetime] {copies : ℕ}
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (rule : passes.tree.Rule) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit := Tree.pinned (T := passes.tree) pp.kits.key rule passes.standIn
def named (rule : Rule copies) (pp : PublicParameters) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit := .ifPasses (Once.Passes copies pp) fun passes => keyed passes.toPasses (rule pp passes.toPasses)
/-- **The scheme**, for any planner and any rule. -/
def scheme (planner : Planner) (rule : Rule copies) : Scheme.WithLinks 256 claims := Named.scheme planner.derive (named rule) Par.requests Par.links Par.turns
variable {pp : PublicParameters} (passes : Once.Passes copies pp)
/-- Step 7 alone, under seals that the provider brings. -/
def underSeals (root masters : List Commitment) (x : ((Tag × Bytes) × Tag × Bytes) × pp.kits.Key × (KitFiles × Bytes) × Option Keyed.Proof.Sound.Link × Request × Keyed.Proof) : CommitAndProve.OracleAlgorithm 256 Bool := let T := passes.toPasses.tree
  decides (Kits.Root.checkUnderSeals (Y := Beside.outers T.beside) T.under.twinOnce (pp.kits.key x.2.1) x.1 root masters x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
/-- With BLAKE2b, klo's check of the kit's twin passes, from this digest to the root, under this tag and seal. -/
def TwinPasses (kit : pp.kits.Kit) (root own : Commitment) (bond : Bond.Given) (stamp : Tag × Bytes) : Prop := (passes.toPasses.tree.under.checkOnce kit root own (bond, stamp)).evaluate blake2b = true
/-- The request is right in this room at all weights of the kit with the tensors of the root's rows, and so are the bits that the program prints for the client's slot. -/
def RightOnDigests (c : Commitment × (Fin pp.guards → Commitment)) (log : QueryLog) (kit : pp.kits.Kit) (room : (pp.kits.kit kit).Room) (client : Client) (answer : Entry.Said) : Prop :=
  let T := passes.toPasses.tree; let rooms := T.beside.sets kit; let files := rooms.setup room
  ∃ rows ∈ T.extractor c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor (c.2 (pp.guardOf kit)) log, ∀ weights, T.under.Of kit rows.1.1 weights → let w := Final.Rooms.Weights.at weights room
    files.ValidOutput w client.1 client.2.1 ∧ ∀ bits ∈ answer.2.bind (·.lookup (number (((L client.2.2).drop 1).take 4))), files.IsVerdict w (Final.Rooms.Safeguard.at safeguard room) client.1 client.2.1 bits
end KL.Keyed.UnderRoot.Pinned
