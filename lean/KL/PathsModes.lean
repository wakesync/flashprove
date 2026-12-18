-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsModes.lean: the verifier that takes a seal with each proof, checks it, and opens the public word under its root. -/
import KL.PathsBatch
import KL.CompileModes
import Face.ChargedOnceVerdicts
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference HashCore.Game
variable {Mode Tag W S V : Type} (modes : Modes (Mode × Tag) W S V)
/-- What the indexer makes. -/
structure Indexed (Tag : Type) where
  tag : Tag
  sealed : Bytes
  word : ℕ → Bytes
  tree : Tree
/-- A batch hashes a tag of the seal first, so the tag is part of the mode. -/
structure Sealing where
  key : (mode : Mode × Tag) → (sealed : Bytes) → Key (modes.at mode)
  /-- The check of a seal and its tag. -/
  take : Mode × Tag → (sealed : Bytes) → Check Unit
  /-- The honest indexer. -/
  make : Mode → DeterministicOracleAlgorithm (Indexed Tag)
variable {modes} (X : Sealing modes)
namespace Sealing
/-- A proof carries its mode and tag, a seal, its files and links. -/
abbrev Proof (_ : Sealing modes) : Type := (Mode × Tag) × Bytes × ProofFiles × LinkFiles
/-- The check of the seal and of the links. -/
def front (cs : Commitment × Commitment) (proof : X.Proof) : Check (ProofFiles × KeptDigests) := do
  X.take proof.1 proof.2.1
  (modes.at proof.1).resolve (modes.linked proof.1).links cs proof.2.2.1 proof.2.2.2
/-- Then the check of the batch. -/
def batch (cs : Commitment × Commitment) (proof : X.Proof) : Check (Bytes × (modes.at proof.1).Outcome) := do
  let q ← X.front cs proof
  (X.key proof.1 proof.2.1).batch cs q.1 q.2
/-- **The client's check.** -/
def check (textOnly : Bool) (c : Commitment) (prompt output : List Token) (proof : X.Proof) : Check Unit :=
  X.batch (c, proof.2.2.1.safeguardCommitment) proof >>= asClient _ textOnly prompt output proof.2.2.1.client
/-- **The bit check.** -/
def read (cs : Commitment × Commitment) (proof : X.Proof) (evidence : List Bytes) : Check (List (ℕ × V)) := X.batch cs proof >>= asBitsRead _ evidence
noncomputable def system (nextToken : W → List Token → Option Token) (sample : RandomizedOracleAlgorithm modes.model.Randomness)
    (prove : W → modes.model.Randomness → List Token → List Token → RandomizedOracleAlgorithm X.Proof) : ArgumentSystem :=
  { Weights := W, PublicParameters := Unit, publicParameters _ := (), CommitmentRandomness := modes.model.Randomness, Proof := X.Proof, nextToken
    sampleCommitmentRandomness := sample, commit := modes.model.commit modes.randomString, prove
    verify c prompt output proof := do pure (← (X.check false c prompt output proof).run).isSome }
def bitCheck (textOnly : Bool) : BitCheck where
  ClientFiles := X.Proof
  Shared := X.Proof
  Evidence := List Bytes
  Reading := Mode × V
  shared proof := (proof.1, proof.2.1, { proof.2.2.1 with client := [] }, proof.2.2.2)
  slot proof := number ((proof.2.2.1.client.drop 1).take 4)
  check cs prompt output proof := do pure ((← (X.check textOnly cs.1 prompt output proof).run).isSome ∧ proof.2.2.1.safeguardCommitment = cs.2)
  read cs shared evidence := do
    let verdicts ← (X.read cs shared evidence).run
    pure fun slot => (verdicts.bind (·.lookup slot)).map (shared.1.1, ·)
/-- The files with the batch's written anew, or as they are if the seal or a link fails. -/
def rewrite (cs : Commitment × Commitment) (proof : X.Proof) (own : List ℕ → Reading (List Bytes × Bytes)) : DeterministicOracleAlgorithm ProofFiles := do
  match ← (X.front cs proof).run with
  | none => pure proof.2.2.1
  | some q => pure { proof.2.2.1 with batch := ← (X.key proof.1 proof.2.1).rewrite cs q.1 q.2 own }
/-- **What the prover adds** to files for the verifier that holds the word. It reads public things alone. -/
def paste (made : Indexed Tag) (cs : Commitment × Commitment) (mode : Mode) (files : ProofFiles) (links : LinkFiles) := X.rewrite cs ((mode, made.tag), made.sealed, files, links) (pasting made.word made.tree)
/-- The seal is taken at this mode, and its key fits the word. -/
structure Honest (h : Hash) (made : Indexed Tag) (mode : Mode) : Prop where
  taken : Check.at h (X.take (mode, made.tag) made.sealed) = some ()
  fits : (X.key (mode, made.tag) made.sealed).Fits ((drawString modes.randomString).evaluate h) made.word
  fills : Fills (X.key (mode, made.tag) made.sealed).shape made.word
  root : (X.key (mode, made.tag) made.sealed).root = (rootOf (X.key (mode, made.tag) made.sealed).shape made.word).evaluate h
  tree : made.tree = (treeOf (X.key (mode, made.tag) made.sealed).shape made.word).evaluate h

variable {X} {h : Hash} {cs : Commitment × Commitment} {m : Mode × Tag} {sealed : Bytes} {files : ProofFiles} {links : LinkFiles}
theorem resolve_batch (P : Protocol W S V) (L b) : Check.at h (P.resolve L cs { files with batch := b } links) = (Check.at h (P.resolve L cs files links)).map fun r => ({ r.1 with batch := b }, r.2) := by
  simp only [Protocol.resolve, Check.at_bind, Option.map_bind, Function.comp_def, Check.at_pure, Option.map_some]
theorem resolve_keeps {P : Protocol W S V} {L r} (e : Check.at h (P.resolve L cs files links) = some r) : r.1.client = files.client ∧ r.1.safeguardCommitment = files.safeguardCommitment := by
  simp only [Protocol.resolve, Check.at_bind, Option.bind_eq_some_iff, Check.at_pure, Option.some.injEq] at e
  obtain ⟨_, -, _, -, _, -, rfl⟩ := e; exact ⟨rfl, rfl⟩
/-- The check of links and batch by the verifier that holds the word. -/
def whole {M : Type} (modes : Modes M W S V) (m : M) (cs : Commitment × Commitment) (files : ProofFiles) (links : LinkFiles) : Check (Bytes × (modes.at m).Outcome) := do
  let r ← (modes.at m).resolve (modes.linked m).links cs files links
  (modes.at m).checkBatch cs r.1 r.2
theorem whole_check {M : Type} {modes : Modes M W S V} (m textOnly c prompt output) : Check.at h ((modes.at m).checkLinked (modes.linked m).links textOnly c prompt output files links) =
    (Check.at h (whole modes m (c, files.safeguardCommitment) files links)).bind fun r => Check.at h (asClient _ textOnly prompt output files.client r) := by
  simp only [Protocol.checkLinked, whole, Check.at_bind, Option.bind_assoc]
  refine Option.bind_congr fun r e => ?_
  rw [client_eq, Check.at_bind, (resolve_keeps e).1, (resolve_keeps e).2]
theorem whole_read {M : Type} {modes : Modes M W S V} (m evidence) : Check.at h ((modes.at m).bitCheckLinked (modes.linked m).links cs files links evidence) =
    (Check.at h (whole modes m cs files links)).bind fun r => Check.at h (asBitsRead _ evidence r) := by
  simp only [Protocol.bitCheckLinked, whole, Check.at_bind, Option.bind_assoc, bitCheck_eq]
theorem front_of {r} (a : Check.at h (X.take m sealed) = some ()) (b : Check.at h ((modes.at m).resolve (modes.linked m).links cs files links) = some r) :
    Check.at h (X.front cs (m, sealed, files, links)) = some r := by simp only [front, Check.at_bind, a, b, Option.bind_some]
theorem rewrite_eq {proof : X.Proof} {own q} (e : Check.at h (X.front cs proof) = some q) : (X.rewrite cs proof own).evaluate h = { proof.2.2.1 with batch := ((X.key proof.1 proof.2.1).rewrite cs q.1 q.2 own).evaluate h } := by
  rw [rewrite, evaluate_bind, show DeterministicOracleAlgorithm.evaluate h _ = _ from e]; exact evaluate_bind ..
theorem rewrite_keeps (proof : X.Proof) (own) : ∃ b, (X.rewrite cs proof own).evaluate h = { proof.2.2.1 with batch := b } := by
  rw [rewrite, evaluate_bind]; split; exacts [⟨_, rfl⟩, ⟨_, evaluate_bind ..⟩]
/-- **Completeness**: what passes where the word is held passes, pasted, with the honest seal. -/
theorem paste_passes {made mode} (honest : X.Honest h made mode) {r} (yes : Check.at h (whole modes (mode, made.tag) cs files links) = some r) :
    Check.at h (X.batch cs ((mode, made.tag), made.sealed, (X.paste made cs mode files links).evaluate h, links)) = some r := by
  rw [whole, Check.at_bind] at yes; obtain ⟨q, b, yes⟩ := Option.bind_eq_some_iff.1 yes
  rw [paste, rewrite_eq (front_of honest.taken b), batch, Check.at_bind, front_of honest.taken ((resolve_batch ..).trans (congrArg _ b)), Option.bind_some, honest.tree]
  exact Key.paste_passes honest.fits honest.fills honest.root yes
end Sealing
end KL.Paths
