-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/LinkedProtocolComplete.lean: lemmas on the check with links at the files of the compiled prover after a link.
-/
import Face.LinkedProtocol
import FaceProof.ProverGeneral
import FaceProof.RoundSound

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

attribute [-simp] evaluate_hash

section
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {h : Hash} {string : List Bytes} {c : Commitment}

/-- A file that passes whole passes at its own digest. -/
theorem first_atOwnDigest {file r} (e : Check.at h (part.first string c file none) = some r) :
    Check.at h (part.first string c file (some ((part.keep c file).evaluate h))) = some r := by
  have run := Check.does_of_at e
  generalize asks h _ = qs at run
  unfold Committed.first at run
  rw [Reading.does_whole, Reading.read_bind] at run
  obtain ⟨options, _, lo, rfl, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨anchor, _, la, rfl, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨copies, _, lc, rfl, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨index, tail, li, rfl, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, -⟩ := run
  rw [Reading.guard_bind, Reading.lift_bind] at run
  obtain ⟨g, _, run, -⟩ := run
  simp only [] at run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, _, _, -, r2, -⟩ := run
  obtain ⟨rfl, -⟩ := Reading.does_pure.1 r2
  unfold Committed.first
  generalize part.keep c _ = keep
  have read {n : ℕ} {x : Bytes} (l : x.length = n) (y : Bytes) : Reading.at h (read n) (x ++ y) = some (x, y) := by subst l; simp
  simp only [Reading.at_whole, Reading.at_bind, read lo, read la, read lc, read li, Option.bind_some, Reading.at_liftM, if_true,
    Reading.at_guard, if_pos g, reduceCtorEq, if_false, Reading.at_pure]
  rfl

/-- At a kept digest neither label nor rounds are read. -/
theorem via_first_kept (link : LinkProof Name) (asked : Bool) (file : Bytes) (d : Digest) :
    (part.via link asked).first string c file (some d) = part.first string c file (some d) := by
  unfold Committed.first
  simp only [reduceCtorEq, if_false]
  rfl

theorem check_via {link : LinkProof Name} {asked file names l} (e : Check.at h ((part.via link asked).check string c file names none) = some l) :
    (∃ r, Check.at h ((part.via link asked).first string c file none) = some r) ∧
      Check.at h (part.check string c file names (some ((part.keep c file).evaluate h))) = some l := by
  simp only [check_split, Check.at_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨r, a, b⟩ := e
  exact ⟨⟨r, a⟩, r, via_first_kept (part := part) link asked file _ ▸ first_atOwnDigest a, b⟩

theorem resolve_link {link : LinkProof Name} {setup file r r'} (zero : setup.head? = some 0) (one : file.head? = some 1)
    (a : Check.at h (part.first string c setup none) = some r) (b : Check.at h ((part.via link).first string c file none) = some r') :
    Check.at h (part.resolve link string c setup none (some file) none) = some (file, some ((part.keep c file).evaluate h)) := by
  simp only [Committed.resolve, Check.at_bind, Check.at_guard, zero, one, if_true, Option.bind_some, a, b, Check.at_liftM, Check.at_pure]

variable (h) in
/-- The first byte of a released file is the mark of the attempts. -/
theorem Committed.release_mark (prover : part.Prover) {mark : UInt8}
    (marked : ∀ root point second, (prover.attempts string root point second).1.head? = some mark) :
    ((part.release string prover).evaluate h).weightsFile.head? = some mark := by
  simp only [Committed.release, Attempts.write, evaluate_bind, evaluate_pure]
  have one {a b : Bytes} (e : a.head? = some mark) : (a ++ b).head? = some mark := by rw [List.head?_append, e]; rfl
  split
  · simp only [evaluate_bind, evaluate_pure, List.append_assoc]; exact one (marked ..)
  · simp only [evaluate_pure, List.append_assoc]; exact one (marked ..)

end

variable {Weights Safeguard Verdict : Type} {h : Hash}

section
variable {protocol : Protocol Weights Safeguard Verdict} {links : protocol.Links}

theorem checkBatch_parts (cc : Commitment × Commitment) (files : ProofFiles) (kept : KeptDigests) :
    Check.at h (protocol.checkBatch cc files kept) = let string := (drawString protocol.randomString).evaluate h
      (Check.at h (protocol.model.check string cc.1 files.weights files.names kept.1)).bind fun model =>
      (protocol.safeguard.elim (some { statement := List.replicate 96 0, roots := [], data := ([], []) }) fun part =>
        Check.at h (part.check string cc.2 files.safeguardWeights files.safeguardNames kept.2)).bind fun safeguard =>
      Check.at h (protocol.batchRest string files.batch model safeguard) := by
  simp only [Protocol.checkBatch, Protocol.batchRest, Check.at_bind, Check.at_liftM, Option.bind_some]
  generalize protocol.safeguard = optional
  cases optional <;> rfl

theorem batchRest_via (asked : Bool × Bool) : (protocol.via links asked).batchRest = protocol.batchRest := by
  unfold Protocol.batchRest
  rfl

/-- A batch that passes on the protocol after the links passes after resolve, if each commitment's files do. -/
theorem resolve_batch {asked : Bool × Bool} {c c' : Commitment} {files : ProofFiles} {setup setup' : Bytes} {linkFiles : LinkFiles} {x}
    (e : Check.at h ((protocol.via links asked).checkBatch (c, c') files (none, none)) = some x)
    (model : let string := (drawString protocol.randomString).evaluate h
      ∀ l, Check.at h ((protocol.model.via links.model asked.1).check string c files.weights files.names none) = some l →
      ∃ kept, Check.at h (protocol.model.resolve links.model string c setup none linkFiles.1 none) = some (files.weights, kept) ∧
        Check.at h (protocol.model.check string c files.weights files.names kept) = some l)
    (safeguard : let string := (drawString protocol.randomString).evaluate h
      ∀ part, protocol.safeguard = some part → ∀ l,
      Check.at h ((part.via links.safeguard asked.2).check string c' files.safeguardWeights files.safeguardNames none) = some l →
      ∃ kept, Check.at h (part.resolve links.safeguard string c' setup' none linkFiles.2 none) = some (files.safeguardWeights, kept) ∧
        Check.at h (part.check string c' files.safeguardWeights files.safeguardNames kept) = some l)
    (absent : protocol.safeguard = none → setup' = files.safeguardWeights) :
    ∃ kept, Check.at h (protocol.resolve links (c, c') { files with weights := setup, safeguardWeights := setup' } linkFiles (none, none) (none, none)) =
        some (files, kept) ∧ Check.at h (protocol.checkBatch (c, c') files kept) = some x := by
  simp only [checkBatch_parts, batchRest_via, Option.bind_eq_some_iff] at e
  obtain ⟨l, a, l', b, rest⟩ := e
  obtain ⟨kept, a1, a2⟩ := model l a
  simp only [Protocol.resolve, checkBatch_parts, Check.at_bind, Check.at_liftM, Option.bind_some, a1, Check.at_pure]
  revert b safeguard absent
  generalize protocol.safeguard = optional
  cases optional with
  | none =>
    intro _ absent b
    obtain rfl := absent rfl
    obtain rfl := Option.some.inj b
    exact ⟨(kept, none), rfl, by simp only [a2, Option.bind_some, Option.elim_none, rest]⟩
  | some part =>
    intro safeguard _ b
    obtain ⟨kept', b1, b2⟩ := safeguard part rfl l' b
    exact ⟨(kept, kept'), by simp only [b1, Option.bind_some], by simp only [a2, b2, Option.bind_some, Option.elim_some, rest]⟩

end

theorem release_model (p : Protocol Weights Safeguard Verdict) (c : p.Committers) :
    ((p.release c).evaluate h).1 = (p.model.release ((drawString p.randomString).evaluate h) c.model).evaluate h := by
  simp only [Protocol.release, evaluate_bind, evaluate_pure]

theorem release_safeguard (p : Protocol Weights Safeguard Verdict) (c : p.Committers) :
    (∀ part mem, ((p.release c).evaluate h).2 = (Committed.release part ((drawString p.randomString).evaluate h) (c.safeguard part mem)).evaluate h) ∧
    (p.safeguard = none → ((p.release c).evaluate h).2.weightsFile = []) := by
  simp only [Protocol.release, evaluate_bind, evaluate_pure]
  generalize c.safeguard = guards
  revert guards
  generalize p.safeguard = optional
  intro guards
  exact ⟨by rintro part rfl; rfl, by rintro rfl; rfl⟩

theorem prove_files (p : Protocol Weights Safeguard Verdict) (c : p.Committers) (q : p.Prover) (name : ℕ → Bytes) (slot : ℕ) :
    let files := ((p.prove c q name).evaluate h slot).1
    files.weights = ((p.release c).evaluate h).1.weightsFile ∧ files.safeguardWeights = ((p.release c).evaluate h).2.weightsFile ∧
      files.safeguardCommitment = ((p.release c).evaluate h).2.commitment := by
  simp only [Protocol.prove, Protocol.writeBatch, evaluate_bind, evaluate_pure, and_self]

theorem proverVia_at {Name Secret : Type} (link : LinkProof Name) (later : Option (LinkProver Name)) {optional : Option (Committed Name Secret)}
    (prover : ∀ part, optional = some part → part.Prover) (part) (mem : optional = some part) :
    ∃ mem', proverVia link later optional prover (part.via link later.isSome) mem' = (prover part mem).via link later := by
  subst mem; exact ⟨rfl, rfl⟩

variable {protocol : LinkedProtocol Weights Safeguard Verdict} {committers : protocol.Committers} {later : LinkProvers protocol.Name} {prover : protocol.Prover}

variable (h committers later prover) in
/-- The files of the protocol after the links. -/
abbrev LinkedProtocol.ownFiles (name : ℕ → Bytes) : ℕ → ProofFiles × Bytes :=
  ((protocol.after later).prove (protocol.committersAfter committers later) (protocol.proverAfter later prover) name).evaluate h

theorem proveAfter_eq (name : ℕ → Bytes) (slot : ℕ) : (protocol.proveAfter committers later prover name).evaluate h slot =
    let own := protocol.ownFiles h committers later prover name slot
    (({ own.1 with weights := ((protocol.release committers).evaluate h).1.weightsFile, safeguardWeights := ((protocol.release committers).evaluate h).2.weightsFile },
      later.1.map fun _ => own.1.weights, later.2.map fun _ => own.1.safeguardWeights), own.2) := by
  simp only [LinkedProtocol.proveAfter, evaluate_bind, evaluate_pure]

theorem ownFiles_safeguardCommitment (name : ℕ → Bytes) (slot : ℕ) (part) (mem : protocol.safeguard = some part) :
    (protocol.ownFiles h committers later prover name slot).1.safeguardCommitment =
      (part.commit protocol.randomString (committers.safeguard part mem).secret (committers.safeguard part mem).randomness).evaluate h := by
  obtain ⟨mem', same⟩ := proverVia_at protocol.links.safeguard later.2 committers.safeguard part mem
  have second := Protocol.prove_safeguardCommitment h (protocol := protocol.after later) (committers := protocol.committersAfter committers later)
    (prover := protocol.proverAfter later prover) name slot _ mem'
  rwa [show (protocol.committersAfter committers later).safeguard _ mem' = _ from same] at second

end FlashProve.Compiler
