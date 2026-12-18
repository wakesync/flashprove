-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ProverGeneral.lean: lemmas on the files of the compiled prover: what a strategy writes, the opening that the kept proof
begins with, the test of an honest seal, and the commitments.
-/
import FaceProof.ProverGeneralRounds

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

attribute [-simp] evaluate_hash

variable {Name Secret Weights Safeguard Verdict : Type} (h : Hash)

theorem finished_some {α : Type} (a : α) : finished (some (a, [])) = some a := rfl

theorem Reading.at_read_all {n : ℕ} {a : Bytes} (ha : a.length = n) : Reading.at h (read n) a = some (a, []) := by
  subst ha; simp

theorem Committed.release_commitment [DecidableEq Name] (part : Committed Name Secret) (pieces : List Bytes) (prover : part.Prover) :
    ((part.release ((drawString pieces).evaluate h) prover).evaluate h).commitment =
      (part.commit pieces prover.secret prover.randomness).evaluate h := by
  simp only [Committed.release, Committed.commit, evaluate_bind, evaluate_pure, TreeShape.build_root]

/-- A strategy writes behind the file so far. -/
theorem Strategy.run_extends [DecidableEq Name] {β : Type} (strategy : Strategy Name β) : ∀ transcript trees file,
    ∃ more, ((strategy.run transcript trees file).evaluate h).1 = file ++ more := by
  induction strategy with
  | done _ => exact fun _ _ _ => ⟨[], (List.append_nil _).symm⟩
  | coins _ _ ih | draw _ _ ih => intro _ _ _; simp only [Strategy.run, evaluate_bind]; exact ih _ _ _ _
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih =>
    intro _ _ _
    simp only [Strategy.run, evaluate_bind]
    exact (ih _ _ _).elim fun _ e => ⟨_, e.trans (List.append_assoc ..)⟩
  | work _ _ ih =>
    intro _ _ _
    simp only [Strategy.run, evaluate_bind]
    exact (ih _ _ _ _).elim fun _ e => ⟨_, e.trans (by rw [List.append_assoc, List.append_assoc])⟩

/-- If each attempt opens one tree first, the proof that is kept begins with that opening. -/
theorem Attempts.write_opens [DecidableEq Name] {β : Type} {attempts : Attempts Name β} {name : Name} {places : List ℕ} {trees} {tree : Tree}
    (first : ∀ second, ∃ next, (attempts second).2 = .answer [name] places false next) (found : List.lookup name trees = some tree)
    (retry : Bool) (label : String) (statement : Bytes → Bytes) :
    ∃ more, ((attempts.write retry label statement trees).evaluate h).2.1 = tree.opening places ++ more := by
  have one (second : Bool) (transcript) : ∃ more, (((attempts second).2.run transcript trees []).evaluate h).1 = tree.opening places ++ more := by
    obtain ⟨next, e⟩ := first second
    rw [e]
    simp only [Strategy.run, evaluate_bind, List.filterMap_cons, found, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append]
    exact next.run_extends h _ _ _
  simp only [Attempts.write, evaluate_bind, evaluate_pure]
  split
  · simp only [evaluate_bind, evaluate_pure]; exact one true _
  · exact one false _

theorem Committed.length_point (part : Committed Name Secret) (root : Bytes) : ((part.point root).evaluate h).length = 32 := by
  simp [Committed.point, Cell.value]

/-- The test of an honest seal passes and leaves the file as it is. -/
theorem Committed.at_unseal (part : Committed Name Secret) {root salt answer : Bytes} {leaf : Leaves} (lr : root.length = 32) (ls : salt.length = 32)
    (la : answer.length = part.answerLength) (e : leaf 0 = (salt, root ++ (part.point root).evaluate h ++ answer)) (rest : Bytes) :
    let sealed := (part.sealShape.build leaf).evaluate h
    Reading.at h (part.unseal sealed.root) (sealed.opening [0] ++ rest) = some (root, sealed.opening [0] ++ rest) := by
  intro sealed
  have lp := part.length_point h root
  have o := TreeShape.opening_build h part.sealShape leaf [0] (by
    simp only [List.mem_singleton, forall_eq, e, List.length_append, lr, lp, la, ls, Committed.sealShape]; simp) rest
  have get (file : Bytes) : Reading.at h (get : Reading Bytes) file = some (file, file) := rfl
  have set (b file : Bytes) : Reading.at h (set b : Reading PUnit) file = some (⟨⟩, b) := rfl
  simp only [Committed.unseal, Reading.at_bind, get, set, Option.bind_some, sealed, o, List.map_singleton, e, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc, List.take_left' lr, List.drop_left' lr, List.take_left' lp, Reading.at_liftM, Reading.at_guard, reduceIte,
    Reading.at_pure]

variable {protocol : Protocol Weights Safeguard Verdict} {committers : protocol.Committers} {prover : protocol.Prover}

variable (protocol committers) in
/-- The commitment to the model. -/
abbrev Protocol.commitment : Commitment :=
  (protocol.model.commit protocol.randomString committers.model.secret committers.model.randomness).evaluate h

theorem coins_drawString (pieces : List Bytes) : Coins pieces.length ((drawString pieces).evaluate h) := by
  simp [drawString, Coins]

/-- The commitment to the safeguard in the files is the compiler's commitment. -/
theorem Protocol.prove_safeguardCommitment (name : ℕ → Bytes) (slot : ℕ) (part : Committed protocol.Name Safeguard)
    (mem : protocol.safeguard = some part) : ((protocol.prove committers prover name).evaluate h slot).1.safeguardCommitment =
      (part.commit protocol.randomString (committers.safeguard part mem).secret (committers.safeguard part mem).randomness).evaluate h := by
  simp only [Protocol.prove, Protocol.writeBatch, Protocol.release, evaluate_bind, evaluate_pure, ← Committed.release_commitment]
  generalize committers.safeguard = guards
  revert guards mem
  generalize protocol.safeguard = optional
  rintro rfl guards
  rfl

end FlashProve.Compiler
