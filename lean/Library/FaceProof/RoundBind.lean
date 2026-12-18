-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundBind.lean: a commitment whose honest anchor opens to its secret binds at the tree extractor.
-/
import FaceProof.RoundGame
import FaceProof.RoundSealed

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name Secret : Type}

theorem length_fileHashes (part : Committed Name Secret) (h : Hash) :
    (part.fileHashes.evaluate h).length = 32 * part.publicFiles.length := by
  simp only [Committed.fileHashes, evaluate_bind, evaluate_mapM, evaluate_pure, evaluate_hash]
  induction part.publicFiles with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, Dig.length_bytes, List.length_cons]; omega

/-- The input of a commitment. -/
def Committed.input (part : Committed Name Secret) (h : Hash) (root : Bytes) : Bytes :=
  tagged 7 (part.frame ++ part.fileHashes.evaluate h ++ root)

theorem digOf_commitment (part : Committed Name Secret) (h : Hash) (root : Bytes) :
    digOfDigest ((part.commitment root).evaluate h) = fn h (part.input h root) := by
  simp only [Committed.commitment, evaluate_bind, evaluate_digestOf]; rfl

theorem input_asked (part : Committed Name Secret) (h : Hash) (root : Bytes) :
    part.input h root ∈ asks h (part.commitment root) := by
  simp [Committed.commitment, Committed.input]

theorem digAt_input (part : Committed Name Secret) (h : Hash) {root : Bytes} (long : root.length = 32) :
    digAt (part.input h root) (part.frame.length + 32 * part.publicFiles.length) = Dig.ofBytes root := by
  have := digAt_hInput 7 (part.frame ++ part.fileHashes.evaluate h) [] (Dig.ofBytes root)
    (n := part.frame.length + 32 * part.publicFiles.length) (by rw [List.length_append, length_fileHashes])
  rwa [List.append_nil, bytes_ofBytes long, ← tagged_eq] at this

/-- The extractor reads the anchor and the sample that the final log shows under the root in the commitment's input. -/
theorem Ended.extractor {Found : Type} {X : Bytes → List Dig} {q : ℕ} {h : Hash} {c : Commitment} {log : QueryLog}
    {qs : List Bytes} {H : Log} (ended : Ended X q h c log qs H) (part : Committed Name Secret) (extract : Oracle → Option Found)
    (ok : part.anchor.2.Regular) {y : Bytes} (m : (y, digOfDigest c) ∈ H)
    (place : digAt y (part.frame.length + 32 * part.publicFiles.length) ∈ X y) :
    part.extractor extract c log =
      extract (part.openAt H (digAt y (part.frame.length + 32 * part.publicFiles.length))) := by
  obtain ⟨L, s, e, first⟩ := ended.first
  have m' := first y m
  rw [Committed.extractor, e, ofBits_digest, preAt_toNat, (ended.good.mono s).pre m', Option.bind_some,
    openAt_stable ended.good s (seen_place m' (extra_mem place)) ok]
  simp only [digestAt_eq, preAt_toNat]
  rfl

/-- What an honest commitment leaves in a good log. -/
theorem commit_opens {X : Bytes → List Dig} {h : Hash} {H : Log} {part : Committed Name Secret} {pieces : List Bytes}
    {extract : Oracle → Option Secret} (opens : part.Opens extract) (good : Good X H) {w : Secret} {t : part.Randomness}
    (lg : Logged h H (asks h (part.commit pieces w t))) :
    ∃ r : Dig, (part.input h r.bytes, digOfDigest ((part.commit pieces w t).evaluate h)) ∈ H ∧ extract (part.openAt H r) = some w := by
  simp only [Committed.commit, evaluate_bind, asks_bind, logged_append, seal_root, evaluate_hash', asks_hash, logged_cons,
    Committed.sealLeaf, List.append_assoc] at lg ⊢
  obtain ⟨holds, reads⟩ := opens.2 ((drawString pieces).evaluate h) w t
  obtain ⟨long, table⟩ := root_oracle good opens.1 holds lg.2.1
  obtain ⟨la, reads⟩ := reads _ (point_length (h := h) part _)
  refine ⟨_, by rw [digOf_commitment]; exact lg.2.2.2.2 _ (input_asked part h _), ?_⟩
  rw [openAt_seal good lg.2.2.2.1.1 long (by rw [List.length_append, point_length, la]), table, reads]

theorem Proof.commit_binds {Name : Type} {system : ArgumentSystem} {part : Committed Name system.Weights} {pieces : List Bytes}
    {extract : Oracle → Option system.Weights} {queries : ℕ} (tape : system.CommitmentRandomness → part.Randomness)
    (commits : ∀ w t, system.commit w t = part.commit pieces w (tape t)) (opens : part.Opens extract)
    (few : ∀ w t, (part.commit pieces w t).asExperimentStep.QueryBound queries) :
    BindsWith system (part.extractor extract) fun q => collisionError (q + queries) := by
  intro cq pq State committer hc opener hp
  rw [Sh.Game.binding_form]
  have := game (X := fun y => [digAt y (part.frame.length + 32 * part.publicFiles.length)]) (fun _ => by simp)
    (Φ := fun _ _ => 0) (Ψ := fun _ _ => 0) (B := 0) (fun _ _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => le_rfl⟩)
    (fun _ L => by induction L <;> simp_all [sumL]) ∅ (second := opener) (third := fun _ v => system.commit v.1 v.2)
    (res := fun c log v r => (part.extractor extract c log, c, v.1, r))
    (E := {(extracted, commitment, weights, recomputed) | recomputed = commitment ∧ extracted ≠ some weights}) hc hp
    (fun _ v => commits v.1 v.2 ▸ few _ _) fun h c log v H ended _ z => (z.2 ?_).elim
  · exact this.trans (by simp)
  have z1 : (system.commit v.1 v.2).evaluate h = c := z.1
  have lg := ended.logged
  rw [commits] at z1 lg
  obtain ⟨r, m, reads⟩ := commit_opens opens ended.good lg
  rw [z1] at m
  rw [ended.extractor part extract opens.1 m List.mem_cons_self, digAt_input part h (Dig.length_bytes r), Dig.ofBytes_bytes, reads]

end FlashProve.Compiler
