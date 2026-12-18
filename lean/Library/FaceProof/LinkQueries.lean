-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/LinkQueries.lean: the checks with links ask at most 2^38 queries, at every setup and mode. The count is loose: it takes a setup's proof twice and each link's at 2^34.
-/
import FaceProof.FrontQCount
import FaceProof.LinkRound
import Face.AdaptiveProver
import Face.LinkedProtocol
import HashCoreProof.Sh.PrintedSound

noncomputable section
set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore Counted

variable {Name Secret Weights Safeguard Verdict : Type} [DecidableEq Name] {part : Committed Name Secret} {link : LinkProof Name} {a l n : ℕ}

theorem few_first (cheap : Cheap part a) (string c file kept) : Few (part.first string c file kept) (10 + a) Any := by
  refine few_whole ?_
  iterate 4 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  refine step (a := 3) (P := Any) (liftR (step (few_files part cheap.1) (fun _ _ => few_digest _) (by omega))) (fun _ _ => ?_) (by omega)
  refine step (guardR _) (fun _ _ => ?_) (Nat.zero_le _)
  refine step (liftR (few_files part cheap.1)) (fun _ _ => ?_) (by omega)
  refine step (a := 5 + a) (P := Any) ?_ (fun _ _ => done trivial) (by omega)
  split
  · refine step (few_unseal _ _) (fun _ _ => ?_) (by omega)
    exact step (few_start (cheap.2 _ _ _ _) _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) (by omega)
  · exact step (a := 2) (P := Any) (liftR (step (few_hash _) (fun _ _ => few_digest _) (by omega)))
      (fun _ _ => step (guardR _) (fun _ _ => few_le few_set (Nat.zero_le _)) (Nat.zero_le _)) (by omega)

theorem few_resolve (cheap : Cheap part a) (linked : Cheap (part.via link) l) (string c file kept linkFile keptLink) :
    Few (part.resolve link string c file kept linkFile keptLink) (22 + a + l) Any := by
  unfold Committed.resolve
  refine step (guardC _) (fun _ _ => ?_) (Nat.zero_le _)
  split
  · exact done trivial
  refine step (guardC _) (fun _ _ => step (few_first cheap ..) (fun _ _ => step (few_first linked ..) (fun _ _ => ?_) (by omega)) (by omega)) (Nat.zero_le _)
  exact step (a := 2) (P := Any) (liftC (step (few_hash _) (fun _ _ => few_digest _) (by omega))) (fun _ _ => done trivial) (by omega)

/-- Each link's proof costs at most l. -/
def Protocol.CheapLinks (p : Protocol Weights Safeguard Verdict) (links : p.Links) (l : ℕ) : Prop :=
  Cheap (p.model.via links.model) l ∧ ∀ part ∈ p.safeguard, Cheap (part.via links.safeguard) l

namespace Protocol.Sized
variable {p : Protocol Weights Safeguard Verdict} {links : p.Links} (h : p.Sized n) (k : p.CheapLinks links l)
include h

theorem batch (cc files kept) : Few (p.checkBatch cc files kept) n Any :=
  let ⟨_, _, _, _, _, model, small, guard, batch, le⟩ := h
  few_le (few_batchOf p model small guard (fun _ _ _ _ _ _ _ => batch _ _ _ _ _ _) ..) (by omega)

include k

theorem resolve (cc files linkFiles kept keptLinks) : Few (p.resolve links cc files linkFiles kept keptLinks) (n + 2 * l + 12) Any := by
  obtain ⟨a, b, c, d, M, model, -, guard, -, le⟩ := h
  unfold Protocol.resolve
  refine step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => step (few_resolve model k.1 ..) (fun _ _ => ?_) (by omega)) (by omega)
  refine step (a := 22 + b + l) (P := Any) ?_ (fun _ _ => done trivial) (by omega)
  split
  exacts [few_resolve (guard _ ‹_›).1 (k.2 _ ‹_›) .., done trivial]

theorem checkLinked (textOnly com prompt output files linkFiles kept keptLinks) :
    Few (p.checkLinked links textOnly com prompt output files linkFiles kept keptLinks) (2 * n + 2 * l + 12) Any :=
  step (h.resolve k ..) (fun _ _ => few_le (h.client ..) (by omega)) (by omega)

end Protocol.Sized

end FlashProve.Compiler
