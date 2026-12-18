-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ClosedRun
import Proofs.Closed.Protocol

/-! The program on a closed protocol answers as its verifier does. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Closed
open Statements Proofs.Front Proofs.Core Proofs.Picked Proofs.Steps KL.Klv KL.Final

/-- The kept programs of a length variant, in the form that seals ask, and a key that is three seals in their places. -/
structure Runs (c : Closed) (i : Fin (c.V.last + 1)) (K : Kept) : Prop where
  kept : ∃ R ∈ (c.V.variant i).ahead (), K = keptOf (c.V.contents i).schedules R
  form : (K.sealed []).isSome ∧ K.formedOnce ∧ (c.V.variant i).RowsApart
  key : ∀ q, let p : c.V.iop.BatchLayout := ⟨i, q⟩; let raw := c.files.raw i
    c.V.iop.packed p (raw.key p) (raw.commitKey p false) (raw.commitKey p true) = Quick.Run.L (c.indexCommitments i)

attribute [local irreducible] KL.Entry.sealsPass Kept.sealedAll OnRequests.Answer in
theorem executable {c : Closed} {i K} (runs : c.Runs i K) (log bytes C) (proof : ProofStrings) (requests : List (ProofRequest × Bytes × Bytes)) : let b := List.toByteArray
    (KL.Entry.verifyClosed K (c.indexCommitments i) log C proof.safeguardCommitment proof.shared (bytes.map b) proof.links
      (requests.map fun (r, client, opening) => ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩) []).1 =
    (c.protocol.toKeyed.under c.protocol.publishedSeparators).answer i bytes C proof requests := by
  letI := intake fun _ => c
  obtain ⟨⟨R, ready, rfl⟩, ⟨form, once, apart⟩, key⟩ := runs
  have e : c.protocol.toKeyed.under c.protocol.publishedSeparators = _ := (congrArg (KeyedIOP.under · _) (keyed (fun _ => c) 0)).symm.trans ((chosen (fun _ => c) 0).interpret (Honest.ownLabels c.V))
  rw [e]
  refine Eq.trans ?_ (congrArg Prod.fst (lean_eq "" i bytes C proof requests []))
  let S := c.V.rooms.setup i; let raw := c.files.raw i
  by_cases pass : ∃ k ∈ (keptOf S.schedules R).sealedAll (Quick.Run.L raw.indexCommitments), KL.Entry.sealsPass (keptOf S.schedules R) raw.indexCommitments
  · obtain ⟨k, s, yes⟩ := pass
    obtain ⟨tag, named⟩ := Once.Proof.tagged (files := S) ready s yes
    have a x y := OnRequests.closed_answers (files := S) ready s yes named (c.kind i) log C proof.safeguardCommitment proof.shared (bytes.map List.toByteArray) proof.links x y
    simp only [Option.isSome_map] at a
    refine congrArg Prod.fst ?_
    by_cases g : S.shared = bytes.isSome
    · exact keyed_eq c.V i (raw := raw) (d := ⟨"", C, bytes, proof, _, _⟩) ((if_pos g).mp (a ..)) (taken_of (S := S) ready s yes named) g.symm
    refine ((if_neg g).mp (a ..)).trans ?_
    unfold Statements.leanVerifier; rw [if_neg fun z => g z.symm]; rfl
  unfold KL.Entry.verifyClosed
  erw [Option.filter_eq_none_iff.2 fun k s y => pass ⟨k, s, y⟩]
  refine (congrArg Prod.fst (verdicts_none ..)).trans ?_
  unfold Statements.leanVerifier; split; · rfl
  rename_i p m
  obtain ⟨j, q⟩ := p
  obtain rfl : j = i := by
    have own := (placements c.V).1 i bytes ⟨j, q⟩
    simp only [layoutOf, Fin.ofNat_val_eq_self, Nat.le_of_lt_succ i.2, true_and] at own
    exact Fin.ext (own m)
  simp only [HolographicProtocol.decisions, RawVerifierDescription.proof, noToAll, List.map_map]
  refine List.map_congr_left fun ⟨r, client, opening⟩ _ => Eq.symm (Bool.eq_false_iff.2 fun y => pass ?_)
  obtain ⟨u, ⟨v, -⟩, ⟨w, -⟩, -⟩ := checkAll_steps.1 y
  rw [Proofs.Hash.blake2bHash_eq] at u v w
  have t : c.V.iop.Takes (ruledHash FlashProve.blake2b) ⟨j, q⟩ (raw.key _) (raw.commitKey _ false) (raw.commitKey _ true) := ⟨by
    replace u := (decides_iff _).1 u; rw [Check.at_bind, Check.at_liftM, Option.bind_some] at u; exact Option.eq_some_of_isSome u, takes_iff.1 v, takes_iff.1 w⟩
  replace t := ((c.V.outers_room ⟨j, q⟩).takes_iff _ _ _ _).1 t
  rw [key q] at t
  obtain ⟨_, form⟩ := Option.isSome_iff_exists.1 form
  exact Once.Proof.takes (setup := S) ready (c.V.formedOnce j) (c.V.formed j).2.1 form once apart t

end Proofs.Closed
