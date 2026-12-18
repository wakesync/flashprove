-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.MasterPicked.Game
import Proofs.MasterSound.Binding

open scoped Proofs.Conditions

/-! Master commitments bind under any equality files and any frame, picked after the commitment. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.MasterPicked

open KL KL.Final KL.Final.Proof KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game in
theorem bindsAnyPart {P : Type} {S : P → Type} (part : ∀ p, Committed ℕ (S p)) (pieces : P → List Compiler.Bytes)
    (extract : ∀ p, Oracle → Option (S p)) (opens : ∀ p, (part p).Opens (extract p)) (files : ∀ p, (part p).publicFiles = [])
    (few : ∀ p w t, Few ((part p).commit (pieces p) w t) (2 ^ 48) Any) :
    BindsAtTied (fun _ => .done true) (fun p w t => ((part p).commit (pieces p) w t).underRule endRule)
      (fun p c l => if FrameUnder c l (part p).frame then (part p).extractor (extract p) c l else none) fun q => collisionError (q + 2 ^ 49) + 1 / 2 ^ 250 := fun cq pq St committer hc opener ho => by
  let answer (x : Σ p, S p × (part p).Randomness) := (part x.1).commit (pieces x.1) x.2.1 x.2.2
  have := AnyFiles.game (Name := ℕ) ⟨fun x => [digAt x ((unH x).length - 32)], 0, fun _ _ => ⟨Unit, ⊤, .reject, [], []⟩, fun _ _ _ => rfl⟩
    (k := 5) (fun x => by simp) (Fine := fun _ => True) (string := 0) (B := 0) (by simp) id id (n := 1) (V := 2 ^ 48)
    (party := fun _ s => once (opener s)) (answer := fun _ => answer)
    (res := fun c log r => ∃ x ∈ r, x.2 = c ∧ (if FrameUnder c log (part x.1.1).frame then (part x.1.1).extractor (extract x.1.1) c log else none) ≠ some x.1.2.1)
    (E := {won | won}) hc (fun _ s => once_bound _ _ (ho s)) (fun _ x => FewAlg.queryBound (Q := Any) (few ..))
    fun h c s log sent H _ both _ ⟨_, m, eq0, no⟩ => (no ?_).elim
  · refine (endRule_rare.prob (fun h k => ?_) _).trans (add_le_add (this.trans ?_) le_rfl)
    · simp only [once_eq, answer, bind, pure, through_run_bind, through_run_step, evaluate_underRule, k, PMF.pure_bind,
        ManyProofsKit.run_done, List.mem_singleton, exists_eq_left, DeterministicOracleAlgorithm.evaluate, true_and]
    · rw [FlashProve.Final.collisionAsForOneProof (le_refl 5), mul_zero, zero_add, zero_add, zero_add]
      exact KL.Cards.Rooted.grows.2 (by omega)
  obtain ⟨⟨p, w, t⟩, mx, rfl⟩ := List.mem_map.1 m
  have ended := both c (.head _)
  obtain ⟨r, m, reads⟩ := commit_opens (opens p) ended.good (pieces := pieces p) (w := w) (t := t)
    fun z k => ended.logged z (List.mem_flatMap.2 ⟨_, mx, k⟩)
  rw [show ((part p).commit (pieces p) w t).evaluate h = c from eq0] at m
  have e : (part p).input h r.bytes = tagged 7 ((part p).frame ++ r.bytes) := by simp [Committed.input, Committed.fileHashes, files p]
  obtain ⟨L, s, l, early⟩ := ended.first
  rw [if_pos ⟨r.bytes, r.length_bytes, by rw [l, ofBits_digest, preAt_toNat, (ended.good.mono s).pre (e ▸ early _ m)]⟩, ended.extractor _ _ (opens p).1 m (by simp [e, unH_tagged, files p, Dig.length_bytes]), digAt_input _ h r.length_bytes,
    Dig.ofBytes_bytes, reads]

open Statements Proofs.MasterSound Proofs.Iop Proofs.Picked
open FlashProve.Compiler (collisionError)

abbrev Framed := Σ files, SameWeightsVerifierDescription files × Bytes

variable (x : Framed)

def framedPapers : KL.Klv.Papers := let T := papers x.2.1
  { T with model := { T.model with frame := x.2.2 }, guard := { T.guard with frame := x.2.2 } }

abbrev framedKernel := (framedPapers x).guarded (meaning x.2.1)

theorem framed_passes : (framedKernel x).passes :=
  ((vouched x.2.1).renamed (papers x.2.1).model.bound (papers x.2.1).guard.bound x.2.2 x.2.2 fun _ => (papers x.2.1).describe).passes

theorem framed_calls : (framedKernel x).calls ≤ 2 ^ 48 :=
  (KL.Bond.Root.vouched (KL.Final.Proof.owed (x.1.rooms.setup 0)) x.2.1.accepted).2.1

theorem framed_lists : Lists { x.2.1.reference with label := x.2.2 } (framedPapers x).guard := by
  have l := lists x.2.1
  exact ⟨rfl, l.code, l.rows, l.tails, l.some⟩

theorem framed_binds : BindsForAnyVerifierDescription (Secret := fun x : Framed => x.2.1.reference.Secret) (fun _ => pure true)
    (fun x matrix => commitOf { x.2.1.format with label := x.2.2 } true x.2.1.iop.randomString ⟨matrix, trivial⟩)
    (fun x C Q => if x.2.2 = (contentsOf C Q).label then masterExtractor { x.2.1.reference with label := x.2.2 } C Q else none) fun q => collisionError (q + 2 ^ 49) + 1 / 2 ^ 250 := by
  have decodes {Secret} {s : FlashProve.Iop.Scheme ℕ Secret} (k : s.Decodes) : (later s).Decodes := fun string w r => k string w (r string)
  have reads (x : Framed) := KL.Bond.reads (framedPapers x) (meaning x.2.1) (framedKernel x).bareKinds id
  · refine binds_of (bindsAnyPart (fun x : Framed => ((later (framedKernel x).indexScheme).dress (framedKernel x).guardLayout).salted)
      (fun x => (framedKernel x).index.pieces) _ (fun x => KL.Final.Proof.opened (decodes (KL.Guarded.index_decodes (framed_passes x))) trivial)
      (fun _ => rfl) fun x _ _ => FlashProve.Compiler.few_le (KL.few_commit _ (KL.small_salted ((framedKernel x).safe.sizes (KL.Guarded.sides (framed_passes x)).2).1)
        rfl (Nat.zero_le _) ..) ((commit_calls _).2.trans (framed_calls x))) fun x s r _ => ?_
    let S := framedKernel x
    have yes := framed_passes x
    let format : CommitmentFormat := { x.2.1.parameters.safeguard with label := x.2.2 }
    have e : format = Before.formatOf S.safe S.index.spare (fun _ => True) (S.feed · S.guardData) (papers x.2.1).guard.indexFrame :=
      (congrArg (fun f : CommitmentFormat => { f with label := x.2.2 }) (safeguard_eq x.2.1 (meaning x.2.1))).trans (by unfolds)
    let equiv := Proofs.Setup.safeguardEquivOf (papers x.2.1) (sizes x.2.1) fun _ => True
    let tape (string : List Bytes) : S.indexScheme.Randomness := (tailsOf (r.1 string), fun s => spareOf S.guard.tail (r.1 s))
    refine ⟨x, equiv ⟨s, trivial⟩, (tape, r.2), fun h _ => ⟨rfl, ?_⟩, fun C Q mem =>
      let ⟨k, mem⟩ := Option.ite_none_right_eq_some.1 mem; (if_pos k.frame).trans ((framed_lists x).reads (reads x).2 mem rfl)⟩
    refine (commitOf_eq (pieces := S.index.pieces) (safeguard_shaped yes e) (safeguard_encodes yes rfl e _ _ (g := ⟨s, trivial⟩)
      (g' := equiv ⟨s, trivial⟩) (padding := r.1) (τ := tailsOf (r.1 (stringAt S.index.pieces h))) (rest := fun s => spareOf S.guard.tail (r.1 s))
      rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) r.2)).trans ?_
    exact (ruled_later S.indexScheme _ _ _ tape _ h).symm

theorem own_holds (F C Q) : ∀ w ∈ extractors.weights F C Q, (contentsOf C Q).Hold none F (arrayOf w.1) := fun w found => by
  obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.1 ((mem_weights F).1 found)
  obtain ⟨u, x, k, z⟩ := weights_under _ C Q _ found
  exact hold_of (π := ⟨[], [], .empty, []⟩) rfl ⟨x, (if_pos ⟨u.1, nofun⟩).trans k, same.symm.trans z⟩

end Proofs.MasterPicked
