-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceProgram
import Proofs.Goals.PickedJudges
import Proofs.Judges.Hear
import Proofs.Picked.Transfer

/-! A picked judge is the implementation's. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical
namespace Proofs.Judges
open Proofs.Iop (later)

section
open KL KL.Final FlashProve FlashProve.Compiler VerifiableInference

def weightsPart (x : PickedJudge) : Committed ℕ x.judge.Weights := ((later x.kernel.model.scheme).dress x.kernel.model.schemeLayout).salted
def safeguardPart (x : PickedJudge) : Committed ℕ x.judge.Safeguard := ((later x.kernel.indexScheme).dress x.kernel.guardLayout).salted

/-- The implementation's anyJudge_bind, for randomness that may depend on the random string. -/
theorem later_bind :
    BindsAtTied PickedJudge.onceTie (fun x w r => ((weightsPart x).commit x.kernel.index.pieces w r).underRule endRule) PickedJudge.weights Picked.fixedBindingError ∧
    BindsAtTied PickedJudge.onceTie (fun x g r => ((safeguardPart x).commit x.kernel.index.pieces g r).underRule endRule) PickedJudge.safeguard Picked.fixedBindingError := by
  have yes (p : PickedJudge) : p.kernel.passes ∧ p.kernel.calls ≤ 2 ^ 48 := Final.Proof.roster.2 (.inr p)
  have decodes {Secret} {s : FlashProve.Iop.Scheme ℕ Secret} (k : s.Decodes) : (later s).Decodes := fun string w r => k string w (r string)
  have brief (p : PickedJudge) : Few p.onceTie 200 Any := have k := p.judge.listed.2.1
    few_le (Bridge.Tie.onceTie_few ((Final.Proof.chair (.inr p)).1.taken.2.1 2 (by decide)) (Bridge.tied_few k :) fun g => by have := Bridge.Tie.brief_of (Bridge.tied_once k g); cases g <;> exact this) (by decide)
  unfold Picked.fixedBindingError
  exact ⟨Final.Proof.bindsBy PickedJudge.schedules (fun p => p.judge.layout) (fun p => some p.judge.part) (fun p => some p.judge.modelPart) PickedJudge.onceTie brief false (fun _ _ _ => Bridge.Tie.onceUnder) weightsPart _ (fun _ => id) _
      (fun p => Final.Proof.opened (decodes (p.kernel.model.decodes (Guarded.sides (yes p).1).1)) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.kernel.model.sizes (Guarded.sides (yes p).1).1).1) rfl (Nat.zero_le _) ..) ((Proofs.Iop.commit_calls p.kernel).1.trans (yes p).2),
    Final.Proof.bindsBy PickedJudge.schedules (fun p => p.judge.layout) (fun p => some p.judge.part) (fun p => some p.judge.modelPart) PickedJudge.onceTie brief true (fun _ _ _ => Bridge.Tie.onceUnder) safeguardPart _ (fun _ => id) _
      (fun p => Final.Proof.opened (decodes (Guarded.index_decodes (yes p).1)) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.kernel.safe.sizes (Guarded.sides (yes p).1).2).1) rfl (Nat.zero_le _) ..) ((Proofs.Iop.commit_calls p.kernel).2.trans (yes p).2)⟩
end

open Statements
variable (J : PickedJudge)

def framesOf : Frames J.judge := ⟨J.label, J.label', J.proofLabel, J.proofLabel', J.description, J.indexLabel, J.specDigest, J.iop.describe,
  fun p => congrArg (J.description, ·.2) ((ownFrames J.judge).same p), J.iop.indices,
  List.getElem?_mapIdx.trans (congrArg (Option.map _) (index_eq J.judge default)), fun _ => True, J.commitIndexLabels,
  J.iop.weights.index, J.iop.safeguard.index, Iop.reformed_encoding .., Iop.reformed_encoding ..⟩

theorem indices_one (J : Judge) : ∃ I, J.iop.indices = [I] :=
  ⟨_, congrArg Option.toList (((sameIndexed J (default : J.iop.BatchLayout)).publicIndex_eq).trans rfl)⟩

theorem framed_one (J : Judge) (g : Bytes) : (J.iop.indices.mapIdx fun _ I => { I with label := g }).map (·.label) = [g] := by
  obtain ⟨I, e⟩ := indices_one J; rw [e]; rfl

def picked : KL.Final.PickedJudge := ⟨src J.judge, J.texts, J.read, J.label, J.label', J.proofLabel, J.proofLabel', J.description, J.specDigest, J.indexLabel, J.commitIndexLabels⟩
def brought : KL.Final.Once.BringsJudge := ⟨picked J, (framesOf J).formed, (framesOf J).formedOnce, ((framesOf J).apart_iff (framed_one ..)).1 J.apart⟩

theorem validateDigests_eq (h) : J.validateDigests.evaluate h = (picked J).onceTie.evaluate h := by
  rw [← DeterministicAlgorithm.evaluate_toSrc, PickedJudge.validateDigests]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := J <;> exact congrArg (·.evaluate h) (Picked.run_toSrc _)

def extractors : Extractors PickedJudge.iop where
  weights J C Q := ((picked J).weights C Q).map (weightsEquiv J.judge).symm
  safeguard J C Q := ((picked J).safeguard C Q).map (safeguardEquiv J.judge).symm

theorem mem_map_symm {α β} (e : α ≃ β) (a) (o : Option β) : a ∈ o.map e.symm ↔ e a ∈ o := by
  cases o <;> simp [Equiv.symm_apply_eq]

theorem mem_weights {C Q w} : w ∈ extractors.weights J C Q ↔ weightsOf J.judge w ∈ (picked J).weights C Q :=
  mem_map_symm (weightsEquiv J.judge) ..
theorem mem_safeguard {C Q g} : g ∈ extractors.safeguard J C Q ↔ safeguardOf J.judge g ∈ (picked J).safeguard C Q :=
  mem_map_symm (safeguardEquiv J.judge) ..

theorem weights_bind : BindsForAnyVerifierDescription PickedJudge.validateDigests (·.iop.commit) extractors.weights Picked.fixedBindingError :=
  Picked.binds_of later_bind.1 fun J w r _ =>
    ⟨picked J, weightsOf J.judge w, (fun s => Iop.tailsOf (r.1 s), r.2), fun h yes => ⟨(validateDigests_eq J h).symm.trans yes,
      ((framesOf J).commit_eq h w (τ := Iop.tailsOf (r.1 (Iop.stringAt J.judge.iop.randomString h))) r.2 fun _ _ _ => rfl).trans
        (Picked.ruled_later (picked J).kernel.model.scheme _ _ _ (fun s => Iop.tailsOf (r.1 s)) r.2 h).symm⟩,
      fun _ _ m => (mem_weights J).2 m⟩

theorem safeguard_bind : BindsForAnyVerifierDescription PickedJudge.validateDigests (·.iop.commitSafeguard) extractors.safeguard Picked.fixedBindingError :=
  Picked.binds_of later_bind.2 fun J g r _ =>
    let rest s := Iop.spareOf J.judge.contents.schedules.guard.tail (r.1 s)
    ⟨picked J, safeguardOf J.judge g, (fun s => (Iop.tailsOf (r.1 s), rest), r.2), fun h yes => ⟨(validateDigests_eq J h).symm.trans yes,
      ((framesOf J).commitSafeguard_eq h g (τ := Iop.tailsOf (r.1 (Iop.stringAt J.judge.iop.randomString h))) (rest := rest) r.2 (fun _ _ _ => rfl) fun _ _ => rfl).trans
        (Picked.ruled_later (picked J).kernel.indexScheme _ _ _ (fun s => (Iop.tailsOf (r.1 s), rest)) r.2 h).symm⟩,
      fun _ _ m => (mem_safeguard J).2 m⟩

theorem apart_of (J : Judge) (new) {a b c d e g} : let T := J.contents.schedules; let frames (s : Bool) := bif s then new.elim T.guard.indexFrame (·.2) else new.elim T.model.indexFrame (·.1)
    (J.iop.withSeparators a b c d (fun _ => e) (fun _ => g) new).IndicesApart ↔
      ((∀ s, (src J).kernel.hasIndex s) → frames false ≠ frames true) ∧ ∀ s, (src J).kernel.hasIndex s → frames s ≠ g :=
  let P := J.iop.withSeparators a b c d (fun _ => e) (fun _ => g) new
  let F : Frames J := ⟨a, b, c, d, e, g, [], P.describe, fun p => congrArg (e, ·.2) ((ownFrames J).same p), P.indices,
    List.getElem?_mapIdx.trans (congrArg (Option.map _) (index_eq J default)), fun _ => True, new, P.weights.index, P.safeguard.index, Iop.reformed_encoding .., Iop.reformed_encoding ..⟩
  (F.apart_iff (framed_one ..)).trans (by simp only [Bool.forall_bool]; rfl)

def own : PickedJudge := let T := J.judge.contents.schedules
  { J with
    label := T.model.frame, label' := T.guard.frame, proofLabel := T.model.bound, proofLabel' := T.guard.bound, description := T.describe
    indexLabel := T.indexFrame, specDigest := T.states, commitIndexLabels := none, apart := (apart_of _ none).2 J.judge.formed.2.2 }

theorem own_iop : (own J).iop = J.judge.iop := by
  refine Picked.withFrames_self _ rfl rfl rfl rfl (fun _ => rfl) fun i I m => ?_
  have e : J.judge.iop.indices = [_] := congrArg Option.toList (((sameIndexed J.judge (default : J.judge.iop.BatchLayout)).publicIndex_eq).trans rfl)
  cases List.mem_singleton.1 (e ▸ List.mem_of_getElem? m :); rfl

theorem own_tie : (own J).validateDigests.evaluate blake2bHash = true := by
  have k := KL.Final.Judge.Proof.naming (src J.judge)
  rw [validateDigests_eq (own J), Proofs.Hash.blake2bHash_eq]
  exact KL.Bridge.Tie.onceTie_blake (KL.Bridge.Tie.tie_blake (T := J.judge.contents.schedules) (by simpa [KL.Entry.hashed, picked, own] using J.read.2.2.1) (KL.Final.Judge.Proof.named (src J.judge)).2.2.2 J.judge.listed.2.1 nofun
    k.1 k.2.1 k.2.2 KL.Bridge.Tie.index_blake) J.judge.listed.2.1

/-- Every picked judge of the implementation over one of the page's judges is one of the page's. -/
theorem picked_onto (J : Judge) (x : KL.Final.PickedJudge) (same : x.judge = src J) (formed : x.FormedOnce) : ∃ J', J'.judge = J ∧ picked J' = x := by
  obtain ⟨_, texts, read, a, b, c, d, e, f, g, new⟩ := x; subst same
  exact ⟨⟨J, texts, read, a, b, c, d, e, g, f, new, (apart_of J new).2 (by have := formed.2.2; simp only [Bool.forall_bool] at this ⊢; exact this)⟩, rfl, rfl⟩

end Proofs.Judges

