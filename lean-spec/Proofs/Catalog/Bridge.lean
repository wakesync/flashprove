-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.FormatTheorems
import Proofs.Iop.Main
import Proofs.Long.Verdicts
import Proofs.Picked.Frames
import Proofs.Surface.Lengths

open scoped Proofs.Conditions

/-! A catalog as the implementation's `Sets`. Each member is bridged by `Proofs.Iop.Files` and `Proofs.Iop.Soundness`. -/

noncomputable section
open scoped Classical ENNReal
namespace Statements.Catalog
open KL.Final
variable (K : Catalog)

abbrev sets (i : Fin (K.last + 1)) : Rooms (K.member i).sharedSlots := (K.member i).rooms

def weightsOf (v : Sets.Weights K.sets) : K.Weights :=
  ⟨fun i => (K.member i).weightsOf (v.1 i), fun i => by simp only [ParsedVerifierDescription.arrayOf_weightsOf]; exact v.2 i⟩

theorem weightsOf_apply (v i) : (K.weightsOf v).1 i = (K.member i).weightsOf (v.1 i) := by unfold weightsOf; rfl

theorem weights_ext {K : Catalog} {a b : K.Weights} {i} (e : arrayOf (a.1 i).1 = arrayOf (b.1 i).1) : a = b :=
  Subtype.ext (funext fun j => Subtype.ext (Proofs.Setup.arrayOf_injective ((a.2 j).trans ((a.2 i).symm.trans (e.trans ((b.2 i).trans (b.2 j).symm))))))

def srcProof (π : Σ i, (K.iop i).Proof) : Sets.KeyedProof K.sets := ⟨π.1, (K.member π.1).srcProof π.2⟩

theorem verify_eq (h C x y) (π : Σ i, (K.iop i).Proof) :
    ((K.iop π.1).verify C x y π.2).evaluate h = (Sets.onceVerify K.sets C x y (K.srcProof π)).evaluate h :=
  (K.member π.1).verify_eq h C x y π.2

def extractor (C : Commitment) (Q : Trace) : Option K.Weights :=
  ((K.member 0).extractor C Q).bind fun found => if all : ∃ w : K.Weights, w.1 0 = found then some all.choose else none

theorem extractor_iff {C Q w} : K.extractor C Q = some w ↔ (K.member 0).extractor C Q = some (w.1 0) := by
  refine ⟨fun m => ?_, fun m => (congrArg (Option.bind · _) m).trans ((dif_pos ⟨w, rfl⟩).trans
    (congrArg some (weights_ext (congrArg (arrayOf ·.1) (Exists.choose_spec (p := fun v : K.Weights => v.1 0 = w.1 0) _)))))⟩
  obtain ⟨x, a, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨k, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  exact a.trans (congrArg some k.choose_spec.symm)

theorem lifts : Proofs.Games.Lifts K.extractor K.weightsOf (Sets.extractor K.sets) := by
  intro C Q v found
  have own := (Sets.Proof.found (sets := K.sets)).1 found
  rw [K.extractor_iff, weightsOf_apply]
  exact (K.member 0).extractor_of C Q (v.1 0) own

variable {K}

theorem IsRead.toSource (read : K.IsRead) : Sets.Kept K.sets := by
  replace read := read.1; rwa [Proofs.Surface.writtenHash_eq] at read

theorem IsRead.formed (read : K.IsRead) : Sets.AllFormedOnce K.sets := by
  have one (s : Setup) (g) : s.kernel.hasIndex g = (bif g then s.schedules.guard else s.schedules.model).part.near.isSome := by obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := s <;> cases g <;> rfl
  have first i j g : ((K.sets i).setup j).kernel.hasIndex g = ((K.sets 0).setup 0).kernel.hasIndex g := by
    have k := ((K.sets i).alike j).programs
    rw [one, one]; refine .trans ?_ (read.2.1 i g); cases g; exacts [congrArg (·.part.near.isSome) k.1, congrArg (·.part.near.isSome) k.2.1]
  have apart := Proofs.Surface.writtenHash_eq ▸ read.2.2
  exact ⟨.ofKept read.toSource fun i j => ⟨((K.member i).formed j).1, ((K.member i).formed j).2.1⟩, fun i => (K.member i).roomsFormedOnce, fun i j i' j' g => ⟨(first ..).trans (first ..).symm,
    Once.frameFixesTheRows ⟨read.toSource.named i j, read.toSource.named i' j'⟩ ⟨(K.member i).formedOnce j, (K.member i').formedOnce j'⟩ (apart.mono fun _ m => m.elim (fun u => by exact ⟨i, j, u⟩) fun u => by exact ⟨i', j', u⟩)⟩⟩

open Proofs.Formats Proofs.Picked

theorem HasOneLabel.reading (one : K.HasOneLabel) (i j) : readingOf (K.member i) 0 false = readingOf (K.member j) 0 false := by
  have apart i := @(one.1 i).2 _ (.inl rfl) _ (.inr rfl)
  rw [Proofs.Surface.writtenHash_eq] at apart
  exact Sets.Proof.reading (sets := K.sets) (fun i => (one.1 i).1) apart i j

theorem _root_.Proofs.Formats.unfixed_of {scope} {files : ParsedVerifierDescription scope} (h : files.FixNothing) (d) : (files.rooms.setup 0).Unfixed d := fun q k => by
  unfold KL.Says.Further.fixesAt; split
  · simpa [KL.Says.Fix.Fixes.idle] using h q k
  · rfl

theorem HasOneLabel.toSource (one : K.HasOneLabel) : Sets.OneFrame K.sets := by
  have apart i (_ : KL.Bridge.hexDigest (readingOf (K.member 0) 0 false) = KL.Bridge.hexDigest (readingOf (K.member i) 0 false)) := one.reading 0 i
  rcases one.2 with all | free
  · refine ⟨fun i => (one.1 i).1, apart, fun i j w => ?_⟩
    obtain ⟨v, e⟩ := all i ((K.member i).weightsOf w)
    replace e : arrayOf (v.1 j).1 = w.1 := (v.2 j).trans ((v.2 i).symm.trans (e ▸ (K.member i).arrayOf_weightsOf w))
    have own := ((K.member j).arraysEquiv (v.1 j)).2
    rw [show ((K.member j).arraysEquiv (v.1 j)).1 = w.1 from e, isWeights_at _ 0] at own
    exact ⟨⟨w.1, own⟩, rfl⟩
  · exact Sets.oneFrame_ofUnfixed (fun i => (one.1 i).1) apart fun i => unfixed_of (free i)

theorem HasOneLabel.extends (one : K.HasOneLabel) (i w) : ∃ all : K.Weights, all.1 i = w := by
  rcases one.2 with all | free
  · exact all i w
  have each (j) : ∃ v : (K.iop j).Weights, arrayOf v.1 = arrayOf w.1 := by
    obtain ⟨v, e⟩ := one.toSource.format i j ⟨_, ((K.member i).arraysEquiv w).2.imp_right (congrFun (isWeights_at _ 0) _).mp⟩
    exact ⟨(K.member j).weightsOf v, ((K.member j).arrayOf_weightsOf v).trans e⟩
  choose v e using each
  exact ⟨⟨v, fun j => (e j).trans (e 0).symm⟩, Subtype.ext (Proofs.Setup.arrayOf_injective (e i))⟩

theorem HasOneLabel.moves (one : K.HasOneLabel) {i j C Q} (w : K.Weights) (m : (K.member i).extractor C Q = some (w.1 i)) :
    (K.member j).extractor C Q = some (w.1 j) := by
  let S (a : ParsedVerifierDescription) : KL.System HashCore.F128.p128 := { (a.rooms.setup 0).kernel.model with Format := ⊤ }
  have loose (a : ParsedVerifierDescription) (w : a.iop.Weights) : a.extractor C Q = some w ↔
      (((S a).scheme.dress (S a).schemeLayout).salted.extractor (S a).scheme.extract C Q).map (·.1) = some (arrayOf w.1) := by
    obtain ⟨x, k⟩ := Proofs.Iop.extractor_filters (a.rooms.setup 0).kernel.model C Q
    refine .trans ?_ Option.map_eq_some_iff.symm
    rw [ParsedVerifierDescription.extractor, Option.map_eq_some_iff]
    simp only [Equiv.symm_apply_eq, exists_eq_right]
    refine (k a.IsWeights (a.arraysEquiv w)).trans ⟨fun e => ⟨⟨_, (a.arraysEquiv w).2.1, trivial⟩, (k ⊤ _).2 e, rfl⟩, fun ⟨u, e, s⟩ => ?_⟩
    exact ((k ⊤ u).1 e).trans (congrArg some s)
  obtain ⟨⟨c, r, t, -⟩, -⟩ := KL.Bridge.Layout.bytes_apart (one.reading i j)
  rw [loose] at m ⊢
  rw [(w.2 j).trans (w.2 i).symm, ← m]
  exact (KL.System.extracted (S := S (K.member i)) (S' := S (K.member j)) ((one.1 i).1.trans (one.1 j).1.symm) c r t rfl rfl C Q).symm

/-- The catalog's extractor is that of each member. -/
theorem HasOneLabel.extractor_eq (one : K.HasOneLabel) (i C Q) : (K.extractor C Q).map (·.1 i) = (K.member i).extractor C Q := by
  refine Option.ext fun w => Option.map_eq_some_iff.trans ⟨?_, fun m => ?_⟩
  · rintro ⟨v, m, rfl⟩; exact one.moves v (K.extractor_iff.1 m)
  · obtain ⟨v, rfl⟩ := one.extends i w
    exact ⟨v, K.extractor_iff.2 (one.moves v m), rfl⟩

theorem HasOneLabel.same_iff (one : K.HasOneLabel) (i j) : Sets.Same K.sets i j ↔ K.ending i = K.ending j :=
  (Sets.same_iff one.toSource i j).trans Proofs.Surface.nameEnding_iff.symm

/-- For a request that a member takes, the implementation's relation for all members is that of this member. -/
theorem validOutput_of_source {w : Sets.Weights K.sets} {i x y} (takes : ∃ j, ((K.member i).rooms.setup j).WellFormed x y)
    (valid : ∀ j, ((K.member i).rooms.setup j).WellFormed x y → ((K.member i).rooms.setup j).ValidOutput ((w.1 i).at j) x y) : (K.iop i).ValidOutput ((K.weightsOf w).1 i) x y :=
  ((K.member i).valid_of (K.member i).full_outputsAgree _ x y).2 ⟨takes, valid⟩

theorem HasOneLabel.validAs (one : K.HasOneLabel) {w i x y} (valid : Sets.ValidAs K.sets i w x y) : K.ValidOutput (K.weightsOf w) x y {j | K.ending j = K.ending i} :=
  ⟨valid.1.imp fun j ⟨r, k⟩ => ⟨(one.same_iff ..).1 k.1, ((K.member j).full_outputsAgree.wellFormed ..).2 ⟨r, k.2⟩⟩,
    fun j same takes => validOutput_of_source (((K.member j).full_outputsAgree.wellFormed ..).1 takes) (valid.2 j · ((one.same_iff ..).2 same))⟩

end Statements.Catalog
