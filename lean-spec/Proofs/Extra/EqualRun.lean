-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualRunLabels
import Proofs.Extra.LiftEqual

/-! The equality program runs the checks of the equality protocol. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound KL.Bond KL.Klv EqualStamps
variable {d e V E} (k : Reads d e V E)
include k

theorem Reads.iop_own : E.iop.under (joined (Honest.ownLabels V) (ownThree E.contents)) = E.iop :=
  Picked.withFrames_self _ rfl rfl rfl rfl (fun _ => rfl) nofun

omit k in
theorem near_of_index (u : E.iop.weights.index = none) : (V.contents 0).schedules.model.part.near = none := by
  have k := (Proofs.Iop.side_model (frames := fun _ => (papers E).model.indexFrame) (passes E) rfl (formed E (meaning E)) (weights_eq E (meaning E))).index_eq
  refine by_contra fun no => ?_
  cases u.symm.trans (k.trans (if_pos (Option.isSome_iff_ne_none.2 no)))

attribute [local irreducible] readKept writeKept KL.Entry.noteOf KL.Hash.blake in
theorem Reads.run (log M C) (π : ProofStrings) (r : ProofRequest) (opening) (names : π.safeguardCommitment = M) :
    runSameWeightsVerifier d e log M C π r opening = if (E.iop.checkEquality () M C ⟨r.score :: r.prompt, r.output,
      { π with weights.key := keyIn e.raw.indexCommitments, safeguard.key := {} }, [opening]⟩).evaluate blake2bHash then if E.contents.alone then 2 else 0 else 1 := by
  obtain ⟨kept, file, -, seals, stored, note, K, ahead, read⟩ := k.kept
  let x : KL.Cards.Rooted.Files := ⟨π.shared, π.links, (r.score :: r.prompt, r.output, π.slotString.toByteArray), [opening.toByteArray]⟩
  obtain ⟨⟨src, none'⟩, on⟩ := Equal.onSealed_at ahead read seals (V.rooms.setup 0).kernel.bareKinds id log M C x
  let y : EqualityProof := ⟨r.score :: r.prompt, r.output, { π with weights.key := keyIn e.raw.indexCommitments, safeguard.key := {} }, [opening]⟩
  have suit : y.strings.Suit E.iop := ⟨fun u => none' (near_of_index u), fun _ => rfl⟩
  have same : x.given false M C = (given y).1 := by
    subst names
    obtain ⟨⟨a, b, l⟩, ⟨a', b', l'⟩, c, batch, client⟩ := π
    simp only [x, ProofStrings.shared, ProofStrings.links, Standard.toByteArray_eq]
    cases l <;> cases l' <;> rfl
  rw [check_eq E (V.rooms.setup 0).kernel.bareKinds id, Proofs.Hash.blake2bHash_eq, @decide_eq_true _ (_) suit, Bool.true_and]
  unfold runSameWeightsVerifier
  rw [stored, Option.elim_some]
  have code (a b : Bool) : (KL.Bond.exit a (!b)).toNat = if a then if b then 2 else 0 else 1 := by cases a <;> cases b <;> rfl
  rw [same, ← src] at on
  rw [note]
  exact (code _ _).trans (if_congr (iff_of_eq (congrArg (· = true) on)) rfl rfl)

attribute [local irreducible] readKept writeKept KL.Entry.noteOf KL.Hash.blake in
theorem Reads.key_taken : (E.iop.weights.keyPasses (keyIn e.raw.indexCommitments)).evaluate blake2bHash = true := by
  obtain ⟨kept, file, -, seals, -, -, K, ahead, read⟩ := k.kept
  obtain ⟨⟨src, none'⟩, -⟩ := Equal.onSealed_at ahead read seals (V.rooms.setup 0).kernel.bareKinds id false default default ⟨ProofStrings.empty.shared, (none, none), ([], [], .empty), []⟩
  obtain ⟨_, r, size, _, s, yes, -⟩ := sealing_some seals
  cases read.symm.trans r
  simp only [Option.mem_def, Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at s
  obtain ⟨-, ⟨_, _⟩, s, -⟩ := s
  rw [Encoding.keyPasses, decides_eq, ← (weights_side E (meaning E)).take _ _ fun u => none' (near_of_index u), src, Proofs.Hash.blake2bHash_eq]
  refine Option.isSome_of_eq_some (y := ()) ?_
  unfold KL.Guarded.takeOnce; split; swap; · rfl
  rename_i near
  let T := (V.contents 0).schedules; let R := E.contents
  have named : (tagIn e.raw.indexCommitments).1 = (Quick.Run.L e.raw.indexCommitments).take 64 := by
    obtain ⟨_, near⟩ := Option.isSome_iff_exists.1 (show T.model.part.near.isSome from near)
    refine List.takeD_eq_take _ ?_
    rw [show (Quick.Run.L e.raw.indexCommitments).length = e.raw.indexCommitments.size by simp [Quick.Run.L], size, Half.stampLength, show (keptOf (R.on T false) K).papers.model.part.near = _ from near, Option.elim_some]; omega
  exact stamp_taken (T := R.on T false) (h := T.model) (A := K.model false) (show Fits _ (R.system T false).model _ _ from KL.Klv.fits.2.1)
    ((prepared_safe (M := R.meaning T false) (before_ok ahead).1).2.2.1 false false) near s named yes

end Proofs.Extra.Equal

open Statements Proofs.Extra.Equal Proofs.Core in
theorem Proved.sameWeightsExecutableIsTheVerifier : delta% Statements.Goal.sameWeightsExecutableIsTheVerifier := by
  intro pp I P
  obtain ⟨V, E, k, -, compared⟩ := reads pp
  have three : pp.published.referenceSeparators = ownThree E.contents := congrArg (Option.elim · _ _) k.parsed
  have own : pp.published.separators = Honest.ownLabels V := k.own_labels
  have e : I = (interp pp.description pp.sameWeights V E).under (joined (Honest.ownLabels V) (ownThree E.contents)) := by
    rw [← three, ← own]; exact Reads.comparison (pp := pp.published) k
  clear_value I
  subst e
  refine ⟨fun log M C π r opening names => ?_, ⟨rfl, (plain pp).1, (plain pp).2.1, fun _ => ⟨rfl, rfl⟩⟩, ⟨(plain pp).2.2, fun h cm => ⟨fun key π => same_verifier pp h key cm π, fun _ => opens_here pp h cm⟩⟩,
    ⟨new_index_few pp, checks_few pp⟩, ⟨?_, fun _ => ?_⟩, labels_exist pp⟩
  · have zero s o i m b (u : b ∈ E.parameters.readBits () s o i m) : b = 0 :=
      Nat.lt_one_iff.1 (k.bits ▸ List.mem_range.1 (List.mem_of_find?_eq_some u))
    have all (P : HolographicProtocol) (u : P = E.iop) : ∀ p : P.BatchLayout, ∀ π', (decides (P.checkAll C M { r with bits := 0 } (p, {}, π') opening)).evaluate blake2bHash =
        (E.iop.checkEquality () M C ⟨r.score :: r.prompt, r.output, π', [opening]⟩).evaluate blake2bHash := by
      subst u
      exact fun p π' => Bool.eq_iff_iff.2 ((checkAll_iff (fun _ => trivial) k.slots zero).trans (and_iff_right rfl))
    rw [k.run log M C π r opening names, compared, comparedBy]
    refine (if_congr (iff_of_eq (congrArg (· = true) (all _ k.iop_own () _))) ?_ rfl).symm
    have := Proofs.Surface.full_iff E
    cases h : E.contents.alone
    · rw [if_pos (this.2 (by rw [h]; rfl))]; rfl
    · rw [if_neg (c := MasterComparison.Full _) fun f => by have := this.1 f; rw [h] at this; cases this]; rfl
  · exact (congrArg₂ (fun x y => (checkSameWeightsSeparators pp.description x pp.sameWeights y).evaluate blake2bHash) own three).trans k.stored_pass
  · have all (P : HolographicProtocol) (u : P = E.iop) : (P.weights.keyPasses (Proofs.Extra.EqualStamps.keyIn pp.sameWeights.raw.indexCommitments)).evaluate blake2bHash = true := u ▸ k.key_taken
    exact all _ k.iop_own
