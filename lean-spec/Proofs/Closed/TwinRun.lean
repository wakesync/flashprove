-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ClosedTwinRun
import Proofs.Closed.TwinServes

/-! The program on a closed twin answers as its verifier does. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Steps Proofs.MasterSound Proofs.Extra.Equal Proofs.Extra.EqualStamps Proofs.Keys Proofs.Core.Honest KL.Bond KL.Klv
open Quick.Run (L)
namespace ClosedTwin
variable {V} {t : ClosedTwin V} {K : Kept}

/-- The kept programs, in the form that a stamp asks, and a key that is a tag and a seal. -/
structure Runs (t : ClosedTwin V) (K : Kept) : Prop where
  kept : let T := (V.contents 0).schedules; ∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K = keptOf (t.contents.on T false) A
  form : K.formedOnce ∧ t.contents.papers.guard.part.near = none
  key : let z := (keyIn t.indexCommitment).src; L t.indexCommitment = if (V.contents 0).schedules.model.part.near.isSome then z.1.1 ++ z.2 else []

variable (runs : t.Runs K)
include runs
theorem Runs.suits : t.E.iop.weights.Suits (keyIn t.indexCommitment) := fun u => by
  have := runs.key; rw [near_of_index u] at this
  rw [keyIn, KL.Bridge.Tie.toList_eq, this]; rfl

attribute [local irreducible] KL.Entry.stampPasses in
theorem Runs.taken : ((underStamp K t.indexCommitment).isSome ↔ (t.E.iop.weights.keyPasses (keyIn t.indexCommitment)).evaluate blake2bHash = true) ∧
    ((underStamp K t.indexCommitment).isSome → ∀ log M C (x : KL.Cards.Rooted.Files) (y : EqualityProof), x.given false M C = (given y).1 → y.strings.weights.key = keyIn t.indexCommitment → y.strings.safeguard.key = {} →
      verifyClosed K t.indexCommitment log M C x = (t.E.iop.checkEquality () M C y).evaluate blake2bHash) := by
  have suits := runs.suits
  obtain ⟨⟨A, ahead, rfl⟩, ⟨form, bare⟩, key⟩ := runs
  dsimp only at key
  rw [Encoding.keyPasses, decides_eq, ← (weights_side t.E (meaning t.E)).take _ _ suits, Proofs.Hash.blake2bHash_eq]
  have go {k} (s : underStamp (keptOf (t.contents.on (V.contents 0).schedules false) A) t.indexCommitment = some k) := And.intro (closed_eq ahead s (tag := tagIn t.indexCommitment) fun near => by
      rw [if_pos near] at key; exact List.takeD_eq_take _ (by rw [key, List.length_append, Subtype.property (p := fun x : Bytes => x.length = 64)]; omega))
    (show (keyIn t.indexCommitment).src = (tagIn t.indexCommitment, (L t.indexCommitment).drop 64) by
      obtain ⟨u, yes⟩ := Option.filter_eq_some_iff.1 s
      simp only [Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at u
      obtain ⟨-, ⟨_, _⟩, u, -⟩ := u
      exact (keyIn_src (of_decide_eq_true yes).1 u).1)
  refine ⟨⟨fun s => ?_, fun yes => ?_⟩, fun s log M C x y same a b => ?_⟩
  · obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 s
    rw [(go s).2]; exact Option.isSome_of_eq_some (go s).1.1
  · replace yes := Option.eq_some_of_isSome yes
    have back : (L t.indexCommitment).toByteArray = t.indexCommitment := by ext1; simp [L]
    have size : (L t.indexCommitment).length = t.indexCommitment.size := by simp [L]
    by_cases near : (V.contents 0).schedules.model.part.near.isSome
    · rw [if_pos near] at key
      have := Equal.twin_passes ahead near ((congrArg _ (if_pos near)).symm.trans yes) form bare
      rw [← key, back, size] at this
      obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 this.2.1
      rw [underStamp, s, Option.filter_some, if_pos (decide_eq_true ⟨this.1, this.2.2⟩)]; rfl
    rw [if_neg near] at key
    replace near : (keptOf (t.contents.on (V.contents 0).schedules false) A).papers.model.part.near = none := Option.not_isSome_iff_eq_none.1 near
    replace bare : (keptOf (t.contents.on (V.contents 0).schedules false) A).papers.guard.part.near = none := bare
    unfold underStamp KL.Entry.stampPasses
    rw [Kept.sealedOnce, if_pos (of_decide_eq_true form).1, ← size, key]
    simp only [Half.sealed, Half.stampLength, near, bare]; rfl
  · obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 s
    rw [check_eq t.E (V.rooms.setup 0).kernel.bareKinds id, @decide_eq_true _ (_) (show y.strings.Suit t.E.iop from ⟨a ▸ suits, fun _ => b⟩), Bool.true_and, (go s).1.2, same, ← (go s).2, ← a]; rfl

theorem Runs.executable (d log M C) (π : ProofStrings) (r : ProofRequest) (opening) (names : π.safeguardCommitment = M) :
    let I := (t.protocol d).toKeyed.under ((ownLabels V).withReference (ownThree t.contents)); let b := List.toByteArray
    verifyClosed K t.indexCommitment log M C ⟨π.shared, π.links, (r.score :: r.prompt, r.output, b π.slotString), [b opening]⟩ =
      I.passes 0 none π (I.iop.checkAll C M { r with bits := 0 } · opening) := by
  intro I b
  let π' : ProofStrings := { π with weights.key := keyIn t.indexCommitment, safeguard.key := {} }
  have all (P : HolographicProtocol) (u : P = t.E.iop) : ∀ p : P.BatchLayout, (decides (P.checkAll C M { r with bits := 0 } (p, {}, π') opening)).evaluate blake2bHash =
      (decides (t.E.iop.checkAll C M { r with bits := 0 } ((), {}, π') opening)).evaluate blake2bHash := by subst u; exact fun _ => rfl
  refine .trans ?_ (all I.iop (Picked.withFrames_self _ rfl rfl rfl rfl (fun _ => rfl) nofun) ()).symm
  subst names
  by_cases s : (underStamp K t.indexCommitment).isSome
  · refine (runs.taken.2 s log _ C _ ⟨r.score :: r.prompt, r.output, π', [opening]⟩ ?_ rfl rfl).trans (Bool.eq_iff_iff.2 ((Extra.Equal.checkAll_iff (P := t.E.iop) (p := ()) (r := { r with bits := 0 }) (fun _ => trivial) t.slots fun s o i m b u => ?_).trans (and_iff_right rfl))).symm
    · obtain ⟨⟨a, _, l⟩, ⟨a', _, l'⟩, c, batch, client⟩ := π
      simp only [b, ProofStrings.shared, ProofStrings.links, Standard.toByteArray_eq]
      cases l <;> cases l' <;> rfl
    · exact Nat.lt_one_iff.1 ((List.mem_range.1 (List.mem_of_find?_eq_some u)).trans_eq t.bits)
  rw [verifyClosed, Option.not_isSome_iff_eq_none.1 s]
  exact (Bool.eq_false_iff.2 fun y => s (runs.taken.1.2 ((checkAll_steps (files := π')).1 y).2.1.1)).symm
omit runs
set_option backward.isDefEq.respectTransparency false in
theorem weights (t : ClosedTwin V) (d x y) : let I := (interp d t.files V t.E).under (joined x y); let J := Core.interp d V x
    I.iop.weights.index = J.iop.weights.index ∧ ∀ hash cm, (∀ key π, (I.iop.weights.verify false false I.iop.drawString key cm π).evaluate hash = (J.iop.weights.verify false false J.iop.drawString key cm π).evaluate hash) ∧
      ∀ key W o, (((J.iop.weights.scheme false J.iop.drawString).onTensors J.weights).opens key cm W o).evaluate hash = true →
        ∃ o', (((I.iop.weights.scheme false I.iop.drawString).onTensors I.weights).opens key cm W o').evaluate hash = true := by
  have weights : t.E.parameters.weights = formatOf (V.contents 0).schedules false fun _ => True := congrFun (format_same (T := t.E.joint.schedules) (U := (V.contents 0).schedules) rfl t.kinds) _
  refine ⟨(congrArg (fun F : CommitmentFormat => F.encoding.index.map fun I : PublicIndex => ({ I with label := Option.getD (x.commitIndexLabels.map Prod.fst) I.label } : PublicIndex)) weights).trans rfl,
    fun h cm => ⟨fun key π => ?_, fun _ W o yes => ?_⟩⟩
  · have u (F : CommitmentFormat) (w : F = formatOf (V.contents 0).schedules false fun _ => True) (s) :
        (Encoding.verify { F.encoding with label := x.label, proofLabel := x.proofLabel, index := F.encoding.index.map fun I => { I with label := Option.getD (x.commitIndexLabels.map (·.1)) I.label } } false false s key cm π).evaluate h =
        ((V.iopWith x).weights.verify false false (V.iopWith x).drawString key cm π).evaluate h := by
      subst w; exact verify_same ..
    exact u _ weights _
  · obtain ⟨w, r, salts⟩ := o
    obtain ⟨a, b⟩ := opens_iff.1 yes
    let s := (V.iopWith x).drawString.evaluate (ruledHash h)
    exact ⟨(⟨w.1, trivial⟩, fun _ => r s, salts), opens_iff.2 ⟨a, (commit_same (d := d) (e := t.files) x y w ⟨w.1, trivial⟩ rfl (fun _ => r s) r salts _ s _ rfl).trans b⟩⟩
end ClosedTwin

open Twins in
set_option backward.isDefEq.respectTransparency false in
theorem Twinning.executable [intake : KL.Final.Intake] (door : intake.door.lets True) (z : Twinning) (pp : z.family.Separated) :
    let I := pp.published.keyedComparison; let P := pp.keyedComparison.iop; let t := z.twin pp.sameWeights; let b := List.toByteArray
    (∀ K, t.Runs K → (∀ logging M C (proof : ProofStrings) (r : ProofRequest) opening, proof.safeguardCommitment = M →
        verifyClosed K t.indexCommitment logging M C ⟨proof.shared, proof.links, (r.score :: r.prompt, r.output, b proof.slotString), [b opening]⟩ =
          I.passes 0 none proof (I.iop.checkAll C M { r with bits := 0 } · opening)) ∧
      ∀ p, (underStamp K t.indexCommitment).isSome ↔ (I.iop.weights.keyPasses (I.commitKey p (ofSafeguard := false))).evaluate blake2bHash = true) ∧
    (pp.compared = none ↔ ¬t.contents.alone) ∧
    ((I.batchLayout 0 none).isSome ∧ P.indices = [] ∧ P.safeguard.index = none ∧ ∀ p, I.key p = {} ∧ I.commitKey p (ofSafeguard := true) = {}) ∧
    (P.weights.index = pp.iop.weights.index ∧ ∀ hash cm,
      let S {D} (I : KeyedIOP D) := (I.iop.weights.scheme (ofSafeguard := false) I.iop.drawString).onTensors I.weights
      let (A, A') := (S pp.keyed, S pp.keyedComparison)
      (∀ key π, (A'.verify key cm π).evaluate hash = (A.verify key cm π).evaluate hash) ∧
      ∀ key W o, (A.opens key cm W o).evaluate hash = true → ∃ o', (A'.opens key cm W o').evaluate hash = true) ∧
    (pp.argument.index.toRandomized.QueryBound (2 ^ 54) ∧ pp.allSeparatorsPass.toRandomized.QueryBound 0 ∧
      ∀ C M r proof opening, (P.checkAll C M r proof opening).run.toRandomized.QueryBound (2 ^ 49)) ∧
    ∀ hash, pp.published.allSeparatorsPass.evaluate hash = true ∧ pp.published.separatorsPass.evaluate hash = true := by
  intro I P t b
  let V := z.V pp.name; let d := (z.member pp.name).description; let x := pp.separators; let y := pp.referenceSeparators
  have own {d V} (c : Chosen d V) : publishedSeparators d = ownLabels V := by
    obtain ⟨version, last, raw⟩ := d
    obtain rfl : V.last = last := c.is.1
    exact stored_eq (Is.read c.is)
  replace own := own (z.chosen pp.name)
  have e : I = (t.protocol d).toKeyed.under ((ownLabels V).withReference (ownThree t.contents)) := congrArg (fun x : DomainSeparators => (t.protocol d).toKeyed.under (x.withReference _)) own
  have keyed : pp.keyed = Core.interp d V x := (z.chosen pp.name).interpret x
  clear_value I; subst e
  refine ⟨fun K runs => ⟨runs.executable d, fun _ => runs.taken.1.trans ?_⟩, ?_, ⟨rfl, rfl, congrArg (Option.map _) (safeguard_both t.E (meaning t.E)).1.noIndex, fun _ => ⟨rfl, rfl⟩⟩, ?_,
    ⟨(index_few (old pp)).1, trivial, ?_⟩, fun h => ⟨decide_eq_true ⟨own, rfl⟩, ?_⟩⟩
  · have all (P : HolographicProtocol) (u : P = t.E.iop) : t.E.iop.weights.keyPasses = P.weights.keyPasses := u ▸ rfl
    rw [all (t.E.iop.under ((ownLabels V).withReference (ownThree t.contents))) (Picked.withFrames_self _ rfl rfl rfl rfl (fun _ => rfl) nofun)]; rfl
  · show comparedBy _ _ = _ ↔ _
    rw [comparedBy, ite_eq_left_iff, Proofs.Surface.full_iff]; simp [t]
  · unfold ProtocolFamily.Separated.iop; rw [keyed]
    exact t.weights d x y
  · rintro C M r ⟨p, key, files⟩ opening
    have slots : (t.E.iop.under (joined x y)).maxBatchSize () ≤ 2 ^ 35 := t.slots.trans_le Nat.one_le_two_pow
    have : CB ((t.E.iop.under (joined x y)).checkAll C M r ((), key, files) opening) (2 ^ 49) :=
      CB.bind .guard (by omega) fun _ _ => CB.bind (batch_few t.E ..) (by omega) fun ⟨_, _, _, _⟩ _ => (cb_slot slots).mono (by omega) fun _ => id
    exact DB.bound this
  · have : checkSeparators d (publishedSeparators d) = fun _ => pure true := funext fun _ => by rw [checkSeparators, door]; exact congrArg pure (decide_eq_true rfl)
    show DeterministicAlgorithm.evaluate h (List.allM (checkSeparators d (publishedSeparators d)) _) = true
    rw [this]; induction List.range _ with | nil => rfl | cons _ _ ih => exact ih
end Proofs
