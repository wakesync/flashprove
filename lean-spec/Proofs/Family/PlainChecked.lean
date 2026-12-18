-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Follow
import Proofs.Core.Spec
import Proofs.Earlier.Published
import Proofs.Extra.SharpFixed
import Proofs.Family.Plain
import Proofs.Pair.Headline

/-! What the page says of an explicit protocol, for a description that is accepted, under any domain separators. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Pair Proofs.Core

/-- The explicit protocol of a keyed IOP under its separators. -/
def explicit {D} (I : KeyedIOP D) (on : Option D) (s : Spec) (claim : ProtocolClaim) : ExplicitProtocol claim :=
  ⟨I.iop, (tensorReaders.model s.resolvedText <| I.weights ·), (tensorReaders.constraints s.resolvedText <| I.safeguard ·), on.elim ∅ (I.provers · .univ)⟩

section Says
variable {claim : ProtocolClaim} (P : ExplicitProtocol claim)
def Serves : Prop :=
      ∀ n ∈ claim.lengths, ∃ key, ∀ M B r,
        classRelation.Holds claim.spec M B r →
        r.text.length + B.addedTokens < n → P.argument.Serves key r
def Complete (whole : Prop) : Prop :=
    let A := P.argument
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧
      (∀ C C' r proof opening, (P.iop.checkAll C C' r proof opening).run.toRandomized.QueryBound (2 ^ 49)) ∧ Serves P) ∧
    (whole → P.providers.Nonempty) ∧ ∀ provider ∈ P.providers,
      provider.QueryBound (2 ^ 55) ∧ provider.Complete
def Hides : Prop :=
    ∃ simulator, ∀ provider ∈ P.providers,
      provider.stateful.Hides P.argument.index simulator
        claim.bound.batches
        fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230
def Members (whole : Prop) : Prop :=
    let s := claim.spec
    let IsValid := classRelation.IsValid s
    ((∀ w, KL.Eval.IsMember s (P.model w)) ∧
      ∀ g, classRelation.AreConstraints s (P.constraints g)) ∧
    (let written : KL.Eval.LanguageModel → KL.Dsl.Model := fun
      | .transformer N | .hybrid N | .general N | .bf16 N => N.written
    ∀ M, KL.Eval.IsMember s M → ∃ w,
      ((written M).scheme ≠ .bf16 → written (P.model w) = written M) ∧
      (KL.Eval.eval s M).Equivalent (KL.Eval.eval s (P.model w)) ∧
      ∀ B, classRelation.AreConstraints s B → ∃ g,
        IsValid M B = IsValid (P.model w) (P.constraints g)) ∧
    Nonempty P.iop.Secrets ∧ (whole → ∀ w g,
      let IsValid := IsValid (P.model w) (P.constraints g)
      (∃ key r, P.argument.Serves key r ∧ IsValid r) ∧
      ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply,
        IsValid r' ∧ r'.score = r.score ∧
        (∃ key bits, P.argument.Serves key { r' with reply, bits }) ∧
        ∀ bits, ¬ IsValid { r' with reply, bits })
def Batches : Prop :=
    (∃ shapes, P.FormsBatches shapes) ∧
    ∀ chosen, claim.bound.Covers chosen → ∀ x ∈ P.provers,
      let Z := P.iop.batchProver P.IsValid x.provers chosen .univ
      ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
      ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        P.iop.DisclosedPass session.secrets.val hash keys.commitKeys
          keys.indexKey view
def BatchesHide : Prop :=
    ∀ chosen, claim.bound.Covers chosen → ∃ simulator, ∀ x ∈ P.provers,
      let Z := P.iop.batchProver P.IsValid x.provers chosen .univ
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := Z.Hides P.iop.generateKeys simulator
        steps fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      (chosen.links = 0 → Hides (2 ^ 15) (1 / 2 ^ 146))
def Joint {last : ℕ} {claim : Fin (last + 1) → ProtocolClaim} (X : ∀ i, ExplicitProtocol (claim i)) (joint : Set (∀ i, (X i).iop.Secrets) → Set (JointProvers fun i => (X i).iop))
    (chosen : Fin (last + 1) → ChosenProofBound) : Prop :=
    let P i := (X i).iop
    (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧
      (joint {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
    ∃ simulator, ∀ secrets, ∀ J ∈ joint secrets,
      let index := allIndexers fun i => (P i).generateKeys
      let Z := jointProver P (fun i => (X i).IsValid)
        chosen J secrets
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := view.key i
            proofs := view.proofs.filterMap fun (⟨j, step⟩, answer) =>
              if h : j = i then some (h ▸ step, answer) else none }) ∧
      let N := ∑ i, ((chosen i).links + 1)
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1
def Sound (E : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
        let X := P.extractor E E'
        let (s, ε) := (claim.spec, soundnessErrorForOne)
        (X.Binding ε ∧ X.Sound ε ∧
        X.RarelyFooled ε (fun _ (C, _) _ => P.iop.weights.passes (ofSafeguard := false) P.iop.drawString C) (fun model _ _ => ¬ ∃ M ∈ model, KL.Eval.IsMember s M) ∧
        X.RarelyFooled ε (fun _ _ (C', _) => P.iop.safeguard.passes (ofSafeguard := true) P.iop.drawString C') fun _ constraints _ => ¬ ∃ B ∈ constraints, classRelation.AreConstraints s B) ∧
        BindsTo P.iop.commit P.model E fixedBindingError ∧ BindsTo P.iop.commitSafeguard P.constraints E' fixedBindingError
end Says

attribute [local irreducible] drawSalts withWorkFallback in
set_option smartUnfolding false in
theorem batch_eq {D} (I : KeyedIOP D) (V : Tensors → Tensors → ProofRequest → Prop) : I.iop.batchProver (fun x => V (I.weights x.weights) (I.safeguard x.safeguard)) = I.batchProver V := rfl
attribute [local irreducible] drawSalts withWorkFallback in
set_option smartUnfolding false in
theorem joint_eq {n} {D : Fin n → Type} (I : ∀ i, KeyedIOP (D i)) (V : Fin n → Tensors → Tensors → ProofRequest → Prop) :
    jointProver (I · |>.iop) (fun i x => V i ((I i).weights x.weights) ((I i).safeguard x.safeguard)) = jointBatchProver I V := rfl

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled Encoding.passes DeterministicAlgorithm.evaluate HolographicProtocol.generateKeys in
theorem digests {R} {P : HolographicProtocol} {t : SpecOnTensors} {W : P.Weights → Tensors} {G : P.Safeguard → Tensors} {read : RelationReader R} {s ε}
    {E : Commitment → Trace → Option P.Weights} {E' : Commitment → Trace → Option P.Safeguard} {F : Commitment → Trace → Option R.Model} {F' : Commitment → Trace → Option R.Constraints}
    (more : ∀ C Q, (∀ w ∈ E C Q, read.model (W w) ∈ F C Q) ∧ ∀ g ∈ E' C Q, read.constraints (G g) ∈ F' C Q) (model : ∀ w, R.IsModel s (read.model (W w))) (sets : ∀ g, R.AreConstraints s (read.constraints (G g))) :
    let X : (P.compile (R := tensorRelation) t W G id).Extractor := ⟨fun C Q => (E C.1 Q).map W, fun C Q => (E' C.1 Q).map G⟩
    let Y : (P.compile s (read.model <| W ·) (read.constraints <| G ·) read.request).Extractor := ⟨(F ·.1), (F' ·.1)⟩
    X.RarelyFooled ε (fun _ C _ => P.weights.passes false P.drawString C.1) (fun m _ _ => m = none) → X.RarelyFooled ε (fun _ _ C => P.safeguard.passes true P.drawString C.1) (fun _ m _ => m = none) →
    Y.RarelyFooled ε (fun _ C _ => P.weights.passes false P.drawString C.1) (fun m _ _ => ¬ ∃ M ∈ m, R.IsModel s M) ∧
      Y.RarelyFooled ε (fun _ _ C => P.safeguard.passes true P.drawString C.1) fun _ m _ => ¬ ∃ B ∈ m, R.AreConstraints s B := fun d e =>
  ⟨rarely_mono id d fun _ C _ _ _ Q y no => ⟨y, Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_not_mem.2 fun w m => no ⟨_, (more C.1 Q).1 w m, model w⟩)⟩,
    rarely_mono id e fun _ _ C _ _ Q y no => ⟨y, Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_not_mem.2 fun w m => no ⟨_, (more C.1 Q).2 w m, sets w⟩)⟩⟩

theorem binds_to {S Rn V : Type} {commit : S → Rn → DeterministicAlgorithm Commitment} {E ε} {value : S → V} {F : Commitment → Trace → Option V} (z : BindsWith commit E ε)
    (more : ∀ C Q, ∀ w ∈ E C Q, value w ∈ F C Q) : BindsTo commit value F ε := fun n n' c => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z n n' _ c.1 (·.1) c.2 (·.2))
  simp only [RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨⟨C, o⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨w, r⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos ⟨k.1, fun e => k.2 (more C Q w e)⟩).ge

variable [intake : KL.Final.Intake]
section
variable {s par files} (passes : checkVerifierDescription s par files)
theorem sets_iff {s : Spec} {B} : specRelation.AreConstraints s.served ⟨B, []⟩ ↔ classRelation.AreConstraints s.resolvedText B := by
  rw [Tie.served_constraints]
  refine ⟨fun ⟨k, _⟩ => ?_, fun ⟨_, e, k⟩ => ⟨e ▸ .cons k .nil, rfl⟩⟩
  show ∃ block, s.resolvedText.blocks = [block] ∧ _
  generalize s.resolvedText.blocks = l at k ⊢
  obtain _ | ⟨k, _ | _⟩ := k; exact ⟨_, rfl, k⟩
include passes
theorem valid_iff {M B r} (k : classRelation.AreConstraints s.resolvedText B) : specRelation.IsValid s.served M ⟨B, []⟩ r ↔ classRelation.IsValid s.resolvedText M B r :=
  let ⟨_, e, m⟩ := k; Tie.served_valid s (e ▸ .cons m.1 .nil) (Tie.reveal_apart passes)
theorem holds_iff {M B r} : specRelation.Holds s.served M ⟨B, []⟩ r ↔ classRelation.Holds s.resolvedText M B r :=
  and_congr (Tie.served_model s) ((and_congr_left' sets_iff).trans (and_congr_right fun k => valid_iff passes k))
end

abbrev reader (s : Spec) : RelationReader classRelation := ⟨tensorReaders.model s.resolvedText, tensorReaders.constraints s.resolvedText, encode s.resolvedText⟩
section
variable {D} (I : KeyedIOP D) (d : D) (s : Spec) (x : DomainSeparators) {l b u}
theorem providers_of {φ : (explicit (I.under x) (some d) s ⟨s.inner, s.contents, l, b, u⟩).argument.Provider → Prop}
    (k : ∀ y ∈ I.provers d .univ, φ (plainBy (I := I) (read := reader s) (s := s.resolvedText) (x := x) y.1 y.2)) : ∀ P ∈ (explicit (I.under x) (some d) s ⟨s.inner, s.contents, l, b, u⟩).providers, φ P := by
  rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩; exact k y m
attribute [local irreducible] StatefulProver.Hides in
theorem hides_of_keyed (S) (k : ∀ y ∈ I.provers d .univ, (I.provider (reader s) s.resolvedText (pure (some x)) y.1 y.2 .univ).stateful.Hides (keyedAt I (reader s) s.resolvedText x).index S b.batches
    fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230) : Hides (explicit (I.under x) (some d) s ⟨s.inner, s.contents, l, b, u⟩) :=
  ⟨{ S with start k := S.start (upKeys I (reader s) s.resolvedText x k) }, providers_of I d s x fun y m => hides_plain (k y m)⟩
end

section
variable (pp : Given) (on) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)
abbrev bareOf := explicit pp.translated on pp.spec ⟨pp.spec.inner, pp.spec.contents, l, b, u⟩
theorem keys_made : let A := (bareOf pp on l b u).argument; A.index.toRandomized.QueryBound (2 ^ 54) ∧ ∀ C C' r proof opening, (pp.iop.checkAll C C' r proof opening).run.toRandomized.QueryBound (2 ^ 49) :=
  ⟨index_few (I := pp.bare) (read := reader pp.spec) (Pair.index_few pp (sep := pure (some pp.separators)) trivial).bound, (Proved.fewQueries pp).2⟩
theorem described (i bytes) : ∀ p ∈ pp.translated.batchLayout i bytes, (pp.iop.describe p).2 = bytes.getD [] ∧ (bytes = none → (pp.shapes.shape (pp.iop.indexOf p)).track = 1) := by
  obtain ⟨V, h, k⟩ := Core.reads pp
  delta SeparatedParameters.iop SeparatedParameters.translated
  rw [h.tools, k.parameters]
  intro p m
  obtain ⟨y, m⟩ := Option.ite_none_right_eq_some.1 (show (if i ≤ V.last ∧ _ then V.readBatchLayout _ else none) = _ from m)
  obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨j, rfl⟩ : ∃ j : Fin (V.last + 1), j.1 = i := ⟨⟨i, Nat.lt_succ_of_le y.1⟩, rfl⟩
  have e : (Fin.ofNat (V.last + 1) j).1 = j := congrArg _ (Fin.ofNat_val_eq_self j)
  cases bytes with
  | some x => exact ⟨Front.chosen_spec a (by rw [e]; exact y.2.symm), nofun⟩
  | none =>
    have one : (batchShapeOf (V.contents (.ofNat _ j)).schedules (V.sharedSlots (Fin.ofNat (V.last + 1) j))).track = 1 := if_neg fun s => by rw [e, ← y.2] at s; cases s.1
    exact ⟨(PlacementEq.bytes_one q one).2, fun _ => (congrArg (·.track) (Front.shape_eq V _)).trans one⟩
theorem formsAt : (bareOf pp on l b u).FormsBatches pp.shapes := by
  obtain ⟨⟨-, fit⟩, -, ⟨own, -⟩, -⟩ := Proved.iopMatchesSpec pp
  obtain ⟨⟨place, a, e, c⟩, d⟩ := Proved.batchesFollowShapes pp
  refine ⟨fit, ⟨place, a, fun p => ⟨(own p).1, _, Prod.ext rfl ?_⟩, c⟩, d⟩
  obtain ⟨_ | x, m⟩ := (own p).2 <;> obtain ⟨y, z⟩ := described pp _ _ p m
  exacts [y.trans (PlacementEq.bytes_one _ (z rfl)).2.symm, y.trans (e _ _ p m).symm]
theorem forms : ∃ shapes, (bareOf pp on l b u).FormsBatches shapes := ⟨_, formsAt ..⟩
attribute [local irreducible] PreprocessingArgument.Extractor.Binding PreprocessingArgument.Extractor.Sound PreprocessingArgument.Extractor.RarelyFooled PreprocessingArgument.RarelyFooled Encoding.passes BindsTo BindsWith in
set_option smartUnfolding false in
theorem sound_plain {E : Commitment → Trace → Option pp.iop.Weights} {E' : Commitment → Trace → Option pp.iop.Safeguard}
    {F : Commitment → Trace → Option KL.Eval.LanguageModel} {F' : Commitment → Trace → Option KL.Eval.ConstraintSet}
    (more : ∀ C Q, (∀ w ∈ E C Q, (bareOf pp on l b u).model w ∈ F C Q) ∧ ∀ g ∈ E' C Q, (bareOf pp on l b u).constraints g ∈ F' C Q) :
    let I := pp.translated
    let X (_ : Unit) : (I.oldCompiled pp.onTensors (pure true) : PreprocessingArgument tensorRelation).Extractor := ⟨fun (C, _) Q => (E C Q).map I.weights, fun (C', _) Q => (E' C' Q).map I.safeguard⟩
    PreprocessingArgument.Binding X soundnessErrorForOne → PreprocessingArgument.Sound X soundnessErrorForOne →
    PreprocessingArgument.RarelyFooled X soundnessErrorForOne (fun _ _ (C, _) _ => I.iop.weights.passes false I.iop.drawString C) (fun _ model _ _ => model = none) →
    PreprocessingArgument.RarelyFooled X soundnessErrorForOne (fun _ _ _ (C', _) => I.iop.safeguard.passes true I.iop.drawString C') (fun _ _ constraints _ => constraints = none) →
    BindsWith I.iop.commit E fixedBindingError → BindsWith I.iop.commitSafeguard E' fixedBindingError → Sound (bareOf pp on l b u) F F' := fun a c d e f g =>
  have one := read_plain (read := reader pp.spec) (t := pp.onTensors) more (fun _ => (Tie.served_model _).1) (fun _ => sets_iff.1) (fun W G r k => (holds_iff pp.passes).1 (Tie.holds_of pp.toPublicParameters W G r k)) (binding_one a) (sound_one c)
  have two := digests (read := reader pp.spec) (t := pp.onTensors) more (fun w => (Tie.served_model _).1 ((members pp).1 w)) (fun g => sets_iff.1 ((members pp).2 g)) (rarely_one d) (rarely_one e)
  ⟨⟨one.1, one.2, two⟩,
    binds_to f fun C Q => (more C Q).1, binds_to g fun C Q => (more C Q).2⟩
end

variable (pp : Proving) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)
abbrev plain := explicit pp.translated (some pp.proverDescription) pp.spec ⟨pp.spec.inner, pp.spec.contents, l, b, u⟩
theorem sets (g) : classRelation.AreConstraints pp.spec.resolvedText (tensorReaders.constraints pp.spec.resolvedText (pp.bare.safeguard g)) := sets_iff.1 ((members pp.toSeparatedParameters).2 g)
theorem valid (w g r) (v : classRelation.IsValid pp.spec.resolvedText ((reader pp.spec).model (pp.bare.weights w)) ((reader pp.spec).constraints (pp.bare.safeguard g)) r) :
    pp.onTensors.IsValid (pp.bare.weights w) (pp.bare.safeguard g) ((reader pp.spec).request r) ∧ Tie.unwire pp.toPublicParameters ((reader pp.spec).request r) = r :=
  Tie.valid_of pp.toPublicParameters w g r ((valid_iff pp.passes (sets pp g)).2 v)

theorem complete (covers : flashProveChecker.coversKeys pp.spec pp.parameters pp.description) {whole} : Complete (plain pp pp.parameters.lengths b u) whole := by
  obtain ⟨⟨y, m⟩, all⟩ := complete_of (R := classRelation) (read := reader pp.spec) (s := pp.spec.resolvedText) (sep := pure (some pp.separators)) pp (Tie.unwire pp.toPublicParameters) (valid pp)
  refine ⟨⟨(keys_made pp.toSeparatedParameters _ _ b u).1, (Proved.fewQueries pp.toSeparatedParameters).2, fun n m => ?_⟩, fun _ => ⟨_, _, under_mem m _, rfl⟩, ?_⟩
  · obtain ⟨key, k⟩ := (served pp.unseparated).2 covers n m
    exact ⟨key, fun M B r a c => k M ⟨B, []⟩ r ((holds_iff pp.passes).2 a) c⟩
  · exact providers_of pp.bare _ _ _ (φ := fun P => P.QueryBound (2 ^ 55) ∧ P.Complete) fun y m => ⟨few_plain (all _ y m).1, complete_plain (all _ y m).2⟩

theorem hides (few : b.batches ≤ min pp.bound.batches (2 ^ 15)) : Hides (plain pp l b u) := by
  obtain ⟨S, all⟩ := hides_of (R := classRelation) (fun _ : Unit => pp) (s := fun _ => pp.spec.resolvedText) (fun _ => reader pp.spec) (fun _ => pure (some pp.separators)) (fun _ => trivial)
    (fun _ => Tie.unwire pp.toPublicParameters) fun _ => valid pp
  exact hides_of_keyed pp.bare _ _ _ (S ()) fun y m => hides_one (all Unit id (fun _ => _) _ (fun _ => few) fun _ => ⟨_, y, m, rfl⟩)

theorem members' {whole} : Members (plain pp l b u) whole := by
  obtain ⟨P, y, m, rfl⟩ := (Proved.flashProveIsComplete pp.unseparated).2.1
  obtain ⟨⟨a, a'⟩, all, ⟨w₀, g₀, -⟩, some⟩ := Proved.secretsAreMembers pp.unseparated _ ⟨y, m, rfl⟩
  have e M B (k : classRelation.AreConstraints pp.spec.resolvedText B) : specRelation.IsValid pp.spec.served M ⟨B, []⟩ = classRelation.IsValid pp.spec.resolvedText M B := funext fun _ => propext (valid_iff pp.passes k)
  refine ⟨⟨fun w => (Tie.served_model _).1 (a w), sets pp⟩, fun M k => ?_, ⟨(w₀, g₀)⟩, fun _ w g => ?_⟩
  · obtain ⟨w, u, v⟩ := all M ((Tie.served_model _).2 k)
    refine ⟨w, u, ?_, fun B k => ?_⟩
    · obtain ⟨_, -, z, -⟩ := v _ (a' g₀)
      rw [Tie.served_text] at z; exact z
    · obtain ⟨g, -, -, z⟩ := v ⟨B, []⟩ (sets_iff.2 k)
      exact ⟨g, (e M B k).symm.trans (z.trans (e _ _ (sets pp g)))⟩
  · obtain ⟨⟨key, r, u, v⟩, z⟩ := some w g trivial
    have i {r} := valid_iff (M := tensorReaders.model pp.spec.resolvedText (pp.bare.weights w)) (r := r) pp.passes (sets pp g)
    refine ⟨⟨key, r, u, i.1 v⟩, fun r v o => ?_⟩
    obtain ⟨r', reply, a, c, d, f⟩ := z r (i.2 v) o
    exact ⟨r', reply, i.1 a, c, d, fun bits k => f bits (i.2 k)⟩

theorem isValid_eq : (plain pp l b u).IsValid = fun x => pp.onTensors.IsValid (pp.translated.weights x.weights) (pp.translated.safeguard x.safeguard) :=
  funext₂ fun x r => propext (exists_congr fun y => and_congr_right' (valid_iff pp.passes (sets pp x.2)).symm)

abbrev batching (few : b.batches ≤ 2 ^ 15) (e : b = pp.bound) (chosen) (k : b.Covers chosen) : BatchProverParameters flashProveChecker flashProveTranslator := ⟨pp, chosen, e ▸ k, k.2.trans few⟩

attribute [local irreducible] drawSalts withWorkFallback InstanceVerifier.steps HolographicProtocol.DisclosedPass in
set_option smartUnfolding false in
theorem batches (few : b.batches ≤ 2 ^ 15) (e : b = pp.bound) : Batches (plain pp l b u) := by
  refine ⟨forms pp.toSeparatedParameters _ l b u, fun chosen k x m => ?_⟩
  rw [isValid_eq]
  exact (Proved.batchProversAreComplete (batching pp b few e chosen k)).2 .univ x m

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides in
theorem batchesHide (few : b.batches ≤ 2 ^ 15) (e : b = pp.bound) : BatchesHide (plain pp l b u) := fun chosen k => by
  obtain ⟨S, all⟩ := Proved.batchProversHideOthers
  refine ⟨S (batching pp b few e chosen k), fun x m => ?_⟩
  obtain ⟨y, v⟩ := all Unit (fun _ => batching pp b few e chosen k) (fun _ => _) fun _ => ⟨.univ, x, m, rfl⟩
  rw [isValid_eq]; erw [batch_eq]
  exact ⟨fun t => hides_one (y t), fun z => hides_one (v fun _ => z)⟩

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides InstanceVerifier.steps HolographicProtocol.DisclosedPass in
set_option smartUnfolding false in
theorem joint (z : SharedParameters flashProveChecker flashProveTranslator) (l : Fin (z.last + 1) → List ℕ) (b : Fin (z.last + 1) → ProofBound) (u : Fin (z.last + 1) → ForBoth ℕ) :
    Joint (fun i => plain (z.member i).toSeparatedProverParameters (l i) (b i) (u i)) z.provers (z.member · |>.chosen) := by
  obtain ⟨a, S, all⟩ := Proved.sharedBatchProversAreCompleteAndHide
  obtain ⟨some, -, -, c⟩ := a z
  refine ⟨some, S z, fun secrets J m => ?_⟩
  rw [show (fun i => (plain (z.member i).toSeparatedProverParameters (l i) (b i) (u i)).IsValid) = _ from funext fun i => isValid_eq ..]
  exact ⟨(c secrets J m).2.2.2, fun t => hides_one (all Unit (fun _ => z) (fun _ => J) (fun _ => secrets) _ (fun _ => ⟨m, le_rfl⟩) t)⟩

theorem errors (n) : n / 2 ^ 128 + 47 / 2 ^ 125 + ((24 : ℝ≥0∞) * (((n + 2 ^ 55 : ℕ) : ℝ≥0∞) + 1) * ((n + 2 ^ 55 : ℕ) + 2) / 2 ^ 256 + 1 / 2 ^ 250) + setupError = soundnessErrorForOne n := by
  simp only [soundnessErrorForOne, setupError, add_assoc]

theorem meets {s : SpecOnTensors} {W r} (k : s.MeetsScore W r) : r.MeetsScore s.text (s.model W) := by
  obtain ⟨⟨score, n, permits, -⟩, x, ⟨some, e⟩, ⟨a, b, c, d, f, g⟩, met, -⟩ := k
  refine ⟨x, ⟨some, e⟩, ⟨a, b, c, d, le_trans (Nat.add_le_add_left (Nat.zero_le _) _) f, g⟩, fun B m name D o => ⟨?_, met D ⟨B, m, name, o⟩⟩⟩
  have p := permits D ⟨B, m, name, o⟩
  have some' : (encode { families := [] } { x with bits := [] }).output ≠ [] := fun z => some ((congrArg (·.output) e).trans z)
  have z : x.score.number = .some r.score := (Tie.decoded_encode some').2.trans (congrArg (fun y : ProofRequest => Option.some y.score) e).symm
  have same : score = x.score := (KL.Eval.Score.number_some n).2.trans (KL.Eval.Score.number_some z).2.symm
  have hot : r.prompt.getD 8 0 = x.temperature := by
    rw [show r.prompt = (KL.Eval.toWire { families := [] } x []).1.1.tail from congrArg (·.prompt) e]
    replace some' : (KL.Eval.toWire { families := [] } x []).1.2 ≠ [] := some'
    revert some'; unfold KL.Eval.toWire; rw [z]; split
    · rw [if_pos g]; exact fun _ => rfl
    · exact (absurd rfl ·)
  exact ⟨same ▸ p.1, same ▸ p.2.1, hot ▸ p.2.2⟩

end Proofs.Family
