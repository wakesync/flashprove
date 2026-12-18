-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.TwinHeadline
import Proofs.Closed.TwinKeys
import Proofs.Family.ClosedSlots
import Proofs.Family.Numbers
import Proofs.Family.SingleTwins
import Proofs.Family.TwinAccepts
import Proofs.Family.TwinDomain

/-! The theorems on same-weights protocols and restricted provers, from those on closed descriptions. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Family Proofs.Family.Twins Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Pair KL.Final Proofs.Extra.Equal

set_option smartUnfolding false in
theorem Family.hides_less {K Pub I Pf : Type} {Z : StatefulProver K Pub I Pf} {index S N N' ζ} (le : N' ≤ N) (h : Z.Hides index S N ζ) : Z.Hides index S N' ζ := fun n n' m c => by
  let more (s : Z.Session n' (min m N')) : Z.Session n' (min m N) := { s with few := s.few.trans (min_le_min_left _ le) }
  let back (y : K × Z.Session n' (min m N) × InstanceView Pub I Pf) : Option (K × Z.Session n' (min m N') × InstanceView Pub I Pf) :=
    if f : y.2.1.proofs ≤ min m N' then some (y.1, { y.2.1 with few := f }, y.2.2) else none
  have b k s v : back (k, more s, v) = some (k, s, v) := dif_pos s.few
  refine le_trans (le_of_eq ?_) ((distance_map (Option.bind · back) _ _).trans (h n n' m fun k => mapped more (c k)))
  congr 2 <;> erw [after_map (up := id) (down := id) (index := index) (fun _ => rfl) (by simp) more c] <;> rw [bind_map_left, map_bind] <;> congr 1 <;> funext x <;> rcases x with _ | ⟨keys, session⟩ <;>
    simp only [Option.map_some, Option.map_none, map_bind, map_pure, Option.bind_some, id, b] <;> rfl

theorem opens_read {Secret K C P A B : Type} {S : CommitmentScheme Secret K C P} {f : Secret → A} {read : A → B} {k cm W o h}
    (yes : ((S.onTensors f).opens k cm W o).evaluate h = true) : ((S.onTensors (read <| f ·)).opens k cm (read W) o).evaluate h = true := by
  obtain ⟨t, o⟩ := o
  simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at yes ⊢
  exact ⟨congrArg read yes.1, yes.2⟩
theorem opens_own {Secret K C P A B : Type} {S : CommitmentScheme Secret K C P} (f : Secret → A) {g : Secret → B} {k cm N o h}
    (yes : ((S.onTensors g).opens k cm N o).evaluate h = true) : g o.1 = N ∧ ((S.onTensors f).opens k cm (f o.1) o).evaluate h = true := by
  obtain ⟨t, o⟩ := o
  simpa only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, true_and] using yes

namespace ClosedTwin
variable {c : Closed} (t : ClosedTwin c.V)
abbrev bare := (t.protocol c.files).toKeyed
abbrev labels := (ownLabels c.V).withReference (ownThree t.contents)
abbrev reader (c : Closed) := tensorReaders.model c.spec.resolvedText
/-- The same-weights protocol of a closed twin. -/
def explicit (on : Option (ProverDescription × KL.Klv.Scrolls)) (domain : Set t.bare.iop.Secrets) : ExplicitSameWeights := «twin» (t.bare.under t.labels) (reader c) on domain
def reference (M : Commitment) (Q : Trace) := (t.tensors M Q).map (reader c)
abbrev params : @Twins.Params (Closed.intake fun _ => c) := letI := Closed.intake fun _ => c
  ⟨⟨Closed.checked (fun _ => c) 0, ownLabels c.V⟩, ⟨c.V, t⟩, (t.protocol c.files).compared, if_pos (Closed.chosen (fun _ => c) 0), ownThree t.contents⟩
theorem passes : (do pure (if ← (t.protocol c.files).checkSeparators (ownLabels c.V) (ownThree t.contents) then some t.labels else none) : DeterministicAlgorithm _) = pure (some t.labels) := by
  simp only [protocol, pure_bind, and_self, decide_true, if_true]
abbrev argAt (sep : DeterministicAlgorithm (Option DomainSeparators)) : PreprocessingArgument sameWeightsRelation := { (t.bare.compiled ⟨id, id, id⟩ (t.protocol c.files).compared sep : PreprocessingArgument sameWeightsRelation) with Serves _ r := r = emptyRequest }
abbrev byAt (sep) (domain : Set t.bare.iop.Secrets) (H : HonestProvers t.bare.iop) (join : H.Tape → H.Tape → H.Tape) : (t.argAt sep).Provider := { t.bare.provider (R := sameWeightsRelation) ⟨id, id, id⟩ (t.protocol c.files).compared (pure none) H join domain with }
theorem few (on domain) : (t.explicit on domain).argument.index.toRandomized.QueryBound (2 ^ 54) :=
  twin_few t.bare _ on domain (compared := (t.protocol c.files).compared) ((congrArg (fun sep => (t.argAt sep).index.toRandomized.QueryBound (2 ^ 54)) t.passes).mp (@Twins.index_few (Closed.intake fun _ => c) t.params).1)

def Ties (T : ExplicitSameWeights) (E X : Commitment → Trace → Option KL.Eval.LanguageModel) : Prop :=
    RarelyFooledRepeatedly (fun (C, M) => T.accepts C M) (fun (C, M) Q _ accepted => accepted ∧ ¬ ∃ N ∈ X M Q, N ∈ E C Q) (errorForManyCommitments 1) ∧
    (let extractor : T.argument.Extractor := ⟨fun (C, _) => E C, fun (M, _) => X M⟩
    extractor.RarelyFooled soundnessErrorForOne (fun keys _ M (N, opening) => T.argument.constraints.opens keys.constraintsKey M N opening) fun _ extracted (N, _) => extracted ≠ some N) ∧
    IsStable X fixedBindingError

attribute [local irreducible] RarelyFooledRepeatedly PreprocessingArgument.Extractor.RarelyFooled IsStable decides HolographicProtocol.checkAll in
set_option smartUnfolding false in
theorem ties_of {D D'} {P : InferenceProtocol D} {J : KeyedIOP D'} {E E' X : TensorExtractor} {read on domain}
    (few : («twin» J read on domain).argument.index.toRandomized.QueryBound (2 ^ 54)) (steady : IsStable (fun M Q => (X M Q).map read) fixedBindingError) (z : Sound P J none E E' X) :
    Ties («twin» J read on domain) (fun C Q => (E C Q).map read) fun M Q => (X M Q).map read :=
  ⟨Twins.ties J read on domain z.1, Twins.binds J read on domain (F := fun C Q => (E C Q).map read) few z.2.2.2, steady⟩

def Behind (T : ExplicitSameWeights) (P : HolographicProtocol) (s : KL.Dsl.Spec) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) (X : Commitment → Trace → Option KL.Eval.LanguageModel) : Prop :=
    RarelyFooledRepeatedly (fun ((M, C, C'), π) ((r, proof, opening) : ProofRequest × P.Proof × Bytes) => do pure ((← T.accepts C M π) && (← decides (P.checkAll C C' r proof opening))))
      (fun ((M, _, C'), _) Q (r, _) accepted => accepted ∧ ¬ ∃ N ∈ X M Q, ∃ B ∈ E' C' Q, ∃ x, encode s x = r ∧ classRelation.Holds s N B x)
      fun n k => errorForManyCommitments 1 n k + errorForManyCommitments 1 n 1

theorem setup_error (n k : ℕ) : (let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ)
    n / 2 ^ 128 + k * (47 / 2 ^ 125) + (16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250) + setupError) ≤ errorForManyCommitments 1 n k := by
  refine le_add_right ?_
  unfold errorForAnyProtocol setupError
  dsimp only
  generalize ((n + 2 ^ 49 * k : ℕ) : ℝ≥0∞) = m
  have e : (47 / 2 ^ 125 : ℝ≥0∞) ≤ (2 ^ 119)⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]; norm_num
  have b : 16 * (m + 1) * (m + 2) / 2 ^ 256 ≤ 32 * (m + 1) * (m + 2) / 2 ^ 256 := by gcongr; norm_num
  rw [← add_assoc, div_eq_mul_inv (k : ℝ≥0∞)]
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl e)) b) le_rfl) le_rfl

attribute [local irreducible] RarelyFooledRepeatedly decides HolographicProtocol.checkAll SpecOnTensors.Holds in
set_option smartUnfolding false in
theorem behind_of {D'} {J : KeyedIOP D'} {E X : TensorExtractor} {on domain} (z : Sound c.protocol J none E (c.tensors true) X) :
    Behind («twin» J (reader c) on domain) c.separated.iop c.spec.resolvedText c.constraints fun M Q => (X M Q).map (reader c) :=
  repeatedly_mono z.2.1 (fun ⟨⟨_, _, _⟩, _⟩ _ ⟨_, _⟩ _ => .imp_right (mt fun ⟨w, g, _, b, u, _, W', k, e⟩ =>
    ⟨_, Option.mem_map_of_mem _ k, _, Option.mem_map_of_mem _ b, (show _ = W' from funext₂ fun l n => e l n nofun) ▸ c.holds u⟩))
    fun n k => add_le_add (setup_error n k) (tie_error n 0)

variable (whole : (t.protocol c.files).compared = none) (on domain)
include whole
attribute [local irreducible] Sound Behind in
theorem saysBehind : Behind (t.explicit on domain) c.separated.iop c.spec.resolvedText c.constraints t.reference :=
  behind_of ((congrArg (Sound c.protocol (t.bare.under t.labels) · _ _ _) whole).mp (t.sound c c.files))
attribute [local irreducible] Sound Ties in
theorem saysSound (steady : IsStable t.reference fixedBindingError) : Ties (t.explicit on domain) c.model t.reference := by
  have := t.sound c c.files
  exact ties_of (t.few on domain) steady ((congrArg (Sound c.protocol (t.bare.under t.labels) · _ _ _) whole).mp this)
omit whole in
theorem steady : IsStable t.reference fixedBindingError := fun n a few => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => MeasureTheory.OuterMeasure.mono _ ?_) (t.stable n a few)
  rintro ⟨_, Q⟩ ⟨C, Q', x, y, z⟩
  exact ⟨C, Q', x, y, fun e => z (congrArg (Option.map (reader c)) e)⟩

def Serves (T : ExplicitSameWeights) (N : ℕ) : Prop :=
    (T.argument.index.toRandomized.QueryBound (2 ^ 54) ∧ ∀ provider ∈ T.providers, provider.QueryBound (2 ^ 55) ∧ provider.Complete) ∧
    ∃ simulator, ∀ provider ∈ T.providers, provider.stateful.Hides T.argument.index simulator N fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1

variable [c.Whole] {own N'} (plans : (t.protocol c.files).proofs (c.prover, own) = some N')
abbrev proving : @Twins.ProverParams (Closed.intake fun _ => c) := letI := Closed.intake fun _ => c
  ⟨t.params, (c.prover, own), Option.isSome_of_eq_some (Closed.hasBound (fun _ => c) 0), N', plans⟩
include plans
omit whole in
theorem valid (some : (t.bare.provers (c.prover, own) domain).Nonempty) : ∀ y ∈ domain, sameWeightsRelation.IsValid (t.protocol c.files).compared (t.bare.weights y.1) (t.bare.safeguard y.2) emptyRequest :=
  let ⟨x, m⟩ := some; fun y k => @Twins.held_valid (Closed.intake fun _ => c) (t.proving plans) domain _ ⟨x, m, rfl⟩ y.1 y.2 k
omit whole in
attribute [local irreducible] StatefulProver.Hides PreprocessingArgument.Provider.Complete PreprocessingArgument.Provider.QueryBound drawSalts withWorkFallback in
set_option smartUnfolding false in
theorem saysServes {N} (le : N ≤ min N' (2 ^ 15)) : Serves (t.explicit (some (c.prover, own)) domain) N := by
  letI := Closed.intake fun _ => c
  obtain ⟨S, all⟩ := Twins.providers_hide
  refine ⟨⟨t.few .., ?_⟩, { S (t.proving plans) with start k := (S (t.proving plans)).start (up t.bare (compared := (t.protocol c.files).compared) k) }, ?_⟩ <;> rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩
  · obtain ⟨a, b, -⟩ := Twins.serves (t.proving plans) domain _ ⟨y, m, rfl⟩
    exact twin_complete (reader c) (some (c.prover, own)) (t.valid domain plans ⟨y, m⟩) ((congrArg (fun sep => (t.byAt sep domain y.1 y.2).QueryBound (2 ^ 55) ∧ (t.byAt sep domain y.1 y.2).Complete) t.passes).mp ⟨a, b⟩)
  · exact twin_hides (reader c) (some (c.prover, own)) (t.valid domain plans ⟨y, m⟩) ((congrArg (fun sep => (t.byAt sep domain y.1 y.2).stateful.Hides (t.argAt sep).index (S (t.proving plans)) N fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1) t.passes).mp
      (hides_less le (hides_one (all Unit (fun _ => t.proving plans) (fun _ => _) fun _ => ⟨domain, y, m, rfl⟩))))
omit whole in
attribute [local irreducible] drawSalts withWorkFallback in
theorem opensThere {claim b} : ∀ provider ∈ (t.explicit (some (c.prover, own)) domain).providers, ∀ w m, provider.Holds w m → ∀ hash key C π state, ((C, π), state) ∈ ((provider.commitModel key w).run hash).support →
    ∃ opening, ((c.explicit claim b).argument.model.opens key C (provider.model w) opening).evaluate hash = true := by
  letI := Closed.intake fun _ => c
  rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩ w x held h key C π state mz
  have k := Twins.opens_there (t.proving plans) domain _ ⟨_, ⟨y, m, rfl⟩, rfl⟩ w x held h ((C, π), state) mz
  have e : (t.proving plans).translated = c.separated := congrArg (·.under (ownLabels c.V)) (Closed.keyed (fun _ => c) 0)
  rw [e] at k
  exact k.imp fun _ y => opens_read (S := c.separated.iop.weights.scheme false c.separated.iop.drawString) (f := c.separated.weights) (read := reader c) (k := key) (cm := C) (W := t.bare.weights w) y
end ClosedTwin

variable [Statements.Aux]
/-- What makes the boxes of same-weights proofs and restricted provers values of closed descriptions. -/
structure RealizedTwins (r : Realized) where
  «twin» : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], ClosedTwin (r.closed n.claim.served).V
  own : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], KL.Klv.Scrolls
  domain : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], Set («twin» n).bare.iop.Secrets
  whole : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], ((«twin» n).protocol (r.closed n.claim.served).files).compared = none
  protocol : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], sameWeightsProtocols Aux.files n = («twin» n).explicit (if n.claim.served ∈ Published.restricted then none else some ((r.closed n.claim.served).prover, own n)) (domain n)
  rejects : ∀ n : PublishedSameWeights, ¬n.claim.served.Expands → sameWeightsProtocols Aux.files n = .rejecting
  plans : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], let c := r.closed n.claim.served
    (∃ N, ((«twin» n).protocol c.files).proofs (c.prover, own n) = some N ∧ n.claim.proofs ≤ min N (2 ^ 15)) ∧ domain n ⊆ («twin» n).matching ∧ («twin» n).Mirrors
  serves : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], n.claim.served ∉ Published.restricted → let c := r.closed n.claim.served
    ((«twin» n).bare.provers (c.prover, own n) (domain n)).Nonempty ∧ ∀ w, ∃ y ∈ domain n, («twin» n).bare.weights y.1 = c.protocol.weights w
  widest : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], n.claim.served ∉ Published.restricted → domain n = («twin» n).matching ∧ («twin» n).Mirrors
  reference : ∀ (n n' : PublishedSameWeights) [n.claim.served.Expands] [n'.claim.served.Expands], n.claim.reference = n'.claim.reference → n.claim.served.claim.definition.proves = n'.claim.served.claim.definition.proves →
    («twin» n).E.reference = («twin» n').E.reference ∧ (r.closed n.claim.served).spec.resolvedText.modelAlone = (r.closed n'.claim.served).spec.resolvedText.modelAlone
  verifier : ∀ (n : PublishedSameWeights) [n.claim.served.Expands], let t := «twin» n; let V := (r.closed n.claim.served).V; let T := (V.contents 0).schedules; ∃ K : KL.Klv.Kept,
    (∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K = KL.Klv.keptOf (t.contents.on T false) A) ∧ (K.formedOnce ∧ t.contents.papers.guard.part.near = none) ∧
    sameWeightsVerifier Aux.files n = ClosedTwin.runTwinKeyed K

def realizedTwins : RealizedTwins realized :=
  { «twin» n x := (n.claim.served.built Aux.files).closedTwin n.claim.served.hasRoot
    own n x := (n.claim.served.built Aux.files).own n.claim.served.hasRoot _ (n.claim.served.total Aux.files)
    domain n x := (n.claim.served.built Aux.files).domain n.claim.served.hasRoot _ (n.claim.served.total Aux.files)
    whole n x := (n.claim.served.built Aux.files).compared _
    rejects _ no := dif_neg no
    protocol n x := (dif_pos x).trans <| (Published.twin_eq ..).trans ((n.claim.served.built Aux.files).twinProtocol _ _ _ (congrArg (·.spec) (realized.claim n.claim.served).1))
    serves n _ := ((n.claim.served.built Aux.files).twinPlans _ _ (n.claim.served.total Aux.files)).choose_spec.2.1.2
    plans n _ := ⟨((n.claim.served.built Aux.files).twinPlans _ _ (n.claim.served.total Aux.files)).choose_spec.1.imp (fun _ => .imp_right fun le => (congrArg (·.proofs) (Published.twin_eq' n)).trans_le ((le_min le_rfl (Published.numbers n n).2.2.2.2.2.2).trans le)),
      by unfold Readable.Roster.Built.domain; split; exacts [Set.empty_subset _, .rfl], (n.claim.served.built Aux.files).mirrors n.claim.served.hasRoot⟩
    widest n _ m := ⟨if_neg m, (n.claim.served.built Aux.files).mirrors n.claim.served.hasRoot⟩
    reference n n' _ _ e v := have k := Published.rootedLike n n' (Published.refers _ _ e).1; ⟨(n.claim.served.built Aux.files).reference _ _ _ k.1 k.2.1,
      Readable.modelAlone_eq (realized.forms n.claim.served n'.claim.served false (Published.refers _ _ e).2).2.2 ((realized.proves _).symm.trans (v.trans (realized.proves _)))⟩
    verifier n x := ((n.claim.served.built Aux.files).twinVerifier n.claim.served.hasRoot).imp fun _ k => ⟨k.1, k.2.1, (congrArg (Readable.twinVerifierOf · _) (Published.first_eq n)).trans k.2.2⟩ }
omit [Aux] in
/-- The reference formats read no auxiliary file. -/
theorem uniformTwins (a b : Aux) (n : PublishedSameWeights) [n.claim.served.Expands] : let t (x : Aux) := (@RealizedTwins.twin x _ (@realizedTwins x) n _).E.reference; t a = t b :=
  (n.claim.served.built a.files).reference n.claim.served.hasRoot (n.claim.served.built b.files) n.claim.served.hasRoot rfl ⟨rfl, rfl, fun _ => rfl⟩
/-- The extractor for reference weights: that of a name which expands, with this reference and variant. -/
def RealizedTwins.found {r} (s : RealizedTwins r) (i v) := if h : ∃ n : PublishedSameWeights, n.claim.served.Expands ∧ n.claim.reference = i ∧ n.claim.served.claim.definition.proves = v then
  have := h.choose_spec.1; (s.twin h.choose).reference else fun _ _ => none
omit [Aux] in
theorem uniformlyTwins {φ : _ → _ → _ → AuxiliaryFiles → Prop} (k : ∀ [Aux] (r : Realized) (s : RealizedTwins r),
    φ r.model r.constraints (fun n : PublishedSameWeights => s.found n.claim.reference n.claim.served.claim.definition.proves) Aux.files) : ∃ E E' X, ∀ files, φ E E' X files := by
  have same a b : @RealizedTwins.found a _ (@realizedTwins a) = @RealizedTwins.found b _ (@realizedTwins b) := funext₂ fun _ _ => congrArg (dite _ · _) <| funext fun h => funext₂ fun M Q => by
    have := h.choose_spec.1; let n := h.choose
    have spec (x : Aux) : (@Realized.closed x (@realized x) n.claim.served _).spec.resolvedText = n.claim.served.claim.spec := congrArg (·.spec) (@Realized.claim x _ _ _).1.symm
    simp only [ClosedTwin.reference, ClosedTwin.tensors, ClosedTwin.reader]; rw [spec, spec]; exact congrArg (fun x => Option.map _ (tensorsIn x M Q)) (uniformTwins a b n)
  exact ⟨_, _, _, fun files => let e := uniform ⟨files⟩ ⟨fun _ => none⟩; e.1 ▸ e.2 ▸ same ⟨files⟩ ⟨fun _ => none⟩ ▸ @k ⟨files⟩ _ (@realizedTwins ⟨files⟩)⟩

namespace RealizedTwins
variable {r : Realized} (s : RealizedTwins r)
include s
theorem found_eq (n : PublishedSameWeights) [x : n.claim.served.Expands] : s.found n.claim.reference n.claim.served.claim.definition.proves = (s.twin n).reference := by
  have h : ∃ m : PublishedSameWeights, m.claim.served.Expands ∧ m.claim.reference = n.claim.reference ∧ m.claim.served.claim.definition.proves = n.claim.served.claim.definition.proves := ⟨n, x, rfl, rfl⟩
  refine (dif_pos h).trans (funext₂ fun M Q => ?_)
  have := h.choose_spec.1; obtain ⟨a, p⟩ := s.reference h.choose n h.choose_spec.2.1 h.choose_spec.2.2
  simp only [ClosedTwin.reference, ClosedTwin.tensors, ClosedTwin.reader, a, tensorReaders, KL.Dsl.Spec.opened_congr p]
theorem verifies [∀ n : Statements.Published, n.Expands] : atFiles% Earlier.publishedSameWeightsVerifiersAreTheVerifiers := fun n => by
  obtain ⟨K, kept, form, v⟩ := s.verifier n
  rw [s.protocol, r.protocol, v]
  let c := r.closed n.claim.served
  letI := Closed.intake fun _ => c
  obtain ⟨-, -, ⟨-, a, a', -⟩, -, ⟨-, -, b⟩, -⟩ := Twinning.executable (Closed.opens _) ⟨Unit, fun _ => Closed.checked (fun _ => c) 0, fun _ => c.V, fun _ => Closed.chosen (fun _ => c) 0, fun _ => Unit, fun _ => s.twin n⟩
    ⟨⟨(), ownLabels c.V⟩, (), ownThree (s.twin n).contents⟩
  obtain ⟨d, e⟩ := (s.twin n).weights c.files (ownLabels c.V) (ownThree (s.twin n).contents)
  rw [← c.separated_eq] at d e
  exact ⟨⟨(), fun _ => rfl, ⟨a, a'⟩, fun log C M x π o => ClosedTwin.anyKeys kept form c.files log C M x π o ()⟩, ⟨d, fun h key C => ⟨(e h C).1 key, fun N o y => let ⟨u, v⟩ := opens_own (S := c.separated.iop.weights.scheme false c.separated.iop.drawString) (g := (ClosedTwin.reader c <| c.separated.weights ·)) c.separated.weights y
    by subst u; exact ((e h C).2 key _ o v).imp fun _ => opens_read (read := ClosedTwin.reader c)⟩⟩, b⟩

theorem complete [∀ n : Statements.Published, n.Expands] : atFiles% Earlier.publishedSameWeightsProofsAreCompleteAndHide := fun n m => by
  obtain ⟨⟨-, -, bare, -⟩, ⟨index, -⟩, -⟩ := s.verifies n
  have honest := accepts_honest bare index (by rw [r.protocol]; exact (r.closed _).weightsKey)
  revert honest; rw [s.protocol]; dsimp only; rw [r.protocol]; intro honest
  rw [if_neg m] at honest ⊢
  haveI := r.whole _ m
  obtain ⟨⟨N, plans, le⟩, -⟩ := s.plans n; obtain ⟨some, all⟩ := s.serves n m
  have v := (s.twin n).saysServes (s.domain n) plans le
  refine ⟨⟨fun x k => ?_, fun x => ((s.widest n m).1 ▸ (s.twin n).mem_matching (s.widest n m).2 ((r.closed _).narrow false) x :), ⟨let ⟨y, k⟩ := some; ⟨_, _, under_mem k _, rfl⟩, fun w => let ⟨y, k, e⟩ := all w; ⟨y, k, congrArg (ClosedTwin.reader _) e⟩⟩⟩,
    ⟨v.1.1, fun p k => ⟨(v.1.2 p k).1, (v.1.2 p k).2, (s.twin n).opensThere _ plans p k⟩⟩, fun p k => honest p k (v.1.2 p k).2, Numbers.proofs n, v.2⟩
  have := (s.twin n).valid _ plans some x k
  rw [s.whole] at this
  exact congrArg (ClosedTwin.reader _) (funext₂ fun l y => this l y nofun)

end RealizedTwins
end Proofs
