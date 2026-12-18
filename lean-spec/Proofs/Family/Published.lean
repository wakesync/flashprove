-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.AnyKeys
import Proofs.Family.Catalog
import Proofs.Family.PlainPartly
import Proofs.Family.Rejects
import Proofs.Stated.Published

/-! The theorems on the published protocols, from those on closed descriptions. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
class Statements.Aux where files : Statements.AuxiliaryFiles
open Lean Elab Term Meta in
/-- A statement for all auxiliary files, at the given ones. -/
elab "atFiles% " c:ident : term => do
  let f ← elabTerm (← `(Statements.Aux.files)) none
  synthesizeSyntheticMVarsNoPostponing
  instantiateForall (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo c)).value! #[← instantiateMVars f]
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Family Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Pair KL.Final

namespace Closed
/-- The explicit protocol of a closed description. -/
def explicit (c : Closed) (claim : ProtocolClaim) (whole := true) : ExplicitProtocol claim := Family.explicit c.separated (bif whole then some c.prover else none) c.spec claim
abbrev claim (c : Closed) (u : ForBoth ℕ) : ProtocolClaim := ⟨c.spec.inner, c.spec.contents, c.parameters.lengths, c.bound, u⟩
variable (all : ℕ → Closed) (k : ℕ)
abbrev before := @Pair.given (intake all) (checked all k)
abbrev behind [(all k).Whole] := @Pair.proving (intake all) (proving all k)
theorem explicit_eq (claim) {whole} : (all k).explicit claim whole = Family.explicit (@SeparatedParameters.translated _ (@flashProveTranslator (intake all)) (before all k)) (bif whole then some (all k).prover else none) (all k).spec claim := by
  show _ = Family.explicit ((@Statements.translate (intake all) ((all k).files k)).under (@publishedSeparators (intake all) ((all k).files k))) _ _ _
  rw [keyed, published]; rfl

variable (c : Closed) [whole : c.Whole] (u : ForBoth ℕ)
instance : ((fun _ => c : ℕ → Closed) 0).Whole := whole
theorem saysComplete {w} : Family.Complete (c.explicit (c.claim u)) w := by
  rw [explicit_eq (fun _ => c) 0]; exact @Family.complete (intake fun _ => c) (behind (fun _ => c) 0) _ _ (covers (fun _ => c) 0) _
theorem saysHides (few : c.bound.batches ≤ 2 ^ 15) : Family.Hides (c.explicit (c.claim u)) := by
  rw [explicit_eq (fun _ => c) 0]; exact @Family.hides (intake fun _ => c) (behind (fun _ => c) 0) _ _ _ (le_min le_rfl few)
theorem saysMembers {w} : Family.Members (c.explicit (c.claim u)) w := by
  rw [explicit_eq (fun _ => c) 0]; exact @Family.members' (intake fun _ => c) (behind (fun _ => c) 0) _ _ _ _
theorem saysBatches (few : c.bound.batches ≤ 2 ^ 15) : Family.Batches (c.explicit (c.claim u)) := by
  rw [explicit_eq (fun _ => c) 0]; exact @Family.batches (intake fun _ => c) (behind (fun _ => c) 0) _ _ _ few rfl
theorem saysBatchesHide (few : c.bound.batches ≤ 2 ^ 15) : Family.BatchesHide (c.explicit (c.claim u)) := by
  rw [explicit_eq (fun _ => c) 0]; exact @Family.batchesHide (intake fun _ => c) (behind (fun _ => c) 0) _ _ _ few rfl

/-- The plans serve all but restricted length variants. -/
def Partly (c : Closed) : Prop := c.V.last ≠ 0 ∧ ∃ marks, ParsedProverDescription.ShownPartly (V := c.V) (withCommonTape <| c.prover.programs ·) marks
omit whole in
theorem Partly.behind {c : Closed} (k : c.Partly) : @Family.Partly (intake fun _ => c) (before (fun _ => c) 0) c.bound := let ⟨a, m, b⟩ := k; ⟨_, m, hasBoundPartly (fun _ => c) 0 a b⟩
omit whole in
theorem bareMembers {w} (no : ¬ w) (k : c.Partly) : Family.Members (c.explicit (c.claim u) false) w := by
  rw [explicit_eq (fun _ => c) 0]; exact @members_partly (intake fun _ => c) (before (fun _ => c) 0) _ _ _ _ k.behind _ no
omit whole in
theorem bareComplete {w} (no : ¬ w) (k : c.Partly) : Family.Complete (c.explicit (c.claim u) false) w := by
  refine ⟨⟨?_, ?_, ?_⟩, (absurd · no), fun _ ⟨_, m, _⟩ => m.elim⟩ <;> rw [explicit_eq (fun _ => c) 0]
  exacts [(@keys_made (intake fun _ => c) (before (fun _ => c) 0) ..).1, (@Proved.fewQueries (intake fun _ => c) (before (fun _ => c) 0)).2,
    @serves_partly (intake fun _ => c) (before (fun _ => c) 0) _ _ _ k.behind (covers (fun _ => c) 0)]
omit whole in
theorem bareBatches : Family.Batches (c.explicit (c.claim u) false) :=
  ⟨by rw [explicit_eq (fun _ => c) 0]; exact @forms (intake fun _ => c) (before (fun _ => c) 0) .., fun _ _ _ m => m.elim⟩
omit whole in
theorem bareHides : Family.Hides (c.explicit (c.claim u) false) ∧ Family.BatchesHide (c.explicit (c.claim u) false) := let blank : ProofStrings := ⟨⟨[], [], none, {}⟩, ⟨[], [], none, {}⟩, fun _ => false, [], []⟩
  ⟨⟨⟨Unit, fun _ => pure (((((fun _ => false), []), []), ((fun _ => false), []), []), ()), fun _ _ => none, fun _ _ => pure (⟨[], [], [], [], []⟩, ())⟩, fun _ ⟨_, m, _⟩ => m.elim⟩,
    fun _ _ => ⟨⟨Unit, fun _ => pure (((fun _ => false), blank), ()), fun _ _ => none, fun _ _ => pure ((blank, []), ())⟩, fun _ m => m.elim⟩⟩

/-- The extractors: models are read off tensors of weights. -/
def model (C : Commitment) (Q : Trace) : Option KL.Eval.LanguageModel := ((c.tensors false C Q).filter (· ∈ Set.range c.protocol.weights)).map (tensorReaders.model c.spec.resolvedText)
def constraints (C : Commitment) (Q : Trace) : Option KL.Eval.ConstraintSet := (c.tensors true C Q).map (tensorReaders.constraints c.spec.resolvedText)
omit whole in
theorem model_mem {C Q w} (m : c.protocol.weights w ∈ c.tensors false C Q) : tensorReaders.model c.spec.resolvedText (c.protocol.weights w) ∈ c.model C Q :=
  Option.mem_map_of_mem _ (Option.filter_eq_some_iff.2 ⟨m, decide_eq_true ⟨w, rfl⟩⟩)

omit whole in
theorem saysSound {w} : Family.Sound (c.explicit (c.claim u) w) c.model c.constraints := by
  letI := intake fun _ => c
  obtain ⟨_, -, all⟩ := Extra.Sharp.oldFixed
  obtain ⟨-, E, E', ⟨V, chose, more⟩, ⟨a, b, d, e, -⟩, ⟨f, g, -⟩, -⟩ := all (before (fun _ => c) 0)
  obtain rfl : c.V = V := unique (is (fun _ => c) 0) chose.is
  have mem := @model_mem c
  rw [← keyed (fun _ => c) 0] at mem
  rw [explicit_eq (fun _ => c) 0]
  simp only [errors] at a b d e
  exact sound_plain (before (fun _ => c) 0) _ _ _ _ (fun C Q => ⟨fun w m => mem ((more C Q).1 w m), fun g m => Option.mem_map_of_mem _ ((more C Q).2 g m)⟩) a b d e f g

omit whole in
theorem stable : IsStable (fun C Q => (c.model C Q, c.constraints C Q)) fixedBindingError := fun n a few => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => MeasureTheory.OuterMeasure.mono _ ?_) (Steps.stable (c.V.format false).loose (c.V.format true).loose n a few)
  rintro ⟨_, Q⟩ ⟨C, Q', x, y, z⟩
  refine ⟨C, Q', x, y, fun e => z ?_⟩
  obtain ⟨p, q⟩ := Prod.mk.inj e
  simp only [model, constraints, tensors, Extra.Sharp.tensorsUnder, p, q]

omit whole in
theorem holds {W G r} (k : c.onTensors.Holds W G r) : ∃ x, encode c.spec.resolvedText x = r ∧ classRelation.Holds c.spec.resolvedText (tensorReaders.model c.spec.resolvedText W) (tensorReaders.constraints c.spec.resolvedText G) x :=
  let ⟨a, b, x, e, v⟩ := k; ⟨x, e, (@holds_iff (intake fun _ => c) _ _ _ (passes (fun _ => c) 0) _ _ _).1 ⟨a, b, v⟩⟩

omit whole in
theorem saysMany {ι : Type} {c : ι → Closed} (kin : Kindred c) (l) : RarelyFooledRepeatedly (fun (x : Commitment × (Fin l → Commitment)) (m : Sent c) => m.accepted x.1)
    (fun x Q m y => let s := (c m.1).spec.resolvedText; let C' := m.2.2.1.strings.safeguardCommitment
      y = true ∧ ¬ ∃ M ∈ (c m.1).model x.1 Q, KL.Eval.IsMember s M ∧ m.2.1.MeetsScore s M ∧
        (C' ∈ Set.range x.2 → ∃ B ∈ (c m.1).constraints C' Q, ∃ r, encode s r = m.2.1 ∧ classRelation.Holds s M B r)) (errorForManyCommitments l) :=
  Extra.Transport.fooled Prod.fst id (fun h x m => by simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, id])
    (fun _ _ m _ => .imp_right (mt fun ⟨a, _, w, u, v⟩ => ⟨_, (c m.1).model_mem u, (Tie.served_model _).1 ((tells (c m.1)).2.2.1 w), meets v, fun named => by
      obtain ⟨-, w', g, u', o, k⟩ := a named
      rw [Option.some.inj (u'.symm.trans u)] at k
      exact ⟨_, Option.mem_map_of_mem _ o, (c m.1).holds k⟩⟩)) (soundBesideBitsCheck kin l)

omit whole in
theorem readAlike (c' : Closed) : (c.spec.part .model = c'.spec.part .model → ∀ w w', c.protocol.weights w = c'.protocol.weights w' →
      let M := tensorReaders.model c.spec.resolvedText (c.protocol.weights w); let M' := tensorReaders.model c'.spec.resolvedText (c.protocol.weights w)
      let Varies (M M' : KL.Eval.LanguageModel) := ∃ N context softmax, M = .bf16 N ∧ M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
      M = M' ∨ c.spec.proves ≠ c'.spec.proves ∧ (Varies M M' ∨ Varies M' M)) ∧
    (c.spec.part .constraints = c'.spec.part .constraints → tensorReaders.constraints c.spec.resolvedText = tensorReaders.constraints c'.spec.resolvedText) := by
  let all (n : ℕ) := if n = 0 then c else c'
  obtain ⟨a, b⟩ := @Proved.readersReadParts (intake all) (checked all 0) (checked all 1)
  refine ⟨fun e => ?_, b⟩
  have := a e
  rw [show c.protocol.toKeyed = _ from (keyed all 0).symm, show c'.protocol.toKeyed = _ from (keyed all 1).symm]
  exact this
omit whole in
theorem layouts : (∀ p : c.separated.iop.BatchLayout, ∃ i bytes, c.separated.batchLayout i bytes = some p) ∧ ∀ i bytes, ∀ p ∈ c.separated.batchLayout i bytes, c.separated.iop.indexOf p = i ∧ ∃ label, c.separated.iop.describe p = (label, bytes.getD []) := by
  obtain ⟨a, b, -⟩ := (@Proved.iopMatchesSpec (intake fun _ => c) (before (fun _ => c) 0)).2.2.1
  unfold separated
  rw [← keyed (fun _ => c) 0, show c.protocol.publishedSeparators = _ from (published (fun _ => c) 0).symm]
  exact ⟨fun p => ⟨_, (a p).2⟩, fun i x p m => ⟨b i x p m, _, Prod.ext rfl (@described (intake fun _ => c) (before (fun _ => c) 0) i x p m).1⟩⟩
end Closed

variable [Statements.Aux]
/-- What makes the boxes values of closed descriptions. -/
structure Realized where
  closed : ∀ (n : Published) [n.Expands], Closed
  whole : ∀ (n : Published) [n.Expands], n ∉ Published.restricted → (closed n).Whole
  restricted : ∀ (n : Published) [n.Expands], n ∈ Published.restricted → (closed n).Partly
  free : ∀ (n : Published) [n.Expands], hasFreeTensor ((closed n).V.variant 0)
  rejects : ∀ n : Published, ¬n.Expands → (publishedProtocols Aux.files).protocol n = .rejecting _
  idles : ∀ {last} (n : Fin (last + 1) → Published), ¬(∀ i, (n i).Expands) → (publishedProtocols Aux.files).jointProvers n = fun _ => ∅
  claim : ∀ (n : Published) [n.Expands], n.claim = (closed n).claim n.claim.commitments ∧ (closed n).bound.batches ≤ 2 ^ 15
  protocol : ∀ (n : Published) [n.Expands], (publishedProtocols Aux.files).protocol n = (closed n).explicit n.claim (n ∉ Published.restricted)
  kin : Closed.Kindred fun n : Published.Live => closed n.1
  lines : ∀ (n : Published) [n.Expands], Multiples.Lines (closed n)
  forms : ∀ (n n' : Published) [n.Expands] [n'.Expands] g, let c := closed n; let c' := closed n'; let number (n : Published) := bif g then n.claim.commitments.safeguard else n.claim.commitments.weights
    number n = number n' → commitmentForm (c.V.contents 0).schedules g = commitmentForm (c'.V.contents 0).schedules g ∧ writtenForm (c.V.contents 0) g = writtenForm (c'.V.contents 0) g ∧
      c.spec.part (bif g then .constraints else .model) = c'.spec.part (bif g then .constraints else .model)
  verifier : ∀ (n : Published) [n.Expands], let c := closed n; ∃ K : ℕ → KL.Klv.Kept,
    (∀ i : Fin (c.V.last + 1), (∃ R ∈ (c.V.variant i).ahead (), K i = KL.Klv.keptOf (c.V.contents i).schedules R) ∧ ((K i).sealed []).isSome ∧ (K i).formedOnce ∧ (c.V.variant i).RowsApart) ∧
    ∀ log i bytes key C strings requests, explicitVerifier Aux.files n log i bytes key C strings requests =
      if i ≤ c.V.last then (Closed.runKeyed (K i) log bytes key C strings requests []).1 else requests.map fun _ => false
  together : ∀ {last links} (n : Fin (last + 1) → Published) [∀ i, (n i).Expands], (List.ofFn n, links) ∈ Published.together → let all k := closed (n (.ofNat _ k))
    (∀ i, (n i).claim.commitments.weights = (n 0).claim.commitments.weights) ∧ (∀ i, n i ∉ Published.restricted) ∧
    KL.Klp.Rooms.beside (List.ofFn fun i => ((closed (n i)).line, links)) ∧
    (∀ i j, let form k := let F := (closed (n k)).V.contents 0; (writtenForm F false, partTitle F false ((closed (n k)).statement 0)); form i = form j) ∧
    (∀ i, (closed (n i)).separated.iop.weights.label = (closed (n 0)).separated.iop.weights.label) ∧
    (publishedProtocols Aux.files).jointProvers n ≍ fun secrets => {J : JointProvers fun i : Fin (last + 1) => ((@Statements.translate (Closed.intake all) ((all i).files i)).under (ownLabels (all i).V)).iop |
      ∃ J₀ ∈ @jointProvers (Closed.intake all) last (fun i => ((all i).files i, (all i).prover)) secrets, J = { J₀ with provers i := (J₀.provers i).under (ownLabels (all i).V) }}

theorem keptBy (n : Published) [n.Expands] : let c := (n.built Aux.files).closed; ∃ K : ℕ → KL.Klv.Kept,
    (∀ i : Fin (c.V.last + 1), (∃ R ∈ (c.V.variant i).ahead (), K i = KL.Klv.keptOf (c.V.contents i).schedules R) ∧ ((K i).sealed []).isSome ∧ (K i).formedOnce ∧ (c.V.variant i).RowsApart) ∧
    ∀ log i bytes key C strings requests bySlot, Readable.verifierOf n.rooms.2 Aux.files.circuits log i bytes key C strings requests bySlot =
      if i ≤ c.V.last then Closed.runKeyed (K i) log bytes key C strings requests bySlot else (requests.map fun _ => false, bySlot.map fun _ => false) := by
  rw [n.rooms_eq]; exact (n.built _).verifier
def realized : Realized where
  closed n := (n.built Aux.files).closed
  whole n _ m := (n.built _).whole (n.kind.1 m)
  restricted n _ m := ((n.kind.2 m).shown (n.built _)).imp_right (⟨_, ·⟩)
  free n _ := ((n.built _).tied 0).free.2
  rejects _ no := dif_neg no
  idles _ no := dif_neg no
  claim n _ := by rw [Closed.claim, (n.built _).bound]; exact n.claimed
  protocol n x := (dif_pos x).trans <| (n.protocol_eq ..).trans ((n.built _).protocol (congrArg (·.spec) n.claimed.1))
  kin := (Published.catalog.some _ (part := []) nofun).kin (fun n : Published.Live => n.1.built _) (fun n => (n.1.family.formed n.2.keys ..).1.1) (fun n n' => n.1.rules n'.1 _)
    fun n n' _ _ e => n.1.repeats n'.1 e.1 _ _ _ _ _ e.2
  lines n x := (n.family.formed x.keys ..).2.1
  forms n n' x x' := (Published.catalog.some _ (part := []) nofun).forms (fun n : Published.Live => n.1.built _) ⟨n, x⟩ ⟨n', x'⟩
  verifier n _ := let ⟨K, a, k⟩ := keptBy n; ⟨K, a, fun log i b key C s r => (congrArg Prod.fst (k log i b key C s r [])).trans (apply_ite Prod.fst ..)⟩
  together n x m := have k := (Published.catalog.some _ (List.forall_mem_singleton.2 (by rw [List.map_ofFn]; exact m))).together (fun n : Published.Live => n.1.built Aux.files) (fun i => ⟨n i, x i⟩) (.head _)
    ⟨k.1, fun i => Published.unrestricted _ m _ (List.mem_ofFn.2 ⟨i, rfl⟩), k.2.1, k.2.2.1, k.2.2.2, (heq_of_eq (dif_pos x)).trans (Readable.jointOf_heq _ (fun i => (n i).iop_eq Aux.files) id)⟩
/-- The extractors find nothing for a name that rejects. -/
def Realized.model (r : Realized) (n : Published) := if _ : n.Expands then (r.closed n).model else fun _ _ => none
def Realized.constraints (r : Realized) (n : Published) := if _ : n.Expands then (r.closed n).constraints else fun _ _ => none

omit [Aux] in
/-- The extractors read no auxiliary file. -/
theorem uniform (a b : Aux) : @Realized.model a (@realized a) = @Realized.model b (@realized b) ∧ @Realized.constraints a (@realized a) = @Realized.constraints b (@realized b) := by
  have k {c c' : Closed} (e : c.tensors = c'.tensors ∧ Set.range c.protocol.weights = Set.range c'.protocol.weights) (s : c.spec = c'.spec) : c.model = c'.model ∧ c.constraints = c'.constraints := by
    unfold Closed.model Closed.constraints; rw [e.1, e.2, s]; exact ⟨rfl, rfl⟩
  have e (n : Published) (x : n.Expands) := k (c := (n.built a.files).closed) (c' := (n.built b.files).closed) ((n.built _).uniform _ ((n.family.formed x.keys ..).1.2.trans (n.family.formed x.keys ..).1.2.symm)) (Eq.refl n.family.spec)
  exact ⟨funext fun n => congrArg (dite _ · _) (funext (e n · |>.1)), funext fun n => congrArg (dite _ · _) (funext (e n · |>.2))⟩
omit [Aux] in
theorem uniformly {φ : _ → _ → AuxiliaryFiles → Prop} (k : ∀ [Aux] (r : Realized), φ r.model r.constraints Aux.files) : ∃ E E', ∀ files, φ E E' files :=
  ⟨_, _, fun files => let e := uniform ⟨files⟩ ⟨fun _ => none⟩; e.1 ▸ e.2 ▸ @k ⟨files⟩ (@realized ⟨files⟩)⟩

namespace Realized
variable (r : Realized)
include r
theorem found (n : Published) [x : n.Expands] : r.model n = (r.closed n).model ∧ r.constraints n = (r.closed n).constraints := ⟨dif_pos x, dif_pos x⟩
theorem live {n} (x : ((publishedProtocols Aux.files).protocol n).iop.Proof) : n.Expands := by_contra fun no => by rw [r.rejects n no] at x; exact x.1.elim
/-- What also holds of a protocol that rejects needs no run. -/
theorem net {φ : ∀ {claim}, ExplicitProtocol claim → Prop} (n : Published) (no : φ (.rejecting n.claim)) (k : ∀ [n.Expands], φ ((publishedProtocols Aux.files).protocol n)) : φ ((publishedProtocols Aux.files).protocol n) :=
  if x : n.Expands then k else r.rejects n x ▸ no
theorem nets {last} {n : Fin (last + 1) → Published} {ψ : _ → Prop} (no : ψ fun _ => ∅) (k : ∀ [∀ i, (n i).Expands], ψ ((publishedProtocols Aux.files).jointProvers n)) : ψ ((publishedProtocols Aux.files).jointProvers n) :=
  if x : ∀ i, (n i).Expands then k else r.idles n x ▸ no
theorem extracts {φ : ∀ {claim}, ExplicitProtocol claim → _ → _ → Prop} (n : Published) (no : ∀ {E E'}, φ (.rejecting n.claim) E E')
    (k : ∀ [n.Expands] u w, let c := r.closed n; φ (c.explicit (c.claim u) w) c.model c.constraints) : φ ((publishedProtocols Aux.files).protocol n) (r.model n) (r.constraints n) := r.net (φ := (φ · _ _)) n no <| by
  intro; rw [(r.found n).1, (r.found n).2, r.protocol]; clear no; generalize n.claim.commitments = u, (r.claim n).1 = e; generalize n.claim = x at e; subst e; exact k ..
/-- The names that expand, as closed descriptions. -/
theorem lives {ψ : (∀ n : Published.Live, ExplicitProtocol n.1.claim) → _ → _ → _ → Prop} (k : let c (n : Published.Live) := r.closed n.1
    ψ (fun n => (c n).explicit n.1.claim (n.1 ∉ Published.restricted)) (c · |>.model) (c · |>.constraints) (c · |>.spec.resolvedText)) :
    ψ (fun n => (publishedProtocols Aux.files).protocol n.1) (fun n : Published.Live => r.model n.1) (fun n : Published.Live => r.constraints n.1) fun n : Published.Live => n.1.claim.spec := by
  rw [funext fun n : Published.Live => r.protocol n.1, funext fun n : Published.Live => (r.found n.1).1, funext fun n : Published.Live => (r.found n.1).2,
    funext fun n : Published.Live => congrArg ProtocolClaim.spec (r.claim n.1).1]; exact k
theorem each {φ : ∀ {claim}, ExplicitProtocol claim → Prop} (n : Published) [n.Expands] (k : ∀ (c : Closed) [c.Whole] u, c.bound.batches ≤ 2 ^ 15 → φ (c.explicit (c.claim u)))
    (k' : n ∈ Published.restricted → ∀ (c : Closed) u, c.Partly → φ (c.explicit (c.claim u) false)) : φ ((publishedProtocols Aux.files).protocol n) := by
  rw [r.protocol]
  generalize n.claim.commitments = u, (r.claim n).1 = e; generalize n.claim = x at e; subst e
  by_cases m : n ∈ Published.restricted
  · rw [decide_eq_false (not_not.2 m)]; exact k' m _ _ (r.restricted n m)
  · rw [decide_eq_true m]; exact @k _ (r.whole n m) _ (r.claim n).2
theorem laid (n : Published) [n.Expands] : Multiples.Laid (r.closed n) := by
  let c := r.closed n; letI := Closed.intake fun _ => c; have is := Closed.is (fun _ => c) 0
  by_cases m : n ∈ Published.restricted
  · obtain ⟨_, _, k⟩ := (r.restricted n m).behind
    exact ⟨r.free n, (Further.extended (extended _ _ k) _ is).1, ⟨(c.bareMembers ⟨0, 0⟩ not_false (r.restricted n m)).2.2.1.some.2⟩⟩
  haveI := r.whole n m
  exact ⟨r.free n, (Further.laid_of_plans (Closed.passes (fun _ => c) 0) is (Closed.proving (fun _ => c) 0).proverPasses).1, ⟨(c.saysMembers ⟨0, 0⟩ (w := False)).2.2.1.some.2⟩⟩

theorem one (n) : Family.Sound ((publishedProtocols Aux.files).protocol n) (r.model n) (r.constraints n) := r.extracts (φ := Family.Sound) n Rejects.sound fun _ _ => Closed.saysSound ..
theorem many : (publishedProtocols Aux.files).SoundForManyProofs r.model r.constraints errorForManyCommitments := fun l =>
  repeatedly' (fun m => ⟨⟨m.1, r.live m.2.2.1⟩, m.2⟩) (r.lives (ψ := fun P E E' s => RarelyFooledRepeatedly
    (fun (x : Commitment × (Fin l → Commitment)) (m : Σ n, ProofRequest × (P n).iop.Proof × Bytes) => decides ((P m.1).iop.checkAll x.1 m.2.2.1.strings.safeguardCommitment m.2.1 m.2.2.1 m.2.2.2))
    (fun x Q m y => let s := s m.1; let C' := m.2.2.1.strings.safeguardCommitment; y = true ∧ ¬ ∃ M ∈ E m.1 x.1 Q, KL.Eval.IsMember s M ∧ m.2.1.MeetsScore s M ∧
      (C' ∈ Set.range x.2 → ∃ B ∈ E' m.1 C' Q, ∃ r, encode s r = m.2.1 ∧ classRelation.Holds s M B r)) (errorForManyCommitments l)) (Closed.saysMany r.kin l))
    (fun ⟨_, _⟩ ⟨_, _, _, _⟩ => rfl) fun ⟨_, _⟩ _ ⟨_, _, _, _⟩ => rfl
theorem proves (n : Published) [n.Expands] : n.claim.definition.proves = (r.closed n).spec.proves := congrArg (·.definition.proves) (r.claim n).1

theorem binds : (publishedProtocols Aux.files).BindAndAreSound r.model r.constraints := by
  refine ⟨r.one, r.many, fun n => ?_, fun n n' C Q => ?_⟩ <;> unfold model constraints
  · split; exacts [Closed.stable _, Rejects.stable]
  by_cases x : n.Expands; swap; · simp only [dif_neg x]; exact ⟨fun _ _ m => (nomatch m), fun _ _ m => nomatch m⟩
  by_cases x' : n'.Expands; swap; · simp only [dif_neg x']; exact ⟨fun _ _ _ _ m => (nomatch m), fun _ _ _ _ m => nomatch m⟩
  rw [dif_pos x, dif_pos x, dif_pos x', dif_pos x']
  refine ⟨fun e M m M' m' => ?_, fun e B m B' m' => ?_⟩
  · obtain ⟨a, b, p⟩ := r.forms n n' false e
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨_, u', rfl⟩ := Option.map_eq_some_iff.1 m'
    obtain ⟨u, x⟩ := Option.filter_eq_some_iff.1 u
    obtain ⟨u', x'⟩ := Option.filter_eq_some_iff.1 u'
    obtain ⟨w, rfl⟩ := of_decide_eq_true x
    obtain ⟨w', rfl⟩ := of_decide_eq_true x'
    rw [← Closed.oneExtractor false a b] at u'
    have z := Option.some.inj (u.symm.trans u')
    rw [← z, r.proves, r.proves]; exact (Closed.readAlike _ _).1 p w w' z
  · obtain ⟨a, b, p⟩ := r.forms n n' true e
    obtain ⟨G, u, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨G', u', rfl⟩ := Option.map_eq_some_iff.1 m'
    rw [← Closed.oneExtractor true a b] at u'
    rw [Option.some.inj (u.symm.trans u'), (Closed.readAlike _ _).2 p]

theorem verifies [∀ n : Statements.Published, n.Expands] : atFiles% Statements.Stated.publishedVerifiersAreTheVerifiers := fun n => by
  obtain ⟨K, kept, e⟩ := r.verifier n
  rw [r.protocol]
  exact ⟨(r.closed n).separated.batchLayout, (r.closed n).layouts, fun log i bytes key C strings requests => (e ..).trans (Closed.anyKeysAll kept ..)⟩

/-- A property of one protocol, from accepted descriptions with and without provers. -/
theorem checked {φ : ∀ {claim}, ExplicitProtocol claim → Prop} (n : Published) [n.Expands]
    (k : ∀ [Intake] (pp : Proving) u, pp.bound.batches ≤ 2 ^ 15 → φ (plain pp pp.parameters.lengths pp.bound u))
    (k' : n ∈ Published.restricted → ∀ [Intake] (pp : Given) b u, Family.Partly pp b → φ (bareOf pp none pp.parameters.lengths b u)) : φ ((publishedProtocols Aux.files).protocol n) :=
  r.each n (fun c _ u few => by rw [Closed.explicit_eq (fun _ => c) 0]; exact @k (Closed.intake fun _ => c) (Closed.behind (fun _ => c) 0) u few) fun m c u p => by
    rw [Closed.explicit_eq (fun _ => c) 0]; exact @k' m (Closed.intake fun _ => c) (Closed.before (fun _ => c) 0) _ u p.behind

/-- A property of protocols that run together, from co-committed batch provers. -/
theorem jointly {last links} {ψ : ∀ {claim : Fin (last + 1) → ProtocolClaim} (X : ∀ i, ExplicitProtocol (claim i)), (Set (∀ i, (X i).iop.Secrets) → Set (JointProvers fun i => (X i).iop)) → Prop}
    (n : Fin (last + 1) → Published) [∀ i, (n i).Expands] (chosen : Fin (last + 1) → ChosenProofBound) (m : (List.ofFn n, links) ∈ Published.together) (allowed : ∀ i, (n i).claim.bound.Covers (chosen i) ∧ (chosen i).links = links)
    (k : ∀ [Intake] (member : Fin (last + 1) → Proving) (covered : ∀ i, (member i).bound.Covers (chosen i) ∧ (chosen i).batches ≤ 2 ^ 15) passes oneLabel (u : Fin (last + 1) → ForBoth ℕ), (∀ i j, (member i).spec.part .model = (member j).spec.part .model) →
      let z : SharedParameters flashProveChecker flashProveTranslator := ⟨last, fun i => ⟨member i, chosen i, covered i⟩, passes, oneLabel⟩
      ψ (fun i => plain (member i) (member i).parameters.lengths (member i).bound (u i)) z.provers) :
    ψ (fun i => (publishedProtocols Aux.files).protocol (n i)) ((publishedProtocols Aux.files).jointProvers n) := by
  have cast {claim claim' : Fin (last + 1) → ProtocolClaim} {X : ∀ i, ExplicitProtocol (claim i)} {X' : ∀ i, ExplicitProtocol (claim' i)} {J J'}
      (a : claim = claim') (b : X ≍ X') (c : J ≍ J') (k : ψ X' J') : ψ X J := by
    subst a; cases b; cases c; exact k
  obtain ⟨numbers, free, tails, same, label, joint⟩ := r.together n m
  let all k := r.closed (n (.ofNat _ k))
  letI := Closed.intake all
  have back (i : Fin (last + 1)) : all i = r.closed (n i) := congrArg (fun i => r.closed (n i)) (Fin.ofNat_val_eq_self i)
  haveI (i : ℕ) : (all i).Whole := r.whole _ (free _)
  have lab (i : Fin (last + 1)) : (Closed.behind all i).iop.weights.label = (r.closed (n i)).separated.iop.weights.label := by
    rw [← back]; exact (congrArg (·.iop.weights.label) (Closed.explicit_eq all i (n i).claim (whole := true))).symm
  refine cast (funext fun i => ((r.claim _).1.trans (back i ▸ rfl))) ?_ (joint.trans ?_) (k (fun i => Closed.behind all i)
    (fun i => have c : (all i).bound.Covers (chosen i) := by rw [back, show (r.closed (n i)).bound = _ from (congrArg (·.bound) (r.claim (n i)).1).symm]; exact (allowed i).1
      ⟨c, c.2.trans (back i ▸ (r.claim _).2)⟩) ?_ (fun i => (lab i).trans ((label i).trans (lab 0).symm)) (fun i => (n i).claim.commitments)
    fun i j => (r.forms _ _ false ((numbers _).trans (numbers _).symm)).2.2)
  rotate_right
  · have := Closed.shares all (List.ofFn fun i : Fin (last + 1) => (i, links)) (by simpa only [List.map_ofFn, Function.comp_def, back] using tails) fun x a y b => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 a; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 b
      have e (i : Fin (last + 1)) := congrArg (fun c : Closed => let F := c.V.contents 0; (writtenForm F false, partTitle F false (c.statement 0))) (back i)
      exact (e i).trans ((same i j).trans (e j).symm)
    rw [List.map_ofFn] at this
    simp only [(allowed _).2]; exact this
  · refine Function.hfunext rfl fun i _ e => ?_
    cases e
    rw [r.protocol, decide_eq_true (free i)]; generalize (n i).claim.commitments = u, (r.claim (n i)).1 = e; generalize (n i).claim = x at e; subst e
    rw [← back, Closed.explicit_eq all i]; rfl
  · have e : (fun i : Fin (last + 1) => ownLabels (all i).V) = fun i : Fin (last + 1) => publishedSeparators ((all i).files i) := funext fun i => (Closed.published all i).symm
    exact congr_arg_heq (fun x : Fin (last + 1) → DomainSeparators => fun secrets => {J : JointProvers fun i : Fin (last + 1) => ((Statements.translate ((all i).files i)).under (x i)).iop |
      ∃ J₀ ∈ jointProvers (fun i : Fin (last + 1) => ((all i).files i, (all i).prover)) secrets, J = { J₀ with provers i := (J₀.provers i).under (x i) }}) e

theorem shares [∀ n : Statements.Published, n.Expands] : atFiles% Statements.Stated.publishedBatchProversShareWeights := fun n chosen ⟨_, m, allowed⟩ =>
  ⟨(r.together n m).1, r.jointly (ψ := (Family.Joint · · chosen)) n chosen m (fun i => (allowed i).symm) fun _ _ _ _ u _ => by intro z; exact Family.joint z _ _ u⟩
end Realized
end Proofs

open Proofs
theorem Bridged.publishedVerifiersAreTheVerifiers [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedVerifiersAreTheVerifiers := fun files => letI : Statements.Aux := ⟨files⟩; realized.verifies
theorem Bridged.publishedBatchProversAreComplete [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedBatchProversAreComplete := fun files => letI : Statements.Aux := ⟨files⟩; fun n => realized.each (φ := Family.Batches) n (fun c _ => c.saysBatches) fun _ c u _ => c.bareBatches u
theorem Bridged.publishedBatchProversHideOthers : delta% Statements.Stated.publishedBatchProversHideOthers := fun files => letI : Statements.Aux := ⟨files⟩; fun n => realized.net (φ := Family.BatchesHide) n
  (fun _ _ => ⟨Rejects.idle Rejects.nothing (.empty, []), nofun⟩) <| realized.each (φ := Family.BatchesHide) n (fun c _ => c.saysBatchesHide) fun _ c u _ => (c.bareHides u).2
theorem Bridged.publishedBatchProversShareWeights [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedBatchProversShareWeights := fun files => letI : Statements.Aux := ⟨files⟩; realized.shares
