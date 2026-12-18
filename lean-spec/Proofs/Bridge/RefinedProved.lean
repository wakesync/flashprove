-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Protocols
import Proofs.Bridge.Batches
import Proofs.Bridge.Stated.Refined
import Proofs.Family.Expand
import Proofs.Family.PublishedGames
import Proofs.Family.PublishedGamesSlots
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
open Statements Statements.Bridge Proofs Proofs.Family
/-- Many proofs under one protocol and two commitments. -/
def Proofs.Family.ManyForOne {claim} (P : ExplicitProtocol claim) (E : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
  RarelyFooledRepeatedly (fun (C : Commitment × Commitment) (x : ProofRequest × P.iop.Proof × Bytes) => decides (P.iop.checkAll C.1 C.2 x.1 x.2.1 x.2.2))
    (fun C Q x passes => passes = true ∧ ¬ ∃ M ∈ E C.1 Q, ∃ B ∈ E' C.2 Q, ∃ y, encode claim.spec y = x.1 ∧ classRelation.Holds claim.spec M B y) fun n k => knowledgeErrorForOneProtocol n 0 k
theorem Proofs.Family.manyForOne_of {claim D} {I : KeyedIOP D} {on s E E' Wrong} {b : ℝ≥0∞ → ℕ → ℝ≥0∞} (e : b = fun (j : ℝ≥0∞) (m : ℕ) => j * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250)
    (k : RarelyFooledRepeatedly (fun (C : Commitment × Commitment) (x : ProofRequest × I.iop.Proof × Bytes) => decides (I.iop.checkAll C.1 C.2 x.1 x.2.1 x.2.2)) Wrong
      fun n k => n / 2 ^ 128 + k * (47 / 2 ^ 125) + b 16 (n + 2 ^ 49 * k) + setupError)
    (le : ∀ C Q x y, (y = true ∧ ¬ ∃ M ∈ E C.1 Q, ∃ B ∈ E' C.2 Q, ∃ y, encode claim.spec y = x.1 ∧ classRelation.Holds claim.spec M B y) → Wrong C Q x y) : ManyForOne (explicit I on s claim) E E' := fun a a' j A => by
  refine (Closed.repeatedly_of k le a a' j A).trans_eq ?_
  simp only [e, knowledgeErrorForOneProtocol, setupError, div_eq_mul_inv]; push_cast; ring
attribute [local irreducible] RarelyFooledRepeatedly ManyForOne in
theorem Proofs.Closed.manyForOne (c : Closed) (u w) : ManyForOne (c.explicit (c.claim u) w) c.model c.constraints :=
  manyForOne_of (I := c.separated) rfl c.bindsAndIsSound.2 fun _ _ _ _ => .imp_right (mt fun ⟨w, g, a, b, z, _⟩ => ⟨_, c.model_mem a, _, Option.mem_map_of_mem _ b, c.holds z⟩)
attribute [local irreducible] Prob in
theorem Statements.Bridge.manyForOne_new {claim} {P : ExplicitProtocol claim} {s E E'} (e : s = claim.spec) (k : ManyForOne P E E') {tC tP j}
    (A : Surface.StatefulAdversary Unit (Commitment × Commitment) tC (Surface.BoundedAdaptive tP j (ProofRequest × P.iop.slim.Proof × Surface.SlotProof) Bool)) : Prob (do
      let (c, tr) ← (A.firstStage ()).val.withTrace
      let l ← (A.secondStage c.2).val.submissions fun x => decides (P.iop.slim.checkAll c.1.1 c.1.2 x.1 x.2.1 x.2.2)
      pure (∃ r rest, ((r, rest), true) ∈ l ∧ ¬ ∃ M ∈ E c.1.1 tr, ∃ B ∈ E' c.1.2 tr, ∃ y, encode s y = r ∧ (Surface.classRelation s).Holds M B y)) {won | won} ≤ knowledgeErrorForOneProtocol tC tP j := by
  subst e
  let W (c : Commitment × Commitment) (tr : Trace) (r : ProofRequest) (y : Bool) := y = true ∧ ¬ ∃ M ∈ E c.1 tr, ∃ B ∈ E' c.2 tr, ∃ y, encode claim.spec y = r ∧ classRelation.Holds claim.spec M B y
  let m (D : Commitment) (x : ProofRequest × P.iop.slim.Proof × Surface.SlotProof) : ProofRequest × P.iop.Proof × Bytes := (x.1, oldProof (x.2.1.old D x.2.2.1), x.2.2.2)
  have := Games2.ofRepeatedly k (tC := tC) (tP := tP) (j := j) ⟨Commitment × A.State, fun u => Games2.mapB (fun x => (x.1, x.1.2, x.2)) (A.firstStage u),
    fun s => ⟨(A.secondStage s.2).1.old (m s.1), (bound_old _).2 (A.secondStage s.2).2⟩⟩ id (game := fun y => ((A.secondStage y.1.2.2).1.old (m y.1.2.1)).run (fun x => decides (P.iop.checkAll y.1.1.1 y.1.1.2 x.1 x.2.1 x.2.2)) >>= fun l => pure (∃ x ∈ l, W y.1.1 y.2 x.1.1 x.2)) (fun c tr l => ∃ x ∈ l, W c tr x.1.1 x.2) (fun _ _ _ => rfl) fun _ _ _ => .rfl
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) this
  dsimp only [Games2.mapB]; rw [Games2.log_map, bind_map_left]
  refine bind_congr fun (((C, C'), st), tr) => ?_
  dsimp only [Prod.map, id]; rw [run_old, bind_map_left]
  refine congrArg₂ _ (congrArg (Surface.AdaptiveAdversary.submissions · _) (funext fun (_, _, _, _) => congrArg decides (all_old ..))) (funext fun l => congrArg pure (propext ?_))
  simp only [List.mem_map, exists_exists_and_eq_and]
  exact ⟨fun ⟨_, _, m, u⟩ => ⟨_, m, rfl, u⟩, fun ⟨((_, _), _), m, rfl, u⟩ => ⟨_, _, m, u⟩⟩
theorem Bridge.publishedWeightsAreInteroperable : delta% Surface.New.publishedWeightsAreInteroperable := by
  obtain ⟨E, E', k⟩ := uniformly (φ := fun E E' files => (publishedProtocols files).AreBindingAndSound E E' ∧ ∀ n, ManyForOne ((publishedProtocols files).protocol n) (E n) (E' n))
    fun r => ⟨r.bindsBatches, fun n => r.extracts (φ := ManyForOne) n (Rejects.repeatedly fun _ m => m.2.1.1.elim) fun u w => Closed.manyForOne _ u w⟩
  exact ⟨PublishedExtractors.new ⟨E, E'⟩, fun files => ⟨refined_iff.1 (Games2.published (k files).1).symm, fun n _ _ _ A => manyForOne_new n.spec_eq ((k files).2 n.old) A⟩⟩
theorem Statements.Bridge.batch_run {P : HolographicProtocol} {V V' : P.Secrets → ProofRequest → Prop} (e : V = V') {H : HonestProvers P} {j b h keys x pub steps} (run : (pub, steps) ∈ (P.slim.batchProver₁ V (H.slim j) b).possibleRuns h keys x) :
    ∃ t k, ∃ session : (P.batchProver V' H b.chosen .univ).Session t k, session.secrets = ⟨x, trivial⟩ ∧ ∃ view ∈ ((session.real (oldKeys keys)).run h).support, view.key = pub ∧ view.proofs = steps := by
  subst e
  have k {Z Z' : Surface.StatefulProver P.slim.Keys Statements.Publication (DisclosedStep P) Statements.StepAnswer} (e : Z = Z') {y y'} (u : HEq y y') : Z.possibleRuns h keys y = Z'.possibleRuns h keys y' := by subst e; cases u; rfl
  rw [k (batchProver_eq V H j b) (y' := x) .rfl, runs_onSecrets] at run
  exact runs_pull.1 run
attribute [local irreducible] explicitVerifier explicitSlotVerifier publishedProtocols in
theorem Bridge.explicitVerifiersAcceptHonestProofs : delta% Surface.New.explicitVerifiersAcceptHonestProofs := by
  rintro files n P keys b covers _ ⟨x, m, rfl⟩ secrets C C' first steps run p disclosed D strings parts step
  obtain ⟨t, k, session, -, view, v, key, e⟩ := batch_run (j := x.join) (isValid_eq n.spec_eq) ((Surface.batchProver_sim ..).runs.2 ⟨_, _, run, rfl, rfl⟩)
  replace step : (some (p, disclosed), strings.old D, parts) ∈ view.proofs := e ▸ List.mem_map.2 ⟨_, step, rfl⟩
  clear e
  obtain ⟨-, named, each⟩ := ((Bridged.publishedBatchProversAreComplete files n.old).2 _ (n.covers_iff.1 covers) x m _ _ ((keys_mem generateKeys_eq).2 rfl) t k session view v).2 _ _ _ step
  rw [key] at named each; obtain rfl : D = C' := named
  obtain ⟨⟨read, ⟨onto, own⟩, e⟩, -⟩ := Bridged.explicitSlotVerifiersDecideAsCompiled files n.old
  obtain ⟨i, bytes, r⟩ := onto p; obtain rfl := (own i bytes p r).1
  have all {α β γ} {R : α × β → γ → Prop} {l l'} (k : List.Forall₂ R l l') {t : β × γ → Bool} (yes : ∀ x y, R x y → t (x.2, y) = true) : (l.unzip.2.zip l').map t = .replicate l.length true := by
    induction k with
    | nil => rfl
    | cons a _ ih => simp only [List.unzip_cons, List.zip_cons_cons, List.map_cons, List.length_cons, List.replicate_succ, ih, yes _ _ a]
  refine ⟨bytes, (e false _ bytes _ C (strings.old D) _ []).2.trans (Prod.ext ?_ rfl)⟩
  erw [r]; exact all each fun ⟨_, _⟩ ⟨_, _⟩ ok => ok.2
