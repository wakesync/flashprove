-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.TwinsBoxes
import Proofs.Bridge.Once
import Proofs.Bridge.Middle.Twins
/-! Same-weights protocols of the page, from those that the proofs use. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {T : ExplicitSameWeights}
@[reducible] def ExplicitSameWeights.oldProof (π : T.slim.Proof₁) : T.iop.BatchLayout × ProofRequest × ProofStrings × Bytes := (π.layout, π.request, π.strings, π.opening)
@[reducible] def ExplicitSameWeights.newProof (π : T.iop.BatchLayout × ProofRequest × ProofStrings × Bytes) : T.slim.Proof₁ := ⟨π.1, π.2.1, π.2.2.1, π.2.2.2⟩
namespace Bridge
theorem accepts₁_eq (C M π) : T.slim.accepts₁ C M π = T.accepts C M (T.oldProof π) := congrArg decides (checkAll_eq ..)
theorem accepts_eq (C M π) : T.slim.accepts C M π = T.accepts C M (T.oldProof (π.old M)) := (Surface.accepts_old ..).symm.trans (accepts₁_eq ..)
theorem checkAll_slim {P : HolographicProtocol} (C C' r π s o) : P.slim.checkAll C C' r π (s, o) = P.checkAll C C' r (oldProof (π.old C' s)) o := (Surface.checkAll_old ..).symm.trans (checkAll_eq ..)
/-- Games against a verifier, with submissions in two forms. -/
theorem submitted_iff {Cs Cs₀ M M₀ : Type} (c : Cs ≃ Cs₀) (m : M ≃ M₀) {v : Cs → M → DeterministicAlgorithm Bool} {v₀ : Cs₀ → M₀ → DeterministicAlgorithm Bool} {Bad : Cs → Trace → M → Prop} {Bad₀ : Cs₀ → Trace → M₀ → Prop} {ε : ℕ → ℕ → ℕ → ℝ≥0∞}
    (hv : ∀ C x, v C x = v₀ (c C) (m x)) (hb : ∀ C tr x, Bad C tr x ↔ Bad₀ (c C) tr (m x)) :
    (∀ tC tP k (A : StatefulAdversary Unit Cs₀ tC (BoundedAdaptive tP k M₀ Bool)), Prob (do
        let y ← (A.committer ()).val.withTrace
        let l ← (A.prover y.1.2).val.run (v₀ y.1.1)
        pure (∃ x, (x, true) ∈ l ∧ Bad₀ y.1.1 y.2 x)) {won | won} ≤ ε tC tP k) ↔
    ∀ tC tP k (A : Surface.StatefulAdversary Unit Cs tC (Surface.BoundedAdaptive tP k M Bool)), Prob (do
        let y ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage y.1.2).val.submissions (v y.1.1)
        pure (∃ x, (x, true) ∈ l ∧ Bad y.1.1 y.2 x)) {won | won} ≤ ε tC tP k := by
  have bound {α β} (f : α → β) {t} (a : Bounded t α) : (f <$> a.1).QueryBound t := (Proofs.Games.queryBound_map ..).2 a.2
  refine forall₃_congr fun tC tP k => ⟨fun h A => ?_, fun h A => ?_⟩
  · refine le_of_eq_of_le (congrArg (Prob · _) ?_) (h ⟨_, fun _ => ⟨_, bound (Prod.map c id) (A.firstStage ())⟩, fun s => ⟨(A.secondStage s).1.old m, (bound_old m).2 (A.secondStage s).2⟩⟩)
    simp only [trace_map, bind_map_left, run_old]
    refine bind_congr fun y => ?_
    rw [show v y.1.1 = v₀ (c y.1.1) ∘ m from funext (hv _)]
    refine bind_congr fun l => congrArg pure (propext ⟨fun ⟨x, a, b⟩ => ⟨m x, List.mem_map_of_mem (f := Prod.map m id) a, (hb ..).1 b⟩, fun ⟨x, a, b⟩ => ?_⟩)
    obtain ⟨⟨x, _⟩, a, ⟨⟩⟩ := List.mem_map.1 a; exact ⟨x, a, (hb ..).2 b⟩
  · refine le_of_eq_of_le (congrArg (Prob · _) ?_) (h ⟨_, fun _ => ⟨_, bound (Prod.map c.symm id) (A.committer ())⟩, fun s => ⟨(A.prover s).1.new m.symm, (bound_new m.symm).2 (A.prover s).2⟩⟩)
    simp only [trace_map, bind_map_left, submissions_new]
    refine bind_congr fun y => ?_
    rw [show v₀ y.1.1 = v (c.symm y.1.1) ∘ m.symm from funext fun x => by simp [hv]]
    refine bind_congr fun l => congrArg pure (propext ⟨fun ⟨x, a, b⟩ => ⟨m.symm x, List.mem_map_of_mem (f := Prod.map m.symm id) a, (hb ..).2 (by simpa using b)⟩, fun ⟨x, a, b⟩ => ?_⟩)
    obtain ⟨⟨x, _⟩, a, ⟨⟩⟩ := List.mem_map.1 a; exact ⟨x, a, by simpa using (hb ..).1 b⟩
def twinProofs : T.slim.Proof₁ ≃ T.iop.BatchLayout × ProofRequest × ProofStrings × Bytes := ⟨T.oldProof, T.newProof, fun _ => rfl, fun _ => rfl⟩
attribute [local irreducible] Prob decides in
theorem twinSound_iff {E X ε} : T.KnowledgeSound E X ε ↔ T.slim.IsKnowledgeSound E X ε :=
  Iff.trans (b := T.slim.IsKnowledgeSound₁ E X ε) (submitted_iff (.refl (Commitment × Commitment)) twinProofs (v := fun C => T.slim.accepts₁ C.1 C.2) (v₀ := fun C => T.accepts C.1 C.2) (Bad := fun C tr _ => ¬ ∃ M ∈ X C.2 tr, M ∈ E C.1 tr) (Bad₀ := fun C tr _ => ¬ ∃ M ∈ X C.2 tr, M ∈ E C.1 tr) (fun _ _ => accepts₁_eq ..) fun _ _ _ => .rfl) Surface.twinSound_new
@[reducible] def twinKeying (T : ExplicitSameWeights) : T.batchArgument.Keying := keyingWith (R := equalModels) () T.model T.reference id fun _ b => b = [some emptyRequest]
theorem twinFits : (twinKeying T).Fits := fitsWith ..
theorem twinArgument_eq : T.slim.argument = (twinKeying T).argument := rfl
/-- The prover that the proofs use. -/
def twinProver (x : JoiningProvers T.iop) : T.batchArgument.Prover :=
  { T.iop.argumentProver (R := equalModels) (spec := ()) (model := T.model) (constraints := T.reference) (request := id) x.provers x.join with
    InDomain w m := (w, m) ∈ T.domain
    renew state := let empty := ((0, []), []); pure ((empty, empty), state) }
abbrev twinSteps (x : JoiningProvers T.iop) : Steps ((twinProver x).new (twinKeying T)) := { T.slim.argumentProver (x.provers.slim x.join) with }
theorem twinProver_eq (x : JoiningProvers T.iop) : T.slim.argumentProver (x.provers.slim x.join) = (twinSteps x).prover := rfl
def twinSame {x : JoiningProvers T.iop} (o : Once x.provers) : (twinSteps x).Same :=
  let c := same (R := equalModels) (H := x.provers) (j := x.join) () T.model T.reference id
  ⟨c.σ, fun _ => rfl, c.prove, fun b h k ⟨(w, g), _⟩ => c.start b h k ⟨(w, g), trivial⟩, c.row⟩
theorem twin_bound {x : JoiningProvers T.iop} (o : Once x.provers) : ((twinProver x).new (twinKeying T)).QueryBound (2 ^ 55) ↔ (twinSteps x).prover.QueryBound (2 ^ 55) :=
  have g := guard_bounds (R := equalModels) () T.model T.reference id o
  and_congr (model_bound (R := equalModels) () T.model T.reference id) (and_congr (iff_of_true g.1 g.2) (and_congr (iff_of_true (fun _ => trivial) fun _ => trivial) (prove_bound (R := equalModels) () T.model T.reference id)))
theorem forall_twinProvers {ψ : T.batchArgument.Prover → Prop} {φ : T.slim.iop.Provers → Prop} (k : ∀ x ∈ T.provers, ψ (twinProver x) ↔ φ (x.provers.slim x.join)) :
    (∀ p ∈ T.argumentProvers, ψ p) ↔ ∀ H ∈ T.slim.provers, φ H :=
  ⟨fun a _ ⟨x, m, e⟩ => e ▸ (k x m).1 (a _ ⟨x, m, rfl⟩), fun a _ ⟨x, m, e⟩ => (show _ = twinProver x from e) ▸ (k x m).2 (a _ ⟨x, m, rfl⟩)⟩
theorem twinProvers_nonempty : T.argumentProvers.Nonempty ↔ T.slim.provers.Nonempty :=
  ⟨fun ⟨_, x, m, _⟩ => ⟨_, x, m, rfl⟩, fun ⟨_, x, m, _⟩ => ⟨_, x, m, rfl⟩⟩
attribute [local irreducible] CommitmentScheme.Binding Surface.CommitmentScheme.IsBinding in
theorem constraints_binding {R} {A : BatchArgument R} {y : A.Keying} (k : y.Fits) {E ε} : A.constraints.Binding A.index KeySet.constraintsKey E ε ↔
    y.argument.constraints.IsBinding y.argument.index Surface.KeySet.constraintsKey E ε := by
  cases y; obtain ⟨⟨⟩, ⟨⟩⟩ := k.calls; exact binding_iff k.back k.index
attribute [local irreducible] CommitmentScheme.Binding Surface.CommitmentScheme.IsBinding in
theorem twinBinding_iff {E ε} : T.batchArgument.constraints.Binding T.batchArgument.index KeySet.constraintsKey E ε ↔
    T.slim.argument.constraints.IsBinding T.slim.argument.index Surface.KeySet.constraintsKey E ε := constraints_binding twinFits
section
variable {K K₀ Pub X Y : Type} {Z : StatefulProver K₀ Pub X Y} {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {f : K → K₀} {g : K₀ → K}
theorem upTo_pull (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S x} {N : ℕ} (h : Z.IsZeroKnowledge index₀ S N (upTo64 x)) :
    (Z.pull f).IsZeroKnowledge index (S.pull f) (Surface.errorUpTo N x) :=
  zk_mono (zk_pull gf e h) fun a b k => by unfold Surface.errorUpTo upTo64; simp only [Nat.cast_le]; split_ifs <;> first | rfl | tauto
theorem upTo_push (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S x} {N : ℕ} (h : (Z.pull f).IsZeroKnowledge index S (Surface.errorUpTo N x)) :
    Z.IsZeroKnowledge index₀ (S.pull g) N (upTo64 x) := fun a b k c =>
  (zk_push gf e h N a b k c).trans_eq (by unfold Surface.errorUpTo upTo64; simp only [Nat.cast_le, min_le_right, and_true])
end
/-- What the honest provers of a same-weights protocol give, in both forms. -/
theorem twinAccepted_iff {p : T.batchArgument.Prover} : (∀ hash, ∀ keys ∈ T.iop.generateKeys.evaluate hash,
      ∀ batches t k (session : (p.stateful ⟨0, batches⟩).Session t k), ∀ view ∈ ((session.real keys).run hash).support,
      ∀ C head π M head' π', view.key = (((C, head), π), (M, head'), π') →
      ∀ q slot r copy copy' batch slotString opening, (some (q, [(slot, r)]), .inr ((copy, copy', batch), [(slotString, opening)])) ∈ view.proofs →
        (T.accepts C M (q, r, ⟨⟨head.append π, copy, none, keys.commitKeys.weights⟩, ⟨head'.append π', copy', none, {}⟩, M, batch, slotString⟩, opening)).evaluate hash = true) ↔
    ∀ hash batches secrets C head π M head' π' steps, let keys := T.slim.iop.generateKeys.evaluate hash
      ((((C, head), π), (M, head'), π'), steps) ∈ ((p.new (twinKeying T)).stateful { batches, links := 0 }).possibleRuns hash keys secrets →
      ∀ q slot r copy copy' batch part, (.prove q [(slot, r)], .inr ((copy, copy', batch), [part])) ∈ steps →
        (T.slim.accepts C M ⟨q, r, ⟨⟨head.append π, copy, none, keys.modelKey⟩, ⟨head'.append π', copy', none, {}⟩, batch⟩, part⟩).evaluate hash = true := by
  refine forall_congr' fun h => ?_
  simp only [keys_mem generateKeys_eq, forall_eq, accepts_eq, Prod.forall]
  refine forall_congr' fun b => ?_
  rw [stateful_eq twinFits]
  exact ⟨fun c _ C head π M head' π' steps m => let ⟨t, n, session, _, view, v, e, e'⟩ := runs_pull.1 m; e' ▸ c t n session view v C head π M head' π' e,
    fun c t n session view v C head π M head' π' e => c session.secrets C head π M head' π' _ (runs_pull.2 ⟨t, n, session, rfl, view, v, e, rfl⟩)⟩
theorem twinHides_iff (o : ∀ x ∈ T.provers, Once x.provers) {N : ℕ} {x} : (∃ S, ∀ p ∈ T.argumentProvers, (p.stateful ⟨0, N⟩).IsZeroKnowledge T.batchArgument.index S N (upTo64 x)) ↔
    ∃ S, ∀ H ∈ T.slim.provers, ((T.slim.argumentProver H).stateful { batches := N, links := 0 }).IsZeroKnowledge T.slim.argument.index S (Surface.errorUpTo N x) := by
  refine ⟨fun ⟨S, k⟩ => ⟨S.pull (twinKeying T).old, ?_⟩, fun ⟨S, k⟩ => ⟨S.pull (twinKeying T).new, ?_⟩⟩
  · rintro _ ⟨y, m, rfl⟩
    exact (twinSame (o y m)).zk.1 (stateful_eq (p := twinProver y) twinFits ⟨N, 0⟩ ▸ upTo_pull twinFits.back twinFits.index (k _ ⟨y, m, rfl⟩) :)
  · rintro _ ⟨y, m, rfl⟩
    have := (twinSame (o y m)).zk.2 (k _ ⟨y, m, rfl⟩)
    exact upTo_push twinFits.back twinFits.index (stateful_eq (p := twinProver y) twinFits ⟨N, 0⟩ ▸ this)
theorem twinQueries_iff {n} : (∀ C M r proof opening, (T.iop.checkAll C M r proof opening).run.toRandomized.QueryBound n) ↔
    ∀ C M r proof part, (T.slim.iop.checkAll C M r proof part).run.toRandomized.QueryBound n := by
  refine ⟨fun k C M r π (s, o) => checkAll_slim (P := T.iop) .. ▸ k C M r _ o, fun k C M r π o => ?_⟩
  have := k C M r (newProof π).new (π.2.2.slotString, o)
  rw [← show _ = T.iop.checkAll C M r π o from checkAll_eq C M r (newProof π) o, Surface.checkAll_new]
  by_cases e : π.2.2.safeguardCommitment = M
  · simpa only [guard, e, if_true, pure_bind] using this
  · simp only [guard, e, if_false]; cases n <;> trivial
end Bridge
end Statements
