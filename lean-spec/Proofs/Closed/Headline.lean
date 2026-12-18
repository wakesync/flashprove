-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Protocol

/-! Binding, soundness, completeness and zero knowledge of a closed protocol. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
set_option smartUnfolding false
namespace Proofs.Closed
open Statements Proofs.Front Proofs.Core Proofs.Pair Proofs.Games Proofs.Extra.Sharp

theorem answers_via {P Cs : Type} {Keys Answer Answer' : P → Type} {ix : ∀ pp, DeterministicAlgorithm (Option (Keys pp))} (f : ∀ pp, Answer' pp → Answer pp) {ε check check'}
    {Wrong : ∀ pp, Cs → Trace → Answer pp → Prop} {Wrong' : ∀ pp, Cs → Trace → Answer' pp → Prop}
    (le : ∀ pp k C a h Q, DeterministicAlgorithm.evaluate h (check' pp k C a) = true → Wrong' pp C Q a → DeterministicAlgorithm.evaluate h (check pp k C (f pp a)) = true ∧ Wrong pp C Q (f pp a))
    (z : Statements.RarelyFooled ix ε check Wrong) : Statements.RarelyFooled ix ε check' Wrong' := by
  intro n₀ n₁ n₂ c
  let down pp (y : Cs × Bounded n₂ (Answer' pp)) : Cs × Bounded n₂ (Answer pp) := (y.1, ⟨f pp <$> y.2.1, (queryBound_map ..).2 y.2.2⟩)
  let d : ParameterAdversary Keys (fun pp => Cs × Bounded n₂ (Answer pp)) n₀ n₁ :=
    ⟨c.1 >>= fun x => pure ⟨x.1, fun k => ⟨(x.2 k).1 >>= fun y => pure (down _ y), Proofs.Keys.bound_bind (n := 0) (x.2 _).2 fun _ => trivial⟩⟩, Proofs.Keys.bound_bind (n := 0) c.2 fun _ => trivial⟩
  have b : d.run ix = c.run ix >>= fun y => pure (y.1.map fun x => ⟨x.1, x.2.1, down _ x.2.2⟩, y.2) := by
    unfold ParameterAdversary.run
    rw [← Extra.Transport.log_map]
    refine congrArg RandomizedAlgorithm.withTrace ?_
    simp only [d, bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun | none => rfl | some _ => by simp only [Option.map_some, bind_assoc, pure_bind]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z n₀ n₁ n₂ d)
  simp only [b, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨o, Q⟩ => ?_
  obtain _ | ⟨pp, k, C, p⟩ := o; · exact le_rfl
  simp only [Option.map_some, down, bind_map_left, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  refine Proofs.Picked.bind_le _ fun x => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos (le _ _ _ _ _ _ k.1 k.2)).ge

theorem rarely_via {D R} {I : KeyedIOP D} {t : SpecOnTensors} {read : RelationReader R} {s sep ε A A'} (f : A' → A) {X : (I.compiled (R := tensorRelation) ⟨id, id, id⟩ t sep).Extractor} {Y : (I.compiled read s sep).Extractor}
    {check Wrong check' Wrong'} (z : PreprocessingArgument.RarelyFooled (fun _ : Unit => X) ε (Answer := fun _ => A) check Wrong)
    (le : ∀ k C C' a h Q, DeterministicAlgorithm.evaluate h (check' () k C C' a) = true → Wrong' () (Y.model C Q) (Y.constraints C' Q) a →
      DeterministicAlgorithm.evaluate h (check () k C C' (f a)) = true ∧ Wrong () (X.model C Q) (X.constraints C' Q) (f a)) :
    PreprocessingArgument.RarelyFooled (fun _ : Unit => Y) ε (Answer := fun _ => A') check' Wrong' :=
  as_blocks.2 (answers_via (fun _ => f) (fun _ k C => le k C.1 C.2) (as_blocks.1 z))

attribute [local irreducible] PreprocessingArgument.RarelyFooled DeterministicAlgorithm.evaluate Encoding.verify HolographicProtocol.verifyRequest in
/-- From tensors to what is read off them, with extractors that find no less. -/
theorem read_off {D R} {I : KeyedIOP D} {t : SpecOnTensors} {read : RelationReader R} {s sep ε} {X : (I.compiled (R := tensorRelation) ⟨id, id, id⟩ t sep).Extractor} {E E' : TensorExtractor}
    (model : ∀ W, t.IsModel W → R.IsModel s (read.model W)) (sets : ∀ G, t.AreConstraints G → R.AreConstraints s (read.constraints G))
    (holds : ∀ W G r, t.Holds W G (read.request r) → R.Holds s (read.model W) (read.constraints G) r)
    (more : ∀ C Q, (∀ W ∈ X.model C Q, W ∈ E C.1 Q) ∧ ∀ G ∈ X.constraints C Q, G ∈ E' C.1 Q) :
    let Y (_ : Unit) : (I.compiled read s sep).Extractor := ⟨fun C Q => (E C.1 Q).map read.model, fun C Q => (E' C.1 Q).map read.constraints⟩
    PreprocessingArgument.Binding (fun _ : Unit => X) ε → PreprocessingArgument.Sound (fun _ : Unit => X) ε → PreprocessingArgument.Binding Y ε ∧ PreprocessingArgument.Sound Y ε := by
  rintro Y ⟨a, b, u, v⟩ z
  have opens {Secret A} {S : CommitmentScheme Secret CommitKey (Commitment × Bytes) Bytes} {f : Secret → Tensors} {g : Tensors → A} {k C M w r h}
      (yes : ((S.onTensors (g <| f ·)).opens k C M (w, r)).evaluate h = true) : ((S.onTensors f).opens k C (f w) (w, r)).evaluate h = true ∧ g (f w) = M := by
    simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at yes ⊢
    exact ⟨⟨trivial, yes.2⟩, yes.1⟩
  refine ⟨⟨rarely_via id a fun _ _ _ _ _ _ y no => ⟨y, fun ⟨W, m, k⟩ => no ⟨_, Option.mem_map_of_mem _ ((more ..).1 W m), model W k⟩⟩,
    rarely_via id b fun _ _ _ _ _ _ y no => ⟨y, fun ⟨W, m, k⟩ => no ⟨_, Option.mem_map_of_mem _ ((more ..).2 W m), sets W k⟩⟩,
    rarely_via (fun x => (I.weights x.2.1, x.2)) u fun _ _ _ ⟨M, w, r⟩ _ _ y no => ?_, rarely_via (fun x => (I.safeguard x.2.1, x.2)) v fun _ _ _ ⟨M, w, r⟩ _ _ y no => ?_⟩,
    rarely_via (Prod.map id (Prod.map id (Prod.map read.request id))) z fun _ _ _ ⟨⟨_, _⟩, _, _, _⟩ _ _ y no =>
      ⟨y, fun ⟨W, m, G, n, k⟩ => no ⟨_, Option.mem_map_of_mem _ ((more ..).1 W m), _, Option.mem_map_of_mem _ ((more ..).2 G n), holds W G _ k⟩⟩⟩
  · obtain ⟨p, rfl⟩ := opens (f := I.weights) (g := read.model) y
    exact ⟨p, fun m => no (Option.mem_map_of_mem _ ((more ..).1 _ m))⟩
  · obtain ⟨p, rfl⟩ := opens (f := I.safeguard) (g := read.constraints) y
    exact ⟨p, fun m => no (Option.mem_map_of_mem _ ((more ..).2 _ m))⟩

theorem repeatedly_of {Cs M Reply : Type} {check : Cs → M → DeterministicAlgorithm Reply} {Wrong Wrong' : Cs → Trace → M → Reply → Prop} {ε} (z : RarelyFooledRepeatedly check Wrong ε)
    (le : ∀ C Q x y, Wrong' C Q x y → Wrong C Q x y) : RarelyFooledRepeatedly check Wrong' ε := fun n n' k c => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z n n' k c)
  simp only [RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨⟨C, a⟩, Q⟩ => Proofs.Picked.bind_le _ fun run => ?_
  simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos (k.imp fun _ => .imp_right (le _ _ _ _))).ge

variable (c : Closed)

/-- The extractors. -/
abbrev tensors := tensorsUnder c.V

/-- **Sets on one commitment have one extractor.** -/
theorem oneExtractor {c c' : Closed} (g) (form : commitmentForm (c.V.contents 0).schedules g = commitmentForm (c'.V.contents 0).schedules g)
    (written : writtenForm (c.V.contents 0) g = writtenForm (c'.V.contents 0) g) : c.tensors g = c'.tensors g := by
  have k (V : ParsedVerifierDescription) C Q : (Steps.extractor (V.format g).loose C Q).map (arrayOf ·.1) = let F := V.format g
      (Steps.found F.label (F.rows + F.spareRows) { n := F.symbols, len := F.tails + F.columns, e := F.radius, slack := 0, skip := F.skipped } C Q).map
        fun W => arrayOf (Setup.matrixOf F.rows F.columns fun l => W ((F.tails + l.headD 0) :: l.tail)) := by
    unfold Steps.extractor CommitmentFormat.secretIn; dsimp only [CommitmentFormat.loose]; cases Steps.found .. <;> simp
  have e : (c.V.format g |> fun F => (F.label, F.rows, F.spareRows, F.symbols, F.tails, F.columns, F.radius, F.skipped)) = (c'.V.format g |> fun F => (F.label, F.rows, F.spareRows, F.symbols, F.tails, F.columns, F.radius, F.skipped)) := by
    have := congrArg (fun x => let spare := x.2.elim 0 (·.2.2); (x.1.2.2.2, x.1.2.1 - spare, spare, x.1.1.n, x.1.2.2.1, x.1.1.len - x.1.2.2.1, x.1.1.e, x.1.1.skip)) form
    cases g <;> exact this
  have t : (bif g then safeguardTensorsOf else tensorsOf) ((c.V.contents 0).layout.laid.headD []) = (bif g then safeguardTensorsOf else tensorsOf) ((c'.V.contents 0).layout.laid.headD []) := by
    cases g; exacts [(Picked.of_reading written).2, (Picked.of_guard_reading written).2]
  funext C Q
  rw [tensors, tensorsUnder, t]
  refine (Option.map_map ..).symm.trans (.trans ?_ (Option.map_map ..))
  simp only [Prod.mk.injEq] at e
  rw [k, k]; dsimp only; rw [e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2]

/-- **Binding and soundness**, for one proof under the indexer's keys and for many under any keys and links. -/
theorem bindsAndIsSound : let P := c.protocol; let E := c.tensors false; let E' := c.tensors true; let X (_ : Unit) := P.extractor E E'
    let b (j : ℝ≥0∞) (m : ℕ) := j * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250
    let ε (n : ℕ) : ℝ≥0∞ := n / 2 ^ 128 + 47 / 2 ^ 125 + b 24 (n + 2 ^ 55) + setupError
    (PreprocessingArgument.Binding X ε ∧ PreprocessingArgument.Sound X ε) ∧
    let I := P.toKeyed.under P.publishedSeparators; let s := P.spec.onTensors P.read
    RarelyFooledRepeatedly (fun (C : Commitment × Commitment) (x : ProofRequest × I.iop.Proof × Bytes) => decides (I.iop.checkAll C.1 C.2 x.1 x.2.1 x.2.2))
      (fun C Q x passes => passes ∧ ¬ ∃ w g, I.weights w ∈ E C.1 Q ∧ I.safeguard g ∈ E' C.2 Q ∧ s.Holds (I.weights w) (I.safeguard g) x.1 ∧ ∃ i < P.shapes.variants, s.WellFormed x.1 (P.shapes.longest i))
      fun n k => n / 2 ^ 128 + k * (47 / 2 ^ 125) + b 16 (n + 2 ^ 49 * k) + setupError := by
  letI := intake fun _ => c
  let pp := checked (fun _ => c) 0
  obtain ⟨_, -, all⟩ := oldFixed
  obtain ⟨-, E, E', ⟨V, chose, more⟩, ⟨a, b, -⟩, -, many, -⟩ := all (given pp)
  obtain rfl : c.V = V := unique (is (fun _ => c) 0) chose.is
  have sep : (pure (some (given pp).published.separators) : DeterministicAlgorithm _) = pure true >>= fun b => pure (if b then some (given pp).published.separators else none) := rfl
  have k := read_off (read := readerOf pp) (E := c.tensors false) (E' := c.tensors true) (fun _ => Tie.model_of pp) (fun _ => Tie.constraints_of pp) (Tie.holds_of pp)
    (fun C Q => ⟨fun W m => let ⟨w, u, e⟩ := Option.map_eq_some_iff.1 m; e ▸ (more ..).1 w u, fun W m => let ⟨w, u, e⟩ := Option.map_eq_some_iff.1 m; e ▸ (more ..).2 w u⟩) (binding_at sep a) (sound_at sep b)
  have made : makeSeparators pp.description = pure (publishedSeparators pp.description) := by rw [makeSeparators, opens]; rfl
  rw [show c.protocol = _ from protocol_eq (fun _ => c) 0]
  refine ⟨?_, repeatedly_of many fun ⟨_, _⟩ _ ⟨_, _⟩ _ => .imp_right (mt fun ⟨w, u, g, v, k⟩ => ⟨w, g, (more ..).1 w u, (more ..).2 g v, k⟩)⟩
  dsimp only; erw [made]; exact k

variable [c.Whole]

theorem complete : let P := c.protocol; let A := P.argument
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧ (∀ hash, (A.index.evaluate hash).isSome) ∧ P.parameters.lengths ≠ [] ∧
      ∀ n ∈ P.parameters.lengths, ∃ key, ∀ M values r, specRelation.Holds P.spec.served M values r → r.text.length + values.set.addedTokens < n → A.Serves key r) ∧
    (P.providers c.prover .univ).Nonempty ∧ ∀ secrets, ∀ provider ∈ P.providers c.prover secrets, provider.QueryBound (2 ^ 55) ∧ provider.Complete := by
  rw [show c.protocol = _ from protocol_eq (fun _ => c) 0]
  exact (@Proved.flashProveIsComplete (intake fun _ => c) (proving (fun _ => c) 0)).imp_left (.imp_right (.imp_right (.imp_right (· (covers (fun _ => c) 0)))))

theorem members : ∀ P ∈ c.protocol.providers c.prover .univ, let R := specRelation; let s := c.protocol.spec.served
      ((∀ w, R.IsModel s (P.model w)) ∧ ∀ g, R.AreConstraints s (P.constraints g)) ∧
      (∀ M, R.IsModel s M → ∃ w, ((KL.Final.writtenOf M).scheme ≠ .bf16 → KL.Final.writtenOf (P.model w) = KL.Final.writtenOf M) ∧
        ∀ values, R.AreConstraints s values → ∃ g, P.Holds w g ∧ s.Equivalent M values (P.model w) (P.constraints g)) ∧
      (∃ w g, P.Holds w g) ∧ ∀ w g, P.Holds w g → let A := c.protocol.argument; let IsValid := R.IsValid s (P.model w) (P.constraints g)
        (∃ key r, A.Serves key r ∧ IsValid r) ∧ ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply, IsValid r' ∧ r'.score = r.score ∧
          (∃ key bits, A.Serves key { r' with reply, bits }) ∧ ∀ bits, ¬ IsValid { r' with reply, bits } := by
  rw [show c.protocol = _ from protocol_eq (fun _ => c) 0]; exact @Proved.secretsAreMembers (intake fun _ => c) (proving (fun _ => c) 0)

theorem hides : let A := c.protocol.argument; let N := min c.bound.batches (2 ^ 15)
    2 ^ 13 ≤ N ∧ ∃ simulator : StatefulSimulator A.Keys A.Published (A.KeyName × Request) A.Proof, ∀ (ι : Type) (provider : ι → A.Provider),
      (∀ i, ∃ secrets, provider i ∈ c.protocol.providers c.prover secrets) →
      StatefulProver.ZeroKnowledge (fun _ => A.index) (provider · |>.stateful) (fun _ => simulator) (fun _ => N) fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230 := by
  rw [show c.protocol = _ from protocol_eq (fun _ => c) 0]
  obtain ⟨⟨a, S, b⟩, -⟩ := @Proved.flashProveHides (intake fun _ => c)
  exact ⟨a (proving (fun _ => c) 0), S (proving (fun _ => c) 0), fun ι => b ι fun _ => (proving (fun _ => c) 0)⟩

end Proofs.Closed
