-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Shared
import Statements.Code.Earlier.PlainCompiler
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
import Proofs.Family.One
import Proofs.Picked.Game

/-! From the compiler whose keys hold constant domain separators to the compiler of the IOP under them. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements

section Along
variable {K K' Pub I Pf : Type} (Z : StatefulProver K' Pub I Pf) (up : K → K')
abbrev along : StatefulProver K Pub I Pf := { Z with start k := Z.start (up k), prove k := Z.prove (up k) }

theorem after_map {C C' : Type} {n} {index : DeterministicAlgorithm (Option K)} {index' : DeterministicAlgorithm (Option K')} {up : K → K'} {down : K' → K} (inv : ∀ k, down (up k) = k)
    (e : index'.toRandomized = Option.map up <$> index.toRandomized) (f : C → C') (c : K → Bounded n C) :
    afterIndexer index' (fun k => mapped f (c (down k))) = Option.map (fun y => (up y.1, f y.2)) <$> afterIndexer index c := by
  unfold afterIndexer
  rw [e, bind_map_left, map_bind]
  congr 1; funext k
  cases k
  · rfl
  · simp only [Option.map_some, inv, mapped, bind_map_left, map_bind, map_pure]

set_option smartUnfolding false in
theorem hides_along {Z : StatefulProver K' Pub I Pf} {up : K → K'} {index : DeterministicAlgorithm (Option K)} {index' : DeterministicAlgorithm (Option K')} (down : K' → K) (inv : ∀ k, down (up k) = k)
    (e : index'.toRandomized = Option.map up <$> index.toRandomized) {S N ζ} (h : Z.Hides index' S N ζ) :
    (along Z up).Hides index { S with start k := S.start (up k) } N ζ := fun n n' m c => by
  refine le_trans (le_of_eq ?_) ((distance_map (Option.map fun y => (down y.1, ({ y.2.1 with } : (along Z up).Session n' (min m N)), y.2.2)) _ _).trans
    (h n n' m fun k => mapped (fun s => { s with }) (c (down k))))
  congr 2 <;> rw [after_map inv e, bind_map_left, map_bind] <;> congr 1 <;> funext x <;> rcases x with _ | ⟨keys, session⟩ <;>
    simp only [Option.map_some, Option.map_none, map_bind, map_pure, inv] <;> rfl
end Along

theorem rarely_raw {R R' : IndexedRelation} {N CK PK VK Cm : Type} {ix s S CP m c Pf v s' S' CP' m' c' Pf' v' ε A A'} (f : A' → A)
    {X : PreprocessingArgument.Extractor (R := R) ⟨s, N, CK, PK, VK, ix, S, Cm, CP, m, c, Pf, v⟩} {Y : PreprocessingArgument.Extractor (R := R') ⟨s', N, CK, PK, VK, ix, S', Cm, CP', m', c', Pf', v'⟩}
    {check Wrong check' Wrong'} (z : X.RarelyFooled ε (Answer := A) check Wrong)
    (le : ∀ k C C' a h Q, DeterministicAlgorithm.evaluate h (check' k C C' a) = true → Wrong' (Y.model C Q) (Y.constraints C' Q) a →
      DeterministicAlgorithm.evaluate h (check k C C' (f a)) = true ∧ Wrong (X.model C Q) (X.constraints C' Q) (f a)) : Y.RarelyFooled ε (Answer := A') check' Wrong' := fun n n' d => by
  have b := after_map (index := ix) (index' := ix) (up := id) (down := id) (fun _ => rfl) (by simp) (fun y : (Cm × Cm) × Bounded n' A' => (y.1, mapped f y.2)) d
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z n n' fun k => mapped (fun y => (y.1, mapped f y.2)) (d k))
  erw [b, log_map, bind_map_left]
  simp only [RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨o, Q⟩ => ?_
  obtain _ | ⟨k, ⟨C, C'⟩, p⟩ := o; · exact le_rfl
  simp only [Option.map_some, mapped, bind_map_left, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  refine Proofs.Picked.bind_le _ fun x => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos (le _ _ _ _ _ _ k.1 k.2)).ge

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled in
theorem rarely_mono {R R'} {P : HolographicProtocol} {s m c q s' m' c' q' ε A A'} (f : A' → A) {X : (P.compile (R := R) s m c q).Extractor} {Y : (P.compile (R := R') s' m' c' q').Extractor}
    {check Wrong check' Wrong'} (z : X.RarelyFooled ε (Answer := A) check Wrong)
    (le : ∀ k C C' a h Q, DeterministicAlgorithm.evaluate h (check' k C C' a) = true → Wrong' (Y.model C Q) (Y.constraints C' Q) a →
      DeterministicAlgorithm.evaluate h (check k C C' (f a)) = true ∧ Wrong (X.model C Q) (X.constraints C' Q) (f a)) : Y.RarelyFooled ε (Answer := A') check' Wrong' :=
  rarely_raw f z le

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled Encoding.verify HolographicProtocol.verifyRequest decides HolographicProtocol.generateKeys SpecOnTensors.IsModel SpecOnTensors.AreConstraints SpecOnTensors.IsValid DeterministicAlgorithm.evaluate in
/-- From tensors to what is read off them, for extractors of secrets. -/
theorem read_plain {R} {P : HolographicProtocol} {t : SpecOnTensors} {W : P.Weights → Tensors} {G : P.Safeguard → Tensors} {read : RelationReader R} {s ε}
    {E : Commitment → Trace → Option P.Weights} {E' : Commitment → Trace → Option P.Safeguard} {F : Commitment → Trace → Option R.Model} {F' : Commitment → Trace → Option R.Constraints}
    (more : ∀ C Q, (∀ w ∈ E C Q, read.model (W w) ∈ F C Q) ∧ ∀ g ∈ E' C Q, read.constraints (G g) ∈ F' C Q)
    (model : ∀ W, t.IsModel W → R.IsModel s (read.model W)) (sets : ∀ G, t.AreConstraints G → R.AreConstraints s (read.constraints G))
    (holds : ∀ W G r, t.Holds W G (read.request r) → R.Holds s (read.model W) (read.constraints G) r) :
    let X : (P.compile (R := tensorRelation) t W G id).Extractor := ⟨fun C Q => (E C.1 Q).map W, fun C Q => (E' C.1 Q).map G⟩
    let Y : (P.compile s (read.model <| W ·) (read.constraints <| G ·) read.request).Extractor := ⟨(F ·.1), (F' ·.1)⟩
    X.Binding ε → X.Sound ε → Y.Binding ε ∧ Y.Sound ε := by
  rintro X Y ⟨a, b, u, v⟩ z
  have up {C Q y} (m : y ∈ (E C Q).map W) : read.model y ∈ F C Q := let ⟨w, u, e⟩ := Option.map_eq_some_iff.1 m; e ▸ (more C Q).1 w u
  have up' {C Q y} (m : y ∈ (E' C Q).map G) : read.constraints y ∈ F' C Q := let ⟨w, u, e⟩ := Option.map_eq_some_iff.1 m; e ▸ (more C Q).2 w u
  have opens {Secret A} {S : CommitmentScheme Secret IndexKey (Commitment × Bytes) Bytes} {f : Secret → Tensors} {g : Tensors → A} {k C M w r h}
      (yes : ((S.onTensors (g <| f ·)).opens k C M (w, r)).evaluate h = true) : ((S.onTensors f).opens k C (f w) (w, r)).evaluate h = true ∧ g (f w) = M := by
    simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at yes ⊢
    exact ⟨⟨trivial, yes.2⟩, yes.1⟩
  refine ⟨⟨rarely_mono id a fun _ _ _ _ _ _ y no => ⟨y, fun ⟨W, m, k⟩ => no ⟨_, up m, model W k⟩⟩,
    rarely_mono id b fun _ _ _ _ _ _ y no => ⟨y, fun ⟨W, m, k⟩ => no ⟨_, up' m, sets W k⟩⟩,
    rarely_mono (fun x => (W x.2.1, x.2)) u fun _ _ _ ⟨M, w, r⟩ _ _ y no => ?_, rarely_mono (fun x => (G x.2.1, x.2)) v fun _ _ _ ⟨M, w, r⟩ _ _ y no => ?_⟩,
    rarely_mono (fun x : (Bytes × Bytes) × P.BatchLayout × R.Request × RequestProof => (x.1, x.2.1, read.request x.2.2.1, x.2.2.2)) z fun _ _ _ ⟨⟨_, _⟩, _, _, _⟩ _ _ y no =>
      ⟨y, fun ⟨W, m, G, n, k⟩ => no ⟨_, up m, _, up' n, holds W G _ k⟩⟩⟩
  · obtain ⟨p, rfl⟩ := opens (f := W) (g := read.model) y
    exact ⟨p, fun m => no (up m)⟩
  · obtain ⟨p, rfl⟩ := opens (f := G) (g := read.constraints) y
    exact ⟨p, fun m => no (up' m)⟩

theorem repeatedly_mono {Cs M Reply : Type} {check : Cs → M → DeterministicAlgorithm Reply} {Wrong Wrong' : Cs → Trace → M → Reply → Prop} {ε ε'} (z : RarelyFooledRepeatedly check Wrong ε)
    (le : ∀ C Q x y, Wrong' C Q x y → Wrong C Q x y) (less : ∀ n k, ε n k ≤ ε' n k) : RarelyFooledRepeatedly check Wrong' ε' := fun n n' k c => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((z n n' k c).trans (less ..))
  simp only [RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨⟨C, a⟩, Q⟩ => Proofs.Picked.bind_le _ fun run => ?_
  simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos (k.imp fun _ => .imp_right (le _ _ _ _))).ge

section Keys
variable {D R} (I : KeyedIOP D) (read : RelationReader R) (s : R.Spec) (x : DomainSeparators)
abbrev keyedAt := I.compiled read s (pure (some x))
abbrev plainAt := (I.under x).iop.compile s (read.model <| I.weights ·) (read.constraints <| I.safeguard ·) read.request
def upKeys (k : (plainAt I read s x).Keys) : (keyedAt I read s x).Keys := (x.commitKeys k.1, fun p => ((x, (k.2 p).1), x, (k.2 p).2))
def downKeys (k : (keyedAt I read s x).Keys) : (plainAt I read s x).Keys := ((k.1.1.key, k.1.2.key), fun q => ((k.2 q).1.2, (k.2 q).2.2))
theorem index_up : (keyedAt I read s x).index = (plainAt I read s x).index >>= fun o => pure (o.map (upKeys I read s x)) :=
  Eq.symm ((bind_assoc (I.iop.under x).makeKeys (fun y => pure (some (y.1, fun p => ((p, y.2 p), p, (y.2 p).key)))) _).trans (bind_congr fun _ => rfl))
theorem random_map {α β : Type} (f : α → β) (a : DeterministicAlgorithm α) : (a >>= fun y => pure (f y)).toRandomized = f <$> a.toRandomized := by
  induction a with
  | done => rfl
  | query i k ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
theorem bound_unmap {α β : Type} (f : α → β) (a : RandomizedAlgorithm α) {n} (b : (f <$> a).QueryBound n) : a.QueryBound n := (Proofs.Single.bound_map f a n).1 b

variable {I read s x} {H : HonestProvers I.iop} {join}
abbrev plainBy (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) : (plainAt I read s x).Provider := (I.under x).iop.provider (H.under x) join

theorem index_few {n} (k : (keyedAt I read s x).index.toRandomized.QueryBound n) : (plainAt I read s x).index.toRandomized.QueryBound n :=
  bound_unmap _ _ (random_map _ _ ▸ index_up I read s x ▸ k)

attribute [local irreducible] drawSalts withWorkFallback in
theorem few_plain {n} (z : (I.provider read s (pure (some x)) H join .univ).QueryBound n) : (plainBy (read := read) (s := s) (x := x) H join).QueryBound n :=
  ⟨fun k w => z.1 (x.commitKeys (k, k)).1 w, fun k t g => z.2.1 (x.commitKeys (k, k)).2 t g, fun k t r => z.2.2 (x, k) t r⟩

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verifyRequest InstanceVerifier.steps in
theorem complete_plain (z : (I.provider read s (pure (some x)) H join .univ).Complete) : (plainBy (read := read) (s := s) (x := x) H join).Complete := fun h k m => by
  obtain ⟨a, b⟩ := z h (upKeys I read s x k) (by rw [index_up, DeterministicAlgorithm.evaluate_bind, Option.mem_def.1 m]; rfl)
  exact ⟨a, fun n j session => b n j { session with }⟩

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides in
theorem hides_plain {S N ζ} (z : (I.provider read s (pure (some x)) H join .univ).stateful.Hides (keyedAt I read s x).index S N ζ) :
    (plainBy (read := read) (s := s) (x := x) H join).stateful.Hides (plainAt I read s x).index { S with start k := S.start (upKeys I read s x k) } N ζ :=
  hides_along (up := upKeys I read s x) (downKeys I read s x) (fun _ => rfl) ((congrArg _ (index_up I read s x)).trans (random_map ..)) z
end Keys

end Proofs.Family
