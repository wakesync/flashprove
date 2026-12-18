-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
import Proofs.Base.Algorithms
import Proofs.Earlier.Twins

/-! The games with a two-stage adversary and errors of separate query bounds, from the earlier games. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Games2
open Statements
variable {α β K C C' P : Type} {n : ℕ}

theorem log_map (f : α → β) (a : RandomizedAlgorithm α) : (f <$> a).withTrace = Prod.map f id <$> a.withTrace := by
  induction a with
  | done x => rfl
  | query i next ih => exact congrArg (RandomizedAlgorithm.query i) (funext fun x => by
      show RandomizedAlgorithm.bind (RandomizedAlgorithm.withTrace (f <$> next x)) _ = Prod.map f id <$> (RandomizedAlgorithm.bind _ _)
      rw [ih x]; simp only [RandomizedAlgorithm.bind_eq, RandomizedAlgorithm.done_eq, bind_map_left, map_bind, map_pure]; rfl)
  | sample b next ih => exact congrArg (RandomizedAlgorithm.sample b) (funext ih)
theorem bound_map (f : α → β) (a : RandomizedAlgorithm α) : ∀ {n}, a.QueryBound n → (f <$> a).QueryBound n := by
  induction a with
  | done x => exact fun _ => trivial
  | query i next ih => exact fun {n} => match n with | 0 => id | _ + 1 => fun u x => ih x (u x)
  | sample b next ih => exact fun u x => ih x (u x)
def mapB (f : α → β) (a : Bounded n α) : Bounded n β := ⟨f <$> a.1, bound_map f _ a.2⟩
theorem step_bind (a : DeterministicAlgorithm α) (f : α → DeterministicAlgorithm β) : (a >>= f).toRandomized = a.toRandomized >>= fun x => (f x).toRandomized := by
  induction a with
  | done x => rfl
  | query i next ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
theorem after_map (index : DeterministicAlgorithm (Option K)) (c : K → Bounded n α) (f : α → β) :
    afterIndexer index (fun k => mapB f (c k)) = Option.map (Prod.map id f) <$> afterIndexer index c := by
  simp only [afterIndexer, map_bind, mapB]
  exact bind_congr fun | none => rfl | some k => by simp only [bind_map_left, map_bind, map_pure]; rfl
/-- The committer of the earlier games: it hands over the prover in place of the state. -/
def joined (A : StatefulAdversary K C n P) (g : C → C') (q : P → β) (k : K) : Bounded n (C' × β) := mapB (fun x => (g x.1, q (A.prover x.2))) (A.committer k)
theorem joined_after (index) (A : StatefulAdversary K C n P) (g : C → C') (q : P → β) (f : Option (K × C' × β) × Trace → RandomizedAlgorithm α) :
    (afterIndexer index (joined A g q)).withTrace >>= f =
      (afterIndexer index A.committer).withTrace >>= fun x => f (x.1.map fun y => (y.1, g y.2.1, q (A.prover y.2.2)), x.2) := by
  unfold joined; rw [after_map, log_map, bind_map_left]; rfl
theorem joined_alone (A : StatefulAdversary Unit C n P) (g : C → C') (q : P → β) (f : (C' × β) × Trace → RandomizedAlgorithm α) :
    (joined A g q ()).1.withTrace >>= f = (A.committer ()).1.withTrace >>= fun x => f ((g x.1.1, q (A.prover x.1.2)), x.2) := by
  unfold joined mapB; rw [log_map, bind_map_left]; rfl
/-- The adversary whose state is the prover. -/
def split (c : K → Bounded n (C × P)) : StatefulAdversary K C n P := ⟨P, c, id⟩

/-- One proof: any game with the first stage of RarelyFooled. -/
theorem ofRarely {R} {A : BatchArgument R} {X : A.Extractor} {ε Answer check Wrong} (k : X.RarelyFooled (Answer := Answer) ε check Wrong)
    {tC tP} {Sent : Type} (adv : StatefulAdversary A.Keys C tC (Bounded tP Sent)) (g : C → A.Commitment × A.Commitment) (q : Sent → Answer)
    {game : Option (A.Keys × C × adv.State) × Trace → RandomizedAlgorithm Prop} (none : ∀ tr, game (none, tr) = pure False)
    (some : ∀ keys c st tr, game (some (keys, c, st), tr) = do
      let x ← (adv.prover st).1
      let b ← (check keys (g c).1 (g c).2 (q x)).toRandomized
      pure (b = true ∧ Wrong (X.model (g c).1 tr) (X.constraints (g c).2 tr) (q x))) :
    Prob ((afterIndexer A.index adv.committer).withTrace >>= game) {won | won} ≤ ε (tC + tP) := by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k tC tP (joined adv g (mapB q)))
  erw [joined_after]
  refine bind_congr fun | (.none, tr) => none tr | (.some (keys, c, st), tr) => (some ..).trans ?_
  exact (bind_map_left (m := RandomizedAlgorithm) q (adv.prover st).1 fun y => do
    let b ← (check keys (g c).1 (g c).2 y).toRandomized
    pure (b = true ∧ Wrong (X.model (g c).1 tr) (X.constraints (g c).2 tr) y)).symm
/-- Many proofs. -/
theorem ofRepeatedly {M Y : Type} {check : C' → M → DeterministicAlgorithm Y} {Wrong ε} (k : RarelyFooledRepeatedly check Wrong ε)
    {tC tP j} (adv : StatefulAdversary Unit C tC (BoundedAdaptive tP j M Y)) (g : C → C')
    {game : (C × adv.State) × Trace → RandomizedAlgorithm Prop} (Won : C → Trace → List (M × Y) → Prop)
    (e : ∀ c st tr, game ((c, st), tr) = do let l ← (adv.prover st).1.run (check (g c)); pure (Won c tr l))
    (won : ∀ c tr l, Won c tr l ↔ ∃ x ∈ l, Wrong (g c) tr x.1 x.2) :
    Prob ((adv.committer ()).1.withTrace >>= game) {won | won} ≤ ε (tC + tP) j := by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k tC tP j (joined adv g id ()))
  erw [joined_alone]
  refine bind_congr fun ((c, st), tr) => (e ..).trans (bind_congr fun l => congrArg pure (propext (won ..)))

theorem knowledge_eq (a b) : knowledgeError a b = soundnessErrorForOne (a + b) := rfl
theorem binding_eq (a b) : bindingError a b = fixedBindingError (a + b) := rfl
theorem stability_eq : stabilityError = fixedBindingError := rfl
theorem many_eq (l a b k) : knowledgeErrorForMany l a b k = errorForManyCommitments l (a + b) k := by
  simp only [knowledgeErrorForMany, errorForManyCommitments, errorForAnyProtocol, div_eq_mul_inv]; ring
theorem many_one (a b k) : knowledgeErrorForMany 1 a b k = errorForAnyProtocol (a + b) k := by
  rw [many_eq]; simp [errorForManyCommitments]
theorem zk_eq (r a b k) : zeroKnowledgeError r a b k = generalZeroKnowledgeError (2 ^ 51) r k (a + b + k + 2 ^ 54) +
    k * (3 * ((a + b : ℕ) : ℝ≥0∞) + (5 * 2 ^ 48 + 2 ^ 26) * k + 2 ^ 56) / 2 ^ 231 := by
  have N : (a + b + 2 ^ 55 + (r + 1) * (2 ^ 49 + 2 ^ 26 + 11) + k * (2 ^ 51 + 5 * 2 ^ 47 + 2 ^ 27 + 9) : ℝ≥0∞) =
    ((a + b + k + 2 ^ 54 : ℕ) : ℝ≥0∞) + 2 ^ 54 + (r + 1) * (2 ^ 49 + 2 ^ 26 + 11) + k * (((2 ^ 51 : ℕ) : ℝ≥0∞) + 5 * 2 ^ 47 + 2 ^ 27 + 8) := by push_cast; ring
  have E : (2 ^ 51 + 2 ^ 48 + 2 ^ 27 : ℝ≥0∞) = 2 ^ 48 + ((2 ^ 51 : ℕ) : ℝ≥0∞) + 2 ^ 27 := by push_cast; ring
  simp only [zeroKnowledgeError, generalZeroKnowledgeError, N, E, Nat.cast_add]

theorem bindsTo {S Q V : Type} {commit : S → Q → DeterministicAlgorithm Commitment} {value : S → V} {E ε} (k : BindsTo commit value E ε) :
    BindingToValues commit value E fun a b => ε (a + b) := fun tC tP adv => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k tC tP (joined adv id id ()))
  erw [joined_alone]; rfl
theorem stable_iff {E : Commitment → Trace → α} {δ} : StableExtractor E δ ↔ IsStable E δ := by
  have event (p : RandomizedAlgorithm (Unit × Trace)) (U : Set _) : Prob p U = Prob ((· ∈ U) <$> p) {won | won} :=
    MeasureTheory.lintegral_congr fun h => by rw [RandomizedAlgorithm.run_map, PMF.toOuterMeasure_map_apply]; rfl
  exact ⟨fun k n a u => (event ..).trans_le (k n ⟨a, u⟩), fun k n a => (event ..).symm.trans_le (k n a.1 a.2)⟩

section
variable {Keys Pub X Y : Type} {Z : StatefulProver Keys Pub X Y} {index : DeterministicAlgorithm (Option Keys)} {S : StatefulSimulator Keys Pub X Y} {N : ℕ}
theorem zk_iff {ζ : ℕ → ℕ → ℝ≥0∞} : Z.IsZeroKnowledge index S N (fun a b k => ζ (a + b) k) ↔ Z.Hides index S N ζ := by
  refine forall₄_congr fun a b k c => iff_of_eq (congrArg (· ≤ _) (congrArg₂ statisticalDistance rfl (congrArg Prob ?_)))
  refine bind_congr fun | none => rfl | some (keys, session) => ?_
  simp only [StatefulProver.Session.simulated, bind_assoc]
  refine bind_congr fun (_, _) => ?_
  congr 2
/-- From the earlier definition to any error that is at least as large. -/
theorem zk_of {ζ : ℕ → ℕ → ℝ≥0∞} {ζ'} (k : Z.Hides index S N ζ) (le : ∀ a b k, ζ (a + b) k ≤ ζ' a b k := by exact fun _ _ _ => le_rfl) : Z.IsZeroKnowledge index S N ζ' :=
  fun a b j c => (zk_iff.2 k a b j c).trans (le ..)
theorem zk_upTo {e} (k : Z.Hides index S N fun n _ => if n ≤ 2 ^ 64 then e else 1) : Z.IsZeroKnowledge index S N (upTo64 e) := zk_of k
end
/-- WithBatchErrors, for statements that carry over. -/
theorem batchErrors {H H' links} (k : WithBatchErrors H links) (f : ∀ s e, H s (fun n _ => if n ≤ 2 ^ 64 then e else 1) → H' s (upTo64 e)) : HoldsWithBatchErrors H' links :=
  ⟨fun s => f _ _ (k.1 s), fun u => f _ _ (k.2 u)⟩

section
variable {R : IndexedRelation} {A : BatchArgument R}
/-- The prover in the earlier type. -/
def old (p : A.Prover) : A.Provider := { p with Holds := p.InDomain }
theorem stateful_old (p : A.Prover) (b) : (old p).stateful b = p.stateful b := by
  unfold BatchArgument.Provider.stateful BatchArgument.Prover.stateful
  congr 1
  funext keys state step batch
  rcases step with _ | ⟨key, disclosed⟩; · rfl
  refine bind_congr fun ((_, _), _) => ?_
  simp only [List.unzip_eq_map, List.map_map]; rfl
theorem bound_old {p : A.Prover} {t} : (old p).QueryBound t ↔ p.QueryBound t := Iff.rfl
theorem latest_eq (first) (l : List (A.Step × A.Response)) : A.latest first l = (l.filterMap fun (_, answer) => answer.getLeft?).getLastD first := by
  induction l generalizing first with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_, _ | _⟩ <;> rw [BatchArgument.latest, ih]; exacts [List.getLastD_cons.symm, rfl]
theorem complete_old {p : A.Prover} {b} : (old p).Complete b ↔ p.Complete b := by
  refine forall₃_congr fun h keys _ => and_congr_right' ?_
  rw [stateful_old]
  refine forall₅_congr fun _ _ _ view _ => forall₄_congr fun earlier step answer _ => ?_
  rw [latest_eq]
  rcases step with _ | ⟨key, disclosed⟩ <;> rcases answer with _ | ⟨proof, parts⟩ <;> try rfl
  exact List.forall₂_iff_zip.trans (and_congr_right' ⟨fun k _ _ _ u => k u, fun k _ _ u => k _ _ _ u⟩)
theorem binding {X : A.Extractor} {ε} (k : X.Binding ε) : A.Binding X.model X.constraints fun a b => ε (a + b) :=
  ⟨⟨fun _ _ adv => ofRarely k.2.2.1 adv (fun c => (c, c)) id (fun _ => rfl) fun _ _ _ _ => rfl,
    fun _ _ adv => ofRarely k.2.2.2 adv (fun c => (c, c)) id (fun _ => rfl) fun _ _ _ _ => rfl⟩,
    fun _ _ adv => ofRarely k.1 adv (fun c => (c, c)) id (fun _ => rfl) fun _ _ _ _ => rfl,
    fun _ _ adv => ofRarely k.2.1 adv (fun c => (c, c)) id (fun _ => rfl) fun _ _ _ _ => rfl⟩
theorem sound {X : A.Extractor} {ε} (k : X.Sound ε) : A.KnowledgeSound X.model X.constraints fun a b => ε (a + b) := fun _ _ adv =>
  ofRarely k adv id (fun x => ((x.1, x.2.1), x.2.2)) (fun _ => rfl) fun keys (c, c') st tr => bind_congr fun (π, π', ren, key, r, proof, part) => by
    simp only [id, step_bind, bind_assoc]
    refine bind_congr fun a => bind_congr fun b => bind_congr fun x => bind_congr fun y => congrArg pure (propext ?_)
    simp only [Bool.and_eq_true, and_assoc]
end

attribute [local irreducible] drawSalts withWorkFallback in
set_option smartUnfolding false in
theorem old_compiled {P : HolographicProtocol} {R : IndexedRelation} {s : R.Spec} {m c q} (H join) :
    old (P.argumentProver (spec := s) (model := m) (constraints := c) (request := q) H join) = P.batchProvider H join := rfl
theorem old_mem {claim} {P : ExplicitProtocol claim} {p} (u : p ∈ P.argumentProvers) : old p ∈ P.batchProviders :=
  let ⟨x, m, e⟩ := u; ⟨x, m, e ▸ old_compiled ..⟩
attribute [local irreducible] drawSalts withWorkFallback in
set_option smartUnfolding false in
theorem old_memTwin {T : ExplicitSameWeights} {p} (u : p ∈ T.argumentProvers) : old p ∈ T.batchProviders := by
  obtain ⟨x, m, rfl⟩ := u
  exact ⟨x, m, rfl⟩

set_option smartUnfolding false in
theorem strings {claim} {P : ExplicitProtocol claim} {E E' ε} {Secret} {S : Encoding Secret} {o} :
    (∀ {IsMember}, (P.batchExtractor E E').RarelyFooled ε (fun _ (C, _) _ => S.passes o P.iop.drawString C) (fun model _ _ => ¬ ∃ M ∈ model, IsMember M) →
      P.iop.StringsKnowledgeSound S o IsMember E fun a b => ε (a + b)) ∧
    ∀ {IsMember}, (P.batchExtractor E E').RarelyFooled ε (fun _ _ (C, _) => S.passes o P.iop.drawString C) (fun _ constraints _ => ¬ ∃ M ∈ constraints, IsMember M) →
      P.iop.StringsKnowledgeSound S o IsMember E' fun a b => ε (a + b) :=
  ⟨fun z _ _ adv => ofRarely (A := P.batchArgument) (C := Commitment) z adv (fun c => ((c, []), (c, []))) id (fun _ => rfl) fun _ _ _ _ => rfl,
    fun z _ _ adv => ofRarely (A := P.batchArgument) (C := Commitment) z adv (fun c => ((c, []), (c, []))) id (fun _ => rfl) fun _ _ _ _ => rfl⟩
theorem header {claim} {P : ExplicitProtocol claim} {E E'} : (P.batchExtractor E E').model = ignoringHeader E ∧ (P.batchExtractor E E').constraints = ignoringHeader E' :=
  ⟨funext fun (_, _) => rfl, funext fun (_, _) => rfl⟩
theorem oneProof {claim} {P : ExplicitProtocol claim} {E E' ε} (x : (P.batchExtractor E E').Binding ε) (y : (P.batchExtractor E E').Sound ε) :
    P.batchArgument.Binding (ignoringHeader E) (ignoringHeader E') (fun a b => ε (a + b)) ∧
      P.batchArgument.KnowledgeSound (ignoringHeader E) (ignoringHeader E') fun a b => ε (a + b) := by
  have k := And.intro (binding x) (sound y)
  rwa [header.1, header.2] at k
/-- The first theorem's two parts. -/
theorem published {S : PublishedProtocols} {E E'} (k : S.AreBindingAndSound E E') : S.AreKnowledgeSound ⟨E, E'⟩ ∧ PublishedExtractors.Interoperable ⟨E, E'⟩ := by
  refine ⟨⟨fun n => ?_, fun l a b j adv => ?_⟩, k.2.2.2⟩
  · obtain ⟨⟨x, y, z, v⟩, p, q⟩ := k.1 n
    exact ⟨oneProof x y, ⟨strings.1 z, strings.2 v⟩, ⟨bindsTo p, bindsTo q⟩, stable_iff.2 (k.2.2.1 n)⟩
  · rw [many_eq]
    refine ofRepeatedly (k.2.1 l) adv id (fun c tr rs => ∃ s, (s, true) ∈ rs ∧ ¬ S.ExtractionSucceeds ⟨E, E'⟩ c.1 c.2 tr s) (fun (_, _) _ _ => rfl) fun (_, _) _ _ => ?_
    exact ⟨fun ⟨⟨_, _, _, _⟩, m, u⟩ => ⟨_, m, rfl, u⟩, fun ⟨(⟨n, r, π, o⟩, _), m, rfl, u⟩ => ⟨⟨n, r, π, o⟩, m, u⟩⟩
end Proofs.Games2
