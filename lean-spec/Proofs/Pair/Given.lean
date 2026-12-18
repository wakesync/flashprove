-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Unfolded
import Proofs.Pair.Provider
import Proofs.Steps.SoundGames

/-! The compiler at given separators is the compiler for an IOP under them. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Pair
open Statements Proofs.Games Proofs.Core.At Proofs.Steps Proofs.Serves

theorem lift_map {α β} (a : DeterministicAlgorithm α) (f : α → β) : (a >>= fun x => pure (f x)).toRandomized = a.toRandomized >>= fun x => pure (f x) := by
  induction a with
  | done => rfl
  | query i k ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)

theorem blocks_via {P Cs Cs' : Type} {Keys Keys' Answer : P → Type} {ix : ∀ pp, DeterministicAlgorithm (Option (Keys pp))} {ix' : ∀ pp, DeterministicAlgorithm (Option (Keys' pp))} (up : ∀ pp, Keys pp → Keys' pp)
    (index : ∀ pp, ix' pp = ix pp >>= fun o => pure (o.map (up pp))) (cm : Cs' → Cs) {ε check check'} {Wrong : ∀ pp, Cs → Trace → Answer pp → Prop} {Wrong' : ∀ pp, Cs' → Trace → Answer pp → Prop}
    (passes : ∀ pp k C a h, DeterministicAlgorithm.evaluate h (check' pp (up pp k) C a) = true → DeterministicAlgorithm.evaluate h (check pp k (cm C) a) = true)
    (wrong : ∀ pp C Q a, Wrong' pp C Q a → Wrong pp (cm C) Q a)
    (z : Statements.RarelyFooled (Answer := Answer) ix ε check Wrong) : Statements.RarelyFooled ix' ε check' Wrong' := by
  intro n₀ n₁ n₂ c
  let down pp (y : Cs' × Bounded n₂ (Answer pp)) : Cs × Bounded n₂ (Answer pp) := (cm y.1, y.2)
  let first : RandomizedAlgorithm (Option (Σ pp, Keys pp × Cs' × Bounded n₂ (Answer pp))) :=
    c.1 >>= fun x => (ix x.1).toRandomized >>= fun o => o.elim (pure none) fun k => (x.2 (up _ k)).1 >>= fun y => pure (some ⟨x.1, k, y⟩)
  let d : ParameterAdversary Keys (fun pp => Cs × Bounded n₂ (Answer pp)) n₀ n₁ :=
    ⟨c.1 >>= fun x => pure ⟨x.1, fun k => ⟨(x.2 (up _ k)).1 >>= fun y => pure (down _ y), bound_bind (n := 0) (x.2 _).2 fun _ => trivial⟩⟩, bound_bind (n := 0) c.2 fun _ => trivial⟩
  have a : c.run ix' = first.withTrace >>= fun y => pure (y.1.map fun x => ⟨x.1, up _ x.2.1, x.2.2⟩, y.2) := by
    rw [← Extra.Transport.log_map]
    refine congrArg RandomizedAlgorithm.withTrace ?_
    simp only [first, bind_assoc, index, lift_map, pure_bind]
    exact bind_congr fun _ => bind_congr fun | none => rfl | some _ => by simp only [Option.map_some, Option.elim_some, bind_assoc, pure_bind]
  have b : d.run ix = first.withTrace >>= fun y => pure (y.1.map fun x => ⟨x.1, x.2.1, down _ x.2.2⟩, y.2) := by
    rw [← Extra.Transport.log_map]
    refine congrArg RandomizedAlgorithm.withTrace ?_
    simp only [first, d, bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun | none => rfl | some _ => by simp only [Option.map_some, Option.elim_some, bind_assoc, pure_bind]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z n₀ n₁ n₂ d)
  simp only [a, b, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨o, Q⟩ => ?_
  obtain _ | ⟨pp, k, C, p⟩ := o; · exact le_rfl
  simp only [Option.map_some, down, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  refine Proofs.Picked.bind_le _ fun x => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos ⟨passes _ _ _ _ _ k.1, wrong _ _ _ _ k.2⟩).ge

theorem as_blocks {R : IndexedRelation} {P Cm : Type} {spec : P → R.Spec} {N CK PK VK CP Pf : P → Type} {ix : ∀ pp, DeterministicAlgorithm (Option ((CK pp × CK pp) × (N pp → PK pp × VK pp)))} {S : ∀ pp, N pp → R.Request → Prop}
    {m : ∀ pp, CommitmentScheme R.Model (CK pp) Cm (CP pp)} {c : ∀ pp, CommitmentScheme R.Constraints (CK pp) Cm (CP pp)} {v : ∀ pp, VK pp → Cm → Cm → R.Request → Pf pp → DeterministicAlgorithm Bool} {E : ∀ pp, PreprocessingArgument.Extractor ⟨spec pp, N pp, CK pp, PK pp, VK pp, ix pp, S pp, Cm, CP pp, m pp, c pp, Pf pp, v pp⟩}
    {ε} {Answer : P → Type} {check Wrong} : PreprocessingArgument.RarelyFooled (Answer := Answer) E ε check Wrong ↔
      Statements.RarelyFooled ix ε (fun pp k (C : Cm × Cm) => check pp k C.1 C.2) fun pp C Q => Wrong pp ((E pp).model C.1 Q) ((E pp).constraints C.2 Q) :=
  forall₄_congr fun _ _ _ _ => iff_of_eq (congrArg (Prob · _ ≤ _) (bind_congr fun | (none, _) => rfl | (some ⟨_, _, (_, _), _⟩, _) => rfl))

variable {D : Type} (I : KeyedIOP D) {Spec : Type} {M C : Spec → Tensors → Prop} {V : Spec → Tensors → Tensors → ProofRequest → Prop} (spec : Spec) (x : DomainSeparators)
  (test : DeterministicAlgorithm Bool) (sep : DeterministicAlgorithm (Option DomainSeparators)) (S : I.iop.BatchLayout → ProofRequest → Prop)
  (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) (own : Set I.iop.Secrets)

abbrev oldAt : PreprocessingArgument ⟨Spec, Tensors, Tensors, ProofRequest, M, C, V⟩ := { (I.under x).oldCompiled spec test with Serves := S }
abbrev newAt : PreprocessingArgument ⟨Spec, Tensors, Tensors, ProofRequest, M, C, V⟩ := { I.compiled ⟨id, id, id⟩ spec sep with Serves := S }
abbrev oldBy : (oldAt I (M := M) (C := C) (V := V) spec x test S).Provider := { (I.under x).oldProvider (IsModel := M) (AreConstraints := C) (IsValid := V) spec test (H.under x) join own with }
abbrev newBy : (newAt I (M := M) (C := C) (V := V) spec sep S).Provider := { I.provider (R := ⟨Spec, Tensors, Tensors, ProofRequest, M, C, V⟩) ⟨id, id, id⟩ spec sep H join own with }
def upAt (k : I.iop.Keys) : (newAt I (M := M) (C := C) (V := V) spec sep S).Keys := (x.commitKeys k.1, fun p => ((x, (k.2 p).1), x, (k.2 p).2))
def downAt (k : (newAt I (M := M) (C := C) (V := V) spec sep S).Keys) : Unit × I.iop.Keys := ((), (k.1.1.key, k.1.2.key), fun q => ((k.2 q).1.2, (k.2 q).2.2))

variable {I spec x test sep S H join own} (given : sep = test >>= fun b => pure (if b then some x else none))
include given
theorem index_at : (newAt I (M := M) (C := C) (V := V) spec sep S).index = (oldAt I (M := M) (C := C) (V := V) spec x test S).index >>= fun o => pure (o.map (upAt I spec x sep S)) := by
  subst given
  refine (bind_assoc ..).trans (Eq.trans (bind_congr fun b => ?_) (bind_assoc ..).symm)
  cases b; · rfl
  exact Eq.symm ((bind_assoc (I.iop.under x).makeKeys (fun y => pure (some (y.1, fun p => ((p, y.2 p), p, (y.2 p).key)))) _).trans (bind_congr fun _ => rfl))

theorem made_at {h keys} (m : (newAt I (M := M) (C := C) (V := V) spec sep S).index.evaluate h = some keys) :
    ∃ k, (oldAt I (M := M) (C := C) (V := V) spec x test S).index.evaluate h = some k ∧ keys = upAt I spec x sep S k := by
  rw [index_at given, DeterministicAlgorithm.evaluate_bind] at m
  obtain ⟨k, a, b⟩ := Option.map_eq_some_iff.1 m
  exact ⟨k, a, b.symm⟩

omit given in
attribute [local irreducible] drawSalts withWorkFallback in
def readsAt (k) : Reads id id (fun _ => id) id (oldBy I (M := M) (C := C) (V := V) spec x test S H join own).stateful (newBy I (M := M) (C := C) (V := V) spec sep S H join own).stateful k (upAt I spec x sep S k) where
  secrets := id
  witness := id
  state := id
  start _ := (bind_pure _).symm
  step _ _ _ _ a := ⟨a, rfl, fun _ => (bind_pure _).symm⟩

theorem hides_at {Z c N ε} (z : HidesAfter (oldBy I (M := M) (C := C) (V := V) spec x test S H join own).stateful Z c (oldAt I (M := M) (C := C) (V := V) spec x test S).index N ε) :
    HidesAfter (newBy I (M := M) (C := C) (V := V) spec sep S H join own).stateful (named id (fun _ => id) id (fun _ => Z) (downAt I spec sep S)) c (newAt I (M := M) (C := C) (V := V) spec sep S).index N ε :=
  hides_named (e := id) (index := fun _ => _) (Y := fun _ => _) (fun h keys m => by
    obtain ⟨k, b, rfl⟩ := made_at given m
    exact ⟨b, ⟨readsAt k⟩⟩) fun _ => z

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verifyRequest in
theorem complete_at (z : (oldBy I (M := M) (C := C) (V := V) spec x test S H join own).Complete) : (newBy I (M := M) (C := C) (V := V) spec sep S H join own).Complete := by
  intro h keys m
  obtain ⟨k, b, rfl⟩ := made_at given m
  obtain ⟨c1, c2⟩ := z h k b
  refine ⟨c1, fun n j session view mv => ?_⟩
  obtain ⟨w, mw, rfl⟩ := (readsAt (test := test) k).real_support session mv
  intro key r proof shown
  obtain ⟨⟨⟨p, q⟩, π⟩, shown', e⟩ := List.mem_map.1 shown
  have last := c2 n j _ w mw p q π shown'
  cases e
  exact last

theorem rarely_at {E E' : Commitment × Bytes → Trace → Option Tensors} {ε} {Answer : Type} {check check' Wrong}
    (passes : ∀ k a b y h, DeterministicAlgorithm.evaluate h (check' () (upAt I spec x sep S k) a b y) = true → DeterministicAlgorithm.evaluate h (check () k a b y) = true)
    (z : PreprocessingArgument.RarelyFooled (A := fun _ : Unit => oldAt I (M := M) (C := C) (V := V) spec x test S) (Answer := fun _ => Answer) (fun _ => ⟨E, E'⟩) ε check Wrong) :
    PreprocessingArgument.RarelyFooled (A := fun _ : Unit => newAt I (M := M) (C := C) (V := V) spec sep S) (fun _ => ⟨E, E'⟩) ε check' Wrong :=
  as_blocks.2 (blocks_via (fun _ => upAt I spec x sep S) (fun _ => index_at given) id (fun _ k c y h => passes k c.1 c.2 y h) (fun _ _ _ _ => id) (as_blocks.1 z))

omit given in
attribute [local irreducible] drawSalts withWorkFallback in
theorem few_at {n} (z : ∀ x, (oldBy I (M := M) (C := C) (V := V) spec x test S H join own).QueryBound n) : (newBy I (M := M) (C := C) (V := V) spec sep S H join own).QueryBound n := by
  refine ⟨fun ⟨a, b, c, k⟩ w => ?_, fun ⟨a, b, c, k⟩ t g => ?_, fun k t r => (z k.1).2.2 k.2 t r⟩
  · have := (z ⟨a, a, b, b, fun _ => [], fun _ => [], fun _ => [], c.map fun y => (y, y)⟩).1 k w
    cases c <;> exact this
  · have := (z ⟨a, a, b, b, fun _ => [], fun _ => [], fun _ => [], c.map fun y => (y, y)⟩).2.1 k t g
    cases c <;> exact this

theorem binding_at {E E' : Commitment × Bytes → Trace → Option Tensors} {ε}
    (z : PreprocessingArgument.Binding (A := fun _ : Unit => oldAt I (M := M) (C := C) (V := V) spec x test S) (fun _ => ⟨E, E'⟩) ε) :
    PreprocessingArgument.Binding (A := fun _ : Unit => newAt I (M := M) (C := C) (V := V) spec sep S) (fun _ => ⟨E, E'⟩) ε :=
  ⟨rarely_at given (fun _ _ _ _ _ => id) z.1, rarely_at given (fun _ _ _ _ _ => id) z.2.1, rarely_at given (fun _ _ _ _ _ => id) z.2.2.1, rarely_at given (fun _ _ _ _ _ => id) z.2.2.2⟩

theorem sound_at {E E' : Commitment × Bytes → Trace → Option Tensors} {ε}
    (z : PreprocessingArgument.Sound (A := fun _ : Unit => oldAt I (M := M) (C := C) (V := V) spec x test S) (fun _ => ⟨E, E'⟩) ε) :
    PreprocessingArgument.Sound (A := fun _ : Unit => newAt I (M := M) (C := C) (V := V) spec sep S) (fun _ => ⟨E, E'⟩) ε :=
  rarely_at given (fun _ _ _ _ _ => id) z

end Proofs.Pair
