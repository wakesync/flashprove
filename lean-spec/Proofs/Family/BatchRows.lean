-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BatchSound
import Proofs.Family.PublishedRunning
import Proofs.Family.PublishedSlots

/-! Rows of other theorems that name the argument. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Family
open Statements Proofs.Extra.Hold

theorem serves_one {R : IndexedRelation} {P : HolographicProtocol} {s : R.Spec} {m c q key r} : (P.compileBatches s m c q).Serves key [some r] ↔ (P.compile s m c q).Serves key r :=
  and_congr_left' ⟨fun k => k r (.head _), fun k _ u => Option.some.inj (List.mem_singleton.1 u) ▸ k⟩
variable {claim : ProtocolClaim} {P : ExplicitProtocol claim}
theorem serves_eq {key r} : P.batchArgument.Serves key [some r] = P.argument.Serves key r := propext serves_one
set_option smartUnfolding false in
theorem rarely_eq {E E' ε Answer check Wrong} : (P.batchExtractor E E').RarelyFooled (Answer := Answer) ε check Wrong = (P.extractor E E').RarelyFooled (Answer := Answer) ε check Wrong := rfl

set_option smartUnfolding false in
theorem announced (P : ExplicitProtocol claim) (i : ℕ)
    (small : P.batchArgument.index.toRandomized.QueryBound i)
    (E E') (δ ε : ℕ → ℝ≥0∞)
    (stable : IsStable (fun C Q => (E C Q, E' C Q)) δ)
    {Answer : Type} (check Wrong)
    (rarely : (P.batchExtractor E E').RarelyFooled (Answer := Answer) ε check Wrong)
    (n : ℕ) (adversary : P.batchArgument.Keys → Bounded n
      ((Commitment × Bytes) × (Commitment × Bytes) × Answer)) :
    Prob (do
        let (some (keys, (C, head), (C', head'), answer), all) ←
          (afterIndexer P.batchArgument.index adversary).withTrace | pure False
        let passes ← (check keys (C, head) (C', head') answer).toRandomized
        let After (D : Commitment) (Q : Trace) :=
          Q <+: all ∧ List.ofFn D ∈ Q.queries
        pure (passes = true ∧ ¬ ∃ M B,
          (∀ Q, After C Q → E C Q = M) ∧ (∀ Q, After C' Q → E' C' Q = B) ∧
          ¬ Wrong M B answer))
      {won | won} ≤ ε n + δ (i + n) :=
  Single.digestsAnnouncedInStages P i small E E' δ ε stable check Wrong (rarely_eq.mp rarely) n adversary

set_option smartUnfolding false in
/-- The two games of CommitProofsRejectNonSecrets. -/
theorem nonSecrets_eq {E E' size size' ε} : let (S, S') := (P.iop.weights, P.iop.safeguard)
    (let X := P.batchExtractor E E';
      X.RarelyFooled ε (fun _ (C, _) _ => S.passesOnMatrix size (ofSafeguard := false) P.iop.drawString C)
        (fun model _ (_, M, _) => ¬ ∃ w ρ, P.model w ∈ model ∧ ∀ string, S.HasMatrix size w ρ M string) ∧
      X.RarelyFooled ε (fun _ _ (C', _) => S'.passesOnMatrix size' (ofSafeguard := true) P.iop.drawString C')
        fun _ constraints (_, M, _) => ¬ ∃ g ρ, P.constraints g ∈ constraints ∧ ∀ string, S'.HasMatrix size' g ρ M string) =
    (let X := P.extractor E E';
      X.RarelyFooled ε (fun _ (C, _) _ => S.passesOnMatrix size (ofSafeguard := false) P.iop.drawString C)
        (fun model _ (_, M, _) => ¬ ∃ w ρ, P.model w ∈ model ∧ ∀ string, S.HasMatrix size w ρ M string) ∧
      X.RarelyFooled ε (fun _ _ (C', _) => S'.passesOnMatrix size' (ofSafeguard := true) P.iop.drawString C')
        fun _ constraints (_, M, _) => ¬ ∃ g ρ, P.constraints g ∈ constraints ∧ ∀ string, S'.HasMatrix size' g ρ M string) := rfl

theorem Members.batches {whole} (k : Members P whole) (yes : whole) : ∀ w g, let IsValid := classRelation.IsValid claim.spec (P.model w) (P.constraints g)
    (∃ key r, P.batchArgument.Serves key [some r] ∧ IsValid r) ∧ ∀ r, IsValid r → r.score.sum_level = some 0 → ∃ r' reply, IsValid r' ∧ r'.score = r.score ∧
      (∃ key bits, P.batchArgument.Serves key [some { r' with reply, bits }]) ∧ ∀ bits, ¬ IsValid { r' with reply, bits } := by
  refine fun w g => (k.2.2.2 yes w g).imp (.imp fun _ => .imp fun _ => .imp_left serves_eq.mpr) fun z r a b => ?_
  exact (z r a b).imp fun _ => .imp fun _ => .imp_right (.imp_right (.imp_left (.imp fun _ => .imp fun _ => serves_eq.mpr)))

attribute [local irreducible] drawSalts withWorkFallback
theorem stateful_few {R} {A : BatchArgument R} {provider : A.Provider} {b} (k : provider.QueryBound b) (bound) : (provider.stateful bound).QueryBound (2 * b) b :=
  let ⟨x, y, z, v⟩ := k
  ⟨fun _ _ => Keys.bound_mono (Keys.bound_bind (x ..) fun _ => Keys.bound_before (y ..) fun _ => Keys.bound_pure ..) (two_mul b).ge,
    fun _ _ => fun | none, _ => Keys.bound_before (z ..) fun _ => Keys.bound_pure .. | some _, _ => Keys.bound_before (v ..) fun _ => Keys.bound_pure ..⟩
section
variable {R : IndexedRelation} {P : HolographicProtocol} {s : R.Spec} {m c q H join}
theorem prove_stays {h key state batch y} (u : y ∈ (((P.batchProvider (spec := s) (model := m) (constraints := c) (request := q) H join).prove key state batch).run h).support) : y.2 = state := by
  obtain ⟨_, -, u⟩ := mem_then u; obtain ⟨_, -, u⟩ := mem_then u; obtain ⟨_, -, u⟩ := mem_then u
  cases mem_pure u; rfl
/-- Only renewals change the state, and the work doesn't depend on what is disclosed. -/
theorem keeps (bound) : let Z := (P.batchProvider (spec := s) (model := m) (constraints := c) (request := q) H join).stateful bound
    (∀ hash keys state, ∀ x ∉ ({none} : Set _), ∀ u proof next, (proof, next) ∈ ((Z.prove keys state x u).run hash).support → next = state) ∧
    ∀ keys state p disclosed disclosed' u, discard (Z.prove keys state (some (p, disclosed)) u) = discard (Z.prove keys state (some (p, disclosed')) u) := by
  refine ⟨?_, fun _ _ _ _ _ _ => by simp only [BatchArgument.Provider.stateful, discard_bind, discard_pure]⟩
  rintro h keys state (_ | x) ne u proof next k; · exact (ne rfl).elim
  obtain ⟨y, a, k⟩ := mem_then k
  cases mem_pure k; exact prove_stays a
end
end Proofs.Family
