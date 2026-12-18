-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Calls
import Proofs.Core.InSteps
import Proofs.Family.PublishedTwins

/-! Honest same-weights proofs are accepted. -/

noncomputable section
open scoped Classical
namespace Proofs.Family.Twins
open Statements Proofs.Pair Proofs.Core

theorem key_stays {K I W Pf S : Type} {prove : S → I → W → RandomizedAlgorithm (Pf × S)} {env h} : ∀ (V : InstanceVerifier I Pf) n (view : InstanceView K I Pf) s,
    ∀ v ∈ ((V.steps (.sample · .done) (fun state input => .query input fun a => .done (a, state)) prove env n view s).run h).support, v.key = view.key := by
  intro V
  induction V with
  | stop => intro _ _ _ _ m; cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | query _ _ ih => intro _ _ _ _ m; exact (ih _ _ _ _ _ m :)
  | sample _ _ ih => intro _ _ _ _ m; obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (ih _ _ _ _ _ m :)
  | requestProof _ ih =>
    rintro (_ | n) view s v m
    · cases (PMF.mem_support_pure_iff ..).1 m; rfl
    unfold InstanceVerifier.steps at m; split at m
    · cases (PMF.mem_support_pure_iff ..).1 m; rfl
    rw [RandomizedAlgorithm.run_bind] at m; obtain ⟨⟨_, _⟩, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (ih _ _ _ _ _ _ m :)

theorem last_of {A B C D : Type} {a : RandomizedAlgorithm A} {b : A → RandomizedAlgorithm B} {c : A → B → RandomizedAlgorithm C} {f : A → B → C → D} {h y}
    (m : y ∈ ((a >>= fun x => b x >>= fun u => c x u >>= fun v => pure (f x u v)).run h).support) : ∃ x u v, f x u v = y := by
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, rfl⟩ := m; exact ⟨_, _, _, rfl⟩
theorem split_back {A} {S : Encoding A} {c p C head π} (e : S.split c p = ((C, head), π)) : S.split C (head.append π) = ((C, head), π) := by
  cases e; exact congrArg (S.split c) (List.take_append_drop ..)

theorem _root_.Proofs.Closed.weightsKey (c : Closed) (h) : let P := c.separated.iop; (P.weights.keyPasses (P.makeKeys.evaluate h).1.1).evaluate h = true := by
  rw [show c.separated.iop = c.V.iop from (congrArg (·.iop) c.separated_eq).trans (Honest.own_iop c.V)]; exact ((Proved.indexerKeysPass c.V).2 h).1

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verifyRequest InstanceVerifier.steps Encoding.verify Encoding.split in
theorem accepts_honest {T : ExplicitSameWeights} {P : HolographicProtocol} (bare : T.iop.indices = [] ∧ T.iop.safeguard.index = none) (index : T.iop.weights.index = P.weights.index)
    (pass : ∀ h, (P.weights.keyPasses (P.makeKeys.evaluate h).1.1).evaluate h = true) : ∀ provider ∈ T.providers, provider.Complete → ∀ hash, ∀ keys ∈ T.iop.generateKeys.evaluate hash,
      ∀ n k (session : provider.stateful.Session n k), ∀ view ∈ ((session.real keys).run hash).support, ∀ C head π M head' π', view.key = (((C, head), π), (M, head'), π') →
      ∀ p r (x : RequestProof), ((p, r), x) ∈ view.proofs →
        (T.accepts C M (p, r, ⟨⟨head.append π, x.copy, none, keys.commitKeys.weights⟩, ⟨head'.append π', x.copy', none, {}⟩, M, x.batch, x.slotString⟩, x.opening)).evaluate hash = true := by
  rintro _ ⟨y, -, rfl⟩ done h keys made n k session view m C head π M head' π' e p r x u
  obtain ⟨a, b⟩ := done h keys made
  have yes := b n k session view m
  rw [e] at yes; replace yes := yes p r x u
  have empty := key_empty bare.1 p h keys made
  obtain ⟨⟨⟨w, g⟩, held⟩, _⟩ := session
  rw [StatefulProver.Session.real, RandomizedAlgorithm.run_bind] at m
  obtain ⟨⟨pub, s⟩, start, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl : _ = pub := e.symm.trans (key_stays _ _ _ _ _ m)
  simp only [PreprocessingArgument.Provider.stateful, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at start
  obtain ⟨⟨_, s₁⟩, one, start⟩ := (PMF.mem_support_bind_iff ..).1 start; obtain ⟨⟨_, _⟩, two, start⟩ := (PMF.mem_support_bind_iff ..).1 start; cases (PMF.mem_support_pure_iff ..).1 start
  have all := a w g held _ _ _ one _ _ _ two
  simp only [List.forall_mem_cons] at all
  obtain ⟨_, _, _, _⟩ := s₁
  obtain ⟨_, _, _, c⟩ := last_of (h := h) one; obtain ⟨_, _, _, d⟩ := last_of (h := h) two
  replace one := split_back (Prod.mk.inj c).1; replace two := split_back (Prod.mk.inj d).1
  cases (DeterministicAlgorithm.evaluate_bind ..).symm.trans made
  have key : (T.iop.makeKeys.evaluate h).1 = ((P.makeKeys.evaluate h).1.1, {}) := by
    simp only [HolographicProtocol.makeKeys, Encoding.indexer, index, bare.2, Option.elim_none, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  refine (Proved.checkAllInSteps T.iop h C M r p {} ⟨⟨head.append π, x.copy, none, _⟩, ⟨head'.append π', x.copy', none, {}⟩, M, x.batch, x.slotString⟩ x.opening).2 ⟨rfl, ?_, ⟨?_, ?_, nofun⟩, ⟨?_, ?_, nofun⟩, ?_⟩
  · simp only [HolographicProtocol.keyPasses, HolographicProtocol.index, bare.1, decides, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    erw [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_bind]; rfl
  · have := pass h; unfold Encoding.keyPasses Encoding.checkKey at this ⊢; rw [index]; erw [key]; exact this
  · dsimp only; erw [one]; exact all.2.2.1
  · simp only [Encoding.keyPasses, Encoding.checkKey, bare.2, decides, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, guard, if_true]; rfl
  · dsimp only; erw [two]; have := all.2.2.2.1; erw [key] at this; exact this
  · simp only [Option.getD_none]; erw [one, two, ← empty]; exact yes
end Proofs.Family.Twins
