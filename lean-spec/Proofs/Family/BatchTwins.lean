-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BatchRows
import Proofs.Family.ClosedTwins
import Proofs.Family.Staged
import Proofs.Pair.Steps

/-! Same-weights proofs as batches of the empty request. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family.Twins
open Statements Proofs.Serves Proofs.Core.At Proofs.Pair.Steps
variable (T : ExplicitSameWeights) (H : HonestProvers T.iop) (join : H.Tape → H.Tape → H.Tape)
abbrev oldBy : T.argument.Provider := { T.iop.provider (R := equalModels) (spec := ()) (model := T.model) (constraints := T.reference) (request := id) H join with Holds w m := (w, m) ∈ T.domain }
abbrev newBy : T.batchArgument.Provider := { T.iop.batchProvider (R := equalModels) (spec := ()) (model := T.model) (constraints := T.reference) (request := id) H join with Holds w m := (w, m) ∈ T.domain, renew state := let empty := ((0, []), []); pure ((empty, empty), state) }
variable {T H join} {b : ℕ}
def down {P : HolographicProtocol} {A B : Type} (s : P.Secrets × (A × Salts) × B × ForBoth CommitOutput) : P.Secrets × A × Salts × ForBoth CommitOutput := (s.1, s.2.1.1, fun i => s.2.1.2 (4 + i.1, i.2), s.2.2.2)
def spread (d : List (ℕ × ProofRequest)) (π : RequestProof) : Staged.Shown ⊕ (Bytes × Bytes × Bytes) × List (Bytes × Bytes) := .inr ((π.copy, π.copy', π.batch), d.map fun _ => (π.slotString, π.opening))

attribute [local irreducible] drawSalts withWorkFallback
theorem start_eq (keys x) : (oldBy T H join).stateful.start keys x = Prod.map id down <$> ((newBy T H join).stateful ⟨0, b⟩).start keys x ∧
    ∀ h, ∀ y ∈ ((((newBy T H join).stateful ⟨0, b⟩).start keys x).run h).support, y.2.2.2.1 = none := by
  obtain ⟨⟨w, g⟩, _⟩ := x
  refine ⟨?_, fun h y m => ?_⟩
  · dsimp only [PreprocessingArgument.Provider.stateful, BatchArgument.Provider.stateful, HolographicProtocol.batchProvider, HolographicProtocol.provider, HolographicProtocol.compileBatches, HolographicProtocol.compile,
      ExplicitSameWeights.argument, ExplicitSameWeights.batchArgument, BatchArgument.Published, PreprocessingArgument.Published]
    simp only [map_bind, map_pure, bind_assoc, pure_bind, Prod.map, down, id, Nat.not_lt.2 (Nat.le_add_right 4 _), if_false]
  obtain ⟨⟨_, _, _, _, _⟩, -, m⟩ := mem_bind.1 m; obtain ⟨_, k, m⟩ := mem_bind.1 m; cases mem_pure.1 m
  iterate 3 obtain ⟨_, -, k⟩ := mem_bind.1 k
  cases mem_pure.1 k; rfl
theorem admitted {x l y u} (k : ((newBy T H join).stateful ⟨0, b⟩).Admits x l y u) : ∃ p d, y = some (p, d) ∧ u = [some emptyRequest] ∧ (∀ z ∈ d, z = (0, emptyRequest)) ∧
    ∀ l, (oldBy T H join).stateful.Admits x l (p, emptyRequest) () := by
  obtain ⟨⟨w, g⟩, _⟩ := x
  obtain _ | ⟨p, d⟩ := y; · exact absurd k.1 (Nat.not_lt_zero _)
  obtain ⟨rfl, v, z⟩ := k.2 p d rfl
  refine ⟨p, d, rfl, rfl, fun ⟨i, r⟩ m => ?_, fun _ => ⟨rfl, v _ (.head _)⟩⟩
  have := z i r m
  cases i <;> cases this; rfl
theorem prove_eq (keys) {s : (newBy T H join).State} (no : s.2.2.1 = none) (p) {d} (all : ∀ z ∈ d, z = (0, emptyRequest)) : ∃ core : RandomizedAlgorithm RequestProof,
    (oldBy T H join).stateful.prove keys (down s) (p, emptyRequest) () = (·, down s) <$> core ∧
    ((newBy T H join).stateful ⟨0, b⟩).prove keys s (some (p, d)) [some emptyRequest] = (spread d ·, s) <$> core := by
  obtain ⟨x, ⟨ρ, salts⟩, _, made⟩ := s; cases no
  have e (f : ℕ → Bytes × Bytes) : d.map (f ·.1) = d.map fun _ => f 0 := List.map_congr_left fun z m => all z m ▸ rfl
  refine ⟨Prod.fst <$> (oldBy T H join).stateful.prove keys (down (x, (ρ, salts), (), made)) (p, emptyRequest) (), ?_, ?_⟩ <;>
    dsimp only [PreprocessingArgument.Provider.stateful, BatchArgument.Provider.stateful, HolographicProtocol.batchProvider, HolographicProtocol.provider, HolographicProtocol.compileBatches, HolographicProtocol.compile,
      ExplicitSameWeights.argument, ExplicitSameWeights.batchArgument, BatchArgument.Published, PreprocessingArgument.Published, down] <;>
    simp only [map_bind, map_pure, bind_assoc, pure_bind, e, spread]
  rfl

/-- Each answer repeats a proof that the provider of single requests may give. -/
theorem repeats {n k keys h} (session : ((newBy T H join).stateful ⟨0, b⟩).Session n k) : ∀ view ∈ ((session.real keys).run h).support, ∀ l x a, l ++ [(x, a)] <+: view.proofs →
    (l.filterMap (·.2.getLeft?) = []) ∧ ∃ p d π, x = some (p, d) ∧ a = spread d π ∧ (∀ z ∈ d, z = (0, emptyRequest)) ∧
      ∃ one : (oldBy T H join).stateful.Session 0 1, ∃ v ∈ ((one.real keys).run h).support, v.key = view.key ∧ ((p, emptyRequest), π) ∈ v.proofs := by
  obtain ⟨e, no⟩ := start_eq (b := b) keys session.secrets
  refine Coupled.trace session (Inv := fun c l s => (c, down s) ∈ (((oldBy T H join).stateful.start keys session.secrets).run h).support ∧ s.2.2.1 = none ∧ l.filterMap (·.2.getLeft?) = [])
    (Good := fun c l x a => (l.filterMap (·.2.getLeft?) = []) ∧ ∃ p d π, x = some (p, d) ∧ a = spread d π ∧ (∀ z ∈ d, z = (0, emptyRequest)) ∧
      ∃ one : (oldBy T H join).stateful.Session 0 1, ∃ v ∈ ((one.real keys).run h).support, v.key = c ∧ ((p, emptyRequest), π) ∈ v.proofs)
    (fun s m => ⟨by erw [e, RandomizedAlgorithm.run_map]; exact (PMF.mem_support_map_iff ..).2 ⟨s, m, rfl⟩, no h s m, rfl⟩) fun c l x u s ok ⟨i, j, o⟩ r m => ?_
  obtain ⟨p, d, rfl, rfl, all, ok⟩ := admitted ok
  obtain ⟨core, old, new⟩ := prove_eq (b := b) keys j p all
  erw [new, RandomizedAlgorithm.run_map] at m
  obtain ⟨π, mπ, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine ⟨⟨o, p, d, π, rfl, rfl, all, ⟨session.secrets, 1, le_rfl, fun _ => .requestProof fun _ _ => .stop, fun _ _ _ => trivial, fun _ => some ((p, emptyRequest), ()), by rintro _ _ _ ⟨⟩; exact ok _⟩,
    { key := c, proofs := [((p, emptyRequest), π)] }, mem_bind.2 ⟨_, i, mem_bind.2 ⟨(π, down s), ?_, mem_pure.2 rfl⟩⟩, rfl, .head _⟩, i, j, by rw [List.filterMap_append, o]; rfl⟩
  erw [old, RandomizedAlgorithm.run_map]; exact (PMF.mem_support_map_iff ..).2 ⟨π, mπ, rfl⟩

attribute [local irreducible] HolographicProtocol.verifyRequest Encoding.verify
theorem complete_new (old : (oldBy T H join).Complete) : (newBy T H join).Complete ⟨0, b⟩ := fun h keys mk => by
  refine ⟨fun w g own C π ⟨_, _, _, _⟩ m C' π' s' m' => ?_, fun n j session view m l x a pre => ?_⟩
  · obtain ⟨s, u, e⟩ := Staged.commits (R := equalModels) (spec := ()) (model := T.model) (constraints := T.reference) (request := id) (key := keys.constraintsKey) m'
    have := (old h keys mk).1 w g own C π _ m C' π' s u
    erw [e] at this; exact this
  obtain ⟨no, p, d, π, rfl, rfl, all, one, v, mv, e, u⟩ := repeats session view m l x a pre
  have yes := (old h keys mk).2 _ _ one v mv p _ π u
  erw [no, ← e]
  exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun z k => all z k ▸ yes)
theorem accepted_new {h keys} {φ : Staged.Shown → T.iop.BatchLayout → ProofRequest → RequestProof → Prop}
    (old : ∀ n k (session : (oldBy T H join).stateful.Session n k), ∀ view ∈ ((session.real keys).run h).support, ∀ p r x, ((p, r), x) ∈ view.proofs → φ view.key p r x)
    {n k} (session : ((newBy T H join).stateful ⟨0, b⟩).Session n k) : ∀ view ∈ ((session.real keys).run h).support, ∀ p slot r copy copy' batch client opening,
      (some (p, [(slot, r)]), .inr ((copy, copy', batch), [(client, opening)])) ∈ view.proofs → φ view.key p r ⟨copy, copy', batch, client, opening⟩ := fun view m p slot r _ _ _ _ _ u => by
  obtain ⟨l, l', e⟩ := List.append_of_mem u
  obtain ⟨-, _, _, ⟨⟩, ⟨⟩, ⟨⟩, all, one, v, mv, e', u'⟩ := repeats session view m l _ _ ⟨l', (List.append_assoc ..).trans e.symm⟩
  cases all _ (.head _)
  exact e' ▸ old _ _ one v mv _ _ _ u'

def layer : Macro Staged.Shown (T.iop.BatchLayout × ProofRequest) RequestProof Staged.Shown (Option (T.iop.BatchLayout × List (ℕ × ProofRequest))) (Staged.Shown ⊕ (Bytes × Bytes × Bytes) × List (Bytes × Bytes)) :=
  ⟨id, fun y => y.toList.map (·.1, emptyRequest), fun c y πs => y.elim (.inl c) fun y => πs.head?.elim (.inl c) (spread y.2)⟩
theorem hides_new {S c N ε} (old : HidesAfter (oldBy T H join).stateful S c T.argument.index N ε) :
    HidesAfter ((newBy T H join).stateful ⟨0, b⟩) (Macro.simulator (fun _ : Unit => layer) (fun _ => S) (⟨(), ·⟩)) c T.batchArgument.index N fun n q k => ε n q (k * 1) := by
  refine hides_macro (Z := fun _ _ => (oldBy T H join).stateful) (index := fun _ => T.argument.index) (mul_one N).le (fun _ _ e => ⟨e, fun _ => old⟩) fun _ keys _ x k _ => ⟨x, fun _ => (), fun l y u _ ok => ?_, fun h _ => ?_⟩
  · obtain ⟨p, d, rfl, rfl, -, ok⟩ := admitted ok; exact ⟨le_rfl, ok _, trivial⟩
  obtain ⟨e, no⟩ := start_eq (b := b) keys x
  refine acts_of (fun s t => s.2.2.1 = none ∧ t.2 = down s) (fun β f g z => ?_) ?_
  · erw [e, RandomizedAlgorithm.run_map, PMF.bind_map]
    exact Coupled.bind_on fun y m => z y.2 (y.1, down y.2) ⟨no h y m, rfl⟩
  rintro l y u s ⟨c, _⟩ ok ⟨j, rfl⟩ β f g z
  obtain ⟨p, d, rfl, rfl, all, -⟩ := admitted ok
  obtain ⟨core, old, new⟩ := prove_eq (b := b) keys j p all
  simp only [Macro.make, layer, Option.toList, List.map, runAll]
  erw [new, old]
  simp only [RandomizedAlgorithm.run_map, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Function.comp_def]
  erw [RandomizedAlgorithm.run_map, RandomizedAlgorithm.run_map, PMF.bind_map, PMF.bind_map]
  exact congrArg _ (funext fun π => z _ _ _ ⟨j, rfl⟩)
theorem few_new {n} (old : (oldBy T H join).QueryBound n) (batch : ∀ key s u, ((newBy T H join).prove key s u).QueryBound n) : (newBy T H join).QueryBound n := by
  refine ⟨old.1, fun key ⟨w, first, o, made⟩ g => bound_unmap (Prod.map id down) _ ?_, fun _ => trivial, batch⟩
  convert old.2.1 key (w, first, o, made) g using 1
  dsimp only [HolographicProtocol.batchProvider, HolographicProtocol.compileBatches, HolographicProtocol.provider, HolographicProtocol.compile, ExplicitSameWeights.argument, ExplicitSameWeights.batchArgument]
  simp only [map_bind, map_pure, Prod.map, down, id, Nat.not_lt.2 (Nat.le_add_right 4 _), if_false]

set_option smartUnfolding false in
/-- The row on binding. -/
theorem binds_eq {E X ε Answer check Wrong} : BatchArgument.Extractor.RarelyFooled (A := T.batchArgument) ⟨E, X⟩ ε (Answer := Answer) check Wrong =
    PreprocessingArgument.Extractor.RarelyFooled (A := T.argument) ⟨E, X⟩ ε (Answer := Answer) check Wrong := rfl
end Proofs.Family.Twins

namespace Proofs.ClosedTwin
open Statements Proofs.Family Proofs.Family.Twins Proofs.Keys Proofs.Core.At Proofs.Extra.Equal
def ServesBatches (T : ExplicitSameWeights) (N : ℕ) : Prop :=
    (∀ provider ∈ T.batchProviders, provider.QueryBound (2 ^ 55) ∧ ∀ k, provider.Complete ⟨0, k⟩) ∧
    ∃ simulator, ∀ provider ∈ T.batchProviders, (provider.stateful ⟨0, N⟩).Hides T.batchArgument.index simulator N fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1
variable {c : Closed} (t : ClosedTwin c.V) (domain) [c.Whole] {own N'} (plans : (t.protocol c.files).proofs (c.prover, own) = some N')
include plans
attribute [local irreducible] drawSalts withWorkFallback in
theorem servesBatches {N} (le : N ≤ min N' (2 ^ 15)) : ServesBatches (t.explicit (some (c.prover, own)) domain) N := by
  letI := Closed.intake fun _ => c
  let T := t.explicit (some (c.prover, own)) domain
  obtain ⟨⟨few, old⟩, -⟩ := t.saysServes domain plans le
  obtain ⟨S, all⟩ := interp_hides (d := c.files) (e := t.files) (E := t.E) t.labels (t.protocol c.files).compared (pure true) (c.prover, own)
  refine ⟨?_, Pair.Steps.Macro.simulator (fun _ : Unit => layer (T := T)) (fun _ => S) (⟨(), ·⟩), ?_⟩ <;> rintro _ ⟨y, m, rfl⟩
  · obtain ⟨a, b⟩ := old _ ⟨y, m, rfl⟩
    refine ⟨few_new a fun ⟨p, index⟩ ⟨x, ⟨ρ, salts⟩, ρ', made⟩ u => ?_, fun _ => complete_new b⟩
    obtain ⟨_, ⟨held, setup, passes, weights, σ, σ', -, -, rfl⟩, rfl⟩ := m
    refine bound_after (fun _ => trivial) fun τ => bound_after (bound_salts _) fun s => bound_before ?_ fun _ => bound_pure ..
    refine Keys.bound_mono (costs_batch (P := t.E.iop.under t.labels) (n := 2 ^ 53) (fun second => KL.effort (t.E.joint.schedules.moves.at second))
      (fun _ _ _ _ _ => effort_schedule _ _ _ _ _ _ _ _) (fun _ _ _ _ _ => even_follow _ _ _ _ _ _) ?_ (by norm_num)).bound (by norm_num)
    rw [show (t.E.iop.under t.labels).randomString.length = _ from string_length t.E.joint ⟨c.V.model, ⊤, ⊤⟩]
    exact (MasterRuns.modest_joint ⟨t.E, own, _, passes⟩).batch
  have valid := t.valid domain plans (let ⟨z, k, _⟩ := m; ⟨z, k⟩)
  have z := all domain y m N ((le.trans (min_le_left ..)).trans_eq (Twins.plans (t.proving plans)).2.symm)
  replace z : HidesAfter (oldBy T y.1 y.2).stateful S 1 T.argument.index N fun n m k => bound (n + m) (min k N) := fun n m k session =>
    z n m k { session with fair := fun v y u e => ⟨(session.fair v y u e).1, (session.fair v y u e).1 ▸ valid _ session.secrets.2⟩ }
  refine hides_one (picked 1 (fun _ => few) (fun _ => hides_new z) fun n m k => ?_)
  split; swap; · exact .inl le_rfl
  exact .inr (bound_le ((min_le_right ..).trans (le.trans (min_le_right ..))) (by omega))
end Proofs.ClosedTwin
