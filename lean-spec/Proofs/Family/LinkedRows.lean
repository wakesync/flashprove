-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BuiltLinked

/-! Linked provers draw without queries, and serve given reference weights. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Linked
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Extra
variable {n : ℕ} {s : Fin (n + 1) → Seated} {number chosen} (k : Facts s number chosen)

def Frugal (P T : Fin (n + 1) → HolographicProtocol) (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) : Prop :=
  (allIndexers fun i => (P i).generateKeys).toRandomized.QueryBound (2 ^ 60) ∧ ∀ secrets, ∀ H ∈ provers secrets,
    H.draw.QueryBound 0 ∧ (∀ m, (H.committer m).QueryBound 0) ∧ ∀ i, (H.provers i).DrawWithoutQueries ∧ ∀ memory m ρ, (H.onlineProver i memory m ρ).QueryBound 0
theorem Frugal.moved {P P' T T' : Fin (n + 1) → HolographicProtocol} {a : P = P'} {b : T = T'} {f} (k : Frugal P' T' f) : Frugal P T (moved a b f) := by subst a b; exact k
theorem given_moved {P P' : Fin (n + 1) → HolographicProtocol} {a : P = P'} {T T' : Fin (n + 1) → ExplicitSameWeights} (e : T = T') {b : (T · |>.iop) = (T' · |>.iop)} {f}
    (k : ∀ y ∈ (T' 0).domain, ∃ x, (f {(x, y.safeguard)}).Nonempty) : ∀ y ∈ (T 0).domain, ∃ x, (moved a b f {(x, y.safeguard)}).Nonempty := by subst a e; exact k
include k
attribute [local irreducible] drawShared in
theorem frugal : Frugal (s · |>.iop) (s · |>.comparison) (provers s number) := by
  have := k.few
  refine ⟨Keys.bound_mono (Shared.all_few fun i => (Honest.index_few (I := Core.interp (s i).c.files (s i).c.V (ownLabels _)) (spec := (s i).c.onTensors) (test := pure true) (by exact trivial) (string_short _) (light_with _ _)).bound) (by omega), ?_⟩
  rintro _ _ ⟨f, rfl, -⟩
  have one {a b α} {u : RandomTape → α} : RandomizedAlgorithm.QueryBound (do let ρ ← RandomTape.sample a b; pure (u ρ)) 0 := Keys.bound_after (fun _ => trivial) fun _ => Keys.bound_pure ..
  exact ⟨Sites.bound_inOrder (q := 0) fun _ => Sites.bound_drawShared _, fun _ => one, fun i => ⟨(blind (f.tables i) _ (f.alone i) (f.scores i) :), fun _ _ _ => one⟩⟩
theorem given (same : (s 0).t.Mirrors) : ∀ y ∈ (s 0).t.matching, ∃ x, (provers s number {(x, y.2)}).Nonempty := fun y ⟨w, _, fine⟩ => by
  obtain ⟨x, m, f, held, rfl, -⟩ := exist k 0 w (fun _ => none) nofun
  have e := ((same.2 _ m).1 (held.2.2 0)).symm.trans ((same.2 _ y.2).1 fine)
  exact ⟨x, _, f, rfl, ⟨_, rfl⟩, by rintro _ rfl; exact ⟨held.1, held.2.1, fun i => (congrArg _ e).mp (held.2.2 i)⟩⟩
end Proofs.Linked
