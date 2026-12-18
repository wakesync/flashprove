-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployExist
import Proofs.Extra.ShowTop
import Proofs.Goals.ExtraTogether

/-! Deployments serve. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Deploy
open Statements Proofs.Front Proofs.Core Reading
variable {z : Whole}

theorem move {D D' : KeyedSystem} (e : D = D') {H H' s s' F F'} (a : H ≍ H') (b : s ≍ s') (c : F ≍ F')
    (φ : ∀ D : KeyedSystem, D.Provers → Set D.Secrets → (∀ i, (D.iop i).Provability) → Prop) (k : φ D' H' s' F') : φ D H s F := by subst e; cases a; cases b; cases c; exact k

theorem cast_back {A B : Type} (e : A = B) (a : A) : ∃ b : B, b ≍ a := ⟨cast e a, cast_heq ..⟩

attribute [local irreducible] drawSalts in
theorem provers_serve {secrets Fits H} (m : H ∈ flashProveSystemTranslator.provers z secrets Fits) : let Z := z.translated.prover H secrets Fits
    ((H.draw.QueryBound 0 ∧ (∀ i, (H.provers i).DrawWithoutQueries) ∧ (∀ j m, (H.committer j m).QueryBound 0) ∧ ∀ e memory m ρ, (H.onlineProver e memory m ρ).QueryBound 0) ∧
      Z.QueryBound 0 (2 ^ 56)) ∧
    ∀ hash, ∃ keys ∈ z.translated.index.evaluate hash, ∀ n k (session : Z.Session n k), ∀ view ∈ ((session.real keys).run hash).support, z.translated.AllPass session.secrets.1 hash keys view.proofs := by
  obtain ⟨r⟩ := reading z
  obtain ⟨f, H', s, F, a, b, c, ⟨x, mx⟩, made⟩ := specified (r := r) m
  refine move f.parts_eq a b c (fun D H secrets Fits => let Z := D.prover H secrets Fits
    ((H.draw.QueryBound 0 ∧ (∀ i, (H.provers i).DrawWithoutQueries) ∧ (∀ j m, (H.committer j m).QueryBound 0) ∧ ∀ e memory m ρ, (H.onlineProver e memory m ρ).QueryBound 0) ∧
      Z.QueryBound 0 (2 ^ 56)) ∧
    ∀ hash, ∃ keys ∈ D.index.evaluate hash, ∀ n k (session : Z.Session n k), ∀ view ∈ ((session.real keys).run hash).support, D.AllPass session.secrets.1 hash keys view.proofs) ⟨?_, fun h => ⟨_, index_eq _ h, fun n k session => ?_⟩⟩
  · obtain ⟨y, M, rfl, -, fit⟩ := made x mx
    have one {a b α} {u : RandomTape → α} : RandomizedAlgorithm.QueryBound (do let ρ ← RandomTape.sample a b; pure (u ρ)) 0 := Keys.bound_after (fun _ => trivial) fun _ => Keys.bound_pure ..
    have two {a b c d} : RandomizedAlgorithm.QueryBound (do
        let ρ ← RandomTape.sample a b
        let ρ' ← RandomTape.sample c d
        pure fun g : Bool => if g then ρ' else ρ) 0 := Keys.bound_after (fun _ => trivial) fun _ => one
    have each {n} {α : Fin n → Type} (u : ∀ i, RandomizedAlgorithm (α i)) (h : ∀ i, (u i).QueryBound 0) : (inOrder u).QueryBound 0 := by
      induction n with
      | zero => exact Keys.bound_pure ..
      | succ n ih => exact Keys.bound_after (h 0) fun _ => Keys.bound_after (ih _ fun i => h i.succ) fun _ => Keys.bound_pure ..
    exact ⟨⟨each _ fun _ => Keys.bound_after (fun _ => trivial) fun _ => Keys.bound_after (Keys.bound_salts _) fun _ => Keys.bound_pure ..,
      fun | .inl i => (blind (f.tables i) _ (f.alone i) (y.coServices.scoresToTry i) :) | .inr j => ⟨two, two, fun _ _ => trivial⟩, fun _ _ => one, fun _ _ _ _ => one⟩, few _ y 0 _ _ fit.texts⟩
  · obtain ⟨y, M, e, own, fit⟩ := made _ session.secrets.2
    subst e
    exact serves (c := 0) fit f.consistent (index_eq _ h) session own

theorem read : Read := fun z r => ⟨⟨(some_fill ⊤).choose⟩, fun _ _ _ m => let ⟨f, H, s, F, a, b, c, d⟩ := specified (r := r) m; ⟨f, H, s, F, a, b, c, d.2, quiet (d.2 _ d.1.some_mem).choose⟩⟩

theorem _root_.Proved.systemsAreCompleteAndHide : delta% Statements.Goal.systemsAreCompleteAndHide := by
  refine ⟨fun z s F H m => ?_, hidden read⟩
  obtain ⟨r⟩ := reading z
  obtain ⟨⟨a, b⟩, c⟩ := provers_serve m
  exact ⟨a.2, index_few (some_fill (r := r) ⊤).choose, b, c⟩

end Proofs.Extra.Deploy
