-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Some witness picks given tables, or by a given rule. -/
import Direct.HonestOffer
import Direct.HonestPlanRig
import Prover.Batch
import Prover.Floats
noncomputable section
namespace Readable.Direct
open KL Offer
/-- The entries of tables, below 2 ^ 64. -/
abbrev Offer.seen (θ : Tabs F) := Offer.entries (Offer.joined θ)
/-- A rule takes one of the values of each set. -/
def Offer.Picker := {f : Set (Indices → F) → Indices → F // ∀ all, all.Nonempty → f all ∈ all}
open Classical in
/-- θ wherever θ serves. -/
def Offer.toward (θ : Tabs F) : Picker := ⟨fun all => if seen θ ∈ all then seen θ else epsilon (· ∈ all), fun all k => by
  dsimp only; split; exacts [‹_›, epsilon_spec k]⟩
namespace Rig
variable (R : Rig) (x : Values) (f : Picker) (θ : Tabs F)
/-- A prover that has copied the array x makes each pick by the rule f. -/
def Obeys : Prop := ∀ σ : Leaves F, σ (witnessId array.1) = x → ∀ {α : Type} [Nonempty α] (view : α → Values) (P : α → Prop),
  (∃ a, P a) → entries (view (pick (R.hid σ).leaves view P)) = f.1 ((entries <| view ·) '' {a | P a})
/-- It picks θ wherever θ serves. -/
def Picks : Prop := ∀ σ : Leaves F, σ (witnessId array.1) = x →
  ∀ P : Tabs F → Prop, P θ → seen (pick (R.hid σ).leaves Offer.joined P) = seen θ
variable {R x f θ} {σ : Leaves F} {m : Mind}
theorem Obeys.picks (h : R.Obeys x (toward θ)) : R.Picks x θ := fun σ e P k => (h σ e _ P ⟨θ, k⟩).trans (if_pos ⟨θ, k, rfl⟩)
theorem obeying (f : Picker) : ∃ x, ∀ R : Rig, R.held.lookup array.1 = none → R.wit.lookup array.1 = some array.2 → R.Obeys x f :=
  let ⟨x, h⟩ := pick_any f.1 f.2; ⟨x, fun R a b σ e _ _ => h _ (by simp only [Rig.hid, Rig.leaves, a, b, e]; rfl)⟩
variable [Setting] (e : σ (witnessId array.1) = x)
include e
/-- **The tables of batches** in integers and of classes. -/
theorem Picks.tabled [Outline] (k : R.Picks x θ) {Q Z plans} (a : Fulfils Q Z plans (R.hid σ).leaves θ) :
    seen ((m.tabled Q Z plans).get "table" · (R.hid σ)) = seen θ := k σ e _ a
/-- In bf16. -/
theorem Picks.tablesBy (k : R.Picks x θ) {P} (a : P (R.hid σ).leaves θ) : seen ((m.tablesBy P).get "table" · (R.hid σ)) = seen θ := k σ e _ a
/-- Further tables depend on coins, so they go by the rule. -/
theorem Obeys.seconds (k : R.Obeys x f) {more exact named} : let τ := (m.get "table" · (R.hid σ)); let P := Extends more exact named τ
    P θ → f.1 (seen '' {T | P T}) = seen θ →
      seen ((m.seconds more exact named).get "table" · (R.hid σ)) = seen fun i => if i ∈ more.map (·.id) then θ i else τ i := by
  intro τ P a b; funext l
  have := congrFun ((k σ e Offer.joined P ⟨θ, a⟩).trans b) l
  simp only [seen, entries, Offer.joined, Mind.seconds, Function.update_self] at this ⊢
  split; exacts [this, rfl]
end Rig
end Readable.Direct
