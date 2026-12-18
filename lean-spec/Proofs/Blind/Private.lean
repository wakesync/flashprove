-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PickedInstallations
import Proofs.Own.Total

/-! An installation is its public part with the rest, and a simulator may be chosen from any installation with the same public part. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Joint
open Statements

variable {n : ℕ} (K : PublicInstallation n)

/-- What a site has beside the public part. -/
structure PrivateSite (i : Fin K.coServices.count) where
  accepted : (K.coServices.verifierDescription i).rooms.Planned (K.coServices.proverDescription i) (K.isPartial i)
  Fits : (K.coServices.verifierDescription i).iop.Secrets → (K.coServices.verifierDescription i).iop.BatchLayout → List (List Token × List Token) → Prop
  admitted : ∀ secrets p texts, Fits secrets p texts → (K.coServices.verifierDescription i).iop.Admitted p (withoutScores texts)
  total : ∀ secrets (p : (K.coServices.verifierDescription i).iop.BatchLayout) texts, K.isPartial i p.1 = false →
    (K.coServices.verifierDescription i).iop.Admitted p (withoutScores texts) → Fits secrets p texts
  renews : AllowsLinks ((K.coServices.verifierDescription i).contents 0).schedules (K.coServices.proverDescription i 0) (K.coServices.bound i).links (K.coServices.bound i).batches
  alone : List Token × List Token → (K.coServices.verifierDescription i).iop.BatchLayout

variable {K} in
abbrev PrivateSite.site {i} (p : PrivateSite K i) : CoService :=
  ⟨K.coServices.verifierDescription i, ⟨K.coServices.proverDescription i, K.isPartial i, p.accepted, p.Fits, p.admitted, p.total⟩, K.coServices.bound i, p.renews, p.alone⟩

/-- A judge's plans, with their contents written as given. -/
abbrev withContents {J : Judge} (P : JudgeProverSetup J) (X) (e : P.description = X) : JudgeProverSetup J := { P with description := X, accepted := e ▸ P.accepted }

theorem withContents_eq {J : Judge} (P : JudgeProverSetup J) (X e) : withContents P X e = P := by subst e; rfl

structure Private where
  site : ∀ i, PrivateSite K i
  last : ℕ
  tables : Fin (last + 1) → ∀ i, Tables (K.coServices.verifierDescription i)
  areWitnesses : ∀ c i, (tables c i).AllWitnesses (K.coServices.proverDescription i) (site i).Fits
  named : ∀ k, ∃ i g, K.coServices.commitmentOf i g = k
  alike : ∀ i g j g', K.coServices.commitmentOf i g = K.coServices.commitmentOf j g' → g = g' ∧ (site i).site.form g = (site j).site.form g
  placement : ∀ j, (K.judge j).iop.BatchLayout
  plans : ∀ j, Fin (last + 1) → JudgeProverSetup (K.judge j)
  same : ∀ j c, (plans j c).description = (K.server (.inr j)).proverDescription
  renews : ∀ j, let S := K.server (.inr j); AllowsLinks (K.judge j).contents.schedules S.proverDescription S.bound.links S.bound.batches
  witnesses : ∀ j c, (withContents (plans j c) _ (same j c)).AllWitnesses

variable {K}
abbrev Private.whole (p : Private K) (number : Fin K.coServices.commitments ↪ Fin n) : Installation n where
  coServices := ⟨K.coServices.count, fun i => (p.site i).site, p.last, p.tables, K.coServices.commitments, K.coServices.commitmentOf, p.named, p.alike⟩
  labelling := K.labelling
  ties := K.ties
  judges := K.judges
  judge j := ⟨K.judge j, p.placement j, (K.server (.inr j)).bound, fun c => withContents (p.plans j c) _ (p.same j c), p.renews j, fun _ => rfl⟩
  number := number
  judgeNumber j := (K.server (.inr j)).commitmentOf
  judgeLabelling := K.judgeLabelling

/-- The installation with another rest. -/
abbrev redo (V : Installation n) (p : Private V.publicPart) : Installation n := p.whole V.number

theorem redo_own (V : Installation n) [V.Total] : ∃ p, V = redo V p := by
  refine ⟨⟨fun i => let S := V.coServices.member i; ⟨S.proverDescription.accepted, S.proverDescription.Fits, S.proverDescription.admitted, S.proverDescription.total, S.renews, S.alone⟩, V.coServices.last, V.coServices.tables,
    V.coServices.areWitnesses, V.coServices.named, V.coServices.alike, fun j => (V.judge j).batchLayout, fun j => (V.judge j).proverSetup, fun j => (V.judge j).same, fun j => (V.judge j).renews,
    fun j c => (congrArg JudgeProverSetup.AllWitnesses (withContents_eq ..)).mpr (V.witnesses j c)⟩, ?_⟩
  have ext {last} (J : ServingJudge last) (plans a b) (e : plans = J.proverSetup) : J = ⟨J.judge, J.batchLayout, J.bound, plans, a, b⟩ := by subst e; rfl
  exact congrArg (Installation.mk V.coServices V.labelling V.ties V.judges · V.number V.judgeNumber V.judgeLabelling)
    (funext fun j => ext (V.judge j) _ _ _ (funext fun c => withContents_eq ((V.judge j).proverSetup c) _ ((V.judge j).same c)))

theorem redo_of {V₀ V : Installation n} [V.Total] (same : V.publicPart = V₀.publicPart) : ∃ p, V = redo V₀ p := by
  have own : ∃ (p : Private V.publicPart) (number : Fin V.publicPart.coServices.commitments ↪ Fin n), V = p.whole number ∧
      ∀ i g, number (V.publicPart.coServices.commitmentOf i g) = (V.publicPart.server (.inl i)).commitmentOf g :=
    (redo_own V).imp fun _ e => ⟨V.number, e, fun _ _ => rfl⟩
  rw [same] at own
  obtain ⟨p, number, e, k⟩ := own
  obtain rfl : number = V₀.number := DFunLike.ext _ _ fun j => by obtain ⟨i, g, rfl⟩ := V₀.coServices.named j; exact k i g
  exact ⟨p, e⟩

/-- A choice that works throughout each fibre of `known` is a function of what is known. -/
theorem by_known {α β : Sort*} (known : α → β) {F : β → Sort*} (some : ∀ K, F K) (G H : α → Prop) (P : ∀ V, F (known V) → Prop)
    (each : ∀ V₀, G V₀ → ∃ s₀ : F (known V₀), ∀ V, known V = known V₀ → H V → ∃ s, HEq s s₀ ∧ P V s) : ∃ f : ∀ K, F K, ∀ V, (∃ V₀, known V₀ = known V ∧ G V₀) → H V → P V (f (known V)) := by
  have (K : β) : ∃ s₀ : F K, (∃ V₀, known V₀ = K ∧ G V₀) → ∀ V, known V = K → H V → ∃ s, HEq s s₀ ∧ P V s := by
    by_cases h : ∃ V₀, known V₀ = K ∧ G V₀
    · obtain ⟨V₀, rfl, h⟩ := h
      exact (each V₀ h).imp fun _ k _ => k
    · exact ⟨some K, fun a => (h a).elim⟩
  choose f k using this
  refine ⟨f, fun V g h => ?_⟩
  obtain ⟨s, e, p⟩ := k _ g V rfl h
  exact eq_of_heq e ▸ p

end Proofs.Joint
