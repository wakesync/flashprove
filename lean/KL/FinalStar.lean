-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStar.lean: several setups under common roots, in one view. -/
import KL.FinalRideLinks
import KL.FinalRestored
import KL.StarSpun
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Tied
variable {setup : Setup} {provider : Provider setup} {guard : Bool} (t : Tied provider guard)
/-- These rows of the root go with the setup's weights and safeguard. -/
def Matches (x : setup.Weights × setup.Safeguard) (y : Rows) : Prop := clip (t.root.half guard).shape y = y ∧ if guard then Bond.Equal t.root.pairs y x.2.1 else Bond.Equal t.root.pairs x.1.1 y
abbrev Rule : Type := {rows : setup.Weights × setup.Safeguard → Rows // ∀ x, t.Matches x (rows x)}
abbrev under (rule : t.Rule) : Tied provider guard := { t with rows := rule.1, equal := rule.2 }
def secret {x y} (k : t.Matches x y) : t.Rule × setup.kernel.Secrets := (⟨fun x' => if x' = x then y else t.rows x', fun x' => by dsimp only; split; exacts [‹x' = x› ▸ k, t.equal x']⟩, x)
/-- The root's texts, and the matrices that its proofs draw. -/
def told := (t.root.half guard, drawnKinds (t.root.on setup.schedules guard).kinds (Bridge.movesOf (t.root.half guard)))
end Tied
/-- **Setups, roots, and bonds or twins**, each between one setup and one root. A root is committed once, by the plans of one of its bonds. -/
structure Joint where
  (n m k : ℕ)
  setup : Fin n → Setup
  provider : ∀ i, Provider (setup i)
  budget : Fin n → LinkBudget
  setupOf : Fin k → Fin n
  rootOf : Fin k → Fin m
  guard : Fin k → Bool
  tie : ∀ e, Tied (provider (setupOf e)) (guard e)
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, guard e = guard (maker (rootOf e)) ∧ (tie e).told = (tie (maker (rootOf e))).told
namespace Joint
variable (J : Joint)
/-- Weights and safeguard of each setup, and the rows of each root. -/
structure Secrets where
  own : ∀ i, (J.setup i).Weights × (J.setup i).Safeguard
  rows : Fin J.m → Rows
  tied : ∀ e, (J.tie e).Matches (own (J.setupOf e)) (rows (J.rootOf e))
/-- A turn names its setup. -/
abbrev interfaceOfAll : Interface := (Ride.Linked Unit ℕ).all fun i => Option (J.setup i).Places
/-- Each root's ID and two files; each bond's proof, receipt and report. -/
abbrev Files : Type := (Fin J.m → Star.Posted) × (Fin J.k → List Bytes)
abbrev interface : Interface := J.interfaceOfAll.also J.Files
def limits [Lifetime] : Limits J.interface.Mode := .all (fun i => (J.provider i).limitsWithLinks.admits) Lifetime.turns (2 ^ 64) (2 ^ 64)
def Renews : Prop := ∀ i, (J.provider i).Renews (J.budget i)
/-- No bond begins as a setup's batch does; the bonds count as one more batch on a setup's copies; a root's copy has room for the places of all its bonds. -/
structure HasRoom : Prop where
  few : J.n ≤ 16 ∧ J.k ≤ 32
  apart : ∀ e i, Unrelated (J.tie e).root.papers.describe (J.setup i).schedules.describe
  setups : ∀ i, let opens := Scrolls.opens (J.setup i).schedules.pair; ∃ places, (opens ≤ places ∧ ∀ g, ∑ e with J.setupOf e = i ∧ J.guard e = g, (J.tie e).places ≤ places) ∧
    places * ((J.budget i).batches + 1) ≤ opens * (J.provider i).plans.serves (J.setup i).schedules.pair
  roots : ∀ j, let t := J.tie (J.maker j); ∑ e with J.rootOf e = j, (J.tie e).places ≤ t.places * t.plansOf.serves
/-- The same beside other tables. -/
def taking (tables : ∀ i, (J.provider i).Tables) : Joint := { J with provider i := (J.provider i).taking (tables i), tie e := { J.tie e with } }
end Joint
namespace Proof
section
variable {setup setup' : Setup} {provider : Provider setup} {provider' : Provider setup'} {g g' : Bool} (t : Tied provider g)
set_option maxHeartbeats 800000 in
theorem nodeFacts (budget blank) (renews : provider.Renews budget) {places} (wide : Scrolls.opens setup.schedules.pair ≤ places) (room : places * (budget.batches + 1) ≤ Scrolls.opens setup.schedules.pair * provider.plans.serves setup.schedules.pair) :
    let S : Spun p128 := setup.kernel; let A := (S.node provider.planned provider.tables (provider.plans.links setup.schedules.pair) provider.somePlaces budget).blanked blank; let z := sup S.toPair.sizes S.atLink.toPair.sizes
    Nonempty (A.Good ⟨places, budget.batches + 1, provider.planned.spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ z (provider.plans.links setup.schedules.pair).opens (2 ^ 53 + 2 ^ 48)) ∧
    (z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ 2 ^ 51) ∧ 0 < S.classes ∧
    ∀ x h, ∀ r ∈ (lawOf A.honest.sample).support, let a := (A.sides x r).evaluate h; ∀ c, ∃ w, S.Shares provider.planned provider.tables c x a.1 r.1 w (a.2 c).data.1 ∧ Shows (a.2 c) w := by
  intro S A _
  have c := (checked setup.accepted).1; have h := planned provider; have one := Spun.settled c
  obtain ⟨⟨a, b, d, e⟩, rare, guess, u, v, y, z⟩ := honest_plain (S := setup.kernel) h rfl rfl rfl
  obtain ⟨⟨some, links, hopes, light, -, rare'⟩, -⟩ := links_plain (S := setup.kernel) h renews.1 rfl rfl rfl renews.2.2.2 0 0
  obtain ⟨-, -, broad, start⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2
  have most : tier setup.schedules.pair ≤ 2 ^ 51 := by unfold tier; split <;> norm_num
  have s := S.seldom _ _ S.bareKinds id id provider.somePlaces c.passes a one provider.meets b e
  have s' := S.atLink.seldom _ _ S.bareKinds id id provider.somePlaces (Pair.atLink_passes c.passes (Spun.some_rule a provider.meets)) (of_decide_eq_true links).1 (Spun.atLink_settled one) (Spun.atLink_meets provider.meets) hopes e
  exact ⟨Spun.blankedGood c.passes one a provider.meets (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2).1.1 links ⟨fun x y c => (s.1 x y c).trans rare, fun x y => (s.2 x y).trans rare⟩
    ⟨fun x y c => (s'.1 x y c).trans rare', fun x y => (s'.2 x y).trans rare'⟩ guess (add_le_add (efforts provider).2 start) ⟨wide, room⟩ renews.2.1 blank,
    ⟨max_le (show 4 * S.widest + 2 ≤ _ by have : S.widest ≤ _ := u; omega) (show 4 * S.atLink.widest + 2 ≤ _ by have : S.atLink.widest ≤ _ := broad; omega), max_le u broad, max_le v v, max_le y start, max_le (z.trans most) (z.trans most)⟩,
    some, Spun.shown (L := provider.plans.links setup.schedules.pair) (first := provider.somePlaces) (budget := budget) c.passes one a provider.meets⟩
end
end Proof
end KL.Final
