-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceDrawn.lean: statements 4 and 5 under keys for batch and one-time files, with drawn routines and with draws from the provider's secret keys. After KL/FinalKeyedDrawn. -/
import KL.FinalOnceServe
import KL.FinalKeyedDrawn
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Provider
variable {setup : Setup} (provider : Provider setup) {safeguard : setup.Safeguard} {weights : setup.Weights} {count : ℕ} (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights)
/-- It first draws its routine. The change is that of Provider.drawnThen‡. -/
def onceDrawn {J : Interface} (change : Service (keyedBatches setup.Places) → Service J) (keys : Option (KeyPlan J.Call)) : Service J := Service.underRule endRule <| fromKeys keys <| drawnService fun i => change (provider.onceAlone (routines i))
def onceDrawnWithLinks (budget : LinkBudget) (keys : Option (KeyPlan (keyedTurns setup.Places).Call)) : Service (keyedTurns setup.Places) :=
  Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.onceRenewing (routines i) budget
end Provider
namespace Once.Proof
open Final.Proof
variable {setup : Setup} (provider : Provider setup) {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
section
variable (formed : setup.Formed) {step : Stamping Seal setup.Places} {P : Type} (kept : step.Made → List ProofFiles → P) {more} (few : step.run.QueryBound more) (once : ∀ z cs files, ((step.stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49)) (le : more ≤ 2 ^ 43)
include formed few once le
theorem aloneAsksBehind : (provider.aloneBehind step kept routine).AsksAtMost (2 ^ 51) (2 ^ 54) 0 := by
  have k := efforts provider; have c := checked setup.accepted
  have a : (Setup.addingBehind step kept).Asks (2 ^ 48 + 2 ^ 49) (5 * 2 ^ 47 + 4) :=
    Recast.Asks.behind (Spun.stampedAsks (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp c.1 formed c.2.1 once)
  have b : (provider.bareBehind step routine).AsksAtMost (more + setup.schedules.pair.sizes.start) setup.schedules.pair.batchEffort 0 := .after few fun z =>
    Keyed.Proof.asksOnce (S := setup.kernel.under (setup.names (step.bytes z)) (step.bytes z).batch.length) _ _ (Pair.passes_named _ _ (Keyed.Proof.ready formed provider).1.1) _
  exact asks_more (Guarded.asks_change (Recast.asks a b) _) (by omega) ((add_le_add_left k.2 _).trans (by norm_num))
theorem renewingAsksBehind {budget} (renews : provider.Renews budget) : (provider.renewingBehind step kept budget routine).AsksAtMost (2 ^ 51) (2 ^ 54) 0 := have k := efforts provider
  asks_more (asksBehind formed provider routine kept few once budget) (by omega) ((add_le_add_left (add_le_add k.2 (of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2).2.2.2) _).trans (by norm_num))
end
set_option exponentiation.threshold 600 in
theorem price {b} (few : b ≤ 2 ^ 15) : KeyPlan.price (2 ^ 64 + 2 ^ 51 + b * 2 ^ 54) b ≤ 1 / 2 ^ 165 := by
  simp only [KeyPlan.price, VerifiableInference.sharedError]; grw [few]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
/-- From each service on one copy to the one that draws among them. -/
theorem drawnClosed {J : Interface} {A B n more} {S : Fin (n + 1) → Service J} {X : ServiceSimulator J A B} {leak admits parts P} (le : more ≤ 2 ^ 43) (keys) (blind : ∀ hash view log, P hash view → P hash { view with queryLog := log }) :
    let limits : Limits J.Mode := ⟨admits, provider.batchLimit, 2 ^ 64, parts⟩; let service := Service.underRule endRule (fromKeys keys (drawnService S))
    (∀ i, (HoldsInEveryRun (S i) limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → P hash view) ∧ (S i).AsksAtMost (2 ^ 51) (2 ^ 54) 0 ∧
      ZeroKnowledgeBy X (S i) leak limits (setup.kernel.leakError provider.planned (up provider.plans.tails.count) provider.batchLimit (2 ^ 64 + provider.batchLimit * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more))) →
    HoldsInEveryRun service limits P ∧ ZeroKnowledgeBy X service leak limits (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0) := fun k =>
  ⟨keyed_holds keys blind fun i => (k i).1, undrawn (keyed_hides keys (fun i => (k i).2) (aloneSmall provider le_rfl le_rfl le) (price (min_le_right ..)))⟩
variable (formed : setup.FormedOnce)
include formed
theorem aloneAsks : (provider.onceAlone routine).AsksAtMost (2 ^ 51) (2 ^ 54) 0 := aloneAsksBehind provider routine formed.1 _ (PublicFiles.cheap formed setup.accepted).1 (PublicFiles.cheap formed setup.accepted).2 (by norm_num)
theorem renewingAsks {budget} (renews : provider.Renews budget) : (provider.onceRenewing routine budget).AsksAtMost (2 ^ 51) (2 ^ 54) 0 :=
  renewingAsksBehind provider routine formed.1 _ (PublicFiles.cheap formed setup.accepted).1 (PublicFiles.cheap formed setup.accepted).2 (by norm_num) renews
end Once.Proof
/-- **4 and 5 under keys, with drawn routines and the provider's keys.** The simulators draw none, so the list is hidden too. -/
theorem Once.drawn [Lifetime] {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights count}
    (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) :
    (∀ keys, let service := provider.onceDrawn routines id keys
      HoldsInEveryRun service provider.limits (provider.OnceServed safeguard weights) ∧
      ZeroKnowledgeBy standIn.onceSimulator service (provider.leakWithBits safeguard weights) provider.limits (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
    ∀ budget, provider.Renews budget → ∀ keys, let service := provider.onceDrawnWithLinks routines budget keys
      HoldsInEveryRun service provider.limitsWithLinks (provider.OnceServedWithLinks budget safeguard weights) ∧
      ZeroKnowledgeBy (standIn.onceSimulatorWithLinks budget) service (provider.leakWithLinks safeguard weights) provider.limitsWithLinks (keyedHidingErrorWithLinks setup + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨fun keys => Proof.drawnClosed provider (by norm_num) keys (fun _ _ _ => id) fun i => ⟨Proof.servesAlone formed provider _, Proof.aloneAsks provider _ formed, Proof.hidesAlone formed provider standIn samePlans (routines i)⟩,
    fun _ renews keys => ⟨keyed_holds keys (fun _ _ _ => id) fun i => Proof.renewing formed provider (routines i) renews,
      undrawn (keyed_hides keys (fun i => ⟨Proof.renewingAsks provider _ formed renews, Proof.hidesRenewing formed provider standIn samePlans (routines i) renews⟩) (Proof.renewingSmall renews.2.2.1 (by norm_num))
        (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 51) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩
end KL.Final
