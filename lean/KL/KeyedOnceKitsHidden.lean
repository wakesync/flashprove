-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsHidden.lean: zero knowledge of the kits whose commit proofs and batches hash tags, up to the queries that indexers and pasting add. -/
import KL.KeyedOnceKitsMix
import KL.KeyedKitsHidden
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (ZeroKnowledge renewing)
open scoped ENNReal Classical
variable [Lifetime] {J : Final.Beside}
variable (J) in
/-- The error of the service after its first step, of the rule, and of the slots that stay shut. -/
def onceError : ℝ≥0∞ := J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * 2 ^ 47 * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + (1 / 2 ^ 249 + (2 ^ 47 : ℕ) * ((2 ^ 47 : ℕ) * (1 / 2 ^ 256))) + 1 / 2 ^ 250 +
  (Indexed.Proof.most : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))
theorem onceError_le : onceError J + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 := by
  have a : ((J.copies * J.copies * 2 ^ 47 * 2 ^ 54 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) = J.copies ^ 2 / 2 ^ 155 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast; ring
  have b : (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (1 / 2 ^ 249 + (2 ^ 47 : ℕ) * ((2 ^ 47 : ℕ) * (1 / 2 ^ 256))) + 1 / 2 ^ 250 + (Indexed.Proof.most : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 : ℝ≥0∞) ≤
      J.keyedError + Lifetime.square / 2 ^ 181 := by
    rw [Final.Beside.keyedError]; simp only [Indexed.Proof.most]; over_turns
  exact le_of_eq_of_le (by rw [onceError, a]; ring) (add_le_add b le_rfl)
namespace Proof
variable (rule : Rule J) (weights : J.Weights) (safeguards : Safeguards J)
theorem onceSlots (standIn : J.StandIn) (bytes e m) : ((((Final.Beside.taggedFleetUnder standIn.tables bytes).sites standIn.secrets).life e).Q m).slots ≤ 2 ^ 24 := by
  revert m
  simp only [Fleet.sites]
  generalize (Final.Beside.taggedFleetUnder standIn.tables bytes).split e = u
  obtain ⟨kit, number⟩ := u
  cases (number.1 != 0) <;> exact fun m => (Rooms.Proof.slots (Final.Beside.staff standIn.tables kit) ⟨m.1, m.2.1⟩).2
attribute [local irreducible] ZeroKnowledgeBy After.Wide in
set_option maxHeartbeats 800000 in
theorem onceHides (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) : let x := Final.Beside.secrets safeguards.1 weights; let budget kit := (J.site kit).budget
    ZeroKnowledgeBy (I := (tagged J).wholeFace) (onceInner standIn)
      (((((outers J).serving rule.onceProvider).whole budget (Kits.drawBehind J.making J.masters) (Kits.outsetBehind J.making rule.onceProvider budget rule.onceOutset) weights safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks ((staff rule weights safeguards kit).tagged.best.tells (x kit))))
      (Final.Beside.Proof.taggedLimits (tables rule weights safeguards) x Indexed.Proof.most) (onceError J) := by
  intro x budget
  have := Lifetime.least
  have few : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed).1
  have k := After.Wide.hides few fun made => Final.Beside.Proof.acrossWide (Final.Beside.Proof.formedOfOnce formed) (others := fun kit => ⟨(J.site kit).provider, rfl, rfl⟩) (Final.Beside.stamped J.own made) room standIn
    (Final.Beside.Proof.tiedAdopting _ (rule.fit weights safeguards)) (q := Indexed.Proof.most) (n := 2 ^ 47) (by unfold Indexed.Proof.most; omega)
  have real := Kits.real_behind (first := J.making) (provider := rule.onceProvider) (budget := budget) (draw := J.masters) (outset := rule.onceOutset) weights safeguards
  replace real := (congrArg (Mix.Real _ _) (funext fun made => (rule.onceWhole_isBeside made weights safeguards).trans (Final.Beside.Proof.sameTagged _ _ (rule.fit weights safeguards)))).mp real
  have k := (Mix.hides (I := (tagged J).wholeFace) real (Mix.ideal_behind _) k).underRule endRule_rare
  let S (made : J.Made) := (Final.Beside.taggedFleetUnder standIn.tables (Final.Beside.stamped J.own made)).sites standIn.secrets
  have small made e m : (((S made).life e).Q m).slots ≤ 2 ^ 24 := onceSlots standIn _ e m
  have k := OwnSlot.hidesKitsBehind S 1 small (some := fun made => (S made).firstSlotsFrom 1) (trim := firstSlots 1) (fun _ => by computes) k
  exact k
end Proof
/-- **Zero knowledge with links for kits whose keys name tags, behind the one-time indexes**, by a simulator that reads no rule. -/
theorem onceHidden {Key : Type} (key : Key → (tagged J).Place × ℕ) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (rule : Rule J)
    (starts : ∀ made, Kits.Starts (rule.onceProvider made) (J.site · |>.budget) J.masters (rule.onceOutset made)) (kits : J.last + 1 ≤ 32) {links N turns : ℕ}
    (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (few : turns * (J.last + 1) ≤ Lifetime.turns) : let P := (outers J).serving rule.onceProvider
    ZeroKnowledge (taggedRelation J key).withLinks (Kits.linking P key).argument (renewing links N turns) (Kits.simulator P key (onceInner standIn) Lifetime.turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then onceError J else 1 := by
  have f := Final.Beside.Proof.formedOfOnce formed
  refine Kits.zeroKnowledge (K := tagged J) (admits := fun w s kit => (Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Kits.starts_behind (first := J.making) starts) within ⟨few, by have := Lifetime.most; omega⟩ (fun w s name request v ok => ?_) fun w s => Proof.onceHides rule w s formed room standIn kits
  have fits := Final.Rooms.Proof.fitted (Proof.staff rule w s _) (untagged J (key name).1).2 (w.1 _, s.1 _) _ (absurd · ok.1) ok.2
  exact ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (key name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩
end KL.Keyed.Beside
