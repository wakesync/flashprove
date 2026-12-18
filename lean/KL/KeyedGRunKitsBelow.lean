-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsBelow.lean: the kits' service behind the one-time indexes, with drawn tables and reports by slot, hides. After KL/KeyedOnceKitsHidden and KL/AskKits. -/
import KL.KeyedGRunKitsAsk
import KL.KeyedGRunBelow
noncomputable section
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference
variable {K : Kits}
theorem still_whole {provider : K.Provider} {Drawn : Type} {budget} {draw : RandomizedOracleAlgorithm Drawn} {outset w s} (k : ∀ kit, (provider.service w s kit).Still) : (provider.whole budget draw outset w s).Still :=
  OwnSlot.stillAll (I := Ride.Linked Unit ℕ) (s := fun kit => (provider.service w s kit).within (budget kit)) fun kit => AsRun.Proof.still_within (k kit) _
theorem still_behind {X : Type} {first : DeterministicOracleAlgorithm X} {provider : X → K.Provider} {w s kit} (k : ∀ x, ((provider x).service w s kit).Still) : ((Provider.behind first provider).service w s kit).Still := by
  rintro ⟨x, σ⟩ i a
  obtain ⟨p, e⟩ := k x σ i a
  exact ⟨p, by simp only [Provider.behind, LinkingService.behind, e]; rfl⟩
end KL.Keyed.Kits
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable [Lifetime] {J : Final.Beside}
variable (J) in
/-- The error of the service after its first step, and of the slots that are opened at their ask. -/
def unruledError : ℝ≥0∞ := J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * 2 ^ 47 * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + (1 / 2 ^ 249 + (2 ^ 47 : ℕ) * ((2 ^ 47 : ℕ) * (1 / 2 ^ 256))) +
  (Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))
variable (J) in
/-- With that of the rule. -/
def slotError : ℝ≥0∞ := unruledError J + 1 / 2 ^ 250
theorem slotError_le : slotError J + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 := by
  have a : ((J.copies * J.copies * 2 ^ 47 * 2 ^ 54 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) = J.copies ^ 2 / 2 ^ 155 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast; ring
  have b : (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (1 / 2 ^ 249 + (2 ^ 47 : ℕ) * ((2 ^ 47 : ℕ) * (1 / 2 ^ 256))) + 1 / 2 ^ 250 + (Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 : ℝ≥0∞) ≤
      J.keyedError + Lifetime.square / 2 ^ 181 := by
    rw [Final.Beside.keyedError]; simp only [Indexed.Proof.most]; over_turns
  exact le_of_eq_of_le (by rw [slotError, unruledError, a]; ring) (add_le_add b le_rfl)
namespace Proof
variable (w : J.Weights) (s : Safeguards J)
omit [Lifetime] in
theorem onceStill (rule : Rule J) (made kit) : ((rule.onceProvider made).service w s kit).Still := fun _ _ _ => ⟨_, rfl⟩
attribute [local irreducible] ZeroKnowledgeBy After.Wide in
set_option maxHeartbeats 800000 in
/-- One rule, ahead of the draw and of the rule for the hash function. -/
theorem slotsHideAt (rule : Rule J) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) : let budget kit := (J.site kit).budget
    ZeroKnowledgeBy (I := (tagged J).slotFace) (slotsInner standIn).perAsk
      (((Kits.Provider.behind (K := tagged J) J.making rule.onceProvider).whole budget (Kits.drawBehind J.making J.masters) (Kits.outsetBehind J.making rule.onceProvider budget rule.onceOutset) w s).asking () slotPart)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most Lifetime.turns) (unruledError J) := by
  intro budget
  have := Lifetime.least; have := Lifetime.most
  have few : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed).1
  have k := After.Wide.hides few fun made => Final.Beside.Proof.acrossWide (Final.Beside.Proof.formedOfOnce formed) (others := fun kit => ⟨(J.site kit).provider, rfl, rfl⟩) (Final.Beside.stamped J.own made) room standIn
    (Final.Beside.Proof.tiedAdopting _ (rule.fit w s)) (q := Indexed.Proof.most) (n := 2 ^ 47) (by unfold Indexed.Proof.most; omega)
  have real := Kits.real_behind (first := J.making) (provider := rule.onceProvider) (budget := budget) (draw := J.masters) (outset := rule.onceOutset) w s
  replace real := (congrArg (Mix.Real _ _) (funext fun made => (rule.onceWhole_isBeside made w s).trans (Final.Beside.Proof.sameTagged _ _ (rule.fit w s)))).mp real
  have k := Mix.hides (I := (tagged J).wholeFace) real (Mix.ideal_behind _) k
  let S (made : J.Made) := (Final.Beside.taggedFleetUnder standIn.tables (Final.Beside.stamped J.own made)).sites standIn.secrets
  have small made e m : (((S made).life e).Q m).slots ≤ 2 ^ 24 := onceSlots standIn _ e m
  let L : Limits (tagged J).wholeFace.Mode := Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most Lifetime.turns
  have k := OwnSlot.fewerRuns k (limits' := { L with parts := Lifetime.turns + L.batches }) (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega)
  have k := OwnSlot.askedKitsBehind S small (by norm_num) (some := fun made => (S made).slotsFrom) (ask := ()) (cut := slotPart) (fun _ => by computes) (limits := L)
    (Kits.still_whole fun kit => Kits.still_behind fun made => onceStill w s rule made kit) (fun b => OwnSlot.Paired.withLinks _ _) k
  exact k
variable {count : ℕ} (rules : Fin (count + 1) → Rule J) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32)
include formed room kits
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
/-- With the draw. -/
theorem slotsHideUnruled : ZeroKnowledgeBy (I := (tagged J).slotFace) (slotsInner standIn).perAsk
      (Kits.slotService (K := tagged J) J.making (fun i => (rules i).onceProvider) (J.site · |>.budget) J.masters (fun i => (rules i).onceOutset) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((Proof.staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (Proof.staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) Lifetime.turns Indexed.Proof.most Lifetime.turns) (unruledError J) :=
  undrawn (drawn_hides fun i => OwnSlot.fewerRuns (slotsHideAt w s (rules i) formed room standIn kits) (fun | ⟨_, none⟩, _, k => k | ⟨_, some _⟩, _, k => k i) le_rfl le_rfl le_rfl)
end Proof
theorem Proof.slotsHide {count : ℕ} (rules : Fin (count + 1) → Rule J) (w : J.Weights) (s : Safeguards J) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) :
    ZeroKnowledgeBy (I := (tagged J).slotFace) (slotsInner standIn).perAsk
      ((Kits.slotService (K := tagged J) J.making (fun i => (rules i).onceProvider) (J.site · |>.budget) J.masters (fun i => (rules i).onceOutset) w s).underRule endRule)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((Proof.staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (Proof.staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) Lifetime.turns Indexed.Proof.most Lifetime.turns) (slotError J) :=
  (Proof.slotsHideUnruled w s rules formed room standIn kits).underRule endRule_rare
end KL.Keyed.Beside
