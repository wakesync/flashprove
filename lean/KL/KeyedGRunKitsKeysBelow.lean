-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysBelow.lean: the kits' service with drawn tables, keys and reports by slot hides; its start, draw by draw. After KL/KeyedGRunKitsBelow. -/
import KL.KeyedGRunKitsKeysHides
import KL.KeyedGRunKitsBelow
noncomputable section
open scoped ENNReal in
open FlashProve FlashProve.Compiler VerifiableInference in
theorem KL.Keyed.Kits.derivedHides {K : KL.Keyed.Kits} {X Drawn A B : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {budget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (plan : KL.KeyPlan K.Turn) {w s more a b}
    (few : first.asExperimentStep.QueryBound more) (asks : ∀ i x, ((p i x).whole budget draw (outset i x) w s).AsksAtMost a b 0) {S : ServiceSimulator K.slotFace A B} {leak admits turns q parts ε}
    (zk : ZeroKnowledgeBy S (slotService first p budget draw outset w s) leak (Limits.all admits turns q parts) ε) :
    ZeroKnowledgeBy S (KL.Keyed.Proof.FromKeys.derived first p budget draw outset plan w s) leak (Limits.all admits turns q parts) (ε + KL.KeyPlan.price (q + (more + a) + turns * b) turns + 1 / 2 ^ 250) :=
  ((derivedDrawsHide _ _ (KL.drawn_asks fun i => asks_behind few (asks i)) (KL.Keyed.AsRun.Proof.costs (I := K.slotFace) _ plan _ _ _)).2 _ _ _ zk).underRule endRule_rare
namespace KL.Keyed.Beside.Proof
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {J : Final.Beside}
set_option maxHeartbeats 800000 in
theorem onceBegun (rule : Rule J) (made : J.Made) : Kits.Begun (rule.onceProvider made) (J.site · |>.budget) J.masters (rule.onceOutset made) := fun w s h => by
  let N kit := Final.Beside.namesTagged (Final.Beside.stamped J.own made) kit
  let out kit r := let staff := (J.site kit).provider.toStaff
    ((Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) (N kit)).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h
  refine ⟨fun r => (default, fun kit => out kit (r kit)), ?_, fun r kit => ⟨(namedReleased rule kit (N kit) w s (r kit) h).1.symm, (namedReleased rule kit (N kit) w s (r kit) h).2.symm⟩⟩
  have k ν kit : fixed h (rule.onceOutset made w s kit ν) = ((rule.onceAt kit (made kit)).sample.bind fun own => .done ((J.site kit).provider.troupe.written J.size (ν ∘ J.master kit) own)).bind fun r => .done ((out kit r).1, (out kit r).2, [], none, r, []) := by
    simp only [Rule.onceOutset, Compiler.Kits.outset, fixed_bind, fixed_step, fixed, Ride.assoc, RandomizedOracleAlgorithm.bind]
    exact congrArg₂ _ (fixed_quiet h _ (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _)) (funext fun r => by computes)
  refine (fixed_bind ..).trans ((congrArg₂ _ (fixed_quiet h _ (Final.Beside.Proof.masters (tables rule w s) (Final.Beside.secrets s.1 w) ▸ Compiler.Kits.Sites.quiet)) (funext fun ν => ?_)).trans (Ride.assoc ..).symm)
  refine (fixed_bind ..).trans ((congrArg₂ _ ((fixed_each ..).trans ((congrArg _ (funext (k ν))).trans (each_then ..))) rfl).trans ((Ride.assoc ..).trans rfl))
set_option maxHeartbeats 800000 in
theorem onceAsks (rule : Rule J) (made : J.Made) (formed : J.Formed) (room : J.HasRoom) (w s) : ((rule.onceProvider made).whole (J.site · |>.budget) J.masters (rule.onceOutset made) w s).AsksAtMost ((J.last + 1) * 2 ^ 54) (2 ^ 54) 0 := by
  let T := tables rule w s; let x := Final.Beside.secrets s.1 w; let P i := Final.Beside.staff T i
  have light i : (P i).tagged.best.Light (P i).links (P i).blank (J.site i).budget.links (2 ^ 53) := ⟨Final.Rooms.Proof.work ((J.site i).provider.taking (T i)), (room.renews i).1.1, fun m => (Final.Keyed.Proof.idle (formed i) (P i) m).met⟩
  refine (congrArg (fun S : Service (tagged J).wholeFace => S.AsksAtMost _ _ _) ((rule.onceWhole_isBeside made w s).trans ((Final.Beside.Proof.sameTagged _ _ (rule.fit w s)).trans (Final.Beside.Proof.taggedSites T _ x formed)))).mpr ?_
  exact Fleet.asksNamed (F := Final.Beside.taggedFleet T) (x := x) (blank := fun i : Fin (J.last + 1) => (P i).blank) (a := 2 ^ 54) (Final.Beside.Proof.taggedReady T formed) (Final.Beside.Proof.framedTagged T _) (fun i => (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some) light (by norm_num)
variable [Lifetime]
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
set_option maxHeartbeats 800000 in
theorem keysHide {count : ℕ} (rules : Fin (count + 1) → Rule J) (plan : KeyPlan (tagged J).Turn) (w : J.Weights) (s : Safeguards J) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (kits : J.last + 1 ≤ 32) :
    ZeroKnowledgeBy (I := (tagged J).slotFace) (slotsInner standIn).perAsk
      (Keyed.Proof.FromKeys.derived (K := tagged J) J.making (fun i => (rules i).onceProvider) (J.site · |>.budget) J.masters (fun i => (rules i).onceOutset) plan w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff (rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff (rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) Lifetime.turns Indexed.Proof.most Lifetime.turns) (slotError J + Lifetime.square / 2 ^ 195) := by
  have few : J.making.asExperimentStep.QueryBound (2 ^ 47) := ManyProofsKit.qb_mono (by omega) (Final.Beside.Proof.cheapOwn formed).1
  have k := Kits.derivedHides (K := tagged J) (p := fun i => (rules i).onceProvider) (outset := fun i => (rules i).onceOutset) plan few (fun i made => onceAsks (rules i) made (Final.Beside.Proof.formedOfOnce formed) room w s) (slotsHideUnruled w s rules formed room standIn kits)
  refine ZeroKnowledgeBy.mono' k ?_
  have price : KeyPlan.price (Indexed.Proof.most + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Indexed.Proof.most + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54 = 2 ^ 65 + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * (2 ^ 50 + 2 ^ 54) by simp only [Indexed.Proof.most]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  exact le_of_le_of_eq (add_le_add (add_le_add le_rfl price) le_rfl) (add_right_comm ..)
end KL.Keyed.Beside.Proof
