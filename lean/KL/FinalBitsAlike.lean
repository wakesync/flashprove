-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsAlike.lean: lemmas in the older game of a service (KL/FinalOlder). For the provider that hands out bits, secrets and shapes look alike at equal leaks, and watchers who are opened no slot see places alone. -/
import KL.FinalBits
import KL.FinalOnceBeside
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
variable {I : Interface} {A B : Type}
/-- The leak where no slot is asked. -/
def withoutAsks {Mode : Type} (leak : Batch Mode → PMF (A × B)) (batch : Batch Mode) : PMF (A × Unit) := (leak batch).map fun told => (told.1, ())
/-- **Alike**: at equal leaks; and where no slot is asked, at equal leaks without the bits of other slots. -/
def AlikeWithBits (service service' : Service I) (leak leak' : Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  LookAlike service service' leak leak' limits error ∧ LookAlike service service' (withoutAsks leak) (withoutAsks leak') { limits with parts := 0 } error
end VerifiableInference
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}
namespace Bits.Proof
variable {I : Interface} {A B : Type} {S : ServiceSimulator I A B} {s s' : Service I} {leak leak' : VerifiableInference.Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {e e' : ℝ≥0∞}
theorem noAsks [Inhabited B] (k : ZeroKnowledgeBy S s leak limits e) : ZeroKnowledgeBy (S.toldThrough (fun _ => id) fun _ => default) s (withoutAsks leak) { limits with parts := 0 } e :=
  withoutParts (limits := { limits with parts := 0 }) rfl default fun run => k ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
theorem alikeOf [Inhabited B] (u : ZeroKnowledgeBy S s leak limits e) (v : ZeroKnowledgeBy S s' leak' limits e') : AlikeWithBits s s' leak leak' limits (e + e') := ⟨u.lookAlike v, (noAsks u).lookAlike (noAsks v)⟩
theorem watched (k : AlikeWithBits s s' leak leak' limits e) (same : ∀ b b', b.corrupted = [] → b'.corrupted = [] → b.mode = b'.mode → withoutAsks leak b = withoutAsks leak' b') :
    AlikeToWatchers s s' { limits with parts := 0 } { limits with parts := 0 } e := fun run run' x y none none' modes => k.2 run run' x y fun view => by
  have := modes view
  cases e : run.scheduler view <;> cases e' : run'.scheduler view <;> simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq] at this ⊢
  rw [same _ _ (none _ _ e) (none' _ _ e') (Option.some.inj this), Option.some.inj this, none _ _ e, none' _ _ e']
theorem unheard {M C : Type} {served : A → List ℕ} {bit : B → ℕ → C} {leak leak' : VerifiableInference.Batch M → PMF (A × B)} {b b' a} (u : withoutAsks leak b = PMF.pure (a, ())) (v : withoutAsks leak' b' = PMF.pure (a, ())) (none : served a = []) :
    withoutAsks (bitsLeak served bit leak) b = withoutAsks (bitsLeak served bit leak') b' := by
  have one {leak : VerifiableInference.Batch M → PMF (A × B)} {b} (u : withoutAsks leak b = PMF.pure (a, ())) : withoutAsks (bitsLeak served bit leak) b = (withoutAsks leak b).map fun told => ((told.1, fun _ => .none), ()) := by
    simp only [withoutAsks, bitsLeak, PMF.map_comp]
    refine ProofService.bind_congr_support _ fun told m => ?_
    have : (told.1, ()) ∈ (withoutAsks leak b).support := (PMF.mem_support_map_iff ..).2 ⟨told, m, rfl⟩
    rw [u] at this; cases (PMF.mem_support_pure_iff ..).1 this; simp [none]
  rw [one u, one v, u, v]
theorem unheardAlone (provider other : Provider setup) {s s' w w'} (b b') (e : b.corrupted = []) (e' : b'.corrupted = []) (m : b.mode = b'.mode) : withoutAsks (provider.bitsLeak s w) b = withoutAsks (other.bitsLeak s' w') b' := by
  have one (P : Provider setup) {s w b} (e : b.corrupted = []) : (P.leakWithBits s w b).map (fun told => (told.1, ())) = PMF.pure (([], []), ()) := by simp only [Provider.leakWithBits, PMF.pure_map, Provider.scores, Provider.numbers, e, nobody e, List.map_nil]
  exact unheard (one _ e) (one _ e') rfl
theorem unheardLinked (provider other : Provider setup) {s s' w w'} (b b') (e : b.corrupted = []) (e' : b'.corrupted = []) (m : b.mode = b'.mode) : withoutAsks (provider.bitsLeakWithLinks s w) b = withoutAsks (other.bitsLeakWithLinks s' w') b' := by
  have one (P : Provider setup) {s w b} (e : b.corrupted = []) : (P.leakWithLinks s w b).map (fun told => (told.1, ())) = PMF.pure (([], b.mode.map fun _ => ([], [])), ()) := by
    simp only [Provider.leakWithLinks, PMF.pure_map, Provider.scores, Provider.numbers, e, nobody e, List.map_nil]; cases b.mode <;> rfl
  exact unheard (one _ e) ((one _ e').trans (by rw [m])) (by cases b.mode <;> rfl)
theorem unheardRooms (staff other : rooms.Staff) {s s' w w'} (b b') (e : b.corrupted = []) (e' : b'.corrupted = []) (m : b.mode = b'.mode) : withoutAsks (staff.asAsked.bitsLeak s w) b = withoutAsks (other.asAsked.bitsLeak s' w') b' := by
  have one (P : rooms.Staff) {s w b} (e : b.corrupted = []) : (P.asAsked.leak s w b).map (fun told => (told.1, ())) = PMF.pure ((b.mode, [], b.mode.map fun _ => ([], [])), ()) := by
    simp only [Rooms.Provider.leak, PMF.pure_map, Provider.numbers, e, nobody e, List.map_nil]; cases b.mode <;> rfl
  exact unheard (one _ e) ((one _ e').trans (by rw [m])) (by cases b.mode <;> rfl)
end Bits.Proof
open Bits.Proof
namespace Once
variable [Lifetime] (formed : setup.FormedOnce) (provider other : Provider setup) (alike : other.plans = provider.plans) {safeguard safeguard' : setup.Safeguard} {weights weights' : setup.Weights}
include formed alike
/-- **At equal leaks secrets look alike**, across providers and routines on the same plans; watchers who are opened no slot see places and renewals. -/
theorem lookAlikeWithBits (routine : Routine setup provider.plans safeguard weights) (routine' : Routine setup other.plans safeguard' weights') :
    (let service := (provider.onceService routine).handsBits; let service' := (other.onceService routine').handsBits; let error := keyedHidingError setup + 1 / 2 ^ 151
      AlikeWithBits service service' (provider.bitsLeak safeguard weights) (other.bitsLeak safeguard' weights') provider.limits (error + error) ∧
      AlikeToWatchers service service' { provider.limits with parts := 0 } { provider.limits with parts := 0 } (error + error)) ∧
    ∀ budget, provider.Renews budget → let service := (provider.onceServiceWithLinks routine budget).handsBitsInTurns; let service' := (other.onceServiceWithLinks routine' budget).handsBitsInTurns
      let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166
      AlikeWithBits service service' (provider.bitsLeakWithLinks safeguard weights) (other.bitsLeakWithLinks safeguard' weights') provider.limitsWithLinks (error + error) ∧
      AlikeToWatchers service service' { provider.limitsWithLinks with parts := 0 } { provider.limitsWithLinks with parts := 0 } (error + error) := by
  have a := servesWithBits formed provider provider rfl _ _ routine; have b := servesWithBits formed provider other alike.symm _ _ routine'
  cases other; cases alike
  exact ⟨have k := alikeOf a.1.2 b.1.2; ⟨k, watched k (unheardAlone _ _)⟩, fun n r => have k := alikeOf (a.2 n r).2 (b.2 n r).2; ⟨k, watched k (unheardLinked _ _)⟩⟩
/-- The same with drawn routines and the providers' keys. -/
theorem drawn_lookAlikeWithBits {count count'} (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) (routines' : Fin (count' + 1) → Routine setup other.plans safeguard' weights') (budget) (renews : provider.Renews budget) (keys keys') :
    let service := (provider.onceDrawnWithLinks routines budget keys).handsBitsInTurns; let service' := (other.onceDrawnWithLinks routines' budget keys').handsBitsInTurns
    let error (keyed : Bool) := keyedHidingErrorWithLinks setup + (if keyed then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166
    AlikeWithBits service service' (provider.bitsLeakWithLinks safeguard weights) (other.bitsLeakWithLinks safeguard' weights') provider.limitsWithLinks (error keys.isSome + error keys'.isSome) ∧
    AlikeToWatchers service service' { provider.limitsWithLinks with parts := 0 } { provider.limitsWithLinks with parts := 0 } (error keys.isSome + error keys'.isSome) := by
  have a := (drawnServesWithBits formed provider provider rfl _ _ routines).2 budget renews keys; have b := (drawnServesWithBits formed provider other alike.symm _ _ routines').2 budget (by cases other; cases alike; exact renews) keys'
  cases other; cases alike
  exact have k := alikeOf a.2 b.2; ⟨k, watched k (unheardLinked _ _)⟩
end Once
/-- **The class of shapes.** The usual shapes are committed and differ (the least of each family, where the key pins no value and lays all kinds in two or more layers, else none; klq shapes= checks a list). Any two providers on the same plans, each with its own weights, safeguard and routine, look alike to watchers who are opened no slot at equal places, and to clients at equal scores and equal own bits. -/
theorem Once.shapesLookAlikeWithBits [Lifetime] (formed : setup.FormedOnce) (provider : Provider setup) {depth dial} (isClass : setup.layout.lineup = .menu depth dial) (unfixed : setup.Unfixed 0) :
    Listed setup depth dial ∧ ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard safeguard' weights weights' (routine : Routine setup provider.plans safeguard weights) (routine' : Routine setup other.plans safeguard' weights'),
      (let service := (provider.onceService routine).handsBits; let service' := (other.onceService routine').handsBits; let error := keyedHidingError setup + 1 / 2 ^ 151
        AlikeWithBits service service' (provider.bitsLeak safeguard weights) (other.bitsLeak safeguard' weights') provider.limits (error + error) ∧
        AlikeToWatchers service service' { provider.limits with parts := 0 } { provider.limits with parts := 0 } (error + error)) ∧
      ∀ budget, provider.Renews budget → let service := (provider.onceServiceWithLinks routine budget).handsBitsInTurns; let service' := (other.onceServiceWithLinks routine' budget).handsBitsInTurns
        let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166
        AlikeWithBits service service' (provider.bitsLeakWithLinks safeguard weights) (other.bitsLeakWithLinks safeguard' weights') provider.limitsWithLinks (error + error) ∧
        AlikeToWatchers service service' { provider.limitsWithLinks with parts := 0 } { provider.limitsWithLinks with parts := 0 } (error + error) :=
  ⟨(Final.shapesLookAlike provider isClass unfixed).1, fun o e _ _ _ _ r r' => lookAlikeWithBits formed provider o e r r'⟩
namespace Rooms.Once
variable [Lifetime] (formed : rooms.FormedOnce)
include formed
/-- **For rooms**, with routines that are fixed or drawn. -/
theorem lookAlikeWithBits (provider other : rooms.Provider) (same : other.plans = provider.plans ∧ other.first = provider.first) (budget) (renews : provider.Renews budget) {safeguard safeguard' weights weights'} :
    let Alike (service service' : Service rooms.keyedInterface) error := AlikeWithBits service.handsBitsInTurns service'.handsBitsInTurns (provider.bitsLeak safeguard weights) (other.bitsLeak safeguard' weights') provider.limits error
    let error (keyed : Bool) := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + (if keyed then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166
    (∀ (routine : Routine provider.toStaff safeguard weights) (routine' : Routine other.toStaff safeguard' weights'), provider.PicksBy routine ∧ other.PicksBy routine' →
      Alike (provider.onceService routine budget) (other.onceService routine' budget) (error false + error false)) ∧
    ∀ count count' (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) (routines' : Fin (count' + 1) → Routine other.toStaff safeguard' weights') keys keys', (∀ i, provider.PicksBy (routines i)) ∧ (∀ i, other.PicksBy (routines' i)) →
      Alike (provider.onceDrawn routines budget keys) (other.onceDrawn routines' budget keys') (error keys.isSome + error keys'.isSome) := by
  have r := (Rooms.Proof.alike same).2 ▸ renews
  have a := routinesServeWithBits formed provider provider.toStaff rfl budget renews (safeguard := safeguard) (weights := weights); have b := routinesServeWithBits formed other provider.toStaff same.1.symm budget r (safeguard := safeguard') (weights := weights')
  rw [(Rooms.Proof.alike same).1] at b
  exact ⟨fun x y p => by simpa only [Bool.false_eq_true, if_false, add_zero] using alikeOf (a.1 x p.1).2 (b.1 y p.2).2, fun _ _ x y k k' p => alikeOf (a.2 _ x k p.1).2 (b.2 _ y k' p.2).2⟩
/-- Watchers who are opened no slot see the places of each batch, and renewals, if each batch is proved in the room asked for. -/
theorem alikeToWatchersWithBits (staff other : rooms.Staff) (same : other.plans = staff.plans ∧ other.first = staff.first) (budget) (renews : staff.Renews budget) {safeguard safeguard' weights weights'}
    (routine : Routine staff safeguard weights) (routine' : Routine other safeguard' weights') : let limits := { staff.asAsked.limits with parts := 0 }; let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166
    AlikeToWatchers (Service.handsBitsInTurns (staff.asAsked.onceService routine budget)) (Service.handsBitsInTurns (other.asAsked.onceService routine' budget)) limits limits (error + error) := by
  have := (lookAlikeWithBits formed staff.asAsked other.asAsked same budget renews).1 routine routine' ⟨fun _ _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩
  simp only [Bool.false_eq_true, if_false, add_zero] at this
  exact watched this (unheardRooms _ _)
/-- **The class of shapes in rooms**, seen from any total room, where each batch is proved in the room asked for. -/
theorem shapesLookAlikeWithBits (staff : rooms.Staff) (room : rooms.Room) (total : ¬staff.first room) {depth dial} (isClass : (rooms.files room).layout.lineup = .menu depth dial) (unfixed : (rooms.setup room).Unfixed 0) :
    Listed (rooms.setup room) depth dial ∧ ∀ other : rooms.Staff, other.plans = staff.plans ∧ other.first = staff.first → ∀ budget, staff.Renews budget →
      ∀ safeguard safeguard' weights weights' (routine : Routine staff safeguard weights) (routine' : Routine other safeguard' weights'),
        let service := (staff.asAsked.onceService routine budget).handsBitsInTurns; let service' := (other.asAsked.onceService routine' budget).handsBitsInTurns; let limits := { staff.asAsked.limits with parts := 0 }
        let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166
        AlikeWithBits service service' (staff.asAsked.bitsLeak safeguard weights) (other.asAsked.bitsLeak safeguard' weights') staff.asAsked.limits (error + error) ∧ AlikeToWatchers service service' limits limits (error + error) :=
  ⟨(Rooms.shapesLookAlike staff room total isClass unfixed).1, fun o e n k _ _ _ _ r r' => by
    have := (lookAlikeWithBits formed staff.asAsked o.asAsked e n k).1 r r' ⟨fun _ _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩
    simp only [Bool.false_eq_true, if_false, add_zero] at this
    exact ⟨this, watched this (unheardRooms _ _)⟩⟩
end Rooms.Once
/-- **For kits.** Watchers who are opened no slot see kit and places, where each batch is proved in the room asked for. -/
theorem Beside.routinesLookAlikeWithBits [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others others' : J.Others} {x x' : J.Secrets}
    {routines : Routines (J := J.runBy others) x} {routines' : Routines (J := J.runBy others') x'} (fit : routines.Fit ∧ routines'.Fit) : let limits := { J.limits with parts := 0 }
    let service := Service.handsBitsInTurns routines.onceService; let service' := Service.handsBitsInTurns routines'.onceService; let error := J.onceError + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := J.keyedInterface.withBits SlotOpening) service service' (bitsLeak (J := J.runBy others) x) (bitsLeak (J := J.runBy others') x') J.limits (error + error) ∧
    (AsAsked others ∧ AsAsked others' → AlikeToWatchers (I := J.keyedInterface.withBits SlotOpening) service service' limits limits (error + error)) :=
  have k := alikeOf ((routinesServeWithBits formed room standIn).1 _ fit.1).2 ((routinesServeWithBits formed room standIn).1 _ fit.2).2
  ⟨k, fun asked => watched k fun b b' e e' m => have u := Final.Proof.unheard asked.1 x b e; have v := Final.Proof.unheard asked.2 x' b' e'
    unheard (leak := leak (J := J.runBy others) x) (leak' := leak (J := J.runBy others') x') u (v.trans (by rw [m]; rfl)) (by cases b.mode.2 <;> rfl)⟩
/-- **For kits under roots.** -/
theorem Ring.rulesLookAlikeWithBits {J : Ring} [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other other' : J.Other}
    {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets} (rules : Ring.Rules x) (rules' : Ring.Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := J.onceInterface.withBits SlotOpening) (Service.handsBitsInTurns rules.onceService) (Service.handsBitsInTurns rules'.onceService) (Ring.bitsLeak x :) (Ring.bitsLeak x' :) J.circle.limits (error + error) :=
  alikeOf ((Ring.rulesServeWithBits formed room quiet stands).1 rules).2 ((Ring.rulesServeWithBits formed room quiet stands).1 rules').2
end KL.Final
