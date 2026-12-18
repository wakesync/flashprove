-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsHeld.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for the provider that hands out bits, with tries of first programs and with work that is held. -/
import KL.FinalBitsAlike
import KL.BitsShows
import KL.SealsApartIndex
import KL.FinalAgainTries
import KL.FinalAgainHeldRoots
import KL.FinalRingOnceInOrder
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths KL.Withheld FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
section
variable {I : Interface} {A B C : Type} (served : A → List ℕ) (bit : B → ℕ → C)
/-- Turns that aren't passed on have no slots and no bits. -/
abbrev slotsIf (told : Option A) : List ℕ := told.elim [] served
abbrev bitsIf (all : Option B) (slot : ℕ) : Option C := all.map (bit · slot)
variable {S : ServiceSimulator I A B} {ask : I.Ask} {piece : I.Part → ℕ → Option SlotOpening} {seat : I.Package → Option ℕ} {ok : A → Prop} (opens : Sealed S ask piece seat ok served bit (2 ^ 24))
  (limits : Limits I.Mode) (Served : Hash → ServiceView I → Prop) (Taken : Hash → ServiceView (I.withBits SlotOpening) → Prop) (leak : VerifiableInference.Batch I.Mode → PMF (A × B))
/-- **With tries**: what left is served and accepted with its bits, and a view tells which tries were kept and the leak of these. -/
def TriesWithBits (may : I.Mode → Prop) (keeps : I.Mode → List ClientRequest → Prop) (service : Service (trying I)) (error : ℝ≥0∞) : Prop :=
  ServesWithBits (I := trying I) ask piece (·.bind seat) service (triedLimits limits) (fun hash view => DropsOnly may view ∧ Served hash (whatLeft view)) (fun hash view => Taken hash (whatLeft view.inside))
    opens.tried.simulator (bitsLeak (slotsIf served) (bitsIf bit) (triedLeak keeps leak)) error
/-- **With held work**: as ServesWithheld, up to 2^39 turns. Openings are handed out when a proof leaves; their price counts all turns. -/
def WithheldWithBits {count : ℕ} (services : Fin (count + 1) → Service I) (error : ℝ≥0∞) : Prop := ∀ (W : Type) (work : Work services W) (turns : ℕ) keys, turns ≤ 2 ^ 39 →
  ServesWithBits (I := holding I W) ask piece (·.bind seat) (Service.underRule endRule <| fromKeys keys <| drawnService fun c => withheld (services c) limits.batches (work.1 c)) (heldLimits W limits turns)
    (fun hash view => Served hash (released view) ∧ AllAgree limits.batches view) (fun hash view => Taken hash (released view.inside)) (opens.waiting W limits.batches).simulator
    (bitsLeak (slotsIf served) (bitsIf bit) (leakAtRelease leak)) (error + (if keys.isSome then heldPrice turns else 0) + turns / 2 ^ 166)
/-- **With both.** -/
abbrev TriesWithheldWithBits (may : I.Mode → Prop) (keeps : I.Mode → List ClientRequest → Prop) {count : ℕ} (services : Fin (count + 1) → Service (trying I)) (error : ℝ≥0∞) : Prop :=
  WithheldWithBits (slotsIf served) (bitsIf bit) opens.tried (triedLimits limits) (fun hash view => DropsOnly may view ∧ Served hash (whatLeft view)) (fun hash view => Taken hash (whatLeft view.inside)) (triedLeak keeps leak) services error

/-! ## Proofs -/
namespace Bits.Proof
variable {served bit limits Served Taken leak} (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1) (taken : ∀ hash below view, Served hash below → Bits.Shows ask piece seat below view → Taken hash view)
include fine
theorem fineIf {b} : ∀ told ∈ ((leak b).map (Prod.map some some)).support, ∀ a ∈ told.1, ok a := fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ by rintro _ ⟨⟩; exact fine _ y m
omit fine in
theorem fineNone : ∀ told ∈ (PMF.pure (none, none) : PMF (Option A × Option B)).support, ∀ a ∈ told.1, ok a := fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
theorem fineTried {keeps} (b) : ∀ told ∈ (triedLeak keeps leak b).support, ∀ a ∈ told.1, ok a := by unfold triedLeak; split; exacts [fineIf fine, fineNone]
theorem fineBegun {ι} : ∀ b, ∀ told ∈ (leakBegun (ι := ι) leak b).support, ∀ a ∈ told.1, ok a | ⟨.inl _, _⟩ => fineIf fine | ⟨.inr _, _⟩ => fineNone
include taken
theorem servesLong [Inhabited I.Package] {s ε} (k : HoldsInEveryRun s limits Served ∧ ZeroKnowledgeBy S s leak limits ε) (few : limits.batches ≤ 2 ^ 39 ∧ limits.queries ≤ 2 ^ 64 ∧ 2 ^ 39 ≤ limits.parts) :
    ServesWithBits ask piece seat s limits Served Taken opens.simulator (bitsLeak served bit leak) (ε + limits.batches / 2 ^ 166) := by
  refine ⟨fun run h view seen => let ⟨u, a, b⟩ := Bits.holds (few.1.trans few.2.2) k.1 limits.parts run h view seen; ⟨taken h u view a b, u, a, b⟩, (opens.hides fine (few.1.trans few.2.2) k.2 limits.parts).mono' (add_le_add le_rfl ?_)⟩
  calc _ ≤ ((2 ^ 65 : ℕ) * ((limits.batches * 2 ^ 25 : ℕ) * (1 / 256 ^ 32)) : ℝ≥0∞) := by gcongr <;> omega
    _ = _ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; push_cast; ring
theorem tried {may keeps s ε} (k : HoldsInEveryRun s (triedLimits limits) (fun hash view => DropsOnly may view ∧ Served hash (whatLeft view)) ∧ ZeroKnowledgeBy (triedSimulator S) s (triedLeak keeps leak) (triedLimits limits) ε)
    (few : limits.batches ≤ 2 ^ 30 ∧ limits.queries ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ limits.parts) : TriesWithBits served bit opens limits Served Taken leak may keeps s (ε + limits.batches / 2 ^ 166) :=
  serves opens.tried (fineTried fine) (fun _ _ _ a b => taken _ _ _ a.2 b.left) k few
theorem held {count} {services : Fin (count + 1) → Service I} {ε} (k : ServesWithheld services limits Served S leak ε) (few : limits.queries ≤ 2 ^ 64 ∧ 2 ^ 39 ≤ limits.parts := by exact ⟨le_rfl, show 2 ^ 39 ≤ 2 ^ 64 by norm_num⟩) :
    WithheldWithBits served bit opens limits Served Taken leak services ε := fun W work turns keys le =>
  servesLong (opens.waiting W _) (fun b => by unfold leakAtRelease; split; exacts [fineIf fine, fineNone]) (fun _ _ _ a b => taken _ _ _ a.1 (b.released a.2)) (k W work turns keys) ⟨le, few⟩
theorem triedHeld {may keeps count} {services : Fin (count + 1) → Service (trying I)} {ε} (k : ServesWithheld services (triedLimits limits) (fun hash view => DropsOnly may view ∧ Served hash (whatLeft view)) (triedSimulator S) (triedLeak keeps leak) ε)
    (few : limits.queries ≤ 2 ^ 64 ∧ 2 ^ 39 ≤ limits.parts := by exact ⟨le_rfl, show 2 ^ 39 ≤ 2 ^ 64 by norm_num⟩) : TriesWithheldWithBits served bit opens limits Served Taken leak may keeps services ε :=
  held opens.tried (fineTried fine) (fun _ _ _ a b => taken _ _ _ a.2 b.left) k few
omit fine taken
theorem blind_bind {α β : Type} {P} {f : α → DeterministicOracleAlgorithm β} (v : ∀ x, (f x).asExperimentStep.AsksOnly P) : ∀ {a : DeterministicOracleAlgorithm α}, a.asExperimentStep.AsksOnly P → (a.bind f).asExperimentStep.AsksOnly P
  | .done _, _ => v _
  | .query .., k => ⟨k.1, fun d => blind_bind v (k.2 d)⟩
theorem always_after {α β : Type} {Q} {f : α → DeterministicOracleAlgorithm β} (v : ∀ x, (f x).asExperimentStep.Always Q) : ∀ a : DeterministicOracleAlgorithm α, (a.bind f).asExperimentStep.Always Q
  | .done _ => v _
  | .query _ k => fun d => always_after v (k d)
theorem pastesOnce {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (made cs files) : (rooms.outer.paste made cs files).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) :=
  let A := rooms.setup 0; (SealsApart.off_pasteOnce (formed.2 0).1.2.1 A.onceFrame A.schedules.describe.length A.indexFrame A.kernel.bareKinds id made cs files).asksOnly
end Bits.Proof
end
open Bits.Proof
variable [Lifetime]

/-! ## The statements -/
/-- **One setup with held work**, on one copy and with links. -/
theorem Once.withheldWithBits {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights count}
    (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) :
    WithheldWithBits (fun told => servedSlots (some (told.1.map Option.isSome, told.2))) bitsAt (standIn.opensBehind formed.1 setup.stamping fun _ => id) provider.limits (provider.OnceServed safeguard weights) (provider.Accepted safeguard weights)
      (provider.leakWithBits safeguard weights) (fun c => provider.onceAlone (routines c)) (keyedHidingError setup) ∧
    ∀ budget, provider.Renews budget → WithheldWithBits (servedSlots ·.2) bitsInTurn (standIn.opensWithLinksBehind formed.1 setup.stamping (fun _ => id) budget) provider.limitsWithLinks (provider.OnceServedWithLinks budget safeguard weights)
      (provider.AcceptedWithLinks safeguard weights) (provider.leakWithLinks safeguard weights) (fun c => provider.onceRenewing (routines c) budget) (keyedHidingErrorWithLinks setup) :=
  have k := Once.withheld formed standIn provider samePlans routines
  ⟨held _ (fineAlone provider safeguard weights) takenAlone k.1, fun budget renews => held _ (fineLinked provider safeguard weights) takenLinked (k.2 budget renews)⟩
namespace Rooms.Once
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {budget : LinkBudget} {s : rooms.Safeguard} {w : rooms.Weights}
/-- **Rooms.** -/
theorem withheldWithBits (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (renews : provider.Renews budget) {count}
    (routines : Fin (count + 1) → Routine provider.toStaff s w) (picks : ∀ c, provider.PicksBy (routines c)) :
    WithheldWithBits (servedSlots ·.2.2) bitsInTurn (other.opensBehind formed.1 rooms.stamping (fun _ => id) budget) provider.limits (provider.OnceServed budget s w) (provider.Accepted s w) (provider.leak s w)
      (fun c => provider.onceRenewing (routines c) budget) (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) :=
  held _ fineRooms takenRooms (Rooms.Once.withheld formed provider other same budget renews routines picks)
variable {staff : rooms.Staff} (other : rooms.Staff) (same : other.plans = staff.plans) (renews : staff.Renews budget)
include same renews
/-- **With first programs in the service's order**, as triesServe, whose limits hold. -/
theorem triesServeWithBits (routine : Routine staff s w) :
    let Serves service error := TriesWithBits (servedSlots ·.2.2) bitsInTurn (other.opensBehind formed.1 rooms.stamping (fun _ => id) budget) rooms.tryLimits (staff.asAsked.OnceServed budget s w) (staff.asAsked.Accepted s w) (staff.asAsked.leak s w)
      (fun asked : Option rooms.Places => ∃ places ∈ asked, staff.first places.1) routine.Keeps service (error + Lifetime.turns / 2 ^ 166)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ attempt, Tries (routine.asAsked budget) attempt rooms.tryLimits.admits routine.Keeps → Serves ((byTries _ attempt).underRule endRule) error) ∧
    (routine.Even → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries (routine.asAsked budget) (inFull _ routine.test)) (error + Lifetime.square / 2 ^ 195)) :=
  have k := triesServe formed routine other same renews
  ⟨fun a t => tried _ fineRooms takenRooms (k.1 a t) turns, fun even keys => tried _ fineRooms takenRooms (k.2 even keys) turns⟩
/-- **With tries and held work**, as triesWithheld. -/
theorem triesWithheldWithBits {count} (routines : Fin (count + 1) → Routine staff s w) (alike : ∀ c, (routines c).Keeps = (routines 0).Keeps) :
    let Serves (attempt : ∀ c, Attempt ((routines c).asAsked budget)) := TriesWithheldWithBits (servedSlots ·.2.2) bitsInTurn (other.opensBehind formed.1 rooms.stamping (fun _ => id) budget) rooms.tryLimits (staff.asAsked.OnceServed budget s w) (staff.asAsked.Accepted s w)
      (staff.asAsked.leak s w) (fun asked : Option rooms.Places => ∃ places ∈ asked, staff.first places.1) (routines 0).Keeps (fun c => byTries ((routines c).asAsked budget) (attempt c)) (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47))
    (∀ attempt, (∀ c, Tries _ (attempt c) rooms.tryLimits.admits (routines 0).Keeps ∧ (byTries _ (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) → Serves attempt) ∧ ((∀ c, (routines c).Even) → Serves fun c => inFull _ (routines c).test) :=
  have k := triesWithheld formed other same renews routines alike
  ⟨fun a t => triedHeld _ fineRooms takenRooms (k.1 a t), fun even => triedHeld _ fineRooms takenRooms (k.2 even)⟩
end Rooms.Once
namespace Beside
variable {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
omit [Lifetime] in
/-- How the simulator at the stand-in's secrets opens slots. -/
abbrev StandIn.opens := opensBehind (Proof.formedOfOnce formed) J.making.asExperimentStep (stamped J.own) J.ownStamps (fun _ => id) standIn.tables standIn.secrets
include room
/-- **Kits on common masters.** -/
theorem withheldWithBits {count} (routines : Fin (count + 1) → Routines (J := J.runBy others) x) (fit : ∀ c, (routines c).Fit) :
    WithheldWithBits (I := J.keyedInterface) (servedSlots ·.2.2) bitsInTurn (standIn.opens formed) J.limits (OnceServed (J := J.runBy others) x) (Accepted (J := J.runBy others) x) (leak (J := J.runBy others) x) (fun c => (routines c).onceUnruled) J.onceError :=
  held _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (onceWithheld formed room standIn routines fit)
variable (asked : (J.runBy others).WhereAsked)
include asked
/-- **With first programs in the service's order**, also on sealed files. -/
theorem triesServeWithBits (routines : Routines (J := J.runBy others) x) (fit : routines.Fit) :
    let Serves service error := TriesWithBits (I := J.keyedInterface) (servedSlots ·.2.2) bitsInTurn (standIn.opens formed) J.tryLimits (OnceServed (J := J.runBy others) x) (Accepted (J := J.runBy others) x) (leak (J := J.runBy others) x)
      (J.runBy others).AtFirst routines.Keeps service (error + Lifetime.turns / 2 ^ 166)
    (∀ attempt, Tries routines.onceUnruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries routines.onceUnruled (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) :=
  have k := onceTriesServe formed room standIn asked routines fit
  ⟨fun a t => tried _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (k.1 a t) turns, fun even keys => tried _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (k.2 even keys) turns⟩
theorem triesServeSealedFilesWithBits (routines : Routines (J := J.runBy others) x) (fit : routines.Fit) (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) : let unruled := routines.sealedOnceUnruled sealer
    let Serves service error := TriesWithBits (I := J.keyedInterface.also J.Seal) (servedSlots ·.2.2) bitsInTurn (opensBehind (Proof.formedOfOnce formed) (makingAfter sealer) (fun y => stamped y.1 y.2) stampsUnder (fun y p => (p, y.1)) standIn.tables standIn.secrets) J.tryLimits
      (UnderTheSeal (sealer.underRule endRule) (OnceServedUnder (J := J.runBy others) x)) (AcceptedSealed (J := J.runBy others) x) (leak (J := J.runBy others) x) (J.runBy others).AtFirst routines.Keeps service (error + Lifetime.turns / 2 ^ 166)
    (∀ attempt, Tries unruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries unruled (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) :=
  have k := onceTriesServeSealedFiles formed room standIn asked routines fit sealer few
  ⟨fun a t => tried _ (fineKits (J := J.runBy others) x) (takenSealedKits (J := J.runBy others)) (k.1 a t) turns, fun even keys => tried _ (fineKits (J := J.runBy others) x) (takenSealedKits (J := J.runBy others)) (k.2 even keys) turns⟩
/-- **With tries and held work.** -/
theorem triesWithheldWithBits {count} (routines : Fin (count + 1) → Routines (J := J.runBy others) x) (fit : ∀ c, (routines c).Fit) (alike : ∀ c, (routines c).Keeps = (routines 0).Keeps) :
    let Serves (attempt : ∀ c, Attempt (routines c).onceUnruled) := TriesWithheldWithBits (I := J.keyedInterface) (servedSlots ·.2.2) bitsInTurn (standIn.opens formed) J.tryLimits (OnceServed (J := J.runBy others) x) (Accepted (J := J.runBy others) x)
      (leak (J := J.runBy others) x) (J.runBy others).AtFirst (routines 0).Keeps (fun c => byTries (routines c).onceUnruled (attempt c)) J.onceError
    (∀ attempt, (∀ c, Tries (routines c).onceUnruled (attempt c) J.tryLimits.admits (routines 0).Keeps ∧ (byTries (routines c).onceUnruled (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) → Serves attempt) ∧ ((∀ c kit, (routines c kit).Even) → Serves fun c => inFull _ (routines c).test) :=
  have k := onceTriesWithheld formed room standIn asked routines fit alike
  ⟨fun a t => triedHeld _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (k.1 a t), fun even => triedHeld _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (k.2 even)⟩
end Beside
namespace Ring
variable {J : Ring}
/-- As TriesServe, with bits. -/
def TriesServeWithBits {x : J.circle.Secrets} (rules : Rules x) {simulator : ServiceSimulator J.onceInterface (J.circle.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ))} (opens : SealedInTurns simulator (·.2.2)) : Prop :=
  let Serves service error := TriesWithBits (I := J.onceInterface) (servedSlots ·.2.2) bitsInTurn opens J.tryLimits (OnceServed x) (Accepted x) (Circle.leak x :) J.First rules.Keeps service (error + Lifetime.turns / 2 ^ 166)
  (∀ attempt, Tries rules.onceUnruled attempt J.tryLimits.admits rules.Keeps → Serves ((byTries _ attempt).underRule endRule) J.error) ∧
  (rules.Even → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries rules.onceUnruled (inFull _ rules.test)) (J.error + Lifetime.square / 2 ^ 195))
theorem TriesServe.withBits {x : J.circle.Secrets} {rules : Rules x} {simulator} (k : J.TriesServe rules simulator) (opens : SealedInTurns simulator (·.2.2)) : TriesServeWithBits rules opens :=
  ⟨fun a t => tried _ (fineRing x) takenRing (k.1 a t) turns, fun even keys => tried _ (fineRing x) takenRing (k.2 even keys) turns⟩
variable (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include room quiet stands
/-- **Under roots**, with held work and with first programs in the service's order. -/
theorem withheldWithBits {count} (rules : Fin (count + 1) → Rules x) :
    WithheldWithBits (I := J.onceInterface) (servedSlots ·.2.2) bitsInTurn (opensOnce formed standIn) J.circle.limits (OnceServed x :) (Accepted x :) (Circle.leak x :) (fun c => (rules c).onceUnruled) J.error :=
  held _ (fineRing x) (takenRing (x := x)) (withheldOnce formed room quiet stands rules)
theorem rulesTryWithBits (asked : (J.runBy other).WhereAsked) (rules : Rules x) : TriesServeWithBits rules (opensOnce formed standIn :) := (rulesTryOnce formed room quiet stands asked rules).withBits _
end Ring
/-- **For a group of kits beside common roots, behind the programs' yeses**, as Group.triesBesideRootsOnce. -/
theorem Group.triesBesideRootsWithBits {G : Group} (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) :
    ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → ∀ (weights : (G.sets 0).Weights) (safeguard : ∀ kit, (G.sets kit).Safeguard), (∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1) →
      ∃ other : J.Other, (J.runBy other).WhereAsked ∧ ∃ x : (J.runBy other).circle.Secrets, Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other), (J.runBy other).WhereAsked → ∀ (x : (J.runBy other).circle.Secrets) (rules : Ring.Rules x),
      Ring.TriesServeWithBits rules (Ring.opensOnce (J := J.taking tables) formed standIn :) ∧ ∃ own : Ring.Rules standIn, own.Even ∧ ∀ asked requests, J.tryLimits.admits asked requests → own.Keeps asked requests) :=
  let ⟨staff, alike, tie, same, is, a, b⟩ := Group.triesBesideRootsOnce yes formed
  ⟨staff, alike, tie, same, is, a, fun some => let ⟨T, y, k⟩ := b some; ⟨T, y, fun other asked x rules => (k other asked x rules).imp_left (·.withBits _)⟩⟩
end KL.Final
