-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsOneTable.lean: lemmas in the older game of a service (KL/FinalOlder). Further forms of 4 and 5 with bits: kits on one table, held work for setups under roots, and look-alikes on one copy. -/
import KL.FinalBitsBegun
import KL.FinalBitsKeys
import KL.FinalBitsRoots
import KL.FinalOneTable
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof
variable [Lifetime]
attribute [local irreducible] ServesWithBits in
/-- **Kits on one table**, begun at once or at any turn, for all routines whose picks fit, fixed or drawn. -/
theorem Beside.servesOnOneTableWithBits {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (plain : J.Plain) {others : J.Others} {x : J.Secrets} (one : OneTable x) :
    let K := J.runBy others; let Picks (routines : Routines (J := K) x) := ∀ kit, (K.site kit).provider.PicksBy (routines kit)
    let AtOnce service error := ServesWithBits (I := J.keyedInterface) () openingAt seatInTurn service J.limits (OnceServed (J := K) x) (Accepted (J := K) x) (bitsSimulator standIn.secrets formed standIn.tables) (bitsLeak (J := K) x) (error + Lifetime.turns / 2 ^ 166)
    let Later service error := ServesWithBits (I := J.keyedInterfaceBegun) () openingAt seatInTurn service (J.limits.begun _) (fun hash => Begun (I := keyedFace) (OnceServed (J := K) x hash))
      (fun hash => Begun (I := keyedFace.withBits SlotOpening) (Accepted (J := K) x hash)) (bitsSimulatorBegun formed standIn) (bitsLeakBegun (leak (J := K) x)) (error + Lifetime.turns / 2 ^ 166)
    (∀ routines, Picks routines → AtOnce routines.onceService J.onceError ∧ Later routines.onceServiceBegun J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, Picks (routines c)) →
      (∀ keys, AtOnce (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) ∧
      ∀ keys, Later (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruledBegun) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have fit {r : Routines (J := J.runBy others) x} := Plain.fit (J := J.runBy others) plain one (routines := r)
  have a := routinesServeWithBits (others := others) (x := x) formed room standIn; have b := servesBegunWithBits (others := others) (x := x) formed room standIn
  ⟨fun r k => ⟨a.1 r (fit k), b.1 r (fit k)⟩, fun n r k => ⟨a.2 n r fun c => fit (k c), b.2 n r fun c => fit (k c)⟩⟩
/-- **Under roots on one table**, begun at once or at any turn. Drawn rules are those of rulesServeWithBits and rulesServeBegunWithBits at these. -/
theorem Ring.servesOnOneTableWithBits {J : Ring} (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (plain : J.Plain) (stands : OneTable standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets} (one : OneTable x) (routine picks hand rows) :
    let rules := Plain.rules (J := J.runBy other) plain one routine picks hand rows
    ServesWithBits (I := J.onceInterface) () Compiler.openingAt seatInTurn rules.onceService J.circle.limits (OnceServed x :) (Accepted x :) (bitsSimulator standIn formed) (bitsLeak x :) (J.error + Lifetime.turns / 2 ^ 166) ∧
    ServesBegunWithBits formed standIn x rules.onceServiceBegun J.error :=
  ⟨(rulesServeWithBits formed room quiet (plain.tied stands)).1 _, (rulesServeBegunWithBits formed room quiet (plain.tied stands)).1 _⟩
/-- **Setups under common roots with held work.** -/
theorem withheldUnderRootsWithBits {J : Joint} (formed : J.FormedOnce) (renews : J.Renews) (room : J.HasRoom) (standIn x : J.Holding) {count} (drawn : Fin (count + 1) → J.Holding) (same : ∀ c, (drawn c).leak = x.leak) :
    WithheldWithBits (I := J.onceInterface) (servedSlots ·.2) bitsInTurn (standIn.opens formed) J.limits (fun hash view => ∃ c, (drawn c).OnceServed hash view) (fun hash view => ∃ c, (drawn c).Accepted hash view) x.leak
      (fun c => (drawn c).onceUnruled) (Lifetime.square / 2 ^ 168) :=
  held _ x.fine (fun h u v ⟨c, a⟩ b => ⟨c, (drawn c).taken h u v a b⟩) (withheldUnderRootsOnce formed renews room standIn x drawn same)
namespace Sets.Keeper
omit [Lifetime]
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (formed : AllFormedOnce sets) (safeguards safeguards' : Safeguards sets) (weights weights' : Weights sets)
include formed
/-- **On one copy secrets look alike at equal leaks**, with safeguards at the start or later, and with links. -/
theorem lookAlikeWithBits {batches} (room : keeper.Serves batches) : let error : ℝ≥0∞ := 1 / 2 ^ 131 + 1 / 2 ^ 142 + batches / 2 ^ 166
    let leak := keeper.bitsLeak safeguards weights; let leak' := keeper.bitsLeak safeguards' weights'
    AlikeWithBits (Service.handsBits (keeper.onceService safeguards weights)) (Service.handsBits (keeper.onceService safeguards' weights')) leak leak' (keeper.limits batches) (error + error) ∧
    AlikeWithBits (Service.handsBits (keeper.onceLateService safeguards weights)) (Service.handsBits (keeper.onceLateService safeguards' weights')) leak leak' (keeper.limits batches) (error + error) :=
  have a := keeper.servesWithBits safeguards weights formed room; have b := keeper.servesWithBits safeguards' weights' formed room
  ⟨alikeOf a.1.2 b.1.2, alikeOf a.2.2 b.2.2⟩
theorem lookAlikeWithBitsAndLinks (budget) (renews : keeper.Renews budget) {turns} (few : turns ≤ 2 ^ 32) : let error := linkedError turns budget.links + 1 / 2 ^ 142 + turns / 2 ^ 166
    let leak := keeper.bitsLeakLinked safeguards weights; let leak' := keeper.bitsLeakLinked safeguards' weights'
    AlikeWithBits (Service.handsBitsInTurns (keeper.onceServiceLinked budget safeguards weights)) (Service.handsBitsInTurns (keeper.onceServiceLinked budget safeguards' weights')) leak leak' (keeper.limitsLinked turns) (error + error) ∧
    AlikeWithBits (Service.handsBitsInTurns (keeper.onceLateLinked budget safeguards weights)) (Service.handsBitsInTurns (keeper.onceLateLinked budget safeguards' weights')) leak leak' (keeper.limitsLinked turns) (error + error) :=
  have a := keeper.servesWithBitsAndLinks budget safeguards weights formed renews few; have b := keeper.servesWithBitsAndLinks budget safeguards' weights' formed renews few
  ⟨alikeOf a.1.2 b.1.2, alikeOf a.2.2 b.2.2⟩
end Sets.Keeper
end KL.Final
