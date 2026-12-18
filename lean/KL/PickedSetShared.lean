-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetShared.lean: KL/PickedSetTop for keys that share a commitment. Scheme, limits and error are those of KL/PickedSharedTop. -/
import KL.PickedSetTop
import KL.PickedSharedTop
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {Key Model Safeguards Request Shown Group : Type} {Passes : Prop}
section
variable {keyed : Passes → ByKeyAfter 256 Key Model Safeguards Request Shown Group} (S : ∀ passes, (keyed passes).linking.Setter Shown)
def ByKeyAfter.setterIf : (ByKeyAfter.ifPasses Passes keyed).linking.Setter Shown := if passes : Passes then cast (by rw [ByKeyAfter.ifPasses, dif_pos passes]) (S passes) else .none _
theorem ByKeyAfter.setter_cases (P : ∀ X : ByKeyAfter 256 Key Model Safeguards Request Shown Group, X.linking.Setter Shown → Prop) (yes : ∀ passes, P _ (S passes)) (no : ∀ X, X.argument.index = .pure none → P X (.none _)) : P _ (ByKeyAfter.setterIf S) := by
  have move {X Y : ByKeyAfter 256 Key Model Safeguards Request Shown Group} (e : X = Y) {a b} (u : a ≍ b) (k : P X a) : P Y b := by cases e; cases u; exact k
  by_cases passes : Passes
  · exact move (dif_pos passes).symm ((heq_of_eq (dif_pos passes : ByKeyAfter.setterIf S = _)).trans (cast_heq ..)).symm (yes passes)
  · rw [ByKeyAfter.setterIf, dif_neg passes]; exact no _ (by rw [ByKeyAfter.ifPasses, dif_neg passes]; rfl)
end
end CommitAndProve.Preprocessing
namespace KL.Picked
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
section
variable {K : Keyed.Kits} (T : K.Steps) (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)) (model : Commitment → QueryLog → Option K.Model)
  (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (S₀ : CommitAndProve.Trace 256 → (Keyed.Kits.Outers.Own.linksBelow Y provider key index).Simulator Unit) (S : (Keyed.Kits.Outers.Own.linksBelow Y provider key index).Setter Unit)
def madeOwnSetter : (madeOwn T Y provider key index model safeguards S₀).linking.Setter Unit := T.ownSetter Y provider key index S model safeguards (S₀ [])
variable {T Y provider key index model safeguards S₀ S} in
theorem madeOwn_sets {l R budget E ζ} (below : HidesBy l R (Keyed.Kits.Steps.top T Y provider key index) budget (fun f => (T.named Y provider key index E (S.at f)).simulator.linked _) ζ) : let kitOf name := (key name).1.1
    HidesBy l R ((madeOwn T Y provider key index model safeguards S₀).linking.argument kitOf) budget (fun f => ((madeOwnSetter T Y provider key index model safeguards S₀ S).at f).linked kitOf) ζ :=
  (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg (LinkingByKey.Simulator.linked _) (Keyed.Kits.Steps.ownSetter_at Y provider key index S T model safeguards (S₀ []) f))).mpr (Keyed.Kits.Steps.ownWith_hidesBy below)
end
variable [Lifetime]
namespace Shared
open Picked.Kits (kits outers index modelOf roomOf outset)
open Keyed.Beside (untagged)
section
variable {J : Final.Beside} (bytes : J.Seal) {seating : Seating (Beside.kits J).Place} (run : Beside.Run J seating) (keys : KeyPlan (Beside.tagged J).Turn) {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (standIn : J.StandIn)
omit [Lifetime] in
def below := let Y := outers bytes; let I := index bytes (roomOf key); let P := Y.serving (provider bytes run)
  (Y.ahead (provider bytes run) key I).setterByKey Y.checkLinkAt (Keyed.Kits.Seals.setterByKit Y.seals P key I (Keyed.Kits.seatedSetter P _ (Beside.slotsProgram standIn (Final.Beside.makingUnder bytes) (Final.Beside.stamped bytes)) (seating.on (untagged J))))
def ownSetter : (own bytes run keys key standIn).linking.Setter Unit :=
  madeOwnSetter (steps bytes run keys) (outers bytes) (provider bytes run) key (index bytes (roomOf key)) (modelOf bytes) (someSafeguards bytes) (simulator bytes run key standIn) (below bytes run key standIn)
variable (formed : J.FormedOnce) {links N : Fin (J.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (few : turns ≤ Lifetime.turns)
include formed within few
attribute [local irreducible] Given.Close Service.AsksAtMost HidesBy in
set_option maxHeartbeats 800000 in
theorem Proof.sets (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) : let kitOf name := (key name).1.1
    HidesBy l (run.fitting key).withLinks ((own bytes run keys key standIn).linking.argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (fun f => ((ownSetter bytes run keys key standIn).at f).linked kitOf)
      fun t => if t ≤ 2 ^ 64 then Beside.plainError J + Lifetime.square / 2 ^ 195 + 5 * stuckAt l else 1 := by
  have kits := Beside.fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed
  have one := Kits.index_quiet bytes formed (roomOf key) rooms; have once := Kits.make_quiet bytes formed kits
  let Y := outers bytes; let P := provider bytes run; let T := steps bytes run keys; let names := Y.seals.names key
  let R := run.fitting fun name => (untagged J (names name).1, (names name).2)
  have same (name : Key) (tag : Tag) : R.holds (name, tag) = (run.fitting key).holds name ∧ R.takes (name, tag) = (run.fitting key).takes name := ⟨rfl, rfl⟩
  let E := (Y.ahead P key (index bytes (roomOf key))).extractor (Y.seals.extractor _ key _ (modelOf bytes) (someSafeguards bytes))
  have fits {i w s kit m l} (k : ((run.rules i).routines w s kit).troupe.Fits (w.1 kit, s.1 kit) m l) : (Beside.Proof.staff (run.rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have price : KeyPlan.price (Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
    rw [show Indexed.Proof.most + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * 2 ^ 54 = 2 ^ 65 + l.length + (2 ^ 47 + (J.last + 1) * 2 ^ 54) + Lifetime.turns * (2 ^ 50 + 2 ^ 54) by simp only [Indexed.Proof.most]; ring]
    exact Lifetime.price_le (by omega) (by omega)
  have cheap : (Final.Beside.makingUnder bytes).asExperimentStep.QueryBound (2 ^ 47) := once.few.queryBound
  have hides w s := Given.Close.mono (Keyed.Kits.derivedBy (l := l) (K := Kits.kits bytes) (p := fun i => Kits.provider bytes (run.rules i)) (outset := fun i => outset bytes (run.rules i)) keys cheap (fun i made => Proof.asks bytes (run.rules i) made f room w s)
    (admits := fun kit move requests => move.elim (requests = []) fun m => ∀ i, (Beside.Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m requests) (leak := slotLeak (leakOfAll fun kit => leakWithLinks ((Beside.Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Given.Close.drawn fun i => OwnSlot.fewerClose (Beside.Proof.slotsBy (standIn := standIn) (run.rules i) w s f room cheap (by omega) (Kits.Proof.real bytes (run.rules i) w s) (Keyed.Kits.still_whole fun kit => Keyed.Kits.still_behind fun made => Proof.still bytes (run.rules i) made w s kit))
      (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)) (add_le_add (add_le_add le_rfl price) le_rfl)
  have hidden := Keyed.Kits.fromKeysBy (l := l) (K := Kits.kits bytes) (first := Final.Beside.makingUnder bytes) (p := fun i => Kits.provider bytes (run.rules i)) (key := names) (plan := keys) (seating := seating.on (untagged J)) (company := fun w s m => run.dealer.batch w s (untagged J m))
    (R := R) (admits := fun w s kit m l => ∀ i, (Beside.Proof.staff (run.rules i) w s kit).tagged.Fits (w.1 kit, s.1 kit) m l) (tells := fun w s kit => (Beside.Proof.staff (run.rules 0) w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Y.serving P) (fun i => Proof.begun bytes (run.rules i)) (fun w s i made kit => Proof.still bytes (run.rules i) made w s kit) within ⟨few, le_rfl⟩ (fun _ _ _ _ => ⟨_, rfl⟩) (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (Beside.Proof.staff (run.rules 0) w s _) (key name.1).1.2 name.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) hides
  refine madeOwn_sets (T := T) (Y := Y) (provider := P) (key := key) (E := E) ?_
  rw [show (below bytes run key standIn).at = _ from funext fun f => (CommitKeys.setterByKey_at ..).trans (congrArg _ ((Keyed.Kits.Seals.setterByKit_at ..).trans (congrArg _ (Keyed.Kits.seatedSetter_at _ _ _ _ Lifetime.turns f))))]
  refine (HidesBy.upTo (Keyed.Kits.Steps.hidesBy (Y := Y) (provider := P) (key := key) same ⟨one.few, Kits.pasted_few bytes formed⟩ once.few (Kits.pastes_few bytes formed kits) hidden E) fun q u => ?_)
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq (by ring)
end
open Keyed.OwnCounts (Planner PublicParameters)
open Keyed.AsRun.Kits (Seatings relation)
open InOrder.OwnCounts (Order Bit)
variable {copies : ℕ} {order : Order} {seatings : Seatings} {kept : Bit} (tries : Tries copies order seatings kept) {pp : PublicParameters}
attribute [local irreducible] own in
/-- **The simulator** under these bytes. It follows the law of the slot alone. -/
def setter (passes : pp.Passes copies) (bytes : passes.beside.Seal) : (keyed tries passes bytes).linking.Setter Bool :=
  (tries.attempt pp passes bytes).setterByKey order.key (ownSetter bytes (tries.runs pp passes) (tries.keys pp passes) pp.key passes.standIn)
attribute [local irreducible] HidesBy own ownSetter in
theorem Proof.setsAt {d} (takes : Takes copies order pp d) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) : HidesBy l ((relation pp).showing (kept pp)).withLinks ((keyed tries takes.once (d.1 takes.once.toAreKits)).linking.argument pp.kitOf) (Joined.budget pp)
    (fun f => ((setter tries takes.once (d.1 takes.once.toAreKits)).at f).linked pp.kitOf) fun t => if t ≤ 2 ^ 64 then Beside.plainError takes.once.beside + Lifetime.square / 2 ^ 195 + 5 * stuckAt l else 1 := by
  have once := takes.once; let run := tries.runs pp once; let X := own (d.1 once.toAreKits) run (tries.keys pp once) pp.key once.standIn
  have k := Proof.sets (J := once.beside) (d.1 once.toAreKits) run (tries.keys pp once) pp.key once.standIn once.formed.2.1 (fun _ => ⟨le_rfl, le_rfl⟩) once.turns.2 once.rooms once.room le
  choose asked back using fun kit => (takes.ordered kit).back
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg (LinkingByKey.Simulator.linked pp.kitOf) (Try.setterByKey_at ..))).mpr ?_
  refine HidesBy.inOrder (X := ⟨X.argument, X.linking, X.extractor, X.simulator []⟩) (R' := run.fitting pp.key) (group := pp.kitOf) (tried := order.key) (tries.attempt pp once _) (fun _ => rfl) k
    (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right taken => ?_
  have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  have back := back _ key.1.2 (taken _ (.head _)).choose_spec.1.1; have fits := tries.fits pp once key w s r right taken
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ taken)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((takes.toPasses.claims ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.Key), a.2)) (back.2 (fits rfl).1)⟩
end Shared
end KL.Picked
