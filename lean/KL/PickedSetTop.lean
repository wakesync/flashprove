-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetTop.lean: zero knowledge of the single theorems whose step 2 hashes by the oracle, with all picks after queries, by simulators that ask the oracle, set answers and read no query of the adversary (KL/PickedSet).
The schemes and their limits are those of KL/PickedSetupTop, PickedRoomsTop and PickedKitsTop. For one setup and rooms the error grows from 25 to 27 times 2^47; for kits it stays. -/
import KL.PickedSetOnce
import KL.PickedRoomsTop
import KL.PickedKitsTop
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open Setting VerifiableInference.Given
variable {Key Model Safeguards Request Shown : Type} {Passes : Prop}
section
variable {keyed : Passes → NamedAfter 256 Key Model Safeguards Request Shown} (S : ∀ passes, (keyed passes).linking.Setter Shown)
/-- The simulator where the check passes. -/
def NamedAfter.setterIf : (NamedAfter.ifPasses Passes keyed).linking.Setter Shown := if passes : Passes then cast (by rw [NamedAfter.ifPasses, dif_pos passes]) (S passes) else .none _
theorem NamedAfter.setter_cases (P : ∀ X : NamedAfter 256 Key Model Safeguards Request Shown, X.linking.Setter Shown → Prop) (yes : ∀ passes, P _ (S passes)) (no : ∀ X, X.argument.index = .pure none → P X (.none _)) : P _ (NamedAfter.setterIf S) := by
  have move {X Y : NamedAfter 256 Key Model Safeguards Request Shown} (e : X = Y) {a b} (u : a ≍ b) (k : P X a) : P Y b := by cases e; cases u; exact k
  by_cases passes : Passes
  · exact move (dif_pos passes).symm ((heq_of_eq (dif_pos passes : NamedAfter.setterIf S = _)).trans (cast_heq ..)).symm (yes passes)
  · rw [NamedAfter.setterIf, dif_neg passes]; exact no _ (by rw [NamedAfter.ifPasses, dif_neg passes]; rfl)
end
theorem NamedAfter.hidesBySetting {C : Claims} {derive} {Digests : C.PublicParameters → Type} {digests} {Takes : ∀ pp, Digests pp → Prop} {keyed : ∀ pp d, Takes pp d → NamedAfter 256 (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp)}
    {S : ∀ pp d takes, (keyed pp d takes).linking.Setter (C.Shown pp)} {requests links turns n most} {ε ζ c : ℝ≥0∞} (few : ∀ pp, (digests pp).QueryBound n) (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
    (each : ∀ spec par d (takes : Takes (derive spec par) d), let X := keyed _ d takes; (Coinless n X.argument.index ∧ requests par ≤ turns par) ∧ ∀ l, l.length ≤ most + 2 * n →
      HidesBy l (C.relation _).withLinks X.linking.argument (renewing (links par) (requests par) (turns par)) (fun f => ((S _ d takes).at f).linked) fun t => if t ≤ most then ε + c * stuckAt l else 1) :
    (NamedAfter.scheme derive digests (fun pp d => .ifPasses (Takes pp d) (keyed pp d)) requests links turns).HidesBySetting (fun pp d => NamedAfter.setterIf (S pp d)) fun t => if t ≤ most then ζ else 1 :=
  HashedScheme.hidesBySetting small few fun spec par d => NamedAfter.setter_cases (S _ d) (fun X S => Coinless n X.argument.index ∧ ∀ l, l.length ≤ most + 2 * n → let ζ t := if t ≤ most then ε + c * stuckAt l else 1
      HidesBy l (C.relation _) X.argument (upTo (requests par)) (fun f => (S.at f).toSimulator) ζ ∧ HidesBy l (C.relation _).withLinks X.linking.argument (renewing (links par) (requests par) (turns par)) (fun f => (S.at f).linked) ζ)
    (fun p => let k := each spec par d p; ⟨k.1.1, fun l le => ⟨HidesBy.core k.1.2 (k.2 l le), k.2 l le⟩⟩) fun X e => ⟨e ▸ ⟨trivial, fun _ => ⟨_, rfl⟩⟩, fun _ _ => ⟨HidesBy.refused e fun _ => rfl, HidesBy.refused (by simp only [Linking.argument, e]; rfl) fun _ => PMF.pure_map ..⟩⟩
end CommitAndProve.Preprocessing
namespace KL.Picked
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
variable [Lifetime]
namespace OneSetup
open Lifetime (turns)
open Keyed.OneSetup (Planner PublicParameters Rules)
open Keyed.Once (later earlier setError)
variable {pp : PublicParameters}
def program (passes : pp.Passes) (bytes : Seal) := Once.OneSetup.program passes (pp.files.names bytes) bytes.batch.length (pp.files.sealed bytes).onceFrame
/-- **The simulator** under these bytes. It reads no rule. -/
def setter {passes : pp.Passes} (bytes : Seal) (rule : Keyed.OneSetup.Rule passes) : (keyed bytes inner rule).linking.Setter Unit :=
  let Y : Paths.Outer (Indexed.paired (pp.files.modesUnder bytes) id) := pp.files.outerUnder bytes; let part := pp.files.partUnder bytes; let Fits (_ : pp.files.Places × Tag) := pp.files.WellFormed
  let P := Once.serving Y part (provider bytes rule); let index := index passes bytes
  (Once.ahead Y part Fits (provider bytes rule) pp.key index).setter (Indexed.setter Y.inner part Fits P pp.key index (Keyed.setter _ part Fits P _ (program passes bytes)))
open Keyed.OneSetup.Proof Final.Proof in
theorem Proof.sets (bytes) (checked : Checked pp) (rule : Keyed.OneSetup.Rule checked.toPasses) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesBy l pp.relation.withLinks (keyed bytes inner rule).linking.argument (renewing pp.par.links pp.par.requests turns) (fun f => ((setter bytes rule).at f).linked) fun t => if t ≤ 2 ^ 64 then setError + 3 * stuckAt l else 1 := by
  have formed := checked.formed; have c := Final.Proof.checked checked.accepted; have := Lifetime.least; let passes := checked.toPasses; let Y := pp.files.outerUnder bytes
  have one := (Quiet.indexUnder checked.accepted bytes formed.1 passes.first).map fun made (_ : pp.Key) => made; have once := Quiet.onceUnder bytes formed.2.1
  have hidden := hiddenBy (l := l) (modes := pp.files.modesUnder bytes) (part := pp.files.partUnder bytes) (Fits := fun _ => pp.files.WellFormed) (provider := .behind Y.make (provider bytes rule)) (key := Indexed.OneSetup.Proof.names pp) (Valid := fun _ => pp.files.ValidOutput) (Admits := (pp.files.Admitted ·.1))
    (IsVerdict := fun _ => pp.files.IsVerdict) (budget := budget pp) (turns := turns) (most := later) (tells := fun w s batch => pp.files.kernel.tells (rule.routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩) (P := program passes bytes)
    (Once.Proof.starts fun made => Once.Proof.startsAt made rule.weightsAlone) (by unfold later; omega) (fun w _ => Indexed.OneSetup.Proof.takes w) (fun _ _ _ => ⟨_, rfl⟩) (fun w s name => Keyed.OneSetup.Proof.told rule w s name.1) fun w s => by
      have some := served passes w
      rw [program, Once.OneSetup.program, dif_pos some]
      exact Once.OneSetup.closeBy (l := l) (setup := passes.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s _ _ _ (by unfold earlier; omega)
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg Linking.Simulator.linked ((CommitKeys.setter_at ..).trans (congrArg _ ((Indexed.setter_at ..).trans (congrArg _ (Keyed.setter_at _ _ _ _ _ _ turns f))))))).mpr ?_
  refine HidesBy.upTo (Once.aheadBy (modes := pp.files.modesUnder bytes) (place := id) (Y := Y) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict) (Admits := pp.files.Admitted) (Valid' := fun _ => pp.files.ValidOutput) (IsVerdict' := fun _ => pp.files.IsVerdict) (Admits' := (pp.files.Admitted ·.1))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) once.few (Once.Proof.fewPastesBy (x := pp.files.names bytes) · c.1.passes c.2.1 formed.2.1) hidden
    ⟨one.few, fun mode own model safeguard proof => ?_⟩ (each := 4 + (2 ^ 49 + 4 + 2 ^ 47))) fun q le => ?_
  · exact Indexed.Proof.fewPasted (modes := pp.files.modesUnder bytes) (place := id) (X := pp.files.sealingUnder bytes) (Once.Proof.fewPasteAt (x := pp.files.names bytes) c.1.passes c.2.1 formed.1 _) ..
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact Once.setSums passes.links.2.2 (Lifetime.tiers _)
/-- **Zero knowledge for one setup, by a simulator that reads no query.** -/
theorem hidesBySetting (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : Rules) :
    (scheme inner planner sealer rules).HidesBySetting (fun pp d => NamedAfter.setterIf fun takes : Takes pp d => setter d.1 (rules pp takes.1.toPasses)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 :=
  NamedAfter.hidesBySetting (Proof.few few sealer) Once.setError_le fun _ _ _ takes => ⟨⟨(Proof.hides _ takes.1 _).1, takes.1.requests.2.2⟩, fun _ => Proof.sets _ takes.1 _⟩
end OneSetup
namespace Rooms
open Lifetime (turns)
open Keyed.Rooms (Planner PublicParameters)
open Indexed.Rooms (Tagged place)
open Picked.Kits (modes part)
open Keyed.Once (later earlier setError)
variable {pp : PublicParameters}
def program (passes : pp.Passes) (bytes : passes.rooms.Seal) : LinkProgram (Keyed.face (Tagged passes.rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) := let rooms := passes.rooms
  if some : Nonempty pp.Weights then Once.Rooms.programBelow (passes.staff some) (rooms.outerUnder bytes).make (fun made => rooms.namesTagged (rooms.stamped bytes made)) ⟨pp.par.links, pp.par.requests⟩ else Once.idle
/-- **The simulator** under these bytes. It reads no rule. -/
def setter (passes : pp.Passes) (bytes : passes.rooms.Seal) (rule : passes.Rule) : (keyed passes bytes inner rule).linking.Setter Unit :=
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := passes.rooms.outerUnder bytes; let Fits (m : Tagged passes.rooms) := (pp.room m.1).WellFormed
  let P := Once.serving Y (part bytes) (serving passes bytes rule); let index := index bytes fun name : pp.Key => name.1.1
  (Once.ahead Y (part bytes) Fits (serving passes bytes rule) pp.key index).setter (Indexed.setter Y.inner (part bytes) Fits P pp.key index (Keyed.setter _ (part bytes) Fits P _ (program passes bytes)))
attribute [local irreducible] Given.Close in
theorem Proof.sets (checked : Checked pp) (bytes : checked.toPasses.rooms.Seal) (rule : checked.toPasses.Rule) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesBy l pp.relation.withLinks (keyed checked.toPasses bytes inner rule).linking.argument (renewing pp.par.links pp.par.requests turns) (fun f => ((setter checked.toPasses bytes rule).at f).linked) fun t => if t ≤ 2 ^ 64 then setError + 3 * stuckAt l else 1 := by
  let passes := checked.toPasses; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes bytes rule; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := rooms.outerUnder bytes; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat := Proof.flat passes; let Admitted := pp.Admitted
  have one := Proof.quietIndex bytes formed fun name : pp.Key => name.1.1; have once := Kits.quietMake bytes formed
  have e some x : P x = provider bytes (rule some) x := dif_pos some
  have e' some : program passes bytes = _ := dif_pos some
  have renews some : (passes.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ Proof.starts bytes (rule ⟨w⟩) x : Starts (P x)) w
  let own w s := Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareUnder (rooms.stamped bytes x) budget (w, s) := by rw [e ⟨w⟩]; exact Proof.service bytes (rule ⟨w⟩) x w s budget
  have fit w s (m : Tagged rooms) l (k : Admitted (flat m) l) := Rooms.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Keyed.Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  let A := rooms.setup 0
  have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  have hidden := hiddenBy (l := l) (modes := modes bytes) (part := part bytes) (provider := .behind Y.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := later) (P := program passes bytes)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold later; omega) takes (fun _ _ _ => ⟨_, rfl⟩)
    (fun w s name request v ok => (Indexed.Rooms.Proof.told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact Once.Rooms.closeBy (l := l) formed (own w s) (passes.staff ⟨w⟩) rfl (renews ⟨w⟩) once.few.queryBound _ ((funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget : Mix.Real _ _ fun x => (own w s).bareUnder (rooms.stamped bytes x) budget (w, s))) (by unfold earlier; omega)
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg Linking.Simulator.linked ((CommitKeys.setter_at ..).trans (congrArg _ ((Indexed.setter_at ..).trans (congrArg _ (Keyed.setter_at _ _ _ _ _ _ turns f))))))).mpr ?_
  refine HidesBy.upTo (Once.aheadBy (modes := modes bytes) (place := place rooms) (Y := Y) (part := part bytes) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) once.few (Once.Proof.fewPastesBy (x := A.names (bytes.at 0)) (n := (bytes.batch 0).length) · c.1.passes c.2.1 F) hidden
    ⟨one.few, Indexed.Proof.fewPasted (modes := modes bytes) (place := place rooms) (X := Y.inner) (Kits.fewPaste bytes formed)⟩) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact Once.setSums passes.links.2 (.inr rfl)
/-- **Zero knowledge for rooms, by a simulator that reads no query.** -/
theorem hidesBySetting (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) :
    (scheme inner planner sealer rule).HidesBySetting (fun pp d => NamedAfter.setterIf fun takes : Takes pp d => setter takes.toPasses (d.1 takes.toAreRooms) (rule pp takes.toPasses)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 :=
  NamedAfter.hidesBySetting (Proof.few few sealer) Once.setError_le fun _ _ _ takes => ⟨⟨(Proof.hides takes.toChecked _ _).1, (le_min_iff.1 takes.requests.2).2⟩, fun _ => Proof.sets takes.toChecked _ _⟩
end Rooms
namespace Kits
open SeveralKits (Planner PublicParameters)
section
variable {J : Final.Beside} (bytes : J.Seal) (rule : Beside.Rule J)
/-- **The simulator** under these bytes. It reads no rule. -/
def setter {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (standIn : J.StandIn) : (keyed bytes rule key (inner standIn bytes)).linking.Setter Unit :=
  let Y := outers bytes; let I := index bytes (roomOf key); let P := Y.serving (provider bytes rule)
  (Y.ahead (provider bytes rule) key I).setter (Keyed.Kits.Seals.setter Y.seals P key I (Keyed.Kits.setter P _ (Beside.firstProgram standIn (Final.Beside.makingUnder bytes) (Final.Beside.stamped bytes))))
attribute [local irreducible] Given.Close in
theorem Proof.sets {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (standIn : J.StandIn) (formed : J.FormedOnce) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) {N links turns}
    (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (J.last + 1) ≤ Lifetime.turns) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesBy l (Beside.relation J key).withLinks (keyed bytes rule key (inner standIn bytes)).linking.argument (renewing links N turns) (fun f => ((setter bytes rule key standIn).at f).linked) fun t => if t ≤ 2 ^ 64 then Beside.plainError J + 5 * stuckAt l else 1 := by
  have kits := Beside.fewKits rooms; have f := Final.Beside.Proof.formedOfOnce formed
  have fewer := (Nat.le_mul_of_pos_right _ J.last.succ_pos).trans few.2.2
  have one := index_quiet bytes formed (roomOf key) rooms; have once := make_quiet bytes formed kits
  let names := (outers bytes).seals.names key
  have hidden := Keyed.Kits.hiddenBy (l := l) (K := Kits.kits bytes) (key := names) (R := Beside.taggedRelation J names) (admits := fun w s kit => (Beside.Proof.staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit)) (tells := fun w s kit => (Beside.Proof.staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))
    (Keyed.Kits.starts_behind (first := Final.Beside.makingUnder bytes) (starts bytes rule)) within ⟨few.2.2, by have := Lifetime.most; omega⟩ (fun _ _ _ _ => ⟨_, rfl⟩) (fun w s name request v ok =>
      have fits := Final.Rooms.Proof.fitted (Beside.Proof.staff rule w s _) (Beside.untagged J (names name).1).2 (w.1 _, s.1 _) _ (absurd · ok.1) ok.2
      ⟨(Final.Keyed.Proof.fits (f _) ..).2 fits, (Indexed.Rooms.Proof.told _ _ (names name).1.2.2.2 fits v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)⟩)
    fun w s => Beside.Proof.firstBy (standIn := standIn) rule w s f room once.few.queryBound (by omega) (Proof.real bytes rule w s)
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg Linking.Simulator.linked ((CommitKeys.setter_at ..).trans (congrArg _ ((Keyed.Kits.Seals.setter_at ..).trans (congrArg _ (Keyed.Kits.setter_at _ _ _ Lifetime.turns f))))))).mpr ?_
  refine HidesBy.upTo (Keyed.Kits.Outers.hidesBy (Y := outers bytes) (provider := provider bytes rule) (key := key) (R' := Beside.relation J key) (fun _ _ => ⟨rfl, rfl⟩) ⟨one.few, pasted_few bytes formed⟩ once.few (pastes_few bytes formed kits) hidden) fun q u => ?_
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul fewer (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq (by ring)
end
/-- **Zero knowledge for kits, by a simulator that reads no query.** -/
theorem hidesBySetting {copies : ℕ} (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : SeveralKits.Rule copies) :
    (scheme planner sealer rule).HidesBySetting (fun pp d => NamedAfter.setterIf fun takes : Takes copies pp d => setter (d.1 takes.toAreKits) (rule pp takes.toPasses) pp.key takes.toPasses.standIn)
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 :=
  NamedAfter.hidesBySetting (Proof.few few sealer) Beside.plainError_le fun spec par d takes => have k := Proof.hides (J := takes.toAreKits.beside) (d.1 takes.toAreKits) (rule _ takes.toPasses) _ takes.toPasses.standIn takes.formed takes.rooms takes.room (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(takes.each 0).requests.1, takes.turns⟩
    ⟨⟨k.1, takes.turns.1⟩, fun l le => by
    have fewer : takes.toAreKits.beside.copies ≤ copies := le_of_eq_of_le (Fin.sum_const ((planner.derive spec par).last + 1) (par.links + 1)) takes.few.2
    refine (congrArg (fun R : Relation _ _ _ _ _ => HidesBy l R.withLinks _ _ _ _) (SeveralKits.Proof.relation_eq takes.toAreKits)).mpr ?_
    exact HidesBy.within (Proof.sets (J := takes.toAreKits.beside) _ _ _ takes.toPasses.standIn takes.formed takes.rooms takes.room (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(takes.each 0).requests.1, takes.turns⟩ le) (by unfold Beside.plainError; gcongr)⟩
end Kits
end KL.Picked
