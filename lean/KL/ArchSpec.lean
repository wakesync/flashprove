-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchSpec.lean: what the public files under a key's name tell of the spec, and that the relation is the spec's.
Limits. Tags and seals in the keys fix the indexes and their frames, not the spec. Under a root the kit's files tell the spec; the root's own frame names no text. -/
import KL.ArchScheme
import KL.ArchRequestSecure
import KL.FinalSpecAlone
noncomputable section
namespace KL.Arch
open KL.Final CommitAndProve.Architecture
open FromKeyed (claims both)
section
variable (setup : Setup) {pinned : Keyed.OneSetup.Pinned} {spec par} (states : pinned.States setup spec par)
include states
theorem namesDigests : NamesDigests spec par.text (stated setup) := by
  obtain ⟨inputs, -, read, tie, -⟩ := Keyed.Top.Proof.overTheSpec setup states
  obtain ⟨a, b⟩ := framesNameTheDigests tie
  unfold NamesDigests stated; dsimp only at a b ⊢
  exact ⟨inputs, read, a, ⟨_, b⟩, fun p o => allows_iff tie p o, tie.filed⟩
theorem holdsAsTheSpec {W S : Type} {model : W → setup.Weights} {block : S → setup.Safeguard} {Holds : W → S → Request → Prop} (same : ∀ w s x, Holds w s x ↔ setup.Holds (model w) (block s) x.asked) :
    HoldsAsTheSpec spec par.text setup model block Holds := by
  obtain ⟨inputs, -, ⟨read, -⟩, tie, -⟩ := Keyed.Top.Proof.overTheSpec setup states
  refine ⟨inputs, read, fun w s x => (same w s x).trans ?_⟩
  have k fit := (theSpecsRelation setup states.read inputs tie (model w)).2 (block s) x.text x.reply x.bits fit (List.cons_ne_nil _ _)
  exact ⟨fun h => ⟨h.2.1.1, (k h.2.1.1).1 h⟩, fun h => (k h.1).2 h.2⟩
end

/-! ## The relation of each form -/

def OneSetup.HoldsAsTheSpec (Takes : ∀ pp : Keyed.OneSetup.PublicParameters, pp.Key → Keyed.Request → Prop) (pp : Keyed.OneSetup.PublicParameters) : Prop :=
  Arch.HoldsAsTheSpec pp.spec pp.par.text pp.files id id fun w s => ((FromKeyed.claims (OneSetup.claims Takes)).relation pp).holds () (both w s)
/-- In a room of these rooms, for data that give their weights and safeguard. -/
def InRoom (pp : Keyed.Rooms.PublicParameters) (room : pp.Room) {W S : Type} (model : W → pp.Weights) (block : S → pp.Safeguard) (Holds : W → S → Request → Prop) : Prop := ∃ are : pp.AreRooms,
  HoldsAsTheSpec pp.spec pp.par.text (pp.room room) (fun w => Final.Rooms.Weights.at (rooms := are.rooms) (model w) room) (fun s => Final.Rooms.Safeguard.at (rooms := are.rooms) (block s) room) Holds
def Rooms.HoldsAsTheSpec (Takes : ∀ pp : Keyed.Rooms.PublicParameters, pp.Key → Keyed.Request → Prop) (pp : Keyed.Rooms.PublicParameters) : Prop := ∀ room, InRoom pp room id id fun w s => ((FromKeyed.claims (Rooms.claims Takes)).relation pp).holds room (both w s)
def Any.HoldsAsTheSpec (Takes : ∀ pp : Keyed.Any.PublicParameters, pp.Key → Keyed.Request → Prop) (pp : Keyed.Any.PublicParameters) : Prop := ∃ are : pp.AreKeys, ∀ name : pp.Name,
  Arch.HoldsAsTheSpec (pp.spec name) (pp.par.texts name) (pp.publicFiles name) (Keys.Weights.at (keys := are.keys) · name) (Keys.Safeguard.at (keys := are.keys) · name) fun w s => ((FromKeyed.claims (Any.claims Takes)).relation pp).holds name (both w s)
def Kits.HoldsAsTheSpec (pp : Keyed.SeveralKits.PublicParameters) : Prop :=
  ∀ ρ : Kits.Room pp, InRoom (pp.kit ρ.1) ρ.2 (fun w : pp.Model => w.1 ρ.1) (fun s : pp.Safeguards => s.1 ρ.1) fun w s => ((FromKeyed.claims Kits.claims).relation pp).holds ρ (both w s)
def Shared.HoldsAsTheSpec (bit : Shared.Bit) (pp : Keyed.OwnCounts.PublicParameters) : Prop :=
  ∀ ρ : Shared.Room pp, InRoom (pp.kit ρ.1) ρ.2 (fun w : pp.Model => w.1 ρ.1) (fun s : pp.Safeguards => s.1 ρ.1) fun w s => ((FromKeyed.claims (Shared.claims bit)).relation pp).holds ρ (both w s)
/-- At any weights with the tensors of the root's rows; each model has such weights (Keyed.OwnRoot.rowsAndWeights). -/
def Rooted.HoldsAsTheSpec (bit : Rooted.Bit) (pp : Keyed.OwnRoot.PublicParameters) : Prop := ∀ ρ : Shared.Room pp.kits,
  InRoom (pp.kits.kit ρ.1) ρ.2 (fun w : {w : pp.Model × pp.kits.Model // pp.Of w.1 w.2} => w.1.2.1 ρ.1) (fun s : pp.kits.Safeguards => s.1 ρ.1) fun w s => ((FromKeyed.claims (Rooted.claims bit)).relation pp).holds ρ (both w.1.1 s)
variable [Lifetime]
theorem inRoom {pp : Keyed.Rooms.PublicParameters} (passes : pp.Passes) (room) {W S : Type} {model : W → pp.Weights} {block : S → pp.Safeguard} {Holds : W → S → Request → Prop}
    (same : ∀ w s x, Holds w s x ↔ (pp.room room).allows x.text ∧ Rooms.Valid pp room (model w) x.text x.reply ∧ Rooms.IsVerdict pp room (model w) (block s) x.text x.reply x.bits) : InRoom pp room model block Holds :=
  ⟨passes.toAreRooms, holdsAsTheSpec (passes.rooms.setup room) (passes.stated room) fun w s x => (same w s x).trans ⟨fun ⟨a, ⟨_, b⟩, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨_, b⟩, _, c⟩⟩⟩

/-! ## Both, at the admitted inputs -/

theorem tells_forASetup (Takes) (planner : Keyed.OneSetup.Planner) : let derive spec par : Keyed.OneSetup.PublicParameters := ⟨planner spec par, spec, par⟩; let Admits spec par := Keyed.Once.OneSetup.Passes (derive spec par)
    TellsTheSpec (C := claims (OneSetup.claims Takes)) derive Admits (fun pp _ => stated pp.files) (fun pp _ spec => NamesDigests spec pp.par.text) ∧ ∀ spec par, Admits spec par → OneSetup.HoldsAsTheSpec Takes (derive spec par) :=
  ⟨fun _ _ passes _ => namesDigests passes.toPasses.setup passes.toStates, fun _ _ passes => holdsAsTheSpec passes.toPasses.setup passes.toStates fun _ _ _ => .rfl⟩
theorem tells_forRooms (Takes) (planner : Keyed.Rooms.Planner) : let Admits spec par := Keyed.Once.Rooms.Passes (planner.derive spec par)
    TellsTheSpec (C := claims (Rooms.claims Takes)) planner.derive Admits (fun pp room => stated (pp.room room)) (fun pp _ spec => NamesDigests spec pp.par.text) ∧ ∀ spec par, Admits spec par → Rooms.HoldsAsTheSpec Takes (planner.derive spec par) :=
  ⟨fun _ _ passes room => namesDigests (passes.rooms.setup room) (passes.stated room), fun _ _ passes room => inRoom passes.toPasses room fun _ _ _ => .rfl⟩
theorem tells_forAnyKeys (Takes) (planner : Keyed.Any.Planner) : let Admits spec par := Keyed.Once.Any.Passes (planner.derive spec par)
    TellsTheSpec (C := claims (Any.claims Takes)) planner.derive Admits (fun pp name => stated (pp.publicFiles name)) (fun pp name spec => NamesDigests (spec name.1) (pp.par.texts name.1)) ∧ ∀ spec par, Admits spec par → Any.HoldsAsTheSpec Takes (planner.derive spec par) :=
  ⟨fun _ _ passes name => namesDigests (passes.keys.setup name) (passes.stated name), fun _ _ passes => ⟨passes.toAreKeys, fun name =>
    holdsAsTheSpec (passes.keys.setup name) (passes.stated name) fun _ _ _ => ⟨fun ⟨a, ⟨_, b⟩, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨_, b⟩, _, c⟩⟩⟩⟩
variable {copies : ℕ}
omit [Lifetime] in
theorem listed {α : Type} {d : α} {l : List α} {n} (e : l.length = n) (i : Fin n) : l.getD i d ∈ l[i.1]? := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (i.2.trans_eq e.symm)]; rfl
theorem tells_forKits (planner : Keyed.SeveralKits.Planner) : let Admits spec par := Keyed.Once.Kits.Passes copies (planner.derive spec par)
    TellsTheSpec (C := claims Kits.claims) planner.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
    ∀ spec par, Admits spec par → Kits.HoldsAsTheSpec (planner.derive spec par) :=
  ⟨fun _ _ passes room => ⟨_, listed passes.count.1 room.1, namesDigests ((passes.each room.1).rooms.setup room.2) ((passes.each room.1).stated room.2)⟩, fun _ _ passes ρ => inRoom (passes.each ρ.1) ρ.2 fun _ _ _ => .rfl⟩
theorem tells_forSharedCommitments (bit) (planner : Keyed.OwnCounts.Planner) (order) : let Admits spec par := Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par)
    TellsTheSpec (C := claims (Shared.claims bit)) planner.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
    ∀ spec par, Admits spec par → Shared.HoldsAsTheSpec bit (planner.derive spec par) :=
  ⟨fun _ _ passes room => ⟨_, listed passes.once.count.1 room.1, namesDigests ((passes.once.each room.1).rooms.setup room.2) ((passes.once.each room.1).stated room.2)⟩, fun _ _ passes ρ => inRoom (passes.once.each ρ.1) ρ.2 fun _ _ _ => .rfl⟩
theorem tells_underAPinnedRoot (bit) (planner : Keyed.OwnRoot.Planner) (order) : let Admits spec par := Keyed.Joined.UnderRoot.Passes copies order (planner.derive spec par)
    TellsTheSpec (C := claims (Rooted.claims bit)) planner.derive Admits (fun pp room => stated ((pp.kits.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kits.kit room.1).par.text told) ∧
    ∀ spec par, Admits spec par → Rooted.HoldsAsTheSpec bit (planner.derive spec par) :=
  ⟨fun _ _ passes room => ⟨_, listed passes.once.count.1 room.1, namesDigests ((passes.once.each room.1).rooms.setup room.2) ((passes.once.each room.1).stated room.2)⟩, fun _ _ passes ρ => inRoom (passes.once.each ρ.1) ρ.2 fun w s x =>
    let mode := (Rooted.home passes.once ρ).1
    (Proof.rootedHolds mode w.1.1 s x).trans ((and_congr_right' (Keyed.OwnRoot.holds_atWeights passes.once.toAreTwins w.2 (mode, x.score) s x.below)).trans (Proof.sharedHolds mode w.1.2 s x).symm)⟩
end KL.Arch
