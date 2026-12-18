-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeys.lean: definitions and steps for any keys on one pair of commitments and one copy, with one count. -/
import KL.AnyKeysSound
noncomputable section
namespace KL.Final.Keys
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped Classical
variable {Name : Type} (keys : Keys Name)
/-- **The key doesn't change what is said.** All keys have one function and, with marks, the same verdicts. -/
theorem keysAgree (weights : keys.Weights) (name) : (keys.setup name).nextToken (weights.at name) = keys.nextToken weights ∧ ∀ prompt output,
    ((keys.setup name).ValidOutput (weights.at name) prompt output ↔ (keys.setup name).WellFormed prompt output ∧ keys.ValidOutput weights prompt output) ∧
    ∀ other, (keys.files other).schedules.terms.marked → ∀ safeguard verdict places places', ((keys.further other).isSome → (keys.setup other).WellFormed prompt output) →
      keys.IsReading weights safeguard prompt output (⟨name, places⟩, verdict) → keys.IsReading weights safeguard prompt output (⟨other, places'⟩, verdict) :=
  ⟨(Proof.agree name keys.base weights).1, fun p o => ⟨⟨fun v => ⟨v.1, Proof.valid v⟩, fun v => v.2.2 name v.1⟩, fun j m s v _ _ => (Proof.agree name j weights).2.2 m s p o v⟩⟩
/-- All keys give one text the same logits, whatever their lengths. -/
theorem keysShareTheLogits (weights : keys.Weights) (name other) :
    (weights.at name).function.map (·.logits (weights.at name).tensors) = (weights.at other).function.map (·.logits (weights.at other).tensors) := by
  obtain ⟨e, t⟩ := Proof.any (i := name) (j := other) (f := (·.logits)) (Lineup.core_cards (Proof.near keys name other) (·.2.2.1.1)) (Lineup.same_weights (·.2.2)) weights
  rw [show (weights.at name).tensors = (weights.at other).tensors from t _ _]
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (· (weights.at other).tensors)) e

/-! ## Completeness and hiding -/

variable {keys}
/-- Plans give a staff; where a further statement fixes parts, weights must exist. A total key fits all admitted batches at all secrets. -/
theorem nothingIsEmpty (plans first) (planned : keys.Planned plans first) (some : (keys.setup keys.base).Unfixed 0 ∨ Nonempty keys.Weights) (endTokens) :
    ∃ staff : keys.Staff, (staff.plans = plans ∧ staff.first = first ∧ staff.endTokens = endTokens) ∧ 2 ^ 13 ≤ staff.serves ∧
      ∀ weights safeguard places requests, staff.Admitted places requests → staff.Fits weights safeguard places requests := by
  obtain ⟨total, each⟩ := planned.1
  obtain ⟨many, ⟨W, h⟩, m, -⟩ := Rooms.Proof.total (keys.setup keys.base) some (Bool.eq_false_iff.2 total ▸ (each keys.base).2); let staff : keys.Staff := ⟨plans, first, planned, W, h, 0, endTokens, _, m⟩
  exact ⟨staff, ⟨rfl, rfl, rfl⟩, many, Proof.fits staff⟩

/-! ## All keys at once -/

/-- One setup with its plans, as keys. -/
def single (setup : Setup) : Keys Unit := ⟨(), fun _ => setup.toFiles, fun _ => setup.further, fun _ => setup.shared, fun _ => setup.accepted, fun _ => setup.listed, fun _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ => rfl⟩
/-- **A key** beside a base: a setup with plans, total or first, that pass their checks and fit those of the base. -/
structure Beside (base : Setup) (basePlans : Scrolls) where
  setup : Setup
  plans : Scrolls
  first : Bool
  alike : setup.toFiles.Alike base.toFiles
  settings : setup.further.map (·.1) = base.further.map (·.1)
  fits : let H := plans.plans setup.schedules.pair; let B := basePlans.plans base.schedules.pair; let knows (X : Scrolls) := (X.fills.getD 0 {}).knows.filter (· ∉ base.schedules.index.here.claims)
    (H.fit B = H ∧ H.opens ≤ B.opens ∧ knows plans ⊆ knows basePlans) ∧
    Cards.Rooms.passing setup.schedules setup.certificates setup.layout setup.oneTimeNames setup.batchNames plans (2 ^ 51) setup.shared first (setup.further.map (·.1))
  links : honestLinks setup.schedules plans
variable {base : Setup} {basePlans : Scrolls} (planned : (single base).Planned (fun _ => basePlans) fun _ => false)
def Beside.itself : Beside base basePlans := ⟨base, basePlans, false, (single base).alike (), rfl, planned.1.2 (), planned.2 ()⟩
/-- **Every key that passes**, made at any time. -/
def every : Keys (Beside base basePlans) :=
  ⟨.itself planned, (·.setup.toFiles), (·.setup.further), (·.setup.shared), (·.setup.accepted), (·.setup.listed), (·.alike), (·.settings)⟩
/-- 4 and 5 hold of them all: their plans give a staff, on the commitments, copies and counts of the base alone. -/
theorem every_planned : (every planned).Planned (·.plans) (·.first) ∧ (every planned).commit = base.commit ∧ (every planned).commitSafeguard = base.commitSafeguard ∧ ∀ key, (every planned).setup key = key.setup :=
  ⟨⟨⟨nofun, (·.fits)⟩, (·.links)⟩, rfl, rfl, fun _ => rfl⟩
/-- Rooms are keys, with the same checks. -/
def ofRooms {kinds} (rooms : Rooms kinds) : Keys rooms.Room := ⟨0, rooms.files, rooms.further, (kinds ·), rooms.accepted, rooms.listed, rooms.alike, rooms.settings⟩
theorem ofRooms_eq {kinds} (rooms : Rooms kinds) : (ofRooms rooms).protocols = rooms.protocols ∧ (ofRooms rooms).ValidOutput = rooms.ValidOutput ∧ (ofRooms rooms).Apart ∧
    ∀ plans first, rooms.Planned plans first → (ofRooms rooms).Planned plans first :=
  ⟨rfl, rfl, ⟨rooms.apart, List.ofFn fun i => 16 * volume (rooms.setup i).kernel.maskShape, by simpa using rooms.few, fun i => List.mem_ofFn.2 ⟨i, rfl⟩⟩, fun _ _ ok => ⟨Rooms.Proof.sizes ok, fun i => (ok.2 i).1⟩⟩
end KL.Final.Keys
