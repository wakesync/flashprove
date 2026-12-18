-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysMany.lean: definitions and steps under 1, 3, 4 and 5 for one copy of the weights under the safeguards of several kits. No links. -/
import KL.KeysSystem
import KL.KeysModel
import KL.FinalSetsAny
import KL.FinalSetsMany
noncomputable section
namespace FlashProve.Compiler.Keys
variable {V R : Type} (K : Keys V R) (a : ∀ k, (K.desk k).Mode → List VerifiableInference.ClientRequest → Prop)
def admitting : Keys V R := { K with desk k := { K.desk k with admits := a k } }
theorem service_admitting (x) : (K.admitting a).service x = K.service x := rfl
theorem program_admitting (z) : (K.admitting a).program z = K.program z := by
  have d : (K.admitting a).draft = K.draft := rfl
  have f : (K.admitting a).fitting = K.fitting := rfl
  have o : (K.admitting a).opening = K.opening := by funext σ t l; unfold opening; split <;> rename_i e <;> erw [e] <;> rfl
  have b : (K.admitting a).begin = K.begin := rfl
  simp only [program, d, f, o, b]; rfl
theorem simulator_admitting : (K.admitting a).simulator = K.simulator := congrArg Star.Program.simulator (K.program_admitting a _)
end FlashProve.Compiler.Keys
open FlashProve FlashProve.Compiler VerifiableInference ENNReal in
theorem KL.Band.Lends.hides {p} [Big p] {B : Band p} (lends : B.Lends) {admits : B.Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε)
    {x : B.model.Root × ∀ k, (B.guard k).Root} (met : ∀ k m l, admits k m l → (B.C k).Met (B.mix k (x.1, x.2 k)) m l) {bounds sizes once asks} (good : (B.shade admits).Good x bounds sizes once asks) (some : Nonempty (Fin B.n)) (q a) :
    ((B.real fun _ _ _ => True).service x).world.SimulatedBy (B.shade fun _ _ _ => True).simulator (fun y => PMF.pure ((B.shade admits).told x y)) ⟨fun m => admits m.1 m.2, bounds.serves, q, a⟩ ((B.shade admits).error bounds sizes once asks bounds.serves q) := by
  have k := lends.simulated r firm met (Keys.hides good le_rfl some q a)
  rw [← Keys.service_admitting (B.real fun _ _ _ => True) admits, ← Keys.simulator_admitting (B.shade fun _ _ _ => True) admits]
  exact k
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Proof
abbrev fitting : keeper.band.Admits := fun k => (keeper.staff k).troupe.Fits (weights.1 k, safeguards k)
theorem lends : keeper.band.Lends := band_lends _ _ _ keeper.one keeper.deaf
theorem effort_le (k i second) : 2 * effort (((keeper.band.C k).room i).online second) ≤ 2 ^ 54 := by
  have cost {T X proofs most} (h : honest T X proofs most) (c) : effort (T.pair.online c) ≤ 4 * most :=
    le_trans (by unfold Pair.batchEffort; cases c <;> omega) (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2).2.2.1
  have := cost (Rooms.Proof.parts ((Rooms.Proof.sizes (keeper.staff k).accepted).2 i).2).2.1 second
  have e : ((keeper.band.C k).room i).online second = ((sets k).files i).schedules.pair.online second := congrArg (·.online second) (Rooms.Proof.own (keeper.staff k) i)
  rw [e]; omega
theorem keeps {batches} : let limits : Limits (Places sets) := ⟨fun m l => fitting keeper safeguards weights m.1 m.2 (l.map ((keeper.scores weights).tag m)), batches, 2 ^ 64, 2 ^ 64⟩
    ∀ m l, (keeper.limits batches).admits m l → limits.admits (keeper.route safeguards weights m l) l ∧ keeper.standsFor (keeper.route safeguards weights m l) = m := fun ⟨k, m⟩ l y =>
  (Rooms.Proof.picks (keeper.provider k) _ _ m l y).imp_right (congrArg (Sigma.mk k))
theorem leak_eq : routedLeak (I := interfaceAsRun sets) (keeper.route safeguards weights) ((keeper.scores weights).leak fun b => PMF.pure ((keeper.band.shade (fitting keeper safeguards weights)).told (weights, safeguards) b)) = keeper.leak safeguards weights := by
  funext ⟨m, members⟩
  simp only [routedLeak, rerouted, Keeper.leak]; generalize keeper.route .. = i; obtain ⟨k, i, y⟩ := i
  let staff := keeper.staff k; let w := weights.1 k
  have t (r : ClientRequest) : decide (staff.troupe.best.relation w ⟨i, y⟩ ((staff.score w i r).getD 0 :: r.prompt) r.output) = (staff.score w i r).isSome := by
    have := Guarded.scoreFrom_iff (S := staff.troupe.room i) staff.firstClass (w := w) (mode := y) (request := r); rw [Rooms.Proof.score_eq] at this; exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans this)
  refine (congrArg (PMF.map _) (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) ?_)))
  · simp only [Keys.told, Keys.Desk.told, Labels.batch, List.zipIdx_map, List.filter_map, List.map_map, Function.comp_def, Prod.map, id]
    refine (List.map_congr_left fun x _ => t x.1.1).trans ?_
    conv_rhs => rw [VerifiableInference.Batch.corrupted, ← List.zipIdx_map_fst 0 members]
    simp only [List.filter_map, List.map_map, Function.comp_def]; rfl
  · simp only [Keys.told, Keys.Desk.told, Labels.batch, List.zipIdx_map, List.filter_map, List.map_map, Function.comp_def, Prod.map, id, Final.Provider.numbers]; rfl
  · simp only [Keys.told, Keys.Desk.told, Labels.batch, List.map_map, Function.comp_def]
    exact congrArg (fun texts => (List.range _).map fun slot => ((sets k).setup i).shownAt slot (((sets k).setup i).wholeVerdict y (w.at i) ((safeguards k).at i) texts slot)) (List.map_map ..)
end Proof
open Sets.Proof
/-- Staffs give a keeper on the same plans, which proves each batch in the room asked for. If all kits read equally many places, it serves 2^13 batches. -/
theorem OneCopy.nothingIsEmpty (one : OneCopy sets) (staff : ∀ kit, (sets kit).Staff) : ∃ keeper : Keeper sets, (∀ kit, (keeper.staff kit).plans = (staff kit).plans ∧ (keeper.staff kit).first = (staff kit).first ∧ (keeper.staff kit).endTokens = (staff kit).endTokens) ∧
    (last < 16 → (∀ kit, ((staff kit).planned 0).opens = ((staff 0).planned 0).opens) → keeper.Serves (2 ^ 13)) := by
  choose tables meets deaf _ using fun kit => (staff kit).deafened (one.reads kit)
  refine ⟨⟨one, fun kit => Rooms.Staff.asAsked { staff kit with tables := tables kit, meets := meets kit }, deaf⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun few same => ⟨few, by norm_num, fun kit => ?_⟩⟩
  obtain ⟨total, each⟩ := Rooms.Proof.sizes (staff kit).accepted
  exact Nat.mul_le_mul (Finset.sup_le fun k _ => ((same k).trans (same kit).symm).le) (Rooms.Proof.total ((sets kit).setup 0) (.inr ⟨(staff kit).tables.model.blank⟩) (Bool.eq_false_iff.2 total ▸ (each 0).2)).1
end KL.Final.Sets
