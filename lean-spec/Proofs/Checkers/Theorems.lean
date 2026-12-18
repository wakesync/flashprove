-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Goals.Checkers
import Proofs.Picked.Identify
import Proofs.Surface.FileHash
import Proofs.Surface.Masters

open scoped Proofs.Conditions

/-! The programs that test sets and plans, from `KL.FinalPlans` and `KL.FinalRoomsPlans`. -/

namespace Proofs.Checkers
open Statements KL.Klv

theorem requests (S : KL.Final.Setup) (roomy : KL.Klp.roomy S.schedules S.layout) (w) :
    (∃ t : List ℕ × List ℕ, S.ValidOutput w t.1 t.2) ∧ ∃ t : List ℕ × List ℕ, S.WellFormed t.1 t.2 ∧ ¬S.ValidOutput w t.1 t.2 :=
  (KL.Final.nothingIsEmpty S).2.2.2.2.1 (of_decide_eq_true roomy) w

theorem wellFormed_within {scope} (files : ParsedVerifierDescription scope) (i x y) :
    Parameters.WellFormed { files.parameters 0 with longest := (files.parameters i).longest } x y ↔ (files.parameters i).WellFormed x y := by
  have same (Φ Ψ : Parameters) (a : Φ.tokens = Ψ.tokens) (b : Φ.firstToken = Ψ.firstToken) :
      Parameters.WellFormed { Φ with longest := Ψ.longest } x y ↔ Ψ.WellFormed x y := by simp only [Parameters.WellFormed, a, b]
  have tokens (j) : (files.parameters j).tokens = files.model.tokens := rfl
  have first (j) : (files.parameters j).firstToken = files.model.firstToken := rfl
  exact same (files.parameters 0) (files.parameters i) ((tokens 0).trans (tokens i).symm) ((first 0).trans (first i).symm)

theorem valid_within {scope} (files : ParsedVerifierDescription scope) (i) (w : files.iop.Weights) (x y) :
    Parameters.ValidOutput { files.parameters 0 with longest := (files.parameters i).longest } w x y ↔
      (files.parameters i).WellFormed x y ∧ files.iop.ValidOutput w x y := by
  have same (Φ : Parameters) (a b w) (v : Parameters.ValidOutput { Φ with longest := a } w x y)
      (well : Parameters.WellFormed { Φ with longest := b } x y) : Parameters.ValidOutput { Φ with longest := b } w x y := ⟨well, v.2⟩
  refine ⟨fun v => ?_, fun v => same (files.parameters 0) (Finset.univ.sup fun j => (files.parameters j).longest) _ w v.2 ((wellFormed_within ..).2 v.1)⟩
  have well := (wellFormed_within files i x y).1 v.1
  exact ⟨well, same (files.parameters 0) (files.parameters i).longest _ w v ((Proofs.Outputs.wellFormed_some x y).2 ⟨i, well⟩)⟩

theorem both_outputs (files : ParsedVerifierDescription) (roomy : ∀ i, KL.Klp.roomy (files.rooms.setup i).schedules (files.rooms.setup i).layout)
    (i) (w : files.iop.Weights) : let Φ := { files.parameters 0 with longest := (files.parameters i).longest }
    (∃ x y, Φ.ValidOutput w x y) ∧ ∃ x y, Φ.WellFormed x y ∧ ¬ Φ.ValidOutput w x y := by
  have h := files.full_outputsAgree
  let v : files.rooms.Weights := ⟨_, (files.arraysEquiv w).2.imp_right (congrFun (congrArg (·.1) (files.conditions_at 0)) _).mp⟩
  obtain ⟨⟨⟨x, y⟩, valid⟩, ⟨x', y'⟩, well, invalid⟩ := requests (files.rooms.setup i) (roomy i) (v.at i)
  rw [h.validOutput_room (w := w) (v := v) rfl, ← h.wellFormed_room, ← valid_within] at valid invalid
  exact ⟨⟨x, y, valid⟩, x', y', (wellFormed_within files i x' y').2 ((h.wellFormed_room i x' y').2 well), invalid⟩

theorem usable {scope} (files : ParsedVerifierDescription scope) {X : Scrolls} (links : honestLinks (files.contents 0).schedules X)
    (some : 0 < X.spare (files.contents 0).schedules.pair / Scrolls.reads (files.contents 0).schedules.pair)
    (roomy : ∀ i, KL.Klp.roomy (files.rooms.setup i).schedules (files.rooms.setup i).layout) :
    files.Usable X (X.serves (files.contents 0).schedules.pair)
      (X.spare (files.contents 0).schedules.pair / Scrolls.reads (files.contents 0).schedules.pair) := by
  refine ⟨Counts.serves_eq _ _, some, (Counts.renews_eq ..).2
    ⟨links, ⟨min_le_right .., (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)⟩, le_rfl⟩, fun i w named => ?_⟩
  exact both_outputs { files with gives := named } roomy i w

theorem summary_eq [KL.Final.Intake] {raw : RawVerifierDescription} {F} (read : raw.ReadAs F) (plans isPartial) : raw.summary plans isPartial =
    KL.Klp.Rooms.room F.certificates F.oneTimeNames F.batchNames plans isPartial raw.statement raw.tokens raw.pin raw.texts := by
  rw [read.2.1, read.2.2.1, read.2.2.2.1]; rfl

theorem bytes_inj {a b : ByteArray} (e : Quick.Run.L a = Quick.Run.L b) : a = b := ByteArray.ext (Array.toList_inj.1 e)

end Proofs.Checkers

open Statements Proofs.Checkers

theorem Proved.summariesGiveVerifierDescription : delta% Statements.Goal.summariesGiveVerifierDescription := by
  rewrite [Proofs.Surface.fileHash_eq, Proofs.Surface.writtenHash_eq]
  intro n raw sets read summaries runs alike noCollision clean
  have apart (i j) : KL.Final.IndexesApart ((sets i).variant 0) ((sets j).variant 0) := ⟨clean ⟨i, .inl rfl⟩ ⟨j, .inl rfl⟩,
    Proofs.Picked.digests_apart clean (fun x m => ⟨i, .inr (by rwa [Quick.Run.toByteArray_L])⟩) fun x m => ⟨j, .inr (by rwa [Quick.Run.toByteArray_L])⟩⟩
  choose plans isPartial runs using runs
  obtain ⟨rooms, last, same⟩ := KL.Final.keptAndLined_giveRooms (fun i => (sets i).rooms.setup 0) (fun i => (read i).1)
    (shared := fun k => (sets (.ofNat _ k)).sharedSlots 0) (fun i => by rw [Fin.ofNat_val_eq_self]; rfl)
    (fun i => (summary_eq (read i) ..).symm.trans (runs i)) alike fun i e => noCollision i (bytes_inj e)
  have beyond k : (fun k => (sets (.ofNat _ k)).sharedSlots 0) k = (fun k => (sets (.ofNat _ k)).sharedSlots 0) (k % (n + 1)) := congrArg (fun i => (sets i).sharedSlots 0) (Fin.ext (Nat.mod_mod ..).symm)
  generalize (fun k => (sets (.ofNat _ k)).sharedSlots 0) = shared at rooms last same beyond
  subst last
  replace same (i) : rooms.setup i = (sets i).rooms.setup 0 := congrFun (eq_of_heq same) i
  have long (i) : (rooms.files i).schedules.describe.length = 128 := by
    have tied : KL.Bridge.firstTied (raw i).texts (rooms.setup i).schedules := by
      rw [same]; show KL.Bridge.firstTied _ ((sets i).contents 0).schedules = true
      simpa [KL.Entry.hashed, KL.Klv.told, dbgTrace] using (read i).1.listed.2
    exact (List.cons.inj (List.cons.inj (List.cons.inj (of_decide_eq_true (Bool.and_eq_true_iff.1 tied).2).1).2).2).1
  have each (i) : (rooms.setup i).FormedOnce ∧ (rooms.setup i).Unlisted := same i ▸ ⟨(sets i).formedOnce 0, ((sets i).formed 0).2.1⟩
  have formed := rooms.formed_of (fun i => same i ▸ (read i).1.named) (fun i => ⟨(each i).1.1, (each i).2, (long i).trans (long 0).symm⟩)
    fun i j => show KL.Final.IndexesApart (rooms.setup i) (rooms.setup j) from same i ▸ same j ▸ apart i j
  refine ⟨{
    valid := ⟨rooms.accepted, rooms.listed, fun i => ⟨(each i).1, (each i).2, (formed i).2.2⟩, rooms.alike⟩
    last := rooms.last, few := rooms.few, contents := rooms.files, settings := rooms.further, sharedSlots := shared, beyond
    sameSettings := rooms.settings, apart i j := ⟨(long i).trans (long j).symm, fun e => rooms.apart i j (.inl e)⟩
    toConstrainedModel := (sets 0).toConstrainedModel
    gives := (congrArg (constrainedModelOf ·.toPublicFiles) (same 0)).trans (sets 0).gives },
    rfl, fun i => ?_⟩
  show (raw i).ReadAs (rooms.setup (.ofNat _ i))
  rw [Fin.ofNat_val_eq_self, same]; exact read i

theorem Proved.programValidatesProverDescription : delta% Statements.Goal.programValidatesProverDescription := by
  intro _ files one raw read plans tensors report runs yes F
  rw [← read.2.1, ← read.2.2.1, ← read.2.2.2.1, Option.mem_def] at runs
  obtain ⟨⟨planned, signs, -⟩, -, veiled⟩ := KL.Final.plansChecker_givesProvider F read.1 runs yes
  refine ⟨planned, trivial, ?_, ?_, signs.2, fun asked => ⟨fun s m => of_decide_eq_true ((veiled asked).1 0 s m), ?_⟩⟩
  · simp only [KL.Klp.checks, KL.Main.pinned, if_pos read.1.pinned, read.1.read.1, read.1.read.2] at runs
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 runs
    simp only [KL.Klp.Report.yes, KL.Klp.report, Task.spawn, KL.Klp.served, Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨-, links, some, roomy⟩, -⟩, -⟩, -⟩ := yes
    exact usable files links (of_decide_eq_true some) fun i => (Fin.ext (by have : i.1 < files.last + 1 := i.2; simp only [Fin.val_zero]; omega) : 0 = i) ▸ roomy
  · simp only [KL.Klp.checks, KL.Main.pinned, if_pos read.1.pinned, read.1.read.1, read.1.read.2] at runs
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 runs
    exact (Proofs.Surface.queryBound_eq _).symm
  · have := (veiled asked).2.1
    revert this; cases F.layout.lineup <;> simp

theorem Proved.summariesGiveProverDescription : delta% Statements.Goal.summariesGiveProverDescription := by
  intro files raw read plans isPartial summaries runs yes T sized
  obtain ⟨X, wide, planned, signs, kinds, each⟩ := (KL.Klp.Rooms.roster_eq (fun i => (read i).1.read) (fun i => KL.Final.Proof.settled (read i).1)
    (fun i => (summary_eq (read i) ..).symm.trans (runs i)) yes.1
    fun i _ => congrArg KL.Klp.Rooms.write (KL.Final.Proof.alike_iff.1 ⟨files.alike i, files.sameSettings i⟩)).2 yes.2
  obtain rfl : sized = X := funext fun i => Option.some.inj (wide i)
  obtain ⟨links, -, serves, count, -, some, -⟩ := each 0
  replace planned : files.rooms.Planned sized isPartial := ⟨planned, fun i => ⟨(each i).1, (read i).1.kind⟩⟩
  refine ⟨planned, ?_, fun i => (KL.Klv.Scrolls.signsRead_some ((each i).2.2.2.2.1 ▸ signs i)).2,
    fun i => ⟨(each i).2.1, (kinds i).1.imp fun j m => ⟨m.2, Bool.eq_false_iff.2 m.1⟩, (kinds i).2⟩⟩
  rw [serves, count]
  exact usable files links (some.trans_eq count) fun i => (each i).2.2.2.2.2.2
