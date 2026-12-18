-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Outputs.Equiv
import Proofs.Own.Defs
import Proofs.Verdicts.Equiv
import Proofs.Witnesses.Generic

/-! `Tables.AreWitnesses` in the implementation's terms. -/

noncomputable section
open scoped Classical
namespace Proofs.Witnesses
open Statements HashCore.F128
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls}

theorem Sane.slots {T proofs X} (h : Sane T proofs X) : 0 < T.slots :=
  h.honest.elim fun _ k => (of_decide_eq_true (Bool.and_eq_true_iff.1 k.2).2).1.1

theorem Sane.branches {T proofs X} (h : Sane T proofs X) : T.model.part.rules.length = T.part.rules.length :=
  (of_decide_eq_true h.passes).2.1

theorem describes (A : Accepted files contents) (some : 0 < (files.contents 0).schedules.model.part.rules.length) (i p s) :
    Describes ((files.rooms.setup i).kernel.at s) ((contents i).plans (files.contents i).schedules.pair) (files.placeEquiv i p)
      (files.parameters i) (batchProgramOf (files.variant i) (contents i)) p s where
  rules pub σ := batch_rules (files.rooms.setup i) (contents i) pub σ <|
    some.trans_eq ((congrArg (·.part.rules.length) (files.alike i).programs.1).symm.trans (A.sane i).branches)
  arrays j b := (files.arrays_eq i p s j).trans (if_pos b)
  own := files.unveilArrays_eq i
  slots := files.slots_eq i
  bitsRead := files.bitsReadArrays_eq i p _
  client _ lt := files.clientArrays_eq_of i Proofs.Hash.noiseAt_eq p _ lt
  passes := Proofs.Setup.passes (files.rooms.setup i)
  some := (A.sane i).slots

/-- The verdicts that the implementation's prover shows. -/
abbrev shown [files.Faithful] (secrets : files.iop.Secrets) (p : files.iop.BatchLayout) (texts : List (List Token × List Token)) (slot : ℕ) : ℕ :=
  (files.rooms.setup p.1).shownAt slot ((files.rooms.setup p.1).wholeVerdict (files.placeEquiv p.1 p.2)
    ((files.weightsEquiv secrets.1).at p.1) ((files.safeguardEquiv secrets.2).at p.1) texts slot)

variable (contents) in
/-- The implementation's condition on the tables of one batch, in its room. -/
abbrev FillsAt [files.Faithful] (secrets : files.iop.Secrets) (p : files.iop.BatchLayout) (texts : List (List Token × List Token)) (s : List Bytes)
    (rows : List ℕ → Scalar) (σ : Arrays Scalar) : Prop :=
  Fills ((files.rooms.setup p.1).kernel.at s) ((contents p.1).plans (files.contents p.1).schedules.pair) (files.placeEquiv p.1 p.2)
    (arrayOf secrets.1.1) rows (Related ((files.rooms.setup p.1).kernel.at s) (files.placeEquiv p.1 p.2) (arrayOf secrets.1.1))
    texts (shown secrets p texts) σ

theorem batchOk_iff [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) (A : Accepted files contents)
    (some : 0 < (files.contents 0).schedules.model.part.rules.length) (secrets : files.iop.Secrets) {p texts}
    (admitted : files.iop.Admitted p (requestsOf texts)) (s rows σ) :
    BatchOk (files.parameters p.1) (batchProgramOf (files.variant p.1) (contents p.1)) p.2 s (arrayOf secrets.1.1) rows
      (files.iop.ValidOutput secrets.1) texts (files.iop.bitsAt p secrets.1 secrets.2 texts) σ ↔
    FillsAt contents secrets p texts s rows σ := by
  have valid : ∀ t ∈ texts, files.iop.ValidOutput secrets.1 t.1 t.2 ↔
      Related ((files.rooms.setup p.1).kernel.at s) (files.placeEquiv p.1 p.2) (arrayOf secrets.1.1) t.1 t.2 := by
    rintro ⟨x, y⟩ mt
    refine .trans ?_ ((KL.Final.Proof.relation_iff (files.rooms.setup p.1) ((files.weightsEquiv secrets.1).at p.1)
      (files.placeEquiv p.1 p.2) x y).trans (O.validOutput_room_iff secrets.1 p.1 x y)).symm
    refine (and_iff_right_of_imp fun v => ?_).symm
    have well : files.iop.WellFormed x y := v.1
    obtain _ | ⟨c, x⟩ := x
    · exact absurd well.2.2.2.1 (by simp [request])
    obtain ⟨P, plays⟩ := O.plays p.1
    exact (plays.wellFormed _ _).1 ((files.wellFormed_iff_at admitted (r := ⟨x, y, 0⟩) (List.mem_map.2 ⟨_, mt, rfl⟩) c).1 well)
  have verdicts := V.verdictAt A.filler p secrets.1 secrets.2 ((files.weightsEquiv secrets.1).at p.1) ((files.safeguardEquiv secrets.2).at p.1)
    rfl rfl _ (files.placeEquiv_same p.1 p.2) texts admitted.1
  refine ((describes A some p.1 p.2 s).batchOk_iff ((files.weightsEquiv secrets.1).at p.1).2.2 ..).trans ?_
  exact ⟨fun k => k.congr (fun t m => (valid t m).2) verdicts, fun k => k.congr (fun t m => (valid t m).1) fun n lt => (verdicts n lt).symm⟩

theorem matrix_eq (T : Tables files) (secrets s) :
    T.matrix secrets true s = (files.rooms.setup 0).kernel.full (arrayOf secrets.2.1) (T.spareRows secrets s) :=
  full_eq (files.rooms.setup 0).kernel (Proofs.Setup.sizes (files.rooms.setup 0)).spare _ _

theorem areWitnesses_iff [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) (A : Accepted files contents)
    (some : 0 < (files.contents 0).schedules.model.part.rules.length) (T : Tables files) {batches}
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) :
    T.AllWitnesses contents batches ↔ ∀ secrets s,
      (∀ g, OnceOk (files.rooms.setup 0).kernel ((contents 0).plans (files.contents 0).schedules.pair) g s (T.matrix secrets g s)
        (T.oneTime g ((files.format g).arrays s) (T.matrix secrets g s))) ∧
      ∀ p texts, batches secrets p texts →
        FillsAt contents secrets p texts s (T.matrix secrets true s) (T.batch p secrets texts s) := by
  refine forall₂_congr fun secrets s => and_congr (forall_congr' fun g => ?_) (forall₃_congr fun p texts b => ?_)
  · cases g
    · exact onceOk_iff (files.rooms.setup 0) (contents 0) false _ s _ _
    · exact onceOk_iff (files.rooms.setup 0) (contents 0) true _ s _ _
  · exact batchOk_iff O V A some secrets (admitted _ _ _ b) s _ _

theorem admitted_nil' (p : files.iop.BatchLayout) : files.iop.Admitted p [] := ⟨⟨Nat.zero_le _, nofun⟩, nofun⟩

end Proofs.Witnesses
