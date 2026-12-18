-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnRing.lean: statement 5 for kits on common commitments under roots, by one simulator for all providers on the same plans. -/
import KL.GluePair
import KL.GlueBands
import KL.GlueDrawn
import KL.FinalOwnSite
import KL.FinalShownMore
noncomputable section
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable (J : Ring)
/-- Other providers on the same plans, their tables, and their rules for the rows of the roots. -/
structure Other where
  provider : ∀ i, (J.site i).Other
  tables : ∀ i, ((J.site i).runBy (provider i)).member.Tables
  rule : ∀ e, (J.ties.tie e).Rule
/-- The same kits, masters, budgets, roots, twins and bonds, run by them. -/
def runBy (other : J.Other) : Ring := { J with
  site i := (J.site i).runBy (other.provider i), tables := other.tables
  ties := { J.ties with tie e := { (J.ties.tie e).under (other.rule e) with } } }
variable {J}
namespace Proof
open _root_.KL.Final.Joined
set_option maxHeartbeats 800000 in
theorem alone (x) {standIn : J.circle.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) : let T := sites x standIn
    (∀ i m, (J.fleet.C i).Met (standIn.own i) m []) ∧ (∀ i, ∃ bounds opens, Nonempty ((T.node i).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ opens (2 ^ 53 + 2 ^ 48))) ∧
    J.ties.m ≤ 32 ∧ ∀ r, (J.circle.star.files x.hands r).QueryBound (2 ^ 60) := by
  intro T
  let P i := (J.site i).provider.taking (J.tables i); let C := J.circle
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  have met i m := (Rooms.Proof.fitted (P i).toStaff m _ [] (quiet i _) (idle _)).met
  have node i : ∃ bounds opens, Nonempty ((T.node i).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ opens (2 ^ 53 + 2 ^ 48)) := let ⟨r, q, u⟩ := Rooms.Proof.steady (P i).toStaff; ⟨_, _, r.1.nodeGood (C := (P i).troupe.best) (trees := 2 ^ 26) (budget := (J.site i).budget) (first := (P i).somePlaces) (blank := standIn.own i)
    (V := (· = x.own i)) (admits := (P i).troupe.Fits (x.own i)) r.2 q (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [a.met, met i m]) (by norm_num) (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some (Rooms.Proof.work (P i)) (Nat.add_comm ..).le u ⟨le_rfl, le_rfl⟩ (room.renews i).1.1⟩
  have m : C.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective C.makes)).trans (Fintype.card_fin _).le)).trans room.roots.few.2
  have most := room.roots.few
  refine ⟨met, node, m, fun r => ?_⟩
  let S := Compiler.Joint.onSites T C.star C.memberOf
  rw [show C.star.files x.hands = S.files ⟨x.own, x.hands.y, x.hands.data⟩ from rfl]
  exact QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (C.m * (2 ^ 53 + 2 ^ 48 + 2) + C.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by change J.n ≤ _ ∧ C.k ≤ _ at most; omega)
    (Star.files_few (S := S) (fun i => let ⟨_, _, ⟨g⟩⟩ := node i; FewAlg.queryBound (g.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGood (each (C.tie (C.maker j))) _⟩⟩)
      fun e _ _ _ _ => Ridden.few_made (each (C.tie e)) ((freeFacts _).2.2.2.1.trans (Nat.le_add_right ..)) ((C.tie e).blank, fun _ _ => 0, fun _ _ => 0) _ _ _ _)
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
theorem roomBy (room : J.HasRoom) : (J.runBy other).HasRoom := ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩
variable (other standIn) in
def moved : (J.runBy other).circle.Secrets := ⟨standIn.own, standIn.rows, standIn.tied⟩
end Proof
end KL.Final.Ring
