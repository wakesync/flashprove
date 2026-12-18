-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.SiteSeat
import Proofs.JointJudge.Seat

/-! A serving judge is a seat. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

variable {n : ℕ} (V : Installation n) (c : Fin (V.coServices.last + 1)) (j : Fin V.judges)

theorem judge_renews : let J := V.judge j; AllowsLinks J.judge.contents.schedules (J.proverSetup c).description J.bound.links J.bound.batches := by
  dsimp only; rw [(V.judge j).same c]; exact (V.judge j).renews

abbrev framesAt := Judges.Framed.labelled (V.judge j).judge (V.judgeLabelling j)

set_option maxHeartbeats 1000000 in
def judgeSeated {W} (A : Judges.AreTables ((V.judge j).proverSetup c) W) : Seated V c (.inr j) (JointJudge.seat A (judge_renews V c j) (framesAt V j)) (JointJudge.tables A) :=
  have renews := judge_renews V c j
  let F := framesAt V j
  have sized : Sized ((JointJudge.seat A renews F).tagged (JointJudge.tables A)) (V.offline (.inr j)) (V.judge j).judge.format :=
    (congrArg (fun X => Sized _ (JointJudge.offline (V.judge j).judge X) _) ((V.judge j).same c)).mp (JointJudge.sized A renews F)
  { μ _ := ⟨(), ()⟩
    adder := JointJudge.adder A renews F
    more _ _ := rfl
    formed := Judges.formedOnce _
    index := ⟨byKernel% ((congrArg Encoding.index F.ew).symm.trans F.weightsSide.index_eq),
      byKernel% ((congrArg Encoding.index F.es).symm.trans F.safeguardSide.index_eq)⟩
    x y := Judges.secretsEquiv _ (y.judge j)
    Good y _ := Judges.Good (V.judge j).judge (y.judge j).1
    stands y := JointJudge.stands A renews F (V.judge j).batchLayout (y.judge j)
    fit y p l := JointJudge.fit A renews F (y.judge j) (((V.judge j).proverSetup c).provers (V.judge j).batchLayout) p l
    papers := rfl
    plans := (V.judge j).same c
    budget := rfl
    frame g := by cases g <;> rfl
    small g := by have k := JointJudge.symbols_le (V.judge j).judge g; cases g <;> exact k
    size := cells_le V _ sized
    renews := trivial
    apart _ k := k _ rfl
    rows y := JointJudge.rows A renews F (y.judge j)
    quiet _ _ := trivial
    start y h marks made marked N shared ν k := by
      let J := (V.judge j).judge; let C := (JointJudge.seat A renews F).tagged (JointJudge.tables A)
      let x := (JointJudge.seat A renews F).hold (JointJudge.tables A) marks (Judges.secretsEquiv _ (y.judge j))
      have drawn := (JointJudge.drawn A renews F (V.judge j).batchLayout marks h).mono (S := fun a r => Drawn (withShared (V.offline (.inr j)) J.format shared a) (C.written N ν r))
        fun _ _ _ _ d => d.written (μ := ν) (shared := shared) sized fun g => by have k := k g; cases g <;> exact k
      have first := startWith_coupled (H := V.provers y c (.inr j)) (secrets := y.judge j) (A := JointJudge.node A renews F marks) (x := x) (h := h) (f := withShared (V.offline (.inr j)) J.format shared)
        (write := ((JointJudge.seat A renews F).stampedTroupe (JointJudge.tables A) marks).written N ν)
        (X := fun d r => Drawn d (byKernel% r : (Judges.src J).kernel.Both (Judges.planned ((V.judge j).proverSetup c)) × Salts)) (byKernel% drawn)
      refine first.mono fun _ _ _ _ ⟨d, r, drawn, e⟩ => ?_
      exact ⟨d, byKernel% r, byKernel% (JointJudge.matched A renews F (V.judge j).batchLayout (y.judge j) h marked drawn), ⟨d, .rfl, byKernel% drawn⟩, byKernel% e⟩
    ties := nofun }

/-- A judge's seat takes any secrets as stand-ins. -/
theorem judge_seated [V.Total] : ∃ s T, Nonempty (Seated V c (.inr j) s T) ∧ ∀ x, s.Quiet x :=
  let ⟨_, A⟩ := Judges.tables_exist _ (V.witnesses j c); ⟨_, _, ⟨judgeSeated V c j A⟩, fun _ => trivial⟩

end Proofs.Joint
