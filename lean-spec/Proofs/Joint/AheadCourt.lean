-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Ahead

/-! A court behind the indexers of its commit proofs. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open KL.Final (Chair HallBy HallsBy FloorBy)
open KL (Indexes)
open FlashProve.Compiler.Joint (ownFace)
open scoped Classical
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

section court
variable [V.Total] {c : Fin (V.coServices.last + 1)} (Z : Seating (sitesOnly V) c)

abbrev courtSeat : V.Server → Chair := Sum.elim (fun i => Z.seat (place (sitesOnly V) (.inl i))) (bench V c)
variable (S) in
/-- The programs, in a form that doesn't name the judges' tables. -/
def courtProgram : Programs S V → KL.System p128 × Bytes :=
  Sum.elim (fun y => Sum.elim (fun i g => (Z.seat (place (sitesOnly V) (.inl i))).onceOf g) (fun j g => (bench V c j).onceOf g) y.1 y.2) (searchAt S)
variable (S) in
def courtIndexes : Indexes p128 (Programs S V) := ⟨Finset.univ.toList, fun y => (courtProgram S Z y).1, fun y => (courtProgram S Z y).2⟩
variable (S) in
theorem courtIndexes_eq : courtIndexes S Z = Indexes.ofSeats (courtSeat Z) (searchAt S) :=
  congrArg (fun f : Programs S V → KL.System p128 × Bytes => (⟨Finset.univ.toList, fun y => (f y).1, fun y => (f y).2⟩ : Indexes p128 _))
    (funext fun | .inl (.inl _, _) | .inl (.inr _, _) | .inr _ => rfl)
abbrev siteOf (k : Fin ((sitesOnly V).coServices.count + (sitesOnly V).judges)) : V.Server := .inl (((place (sitesOnly V)).symm k).elim id Fin.elim0)
abbrev courtMarks (t : Programs S V → Bytes) (k : Fin ((sitesOnly V).coServices.count + (sitesOnly V).judges)) := marksAt t (siteOf k)
abbrev courtUnder (made : Programs S V → KL.Paths.Indexed KL.Tag) := Z.mark (courtMarks ((courtIndexes S Z).tags made)) fun k => madeAt made (siteOf k)
abbrev CourtMode : Type := (FlashProve.Compiler.Joint.courtFace (sitesHall Z).seated.Mode Unit (fun j => (bench V c j).Tagged) (sitesHall Z).seated.Published ℕ S.count).Mode
abbrev courtAt (made : Programs S V → KL.Paths.Indexed KL.Tag) : Adds (CourtMode (S := S) Z) (courtFace S Z).Published (courtFace S Z).Mode ((courtFace S Z).Published × Notes V S) :=
  courtNoted (courtUnder Z made) (fun j => marksAt ((courtIndexes S Z).tags made) (.inr j)) (fun j => madeAt made (.inr j)) (made ∘ .inr)

theorem court_fair (agree : V.publicPart.IndicesAgree S) (few : V.coServices.count ≤ 16 ∧ V.judges ≤ 16) (few' : S.count ≤ 16) : (courtIndexes S Z).Fair := by
  rw [courtIndexes_eq]
  refine fair_of (by rintro (i | j); exacts [Z.formed _, Judges.formedOnce _]) ?_ agree (by omega) few'
  rintro (i | j)
  exacts [(Z.at' (.inl i)).index, (judgeSeated V c j (judgeTables V c j)).index]

variable (S) in
theorem court_back (made) : (courtAt (S := S) Z made).back = (courtAt (S := S) Z fun _ => Indexes.nothing).back := funext fun ⟨i, m⟩ => by
  cases i using Fin.cases; · exact congrArg (Sigma.mk _) ((congrFun (hall_back (sitesHall (courtUnder Z made))) m).trans (congrFun (hall_back (sitesHall (courtUnder (S := S) Z fun _ => Indexes.nothing))) m).symm)
  rename_i i; cases i using Fin.cases; · rfl
  exact congrArg (Sigma.mk _) ((congrFun (seat_back ..) m).trans (congrFun (seat_back ..) m).symm)
variable (S) in
abbrev courtBehind := behind (courtAt (S := S) Z) (court_back S Z)

variable {Z} {y : V.Secrets} {x : (sitesHall Z).Secrets} (holds : Z.Holds V.cells rfl (sitesSecrets y) x) (B : Stocks S) (M : S.Secrets)
  (consistent : V.Consistent) (apart : ∀ i j g, (V.server i).commitmentOf g = V.judgeNumber j g → i = .inr j)

variable (y x) in
abbrev courtSourceAt (t : Programs S V → Bytes) : Src (CourtMode (S := S) Z) (courtFace S Z).Published :=
  HallBy.courtAt x (courtMarks t) Unit (B.shelf.at (t ∘ .inr)) (B.lines M) (bench V c) (benchTables V c) (benchSecrets c y) fun j => marksAt t (.inr j)

variable (y x) in
theorem keeps_court (made) : Keeps (courtAt (S := S) Z made) (courtPlainTakes y x) (courtPlainTells y x)
    (fun m => HallBy.courtTakes x Unit (bench V c) (benchTables V c) (benchSecrets c y) m.1 m.2) (HallBy.courtTagged (bench V c) x (benchTables V c) (benchSecrets c y)) :=
  have k := (hall_keeps (x.mark (courtMarks ((courtIndexes S Z).tags made)))).court Unit
    (fun j => seat_keeps (bench V c j) (benchTables V c j) (benchSecrets c y j) (marksAt ((courtIndexes S Z).tags made) (.inr j))) S.count
  ⟨fun z => byKernel% (k.takes z.1), fun z => byKernel% (k.tells z.1)⟩

include holds consistent apart
theorem starts_court (h) : let made := (courtIndexes S Z).made (ruledHash h)
    Starts (courtTurns S Z) (fun m => scoreOf c y m.1) (fixedInner V c S y M) (courtSourceAt y x B M ((courtIndexes S Z).tags made)) (V.limits y 0).admits h (courtAt Z made) (readCourt S Z) := by
  intro made
  let t := (courtIndexes S Z).tags made
  have facts : (∀ i, Marked (courtSeat Z i) h (marksAt t i) (madeAt made i)) ∧ t ∘ .inr = tagsAt S (ruledHash h) ∧ made ∘ .inr = madeFor S (ruledHash h) := by
    simp only [t, made, courtIndexes_eq]
    exact ⟨marked_at h, search_tags h, search_made h⟩
  have marked : (courtUnder Z made).Marked h := fun k => by
    obtain ⟨i | i, rfl⟩ := (place (sitesOnly V)).surjective k; swap; · exact i.elim0
    have e : siteOf (place (sitesOnly V) (.inl i)) = (.inl i : V.Server) := by simp only [siteOf, Equiv.symm_apply_apply]; rfl
    exact (congrArg (fun z => Marked (Z.seat (place (sitesOnly V) (.inl i))) h (marksAt t z) (madeAt made z)) e).mpr
      (facts.1 (.inl i))
  have all (a : Fin S.count → Bytes) (v) (e : a = tagsAt S (ruledHash h)) (e' : v = madeFor S (ruledHash h)) :
      Starts (courtTurns S (courtUnder Z made)) (fun m => scoreOf c y m.1) (fixedInner V c S y M) (courtSource (Z := courtUnder Z made) (fun j => marksAt t (.inr j)) y (x.mark _) B M a) (V.limits y 0).admits h
        (courtNoted (courtUnder Z made) (fun j => marksAt t (.inr j)) (fun j => madeAt made (.inr j)) v) (readCourt S (courtUnder Z made)) := by
    subst e e'
    exact court_starts (Z := courtUnder Z made) _ _ (holds.mark _ _) B M consistent apart h marked fun j =>
      facts.1 (.inr j)
  exact byKernel% (all (t ∘ .inr) (made ∘ .inr) facts.2.1 facts.2.2)

theorem court_transfer (few : V.coServices.count ≤ 16 ∧ V.judges ≤ 16) (few' : S.count ≤ 16) (fair : (courtIndexes S Z).Fair) {sim ε t}
    (zk : VerifiableInference.ZeroKnowledgeBy sim (VerifiableInference.Service.after (I := FlashProve.Compiler.Joint.courtFace (sitesHall Z).seated.Mode Unit (fun j => (bench V c j).Tagged) (sitesHall Z).seated.Published ℕ S.count)
        (courtIndexes S Z).making.asExperimentStep fun made => let t := (courtIndexes S Z).tags made
        HallBy.courtAt x (courtMarks t) Unit (B.shelf.at (t ∘ .inr)) (B.lines M) (bench V c) (benchTables V c) (benchSecrets c y) fun j => marksAt t (.inr j))
      (fun b => PMF.pure (HallBy.courtTagged (bench V c) x (benchTables V c) (benchSecrets c y) b))
      (.all (HallBy.courtTakes x Unit (bench V c) (benchTables V c) (benchSecrets c y)) t (2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 19 * 2 ^ 57) (2 ^ 64)) ε) :
    ZeroKnowledgeBy (simulator (courtTurns S Z) (courtBehind S Z) (readCourt S Z) sim) (fixedInner V c S y M) (V.leak y) (V.limits y t) (ε + 1 / 2 ^ 250) := by
  refine transfer (a := 19 * 2 ^ 57) (Z' := VerifiableInference.Service.after (I := ownFace (CourtMode (S := S) Z) (courtFace S Z).Published ℕ) (courtIndexes S Z).making.asExperimentStep
      fun made => courtSourceAt y x B M ((courtIndexes S Z).tags made))
    (Fine.behind fun made => byKernel% (court_fine (courtUnder Z made) (fun j => marksAt ((courtIndexes S Z).tags made) (.inr j)) (fun j => madeAt made (.inr j)) (made ∘ .inr) few few'))
    (Keeps.behind (keeps_court y x)) (court_own Z y) (fun h => Starts.behind ?_) (court_told holds) (byKernel% zk)
  rw [(Indexes.making_eq _).trans (fair.made_eq _)]
  exact starts_court holds B M consistent apart h
end court

end Proofs.Joint
