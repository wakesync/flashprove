-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Defs
import Proofs.JointJudge.Provider
import Proofs.Sites.Staff

/-! A judge's honest provers are the node of its seat, in the terms of `Sites.Staffed`. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Blind.Kernel
namespace Proofs.JointJudge
open Statements Proofs.Prover Proofs.Judges HashCore.F128
open Proofs.Sites (Stands Matched Drawn Sized Adder sealAdder)
open Proofs.Plans (tapesOf)

variable {J : Judge} {plans : JudgeProverSetup J} {W : (src J).kernel.Witnesses} (A : AreTables plans W)
  {budget : ChosenProofBound} (renews : AllowsLinks J.contents.schedules plans.description budget.links budget.batches)
  (F : Frames J) (placement : J.iop.BatchLayout) (secrets : J.iop.Secrets)

abbrev offline (J : Judge) (contents : KL.Klv.Scrolls) (g : Bool) : ProverProgram := oneTimeProgramOf ⟨J.contents, none, false⟩ contents g false J.conditions

abbrev under (H : HonestProvers J.iop) := Framed.provers F H H.scoresToTry
abbrev node (marks : KL.Stamps) : FlashProve.Compiler.Star.Node ℕ := (seat A renews F).stampedNode (tables A) marks

abbrev sealing (marks made : KL.Stamps) := let y := Framed.stamped F marks
  sealAdder (A := node A renews F marks) (Framed.sealingAt F y) (Framed.indexingAt F y) KL.Final.Seat.judgeNamed (fun _ : (Framed.iop F).BatchLayout => ()) (Framed.more F made)

def adder (marks made : KL.Stamps) : Adder (node A renews F marks) (fun _ : (Framed.iop F).BatchLayout => (⟨(), ()⟩ : (seat A renews F).Places)) (Joint.seatAdds (seat A renews F) marks) where
  add := (sealing A renews F marks made).add
  more := Framed.more F made
  noted _ _ _ := rfl
  shows _ _ := rfl
  now h c l setup := by
    refine Eq.trans ?_ ((sealing A renews F marks made).now h c l setup)
    unfold Joint.nowOf
    congr 1 <;> exact funext fun | none | some _ => rfl

theorem stands (marks made) : Stands (under F (plans.provers placement)) budget secrets (Framed.iop F).Admitted (fun _ => Good J secrets.1) ((seat A renews F).hold (tables A) marks (secretsEquiv J secrets)) (adder A renews F marks made)
    (((seat A renews F).node (tables A)).tells (secretsEquiv J secrets)) where
  same := rfl
  slot _ _ _ := rfl
  masked := same% (Judges.masked plans placement secrets)
  widest := same% (Judges.widest secrets.1)
  suits _ _ _ p l a := have k := Judges.suits (H := plans.provers placement) A secrets p l a; ⟨same% k.1, k.2, k.3, same% k.4, same% k.5⟩
  leak := ⟨fun _ => (src J).kernel.relation (weightsOf J secrets.1) (), (provider A).troupe.reports (secretsEquiv J secrets),
    (FlashProve.Compiler.Star.Node.leak_eq ((seat A renews F).node (tables A)) _).symm.trans (funext fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl), fun p l a => ⟨same% (Judges.suits (H := plans.provers placement) A secrets p l a).relation, same% (reports_eq (H := plans.provers placement) A secrets p l)⟩⟩

abbrev namesFor (y : KL.Names (src J).kernel.Mode) : KL.Names ((provider A).troupe.tagged fun _ => J.contents.schedules.describe.length).Mode :=
  ⟨y.bound, y.guardBound, y.frame, y.guardFrame, fun m => (Framed.Source.under (src J) y (Framed.front F)).describe m.2⟩
abbrev troupeAt (y : KL.Names (src J).kernel.Mode) := ((provider A).troupe.tagged fun _ => J.contents.schedules.describe.length).named (namesFor A F y)

include renews in
set_option maxHeartbeats 1000000 in
theorem matched_at (h blank) {a} {r : (src J).kernel.Both (planned plans) × Salts} (k : Drawn a r) : let y := Framed.names F h
    Matched (under F (plans.provers placement)) secrets (fun _ => Good J secrets.1) (secretsEquiv J secrets) (sealAdder (A := (troupeAt A F y).node (plans.description.links J.contents.schedules.pair)
      ⟨(), (), KL.someTag⟩ blank (2 ^ 26) (srcBudget budget)) (Framed.sealingAt F y) (Framed.indexingAt F y) KL.Final.Seat.judgeNamed (fun _ => ()) (Framed.more F (Framed.made F h))) h a r := by
  intro y
  let C₀ := (provider A).troupe.tagged fun _ => J.contents.schedules.describe.length
  let L := plans.description.links J.contents.schedules.pair
  have steady : C₀.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C₀.atLink L fun _ => L).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
    same% (KL.Final.Chair.steadyTagged (s := seat A renews F) (tables A) (formed J)).1
  have hands := Framed.taggedHands A placement secrets F (plans.provers placement).scoresToTry h
  have first := (Framed.hands A placement secrets F (plans.provers placement).scoresToTry h).held
  have later := (Framed.linkHands A placement secrets F (plans.provers placement).scoresToTry h (provider_renews A renews).1).held
  have agrees := Framed.agrees A secrets F h
  have met m l (g : W.admits () l) : C₀.Met (secretsEquiv J secrets) m l :=
    same% (KL.Final.Chair.met (s := seat A renews F) (tables A) (secretsEquiv J secrets) (formed J) m l ((congrFun₂ (provider A).admits () _).mp g))
  have held := Batch.troupe_matched (HP := ((under F (plans.provers placement)).direct (Framed.keys F h)).held) (C := troupeAt A F y) (x := secretsEquiv J secrets) (secrets := secrets) (μ := fun m => ⟨(), (), m.2⟩)
    (Good := fun _ => Good J secrets.1) (tape := tapesOf) (link := tapesOf) (reel := Top.tapeOf) (L := L)
    ⟨(placement, KL.someTag)⟩ (fun m => same% (agrees.protocols m)) (fun _ => same% hands.begins.toils)
    ⟨same% (Batch.begins_named first.1 { y with describe := (src J).kernel.describe } (V := W.named { y with describe := (src J).kernel.describe }) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩), first.2, first.3, fun a s => have c := first.4 a s; ⟨same% c.1, same% c.2, same% c.3, same% c.4⟩, fun a s => have c := first.5 a s; ⟨same% c.1, same% c.2, same% c.3, same% c.4⟩⟩
    ⟨same% (Batch.begins_named (S := KL.Spun.atLink ((src J).kernel.named y)) later.1 { y with describe := (src J).kernel.describe } (V := KL.Spun.Witnesses.named (KL.Spun.Witnesses.atLink ((src J).kernel.named y) (W.named y)) _) ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩), later.2, fun a b s => have c := later.3 a b s; ⟨same% c.1, same% c.2, same% c.3, same% c.4⟩, fun a b s => have c := later.4 a b s; ⟨same% c.1, same% c.2, same% c.3, same% c.4⟩⟩
    (fun drawn => same% (Framed.batches A placement secrets J.contents.schedules.describe.length _ none drawn (copies A secrets drawn)))
    (fun drawn fresh => same% (Framed.batches A placement secrets J.contents.schedules.describe.length (tapesOf drawn) (.some (tapesOf fresh))
      ((src J).kernel.renewBoth (planned plans) drawn fresh) fun s => (copies A secrets fresh s).renew drawn)) ⟨(), (), KL.someTag⟩ blank (fun _ => True) h a r k.1 k.2.1
  exact Sites.troupe_keyed (HP := under F (plans.provers placement)) (C := troupeAt A F y) (named := KL.Final.Seat.judgeNamed) (K := fun _ => L) (Framed.pasting F h) (Framed.sealed F plans h) ⟨steady.1.named _, steady.2.namedLink _⟩
    ⟨fun m => same% (agrees.protocols m), agrees.some, agrees.few, fun m t g => (congrFun₃ (KL.Troupe.same_named (namesFor A F y)).1 (secretsEquiv J secrets) _ _).mpr (met _ _ (agrees.admitted m t g)),
      same% agrees.valid⟩ (k.salts ▸ k.2.2.1) (k.mem _) (same% held)

theorem matched (h) {marks made} (marked : Joint.Marked (seat A renews F) h marks made) {a} {r : (src J).kernel.Both (planned plans) × Salts} (k : Drawn a r) :
    Matched (under F (plans.provers placement)) secrets (fun _ => Good J secrets.1) ((seat A renews F).hold (tables A) marks (secretsEquiv J secrets)) (adder A renews F marks made) h a ((seat A renews F).keep (tables A) marks r) := by
  obtain ⟨rfl, tags⟩ := marked
  have e : Framed.stamped F marks = Framed.names F h := congrArg (Framed.base F).stamped (funext fun g => by simp only [KL.Guarded.tagsOf, tags]; rfl)
  have all := matched_at A renews F placement secrets h ((seat A renews F).blank (tables A)) k
  dsimp only at all
  generalize Framed.names F h = y at e all
  subst e
  exact same% all

theorem drawn (marks h) : Coupled (fun a (r : (src J).kernel.Both (planned plans) × Salts) => Drawn a r)
    (salted (under F (plans.provers placement)).sampleTape 32 h) ((node A renews F marks).honest.sample.run (ruledHash h)) :=
  Sites.drawn_of (Writer.salted_near (R := fun ρ r => ρ = tapesOf r) (tape' := FlashProve.Compiler.CodeToy.uniform _)
    (.of_map_left tapesOf (((hands A placement ((secretsEquiv J).symm ((seat A renews F).blank (tables A))) h).sample h).trans (congrArg _ (Plans.run_uniform _ _).symm)) fun _ _ => rfl) le_rfl 32)

theorem sized : Sized ((seat A renews F).tagged (tables A)) (offline J plans.description) J.format :=
  ⟨fun g => by cases g <;> rfl, fun g => by cases g <;> rfl, fun g => by cases g <;> rfl⟩

theorem symbols_le (J : Judge) (g) : (J.format g).symbols ≤ 2 ^ 35 := by
  have all (S : KL.Spun p128) (yes : S.passes) : (bif g then S.guard.code.n else S.code.n) ≤ 2 ^ 35 := by
    have k := KL.Guarded.sides yes
    cases g
    exacts [(S.model.sizes k.1).1, (S.safe.sizes k.2).1]
  have := all (src J).kernel (Source.kernel_ok (src J)).1
  cases g <;> exact this

theorem rows (g string) : ((seat A renews F).troupe (tables A)).rows g (secretsEquiv J secrets) string = plans.matrix secrets g string := by
  cases g
  exacts [rfl, (A.once secrets).rows string]

theorem fit (H : HonestProvers J.iop) (p l) (a : J.iop.Admitted p l) :
    (seat A renews F).Fits (tables A) (secretsEquiv J secrets) ⟨(), ()⟩ (classed H secrets.1 l) :=
  (congrFun₂ (provider A).admits () _).mp (admits_classed A secrets p l a)

theorem points_eq (g) : (seat A renews F).points g = let plan := listedOneTimeProgram J.contents.schedules plans.description g
    symbolsOpened (plan false).moves.1 1 + budget.links * symbolsOpened (plan true).moves.1 1 := by
  simp only [Counts.opened_eq]
  cases g <;> rfl

theorem spares_iff (g) : (seat A renews F).Spares g ↔
    ∀ a ∈ (listedOneTimeProgram J.contents.schedules plans.description g false).data.1.view.answers, a.2.1 = 1 → a.1 = 2 := by
  cases g <;> rfl

end Proofs.JointJudge
