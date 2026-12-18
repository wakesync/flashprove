-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Ahead

/-! A picked installation behind the indexers of its commit proofs. -/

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

variable {S : Statements.Searches}

def settle {Ω ι γ : Type} {β : ι → Type} (pick : Ω → ι) (last : ∀ ω, β (pick ω) → γ) (other : PMF γ) (b : Ω × Σ x, β x) : PMF γ :=
  if e : b.2.1 = pick b.1 then PMF.pure (last b.1 (cast (congrArg β e) b.2.2)) else other

theorem settle_eq {Ω ι γ : Type} {β : ι → Type} (pick : Ω → ι) (last : ∀ ω, β (pick ω) → γ) (other ω a) : settle pick last other (ω, ⟨pick ω, a⟩) = PMF.pure (last ω a) := dif_pos rfl

section picked
variable {R : InstallationRule S} {c : Fin (R.last + 1)} (Z : ∀ x, Seating (R.pick x) (c.cast (R.choices x)))

abbrev Made : Type := HallsBy.Made (G := ⟨R.n, longest R, R.symbols⟩) (r := S.count) (J := halls Z 0) (ι := fun x => Programs S (R.pick x))
abbrev pickedUnder (made : Made Z) (x) : Seating (R.pick x) (c.cast (R.choices x)) := (Z x).under (made x).2 (made x).1
abbrev pickedAt (made : Made Z) : Adds (Σ x, ((hallAt Z x).face Unit S.count).Mode) (Σ x, ((hallAt Z x).face Unit S.count).Published) (Σ x, Modes Z x) ((Σ x, ((hallAt Z x).face Unit S.count).Published) × Shown Z) := pickedNoted (pickedUnder Z made) fun x => (made x).1 ∘ .inr

theorem picked_back (made) : (pickedAt Z made).back = (pickedAt Z fun _ => (fun _ => Indexes.nothing, fun _ => [])).back := funext fun ⟨x, i, m⟩ => by
  cases i using Fin.cases; · exact congrArg (fun z => (⟨x, 0, z⟩ : Σ x, Modes Z x)) ((congrFun (hall_back (hallAt (pickedUnder Z made) x)) m).trans (congrFun (hall_back (hallAt (pickedUnder Z fun _ => (fun _ => Indexes.nothing, fun _ => [])) x)) m).symm)
  rename_i i; cases i using Fin.cases; · rfl
  rename_i i; exact i.elim0
abbrev pickedBehind := behind (pickedAt Z) (picked_back Z)
abbrev readChosen {A : Type} (p : A × Shown Z) := readPicked Z p.2

variable {Z} {most : ℕ} {y : R.Secrets} {X : (halls Z most).Secrets} (holds : ∀ x, (Z x).Holds _ (same_leaves Z x) (y.each x) (X x)) (B : Stocks S)
include holds

abbrev pickedSource := HallsBy.ahead (J := halls Z most) (fun x => (Z x).indexes S) (fun x => (Z x).marksOf) (fun _ => (· ∘ .inr)) B.shelf X fun x => B.lines (y.collections x)

theorem picked_starts (few : ∀ x, (hallAt Z x).n ≤ 16) (few' : S.count ≤ 16) (fair : ∀ x, ((Z x).indexes S).Fair) (h) :
    Starts (pickedTurns Z) (pickedScore c y) (pickedInner R y c) (pickedSource (y := y) (X := X) B) (pickedAdmits y) h (pickedBehind Z) (readChosen Z) := by
  let g := ruledHash h
  let r x := (((Z x).indexes S).jobs.dedup.mapM FlashProve.Compiler.Ahead.Job.run).evaluate g
  let t x := ((Z x).indexes S).tagsOf ((r x).map (·.2))
  let Z' x := (Z x).under (t x) (((Z x).indexes S).madeOf (r x))
  let X' : (halls Z' most).Secrets := fun x => (X x).mark _
  have made x : ((Z x).indexes S).madeOf (r x) = _ := (fair x).made_eq g
  have tags x : t x = ((Z x).indexes S).tags (((Z x).indexes S).made g) := (Indexes.tags_madeOf _).symm.trans (congrArg _ (made x))
  have marked x : (Z' x).Marked h := by
    have all a b (e : a = ((Z x).indexes S).tags (((Z x).indexes S).made g)) (e' : b = ((Z x).indexes S).made g) : ((Z x).under a b).Marked h := by subst e e'; exact (Z x).marked_under h
    exact all _ _ (tags x) (made x)
  have found x : t x ∘ .inr = tagsAt S g := (congrArg (· ∘ Sum.inr) (tags x)).trans (search_tags h)
  have holds' x : (Z' x).Holds _ (same_leaves Z' x) (y.each x) (X' x) := (holds x).mark _ _
  let T := pickedSource (y := y) (X := X) B
  let ids ω := (HallsBy.ids X' B.shelf.base (B.lines (y.collections R.usual)) ω).evaluate g
  let pick ω := (halls Z' most).pick (ids ω)
  let last ω (a : Commitment × (hallAt Z' (pick ω)).seated.Published × (HallBy.seats (X' (pick ω))).State) : Commitment × ((Σ x, ((hallAt Z x).face Unit S.count).Published) × Made Z) × T.State := let x := pick ω
    (default, (⟨x, ![(a.1, .inl a.2.1), (default, .inr [])], B.found (y.collections x) (t x ∘ .inr) g ω.2⟩, HallsBy.madeOf (J := halls Z most) (fun x => (Z x).indexes S) x (r x)),
      ⟨(ω, ids ω, r x), [], Fin.cons a.2.2 (Fin.cons () finZeroElim), []⟩)
  have first : T.start.run g = ((FloorBy.draw ⟨R.n, longest R, R.symbols⟩).run g).bind fun ν => ((FlashProve.Compiler.Joint.stockDraws B.shelf.base).run g).bind fun d =>
      ((HallBy.seatsFrom (X' (pick (ν, d))) ν).run g).bind fun a => PMF.pure (last (ν, d) a) := by
    conv_lhs => simp only [T, pickedSource, HallsBy.ahead, FlashProve.Compiler.Ahead.picked, FlashProve.Compiler.Ahead.service, VerifiableInference.Service.behind, VerifiableInference.Service.also,
      FlashProve.Compiler.Ahead.solo, FlashProve.Compiler.Joint.firstDraw, HallBy.wholeFrom, FlashProve.Compiler.Joint.courtFrom, FlashProve.Compiler.Joint.startFrom,
      run_bind', run_done, Src.run_step, Masters.each_step, PMF.pure_bind, PMF.bind_bind]
    computes
  have source : T.start.run g = (pickedLaw y X' B g).bind (settle pick last (T.start.run g)) := by
    refine first.trans ?_
    simp only [pickedLaw, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun ν => congrArg _ (funext fun d => congrArg _ (funext fun a => ?_)))
    exact (settle_eq (β := fun x => Commitment × (hallAt Z' x).seated.Published × (HallBy.seats (X' x)).State) pick last _ (ν, d) a).symm
  unfold Starts
  erw [source]
  rw [← PMF.bind_pure ((pickedInner R y c).start.run h)]
  refine (picked_coupled holds' B h marked).bind ?_
  rintro _ - ⟨ω, x, b⟩ m ⟨s, u, shared, rfl, k, -⟩
  obtain rfl : x = pick ω := by
    simp only [pickedLaw, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨_, -, _, -, _, -, e⟩ := m
    cases e; rfl
  erw [settle_eq]
  refine Coupled.pure ?_
  let x := pick ω; let Y := HallsBy.madeOf (J := halls Z most) (fun x => (Z x).indexes S) x (r x)
  dsimp only [last]
  erw [behind_start, noting_start]
  simp only [Src.evaluate_bind, Src.evaluate_pure, noteAll_eq]
  have pasted (p) : (pastes ((Y x).1 ∘ .inr) p).evaluate g = fun j => shown g j (p j) := by
    rw [show (Y x).1 ∘ Sum.inr = _ from (congrArg (· ∘ Sum.inr) (made x)).trans (search_made h)]; exact pastes_eq ..
  let U := pickedUnder Z Y
  let files : ((hallAt U x).face Unit S.count).Published := (![(b.1, .inl b.2.1), (default, .inr [])], B.found (y.collections x) (t x ∘ .inr) g ω.2)
  let K := ((pickedAdds U).start default ⟨x, files⟩).evaluate g
  let noted : Notes (R.pick x) S := ((U x).setups h fun i => b.2.1.1 (place _ i), (pastes ((Y x).1 ∘ .inr) files.2).evaluate g)
  let ν x' := nowOf ((U x').turns (Joint.first U x')) h (wholeAdds U x') (K x') fun m => (readPicked U ⟨x, files, noted⟩).2 ⟨x', m⟩
  have now : ν x = _ := (congrArg₂ (nowOf ((U x).turns (Joint.first U x)) h (wholeAdds U x)) (VerifiableInference.Recast.chosen_start ..) (funext fun _ => dif_pos rfl)).trans (whole_now U x h default files)
  have inner := whole_sims (shared := shared) (f := fun j => shown g j (B.found (y.collections x) (tagsAt S g) g ω.2 j)) (u := t x ∘ .inr) holds' B k
  have gate := gate_sims (Z := U) (ν := ν) (h := h) (shared := shared) (found := fun j => shown g j (B.found (y.collections x) (tagsAt S g) g ω.2 j)) (a := (fun i => (s i).2.2, []))
    (b := (Fin.cons b.2.2 (Fin.cons () finZeroElim), [])) (begin' := HallBy.wholeFrom (X' x) Unit (B.shelf.at (t x ∘ .inr)) (B.lines (y.collections x)) ω) (X := X' x) B
    (fun x m => (whole_fine U few x).plain.idle ..) (by rw [now]; exact byKernel% inner)
  refine ⟨rfl, congrArg (Sigma.mk x) ?_, byKernel% (gate.along (Z'' := T) (fun σ => ⟨(ω, ids ω, r x), σ⟩) (fun _ _ _ => by computes) fun _ _ => by computes)⟩
  erw [pasted, found, k.ties]; exact read_eq k.read ..

theorem picked_transfer (few : ∀ x, (hallAt Z x).n ≤ 16) (few' : S.count ≤ 16) (fair : ∀ x, ((Z x).indexes S).Fair) {sim ε t}
    (zk : VerifiableInference.ZeroKnowledgeBy sim (pickedSource (y := y) (X := X) B) (fun b => PMF.pure (HallsBy.wholeTagged X b)) ⟨HallsBy.takes X Unit, t, 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 59, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (simulator (pickedTurns Z) (pickedBehind Z) (readChosen Z) sim) (pickedInner R y c)
      (fun b => (R.pick b.mode.1).leak (y.each _) ⟨b.mode.2, b.members⟩) ⟨pickedAdmits y, t, 2 ^ 64, 2 ^ 64⟩ (ε + 1 / 2 ^ 250) := by
  have keeps x a := (hall_keeps ((X x).mark a)).court Unit (R := fun j : Fin 0 => j.elim0) (v := fun j => (KL.Final.noNode j).takes) (w := fun j => (KL.Final.noNode j).tells j.elim0)
    (v' := fun j => (KL.Final.noNode j).takes) (w' := fun j => (KL.Final.noNode j).tells j.elim0) (fun j => j.elim0) S.count
  let who (i : Fin 2) : FlashProve.Compiler.Joint.Who 0 := FlashProve.Compiler.Joint.who i
  exact transfer (a := 2 ^ 59) (takes := fun m => (who m.2.1).admits (plainTakes (X m.1)) (fun j => (KL.Final.noNode j).takes) m.2.2)
    (tells := fun b => VerifiableInference.leakOfAll (fun i => (who i).told (plainTells (X b.mode.1)) (none, none) fun j => (KL.Final.noNode j).tells j.elim0) ⟨b.mode.2, b.members⟩)
    (Fine.behind fun made => byKernel% (picked_fine (pickedUnder Z made) few few' fun x => (made x).1 ∘ .inr))
    (Keeps.behind fun made => ⟨fun z m => byKernel% ((keeps m.1 (pickedUnder Z made m.1).marks).takes (z.1 _) m.2),
      fun z b => byKernel% ((keeps b.mode.1 (pickedUnder Z made b.mode.1).marks).tells (z.1 _) ⟨b.mode.2, b.members⟩)⟩) (picked_own Z y)
    (picked_starts holds B few few' fair) (fun b ok => byKernel% ((holds b.mode.1).tells ⟨b.mode.2, b.members⟩ ok)) zk
end picked

end Proofs.Joint
