-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Seatings
import Proofs.Blind.Slots
import Proofs.Joint.AheadCourt
import Proofs.Joint.Keys

open scoped Proofs.Conditions

/-! One simulator for all installations with the same public part. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open KL.Final (Chair HallBy HallsBy FloorBy JoinedBy)
open scoped ENNReal
open FlashProve.Compiler.Joint (who)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

def blankPublished {n} (K : PublicInstallation n) (S) : (K.interface S).Published := (fun _ => (default, .empty), (default, fun _ => ⟨[], [], .empty, []⟩), fun _ => (default, {}, [], []))

theorem undraw {I : Interface} {A B n} {S : ServiceSimulator I A B} {Z : Service I} {leak limits e}
    (h : ZeroKnowledgeBy (Keys.drawnSimulator fun _ : Fin (n + 1) => S) Z leak limits e) : ZeroKnowledgeBy S Z leak limits e := fun run => by
  simpa only [Keys.drawn_ideal, PMF.bind_const] using h run

variable {n} {V : Installation n} {S : Statements.Searches}

/-- What zero knowledge asks of an installation. -/
structure Hidable (V : Installation n) (S : Statements.Searches) : Prop where
  consistent : V.Consistent
  fit : V.Fit {i | i.isLeft}
  agree : V.publicPart.IndicesAgree S
  judges : V.judges ≤ 16
  few : S.count ≤ 16
  apart : ∀ i j g, (V.server i).commitmentOf g = V.judgeNumber j g → i = .inr j

theorem Hidable.twin {V' : Installation n} [V'.Total] (ok : Hidable V S) (same : V'.publicPart = V.publicPart) : Hidable V' S := by
  obtain ⟨p, rfl⟩ := redo_of same
  exact ⟨ok.consistent, ok.fit, ok.agree, ok.judges, ok.few, ok.apart⟩

variable (V S) in
def HidesAll (ε : ℕ → ℝ≥0∞) : Prop := ∃ sim : ServiceSimulator (V.interface S) (List (Option ℕ × ℕ)) (List ℕ), Bits.UsualBits sim ∧
  ∀ p, Hidable (redo V p) S → ∀ (t : StepCount) c y M,
    ZeroKnowledgeBy (I := (redo V p).interface S) sim (fixedInner (redo V p) c S y M) ((redo V p).leak y) ((redo V p).limits y t) (ε t)

theorem seat_told (s : Chair) (made k) {α : Type} {a : α} (m : Option s.Places) : ((seatAdds s made).mode k m).map (fun _ => a) = m.map fun _ => a := by
  cases m
  exacts [congrArg _ (seat_mode s made k s.first).choose_spec.2, congrArg _ (seat_mode s made k _).choose_spec.1]

section
open KL.Final (LateSlots)
variable {G : FloorBy} {J : HallBy G} {ι : Type} (N : KL.Indexes p128 ι) (at' : (ι → Bytes) → Fin J.n → KL.Stamps) (x : J.Secrets)
theorem seats_open : LateSlots (HallBy.seatsAhead at' N x) fun m _ c => m.2.map fun _ => (c, List.range c.length) :=
  .ahead (M := J.seated.Mode) (P := J.seated.Published) N fun t => byKernel% (HallBy.seats_both (x.mark (at' t)))

theorem court_open {n r} (B : KL.Final.Shelf r) (tags) (other : Fin n → Chair) (T u) :
    LateSlots (HallBy.courtAhead at' B tags other T u N x) fun m => HallBy.passes J other (who m.1) m.2 :=
  let I := FlashProve.Compiler.Joint.courtFace J.seated.Mode Unit (fun j => (other j).Tagged) J.seated.Published ℕ r
  .ahead (M := I.Mode) (P := I.Published) N fun t => byKernel% (HallBy.court_both (x.mark (at' t)) (B.at (tags t)) other T (u t))
end

theorem seats_usual {c} (Z : Seating V c) (few : V.coServices.count + V.judges ≤ 16) (x : (Z.hall V.cells rfl).Secrets) :
    Bits.UsualBits (simulator (Z.turns id) (Z.seatsBehind S V.cells rfl) (Z.readSeats S V.cells rfl) (HallBy.seatsAhead Z.marksOf (Z.indexes S) x)) := by
  have good := seats_open (Z.indexes S) Z.marksOf x
  exact simulator_usual _ _ (Fine.behind (same := Z.seats_back S V.cells rfl) fun _ => Seating.seats_fine (Z := Z.under _ _) few) good
    (tell' := fun m _ c => m.2.map fun _ => (c, List.range c.length)) (fun k m => funext₂ fun _ _ => seat_told _ (Z.marksOf ((Z.indexes S).tags k.1) m.1) (k.2.1 m.1) m.2) (by rintro ⟨_, _ | _⟩ _ <;> rfl)

set_option smartUnfolding true in
theorem fewer {t : ℕ} (least : 2 ^ 22 ≤ t) : 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 58 + 2 ^ 48 ≤ t * 2 ^ 50 := by omega

set_option maxHeartbeats 4000000 in
theorem ring_hides [V.Total] (ok : Hidable V S) {standIn : V.Secrets} (quiet : standIn.coServices.Quiet) (none : V.judges + S.count = 0) :
    HidesAll V S fun t => V.coServices.copies * t / 2 ^ 156 + t / 2 ^ 157 + 1 / 2 ^ 143 + 1 / 2 ^ 250 := by
  obtain ⟨noJudge, noSearch⟩ := Nat.add_eq_zero_iff.1 none
  have all {V : Installation n} (ok : Hidable V S) (noJudge : V.judges = 0) : V.Fit .univ := by
    rw [← Finset.filter_true_of_mem (s := .univ) (p := fun i : V.Server => i.isLeft) fun | .inl _, _ => rfl | .inr j, _ => (j.cast noJudge).elim0]; exact ok.fit
  have : IsEmpty (Fin V.judges) := ⟨fun j => (j.cast noJudge).elim0⟩
  obtain ⟨Z, fill₀, guests⟩ := shared_seating V 0 ok.consistent standIn
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl standIn fill₀
  have few : V.coServices.count + V.judges ≤ 16 := by have := (Small.of ok.fit (by simp) ok.judges).1; omega
  refine ⟨_, seats_usual Z few x₀, fun p ok' t c y M => ?_⟩
  let := Late.lifetime t
  obtain ⟨G, fill⟩ := guests p c ok'.consistent y
  obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
  have fair := Z.fair ok.agree (by omega) ok.few
  have k := HallBy.seats_ahead (O := G.other V.cells rfl) (x := x) Z.marksOf fair (Z.room _ rfl (all ok noJudge) le_rfl) (holds₀.quiet quiet) holds₀.tied
    (G.seating.room V.cells (L := Z.leaves) rfl (all ok' noJudge) (Nat.le_of_eq rfl)) holds.tied (asked := 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 58) (fewer t.2.1)
  rw [Seating.copies_eq, Fintype.sum_sum_type, Finset.sum_of_isEmpty (Finset.univ : Finset (Fin V.judges))] at k
  have z := Seating.seats_transfer holds few noSearch M (byKernel% fair) (t := t) (ε := V.coServices.copies * t / 2 ^ 156 + t / 2 ^ 157 + 1 / 2 ^ 143) (sim := byKernel% (HallBy.seatsAhead Z.marksOf (Z.indexes S) x₀)) (byKernel% k)
  exact byKernel% z

/-- The rest of the sites alone. -/
abbrev Private.sitesOnly (p : Private V.publicPart) : Private (sitesOnly V).publicPart :=
  ⟨fun i => { p.site i with }, p.last, p.tables, p.areWitnesses, p.named, p.alike, fun j => p.placement j.elim0, fun j => p.plans j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0⟩

set_option maxHeartbeats 4000000 in
theorem court_hides [V.Total] (ok : Hidable V S) {standIn : V.Secrets} (quiet : standIn.coServices.Quiet) : HidesAll V S fun t =>
    V.coServices.copies * t / 2 ^ 154 + t / 2 ^ 157 + (V.judges * t ^ 2 / 2 ^ 172 + t / 2 ^ 167) + 1 / 2 ^ 143 + 1 / 2 ^ 250 := by
  obtain empty | ⟨⟨blank⟩⟩ := isEmpty_or_nonempty S.Secrets
  · exact (Bits.blank_opens (I := V.interface S) (blankPublished V.publicPart S) none none _ _ _).imp fun _ u => ⟨u, fun _ _ _ _ _ => empty.elim⟩
  obtain ⟨B⟩ := stocks_exist blank
  have cells (V : Installation n) : (sitesOnly V).cells ≤ V.cells := Finset.sup_le fun
    | (.inl i, g), _ => Finset.le_sup (f := fun o : V.Server × Bool => (V.offline o.1 o.2).cells) (Finset.mem_univ ((.inl i, g) : V.Server × Bool))
  have few : V.coServices.count ≤ 16 ∧ V.judges ≤ 16 := ⟨(Small.of ok.fit (by simp) ok.judges).1, ok.judges⟩
  obtain ⟨Z, fill₀, guests⟩ := shared_seating (sitesOnly V) 0 (sitesOnly_consistent ok.consistent) (sitesSecrets standIn)
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl (sitesSecrets standIn) fill₀
  let sim := HallBy.courtAhead courtMarks B.shelf (· ∘ .inr) (bench V 0) (benchTables V 0) (fun t j => marksAt t (.inr j)) (courtIndexes S Z) x₀
  have good := court_open (courtIndexes S Z) courtMarks x₀ B.shelf (· ∘ .inr) (bench V 0) (benchTables V 0) fun t j => marksAt t (.inr j)
  refine ⟨simulator (courtTurns S Z) (courtBehind S Z) (readCourt S Z) sim,
    simulator_usual _ _ (Fine.behind (same := court_back S Z) fun _ => court_fine (courtUnder Z _) _ _ _ few ok.few) good
      (tell' := fun m _ c => (who m.1).told (fun b => (b.mode.2.map fun _ => (c, List.range c.length), ())) (none, ()) (fun _ b => (b.mode.map fun _ => (c, List.range c.length), ()))
        ⟨m.2, []⟩ |>.1) ?_ (by rintro ⟨_ | _, _ | _⟩ _ <;> rfl), fun p ok' t c y M => ?_⟩
  · rintro k ⟨i, m⟩
    cases i using Fin.cases; · exact funext₂ fun _ _ => seat_told _ _ _ m.2
    rename_i i; cases i using Fin.cases; · rfl
    exact funext₂ fun _ _ => seat_told _ _ _ m
  let := Late.lifetime t
  obtain ⟨G, fill⟩ := guests p.sitesOnly c (sitesOnly_consistent ok'.consistent) (sitesSecrets y)
  obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl (sitesSecrets y) fill
  have : (redo V p).Total := ⟨⟨p.areWitnesses⟩, p.witnesses⟩
  let T j : (bench V 0 j).Tables :=
    let P := JointJudge.provider (judgeTables (redo V p) c j); let P₀ := JointJudge.provider (judgeTables V 0 j)
    ⟨P.tables, P.meets, P.admits.trans P₀.admits.symm, P.verdicts.trans P₀.verdicts.symm⟩
  have fair := court_fair Z ok.agree few ok.few
  have k := HallBy.court_ahead (O := G.other V.cells rfl) (x := x) courtMarks fair (Z.room _ rfl (sitesOnly_fit ok.fit) (cells V)) (holds₀.quiet quiet) holds₀.tied
    (G.seating.room V.cells (L := Z.leaves) rfl (sitesOnly_fit ok'.fit) (cells (redo V p))) holds.tied (asked := 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 19 * 2 ^ 57)
    (show _ ≤ 2 ^ 64 + t.1 * (5 * 2 ^ 47 + 4) + 2 ^ 62 by have := t.2.2; omega) (fun u => B.good u ok.few) (· ∘ .inr) (bench V 0) (benchTables V 0) T (fun t j => marksAt t (.inr j)) ok.judges
    (fun _ => ⟨Judges.formed _, trivial, fun _ => trivial⟩) (B.lines M) (benchSecrets c y)
  rw [Seating.copies_eq, Fintype.sum_sum_type, Fin.sum_univ_zero] at k
  have z := court_transfer (V := redo V p) (Z := G.seating) (y := y) (x := x) holds B M ok'.consistent ok'.apart few ok.few (byKernel% fair) (t := t)
    (ε := V.coServices.copies * t / 2 ^ 154 + t / 2 ^ 157 + (V.judges * t ^ 2 / 2 ^ 172 + t / 2 ^ 167) + 1 / 2 ^ 143) (sim := byKernel% sim) (byKernel% k)
  exact byKernel% z

end Proofs.Joint
