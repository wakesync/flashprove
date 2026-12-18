-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftCourt
import Proofs.Extra.LiftSeats
import Proofs.Extra.LiftStands
import Proofs.Extra.ShowStandsHall

open scoped Proofs.Conditions

/-! The simulators for installations make packages late. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites Proofs.Own Proofs.Core.At Proofs.Core.Shared HashCore.F128
open KL.Final (Chair HallBy)
open FlashProve.Compiler.Joint (ownFace who)
open FlashProve.Compiler (openingAt bitsInTurn)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared
variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

abbrev LateFor (K : PublicInstallation n) (S : Statements.Searches) := LateStand (K.interface S).Mode (K.interface S).Published fun m => m.2.map (K.server m.1).iop.maxBatchSize

attribute [local irreducible] Stand.Backs in
/-- From installations with tables for all secrets to all, with a simulator for each public part. -/
theorem late_of {Ok : Installation n → Prop} {most stuck} {ε : PublicInstallation n → ℕ → ℝ≥0∞} (total : ∀ V, Ok V → Ok (totalInstallation V)) (redone : ∀ V p, Ok V → Ok (redo V p))
    (each : ∀ (V : Installation n) [V.Total], Ok V → ∀ standIn : V.Secrets, standIn.coServices.Quiet → ∃ D : LateFor V.publicPart S, ∀ p, Backed (redo V p) D.toStand most (ε V.publicPart) stuck) :
    ∃ D : ∀ K, Option (LateFor K S), ∀ V, Ok V → V.publicPart.HasQuietSecrets → ∃ d ∈ D V.publicPart, Backed V d.toStand most (ε V.publicPart) stuck := by
  refine (by_known Installation.publicPart (F := fun K : PublicInstallation n => Option (LateFor K S)) (fun _ => none) (fun V => V.Total ∧ Ok V ∧ ∃ y : V.Secrets, y.coServices.Quiet) (fun V => V.Total)
    (fun V D => ∃ d ∈ D, Backed V d.toStand most (ε V.publicPart) stuck) fun V ⟨_, ok, y, quiet⟩ => ?_).imp fun _ k V ok ⟨V', q, same, quiet⟩ => ?_
  · obtain ⟨D, k⟩ := each V ok y quiet
    refine ⟨some D, fun V' same _ => ?_⟩
    obtain ⟨p, rfl⟩ := redo_of same
    exact ⟨some D, HEq.rfl, D, rfl, k p⟩
  have ok' : Ok (totalInstallation V') := by
    obtain ⟨p, e⟩ := redo_of (V := totalInstallation V') (V₀ := totalInstallation V) same
    exact e ▸ redone _ p (total V ok)
  obtain ⟨d, m, k⟩ := k (totalInstallation V) ⟨totalInstallation V', same, inferInstance, ok', lift q, quiet⟩ inferInstance
  refine ⟨d, m, fun t c y M Q q few => ?_⟩
  rw [fixedInner, installation_service y S c _ _, installation_limits, installation_leak, score_total]
  exact k t c (lift y) M Q q few

attribute [local irreducible] Stand.Backs VerifiableInference.Given.Close in
/-- **Servers that all fit, with ties and no search.** Judges may share commitments. -/
theorem ring_late (none : S.count = 0) : ∃ D : ∀ K : PublicInstallation n, Option (LateFor K S), ∀ V : Installation n, V.Consistent ∧ V.Fit .univ → V.publicPart.HasQuietSecrets →
    ∃ d ∈ D V.publicPart, Backed V d.toStand (2 ^ 70) (fun t => (∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160) 5 := by
  refine late_of (Ok := fun V => V.Consistent ∧ V.Fit .univ) (ε := fun K t => (∑ i, ((K.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160) (fun _ k => ⟨k.1, k.2⟩) (fun _ _ k => ⟨k.1, k.2⟩) fun V _ ok standIn quiet => ?_
  obtain ⟨Z, fill₀, guests⟩ := shared_seating V 0 ok.1 standIn
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl standIn fill₀
  have few : V.coServices.count + V.judges ≤ 16 := by simpa using ok.2.1
  let P : Z.Below (S := S) (N := V.cells) rfl := fun made => byKernel% (HallBy.seatsProgram (x₀.mark (Z.marksOf ((Z.indexes S).tags made))))
  let g v : Opener () FlashProve.Compiler.openingAt FlashProve.Compiler.bitsInTurn (2 ^ 24) (P v) :=
    byKernel% (Opener.ofLaid (HallBy.seatsLaid (x₀.mark (Z.marksOf ((Z.indexes S).tags v)))) (FlashProve.Compiler.Bits.joint_start ..))
  let o v : Shower (I := ownFace _ _ ℕ) () openingAt bitsInTurn (2 ^ 24) (P v) fun m c => m.2.map fun _ => (c, List.range c.length) :=
    byKernel% (HallBy.seats_show (x₀.mark (Z.marksOf ((Z.indexes S).tags v)))).some
  refine ⟨⟨Z.stand few rfl P g, fun (m : Σ _, Option _) c => m.2.map fun _ => (c, List.range c.length), by rintro ⟨_, _ | _⟩ _ <;> rfl,
    (above_shows (Z.behind_fine few rfl) o (join' := fun m c => m.2.map fun _ => (c, List.range c.length)) fun k m => funext fun _ => seat_told _ (Z.marksOf ((Z.indexes S).tags k.1) m.1) (k.2.1 m.1) m.2).some⟩, fun p t c y M Q q short => ?_⟩
  let := Late.lifetime t
  obtain ⟨G, fill⟩ := guests p c ok.1 y
  obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
  have k v (l : Trace) (le : l.length ≤ Q.length + 2 ^ 48) := HallBy.seats_close (O := G.other V.cells rfl) (x := x) (Z.room _ rfl ok.2 le_rfl) (holds₀.quiet quiet) holds₀.tied
    (G.seating.room V.cells (L := Z.leaves) rfl ok.2 (Nat.le_of_eq rfl)) holds.tied (Z.marksOf ((Z.indexes S).tags v)) (fewerAt t.2.1 short le)
  rw [Seating.copies_eq] at k
  have z := Seating.seats_backs (V := redo V p) few holds none M (G := byKernel% P) (g := byKernel% g) (Q := Q) (t := t) (q := q) (k := 4) (ε := (∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160)
    (t.2.2.trans (by norm_num)) (byKernel% k)
  rw [show (4 + 1 : ℝ≥0∞) = (5 : ℕ) by norm_num] at z
  exact byKernel% z

attribute [local irreducible] Stand.Backs VerifiableInference.Given.Close in
theorem court_total_late [V.Total] (B : Stocks S) (few' : S.count ≤ 16) (ok : Courtly V) {standIn : V.Secrets} (quiet : standIn.coServices.Quiet) :
    ∃ D : LateFor V.publicPart S, ∀ p, Backed (redo V p) D.toStand (2 ^ 68) (courtError V.coServices.copies V.judges) 5 := by
  have cells (V : Installation n) : (sitesOnly V).cells ≤ V.cells := Finset.sup_le fun
    | (.inl i, g), _ => Finset.le_sup (f := fun o : V.Server × Bool => (V.offline o.1 o.2).cells) (Finset.mem_univ ((.inl i, g) : V.Server × Bool))
  have few : V.coServices.count ≤ 16 ∧ V.judges ≤ 16 := ⟨(Small.of ok.fit (by simp) ok.judges).1, ok.judges⟩
  obtain ⟨Z, fill₀, guests⟩ := shared_seating (sitesOnly V) 0 (sitesOnly_consistent ok.consistent) (sitesSecrets standIn)
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl (sitesSecrets standIn) fill₀
  let P : CourtBelow S Z := fun made => let t := (courtIndexes S Z).tags made
    FlashProve.Compiler.Joint.courtProgram Unit (B.shelf.at (t ∘ .inr)) (HallBy.seatsProgram (x₀.mark (courtMarks t))) fun j => (bench V 0 j).stampedNode (benchTables V 0 j) (marksAt t (.inr j))
  let g v : Opener () FlashProve.Compiler.openingAt FlashProve.Compiler.bitsInTurn (2 ^ 24) (P v) := let t := (courtIndexes S Z).tags v
    byKernel% (Opener.ofLaid (FlashProve.Compiler.Bits.court Unit (HallBy.seatsLaid (x₀.mark (courtMarks t))) (B.shelf.at (t ∘ .inr)) (HallBy.nodes_few (bench V 0) (benchTables V 0) fun j => marksAt t (.inr j)))
      (FlashProve.Compiler.Bits.court_starts _ _ _ _ (FlashProve.Compiler.Bits.joint_start ..)))
  let o v : Shower (I := ownFace _ _ ℕ) () openingAt bitsInTurn (2 ^ 24) (P v) fun m : CourtMode (S := S) Z => HallBy.passes (sitesHall Z) (bench V 0) (who m.1) m.2 () := let t := (courtIndexes S Z).tags v
    byKernel% (HallBy.court_show (x₀.mark (courtMarks t)) (B.shelf.at (t ∘ .inr)) (bench V 0) (benchTables V 0) fun j => marksAt t (.inr j)).some
  let join (m : (courtFace S Z).Mode) (c : List Bool) := (who m.1).told (fun b => (b.mode.2.map fun _ => (c, List.range c.length), ())) (none, ()) (fun _ b => (b.mode.map fun _ => (c, List.range c.length), ())) ⟨m.2, []⟩ |>.1
  have shows := above_shows (first := (courtIndexes S Z).making) (courtBehind_fine Z few few') o (join' := join) (by
    rintro k ⟨i, m⟩
    cases i using Fin.cases; · exact funext fun _ => seat_told _ _ _ m.2
    rename_i i; cases i using Fin.cases; · rfl
    exact funext fun _ => seat_told _ _ _ m)
  refine ⟨⟨reslot (courtStand Z few few' P g) _, join, by rintro ⟨_ | _, _ | _⟩ _ <;> rfl, shows.some⟩, fun p t c y M Q q short => ?_⟩
  have ok' : Courtly (redo V p) := ⟨ok.1, ok.2, ok.3, ok.4⟩
  let := Late.lifetime t
  obtain ⟨G, fill⟩ := guests p.sitesOnly c (sitesOnly_consistent ok'.consistent) (sitesSecrets y)
  obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl (sitesSecrets y) fill
  have : (redo V p).Total := ⟨⟨p.areWitnesses⟩, p.witnesses⟩
  let T j : (bench V 0 j).Tables :=
    let P := JointJudge.provider (judgeTables (redo V p) c j); let P₀ := JointJudge.provider (judgeTables V 0 j)
    ⟨P.tables, P.meets, P.admits.trans P₀.admits.symm, P.verdicts.trans P₀.verdicts.symm⟩
  have k v (l : Trace) (le : l.length ≤ Q.length + 2 ^ 48) := let u := (courtIndexes S Z).tags v
    HallBy.court_close (O := G.other V.cells rfl) (x := x) (fewerInCourt (t := t) short le) (Z.room _ rfl (sitesOnly_fit ok.fit) (cells V)) (holds₀.quiet quiet) holds₀.tied
      (G.seating.room V.cells (L := Z.leaves) rfl (sitesOnly_fit ok'.fit) (cells (redo V p))) holds.tied (B.good (u ∘ .inr) few') (bench V 0) (benchTables V 0) T (fun j => marksAt u (.inr j)) ok.judges
      (fun _ => ⟨Judges.formed _, trivial, fun _ => trivial⟩) (B.lines M) (benchSecrets c y) (courtMarks u)
  rw [Seating.copies_eq, Fintype.sum_sum_type, Fin.sum_univ_zero] at k
  have z := court_backs (V := redo V p) (Z := G.seating) (y := y) (x := x) few few' holds B M ok'.consistent ok'.apart (G := byKernel% P) (g := byKernel% g) (Q := Q) (t := t) (q := q) (k := 4)
    (ε := courtError V.coServices.copies V.judges t) (t.2.2.trans (by norm_num)) (byKernel% k)
  rw [show (4 + 1 : ℝ≥0∞) = (5 : ℕ) by norm_num] at z
  exact byKernel% (reslot_backs (court_slots (V := redo V p) G.seating) z)

/-- **Co-committed services with ties, beside judges and searches.** -/
theorem court_late (few : S.count ≤ 16) : ∃ D : ∀ K : PublicInstallation n, Option (LateFor K S), ∀ V : Installation n, Courtly V → V.publicPart.HasQuietSecrets → Nonempty S.Secrets →
    ∃ d ∈ D V.publicPart, Backed V d.toStand (2 ^ 68) (courtError V.coServices.copies V.judges) 5 := by
  obtain empty | ⟨⟨blank⟩⟩ := isEmpty_or_nonempty S.Secrets
  · exact ⟨fun _ => none, fun _ _ _ ⟨M⟩ => empty.elim M⟩
  obtain ⟨B⟩ := stocks_exist blank
  exact (late_of (Ok := Courtly) (ε := fun K => courtError (∑ i, ((K.coServices.bound i).links + 1)) K.judges) (fun _ k => ⟨k.1, k.2, k.3, k.4⟩) (fun _ _ k => ⟨k.1, k.2, k.3, k.4⟩)
    fun V _ ok _ quiet => court_total_late B few ok quiet).imp fun _ k V ok quiet _ => k V ok quiet
end Proofs.Joint
