-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftCourtHall
import Proofs.Extra.LiftInstall

open scoped Proofs.Conditions

/-! Installations with judges on commitments of their own and with searches are simulated after given answers, from their public part. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites Proofs.Own Proofs.Core.At Proofs.Core.Shared HashCore.F128
open KL.Final (Chair HallBy)
open FlashProve.Compiler.Joint (ownFace)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared
variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

/-- The same simulator, where the slots are written otherwise. -/
def reslot {Mode A a} (D : Stand Mode A a) (b) : Stand Mode A b := ⟨D.M, D.B', D.mode, D.read, D.program, D.opener⟩
theorem reslot_backs {Mode A a b} {D : Stand Mode A a} (e : a = b) {Z score admits leak T k q ε} (h : D.Backs Z score admits leak T k q ε) : (reslot D b).Backs Z score admits leak T k q ε := by
  subst e; exact h

section
variable [V.Total] {c : Fin (V.coServices.last + 1)} (Z : Seating (sitesOnly V) c) (few : V.coServices.count ≤ 16 ∧ V.judges ≤ 16) (few' : S.count ≤ 16)
variable (S) in
abbrev CourtBelow := (Programs S V → KL.Paths.Indexed KL.Tag) → Sets (ownFace (CourtMode (S := S) Z) (courtFace S Z).Published ℕ)
include few few' in
theorem courtBehind_fine : Fine (courtBehind S Z) (19 * 2 ^ 57) :=
  Fine.behind fun made => byKernel% (court_fine (courtUnder Z made) (fun j => marksAt ((courtIndexes S Z).tags made) (.inr j)) (fun j => madeAt made (.inr j)) (made ∘ .inr) few few')
/-- The simulator over programs for the court. -/
def courtStand (G : CourtBelow S Z) (g : ∀ v, Opener () FlashProve.Compiler.openingAt FlashProve.Compiler.bitsInTurn (2 ^ 24) (G v)) : Stand (V.interface S).Mode (V.interface S).Published (courtTurns S Z).slots :=
  ⟨_, _, (courtTurns S Z).mode, readCourt S Z, above (courtIndexes S Z).making (courtBehind S Z) G, (above_opens (courtBehind_fine Z few few') g).some⟩
theorem court_slots : (courtTurns S Z).slots = fun m => m.2.map (V.server m.1).iop.maxBatchSize := funext fun | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl
variable {Z} {y : V.Secrets} {x : (sitesHall Z).Secrets} (holds : Z.Holds V.cells rfl (sitesSecrets y) x) (B : Stocks S) (M : S.Secrets)
  (consistent : V.Consistent) (apart : ∀ i j g, (V.server i).commitmentOf g = V.judgeNumber j g → i = .inr j)
include holds consistent apart
attribute [local irreducible] Near VerifiableInference.Given.Close in
theorem court_backs {G g} {Q : Trace} {t q ε k} (most : t ≤ 2 ^ 64)
    (close : ∀ v (l : Trace), l.length ≤ Q.length + 2 ^ 48 → VerifiableInference.Given.Close l ((G v).simulatorFrom (l.lookup ·)) (courtSourceAt y x B M ((courtIndexes S Z).tags v))
      (fun b => PMF.pure (HallBy.courtTagged (bench V c) x (benchTables V c) (benchSecrets c y) b))
      ⟨fun m => HallBy.courtTakes x Unit (bench V c) (benchTables V c) (benchSecrets c y) m.1 m.2, t, q + t * (5 * 2 ^ 47 + 4) + 19 * 2 ^ 57, 2 ^ 64⟩ (ε + k * VerifiableInference.Given.stuckAt l)) :
    (courtStand Z few few' G g).Backs (fixedInner V c S y M) (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y) (Q.lookup ·) t q (ε + (k + 1) * stuckAt (Q.lookup ·)) := by
  have made h : (courtIndexes S Z).making.evaluate h = (courtIndexes S Z).made h := by rw [courtIndexes_eq]; exact KL.Indexes.ofSeats_making h
  have brief : (courtIndexes S Z).making.asExperimentStep.QueryBound (2 ^ 48) := by
    rw [courtIndexes_eq]; exact making_few (by rintro (i | j); exacts [Z.formed _, Judges.formedOnce _]) (by omega) few'
  exact ⟨_, _, _, courtBehind S Z, courtPlainTakes y x, courtPlainTells y x, 2 ^ 64, (courtBehind_fine Z few few').plain, most,
    fun h => Starts.behind (by rw [made]; exact starts_court holds B M consistent apart h), court_told holds,
    near_above (courtBehind_fine Z few few') brief (Keeps.behind (keeps_court y x)) close⟩
end

set_option smartUnfolding true in
theorem fewerInCourt {t q a b : ℕ} (u : q + a ≤ 2 ^ 68) (v : b ≤ a + 2 ^ 48) : q + t * (5 * 2 ^ 47 + 4) + 19 * 2 ^ 57 + b ≤ 2 ^ 68 + t * (5 * 2 ^ 47 + 4) + 2 ^ 62 := by omega

/-- Hidable, without the condition on indices. -/
structure Courtly (V : Installation n) : Prop where
  consistent : V.Consistent
  fit : V.Fit {i | i.isLeft}
  judges : V.judges ≤ 16
  apart : ∀ i j g, (V.server i).commitmentOf g = V.judgeNumber j g → i = .inr j

def courtError (copies judges t : ℕ) : ℝ≥0∞ := copies * t / 2 ^ 154 + t / 2 ^ 160 + (judges * t ^ 2 / 2 ^ 172 + t / 2 ^ 167)

attribute [local irreducible] Stand.Backs VerifiableInference.Given.Close in
theorem court_total [V.Total] (B : Stocks S) (few' : S.count ≤ 16) (ok : Courtly V) {standIn : V.Secrets} (quiet : standIn.coServices.Quiet) :
    ∃ D : StandFor V.publicPart S, ∀ p, Backed (redo V p) D (2 ^ 68) (courtError V.coServices.copies V.judges) 5 := by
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
  refine ⟨reslot (courtStand Z few few' P g) _, fun p t c y M Q q short => ?_⟩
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
theorem court_backed (few : S.count ≤ 16) : ∃ D : ∀ K : PublicInstallation n, Option (StandFor K S), ∀ V : Installation n, Courtly V → V.publicPart.HasQuietSecrets → Nonempty S.Secrets →
    ∃ d ∈ D V.publicPart, Backed V d (2 ^ 68) (courtError V.coServices.copies V.judges) 5 := by
  obtain empty | ⟨⟨blank⟩⟩ := isEmpty_or_nonempty S.Secrets
  · exact ⟨fun _ => none, fun _ _ _ ⟨M⟩ => empty.elim M⟩
  obtain ⟨B⟩ := stocks_exist blank
  exact (backed_of (Ok := Courtly) (ε := fun K => courtError (∑ i, ((K.coServices.bound i).links + 1)) K.judges) (fun _ k => ⟨k.1, k.2, k.3, k.4⟩) (fun _ _ k => ⟨k.1, k.2, k.3, k.4⟩)
    fun V _ ok _ quiet => court_total B few ok quiet).imp fun _ k V ok quiet _ => k V ok quiet
end Proofs.Joint
