-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueSealedRooms.lean: KL/SealedTroupe with the simulator at other tables. -/
import KL.GlueRooms
import KL.GlueSealed
import KL.FinalLinks
import KL.WholeTroupe
import KL.FinalSealedRoomsArgument
import KL.WholeSealed
noncomputable section
namespace KL
open HashCore.F128 KL.Klv FlashProve FlashProve.Compiler VerifiableInference Sealed
open scoped ENNReal NNRat Classical
namespace Troupe
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} {w b n : ℕ} {g ε : ℝ≥0∞} {W t v} {blank : C.Secrets} (k : C.Steady w b n g ε) (k₀ : (C.taking W t v).Steady w b n g ε)
  {trees} (wide : w + n + 2 ≤ trees) (idle : ∀ m, (C.taking W t v).Met blank m []) (first first' : C.Mode) (blank' y : C.Secrets)
include k k₀ wide idle
variable {L K} {admits : C.Mode → List ClientRequest → Prop} (r : (C.atLink L K).Steady w b n g ε) (r₀ : ((C.taking W t v).atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H) (met : ∀ m l, admits m l → C.Met y m l)
  {start} (le : C.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C.S).toPair.sizes.start ≤ start) (budget : LinkBudget) (room : budget.links * L.opens ≤ C.H.spare) (turns queries bitChecks more : ℕ)
include r r₀ links met le room
theorem Steady.fromAcross : FromTables more (fun T => (((C.taking W t v).dressed first blank (fun _ => True) trees).linkingSimulator ((C.taking W t v).later L first blank (fun _ => True) trees) T).within budget)
      (((C.dressed first' blank' (fun _ => True) trees).linkingService (C.later L first' blank' (fun _ => True) trees) y).within budget) (leakWithLinks (C.tells y))
      (Limits.withLinks ⟨admits, turns, queries, bitChecks⟩) (hidingErrorWithLinks ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ 1 budget turns (queries + more)) := by
  let B := C.duo y W t v blank; have a : B.Steady w b n g ε := duo_steady k k₀; have a' : (B.atLink L K).Steady w b n g ε := duo_linked r r₀; have m : B.Met admits := duo_met met idle
  obtain ⟨⟨h, e⟩, form⟩ := a.laidHides first trees m wide le.1
  obtain ⟨⟨h', e'⟩, -⟩ := Band.Steady.laidHides (B := B.atLink L K) first trees (admits := admits) a' m wide le.2
  obtain ⟨q⟩ := a.hidesLinks first trees a' links rfl h h' (e'.trans e.symm).le budget.links
  have := Sealed.coreLinked (honest := B.dressed first trees) (later := B.later' L first trees) (budget := budget) (x := true) (limits := ⟨admits, turns, queries, bitChecks⟩) h e form rfl rfl more q (a.formLinks first trees a' wide le.2 _) room
  rw [← Band.later_eq, Band.linkingService_eq _ _ _ _ _ first' blank' fun _ => True] at this
  simp only [Band.linkingSimulator_eq _ _ _ _ fun _ => True] at this
  exact this
set_option maxHeartbeats 1000000 in
theorem Steady.namedAcross (x : Names C.Mode) : FromTables (I := (proofsOnly C.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles)) more
      (fun T => ((((C.taking W t v).named x).dressed first blank (fun _ => True) trees).linkingSimulator (((C.taking W t v).named x).later L first blank (fun _ => True) trees) T).within budget)
      ((((C.named x).dressed first' blank' (fun _ => True) trees).linkingService ((C.named x).later L first' blank' (fun _ => True) trees) y).within budget) (leakWithLinks (C.tells y))
      (Limits.withLinks ⟨admits, turns, queries, bitChecks⟩) (hidingErrorWithLinks ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ 1 budget turns (queries + more)) := by
  have := (k.named x).fromAcross (C := C.named x) (W := W.named _) (t := t) (v := v) (blank := blank) (admits := admits) (k₀.named (C := C.taking W t v) x) wide (fun m => (congrFun₃ (same_named (C := C.taking W t v) x).1 _ m _).mpr (idle m)) first first' blank' y
    (r.namedLink x) (r₀.namedLink (C := C.taking W t v) x) (PairLinks.passes_named x.bound x.guardBound links) (fun m l u => (congrFun₃ (same_named x).1 y m l).mpr (met m l u)) le budget room turns queries bitChecks more
  rw [(same_named x).2] at this
  exact this
end Troupe
attribute [local irreducible] FromTables
theorem Cards.Rooms.acrossUnder {I} {C : Troupe p128 I} {most J K W t v} {first first' : C.Mode} {blank blank' : C.Secrets} (r : C.best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.best.atLink J K).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180))
    (r₀ : (C.taking W t v).best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ ((C.taking W t v).best.atLink J K).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) (q : J.passes C.S.toPair C.H)
    (s : C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48) (idle : ∀ m, (C.taking W t v).Fits blank m []) {budget : LinkBudget} (room : budget.links * J.opens ≤ C.H.spare) (few : budget.batches ≤ C.H.serves) (x turns queries bitChecks y n) :
    FromTables (I := face C) n (simulatorUnder (C.taking W t v) J first blank budget x) (unruledUnder C J first' blank' budget x y) (leakWithLinks (C.best.tells y)) (Limits.withLinks ⟨C.Fits y, turns, queries, bitChecks⟩) (linkBound budget.links turns (queries + n) most) :=
  (r.1.namedAcross (C := C.best) (W := W) (t := (C.taking W t v).best.tables) (v := v) (trees := 2 ^ 26) (admits := C.Fits y) r₀.1 (by norm_num) (fun m => (idle m).met) first first' blank' y r.2 r₀.2 q (fun _ _ a => a.met) s budget room turns queries bitChecks n x).mono
    (link_closed most few turns (queries + n))
end KL
