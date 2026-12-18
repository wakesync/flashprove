-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueRideServe.lean: a service with roots at tables of its own, beside the simulator at other tables. The written form follows KL/RideAlso. -/
import KL.GlueRideTroupe
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p] {ι : Type} {Z : ι → Type} {l : List ι}
namespace Spun
variable {S : Spun p} {H : PairPlans} {W W₀ : S.Witnesses} {L : PairLinks} (first first₀ : S.Mode)
variable (W W₀) in
/-- One pair of secrets at its tables, and all at the other tables. -/
abbrev guest (x : S.Secrets) : S.Band (Option S.Secrets) := ⟨(·.elim W fun _ => W₀), (·.getD x), some, fun _ => rfl, some (W₀.model.blank, W₀.blank), fun _ => True⟩
variable {D : ∀ i, Ridden p (Z i) (S.Both H)} {V : ∀ i, (D i).B.Secrets → Prop} {certs' : ι → _} {tails' : ι → _} {ε ζ guess moves asks wide serves certs tails renewed} {x : S.Secrets}
  {g : ∀ i, Z i → S.Witnesses × S.Secrets} {hand : ∀ i, Z i} {hand₀ : ∀ i, S.Secrets → Z i}
  (fits : ∀ i, (D i).Fits (fun z => S.Shares H (g i z).1 (D i).front (g i z).2) (V i) (certs' i) (tails' i) ε moves asks) (at' : ∀ i, g i (hand i) = (W, x) ∧ ∀ y, g i (hand₀ i y) = (W₀, y))
include fits at'
theorem guestFits (i) : ((D i).pull (Option.elim · (hand i) (hand₀ i))).Fits (fun y : Option S.Secrets => S.Shares H (y.elim W fun _ => W₀) (D i).front (y.getD x)) (V i) (certs' i) (tails' i) ε moves asks := by
  convert (fits i).pull (Option.elim · (hand i) (hand₀ i)) using 2 with y
  cases y <;> simp only [Option.elim, at', Option.getD]
variable (yes : S.passes) (one : S.Settled) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits W x) (shut : S.guess H ≤ guess) (wider : H.opens ≤ wide ∧ wide * serves ≤ H.opens * H.serves)
  (beside : S.Beside H (fun i => (D i).pull (hand₀ i)) wide guess) (nd : l.Nodup) (n q a : ℕ)
include h own
omit fits at' in
theorem guestMeets : (guest W W₀ x).Meets H W₀.admits := ⟨fun | none, _ => own | some y, _ => h.meets.at y, (h.meets.at _).less nofun, _, h.meets.totals⟩
include yes one shut wider beside nd
theorem rideLinkedBeside (links : L.passes S.toPair H) (hopes' : (S.after H L).hopeful S.atLink.toPair certs renewed) (rare : up tails.count ≤ ζ ∧ up renewed.count ≤ ζ) (few : S.toPair.batchEffort + S.atLink.toPair.sizes.start ≤ asks)
    {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) : let trees := max S.forest S.atLink.forest
    ZeroKnowledgeBy (simulatorWithLinks (S.dressed H W₀ first₀ trees) (fun i => ((D i).pull (hand₀ i)).rider) l (S.later H W₀ L first₀ trees) budget)
      (serviceWithLinks (S.dressed H W first trees) (fun i => ((D i).pull fun _ => hand i).rider) l (S.later H W L first trees) budget x) (leakWithLinks (S.tells W x)) (Limits.withLinks ⟨W₀.admits, n, q, a⟩)
      (errorWithLinks budget ⟨wide, serves, H.spare, ζ, guess⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) ε moves asks l.length n q) := by
  obtain ⟨G, ⟨G'⟩⟩ := Band.givenLinks (B := guest W W₀ x) first₀ yes one h.plans (guestMeets h own) h.sizes.1 h.hopes h.overflow shut wider (guestFits fits at') beside links hopes' rare few budget.links
  have k := hidesWithLinks G' (limits := ⟨W₀.admits, n, q, a⟩) (x := none) room trivial nd rfl
  rw [← Ride.simulatorWithLinks_pull _ _ l some (fun _ => True) (W₀.model.blank, W₀.blank) _ _ rfl] at k
  exact k
end Spun
namespace Troupe
variable {I : Type} {C : Troupe p I} {W₀ t v} {L K} (first first₀ : C.Mode) (blank blank₀ : C.Secrets) (trees : ℕ) {D : ∀ i, Ridden p (Z i) (C.S.Both C.H)} {w b n : ℕ} {g ε ε' : ℝ≥0∞} {admits : C.Mode → List ClientRequest → Prop}
  {U : ∀ i, (D i).B.Secrets → Prop} {certs : ι → _} {tails : ι → _} {moves asks wide serves start e : ℕ} {x : C.Secrets} {f : ∀ i, Z i → Spun.Witnesses C.S × C.Secrets} {hand : ∀ i, Z i} {hand₀ : ∀ i, C.Secrets → Z i}
theorem ridesBeside (k : C.Steady w b n g ε ∧ (C.atLink L K).Steady w b n g ε) (k₀ : (C.taking W₀ t v).Steady w b n g ε ∧ ((C.taking W₀ t v).atLink L K).Steady w b n g ε)
    (fits : ∀ i, (D i).Fits (fun z => Spun.Shares C.S C.H (f i z).1 (D i).front (f i z).2) (U i) (certs i) (tails i) ε' moves asks) (at' : ∀ i, f i (hand i) = (C.W, x) ∧ ∀ y, f i (hand₀ i y) = (W₀, y))
    (beside : Spun.Beside C.S C.H (fun i => (D i).pull (hand₀ i)) wide g) (far : ∀ i (m : C.Mode), Unrelated ((D i).B.describe (D i).mode) ((C.room m.1).describe m.2)) (room : w + n + 2 ≤ trees) (one : C.S.Mode)
    (few : ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ e) (most : start + e ≤ asks) (links : L.passes C.S.toPair C.H)
    (met : ∀ m l, admits m l → C.Met x m l) (idle : ∀ m, (C.taking W₀ t v).Met blank₀ m []) (le : C.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C.S).toPair.sizes.start ≤ start) (more : C.H.opens ≤ wide ∧ wide * serves ≤ C.H.opens * C.H.serves)
    (budget : LinkBudget) (spare : budget.links * L.opens ≤ C.H.spare) (turns queries bitChecks : ℕ) (nd : l.Nodup) : let C₀ := C.taking W₀ t v
    ZeroKnowledgeBy (I := (Linked C.Mode ℕ).also (List Ride.Made)) (simulatorWithLinks (C₀.dressed first₀ blank₀ (fun _ => True) trees) (fun i => ((D i).pull (hand₀ i)).rider) l (C₀.later L first₀ blank₀ (fun _ => True) trees) budget)
      (serviceWithLinks (C.dressed first blank (fun _ => True) trees) (fun i => ((D i).pull fun _ => hand i).rider) l (C.later L first blank (fun _ => True) trees) budget x) (leakWithLinks (C.tells x)) (Limits.withLinks ⟨admits, turns, queries, bitChecks⟩)
      (errorWithLinks budget ⟨wide, serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ ε' moves asks l.length turns queries) := by
  let B : C.Band (Option C.Secrets) := ⟨(·.elim C.W fun _ => W₀), (·.elim C.tables fun _ => t), (·.elim C.verdict fun _ => v), (·.getD x), some blank₀, (· = none)⟩
  obtain ⟨G, ⟨G'⟩⟩ := Band.Steady.givenLinks (B := B) (K := K) (admits := admits) (f := some) first₀ trees (fun | none => k.1 | some _ => k₀.1) (Spun.guestFits fits at') beside far room one few most (fun | none => k.2 | some _ => k₀.2) links
    (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [met m l a, idle m]) le more budget.links
  have k := Ride.hidesWithLinks G' (limits := ⟨admits, turns, queries, bitChecks⟩) (x := none) spare rfl nd rfl
  rw [← Ride.simulatorWithLinks_pull _ _ l some (fun _ => True) blank₀ _ _ rfl] at k
  exact k
end Troupe
end KL
