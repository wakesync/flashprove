-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsRoomsLink.lean: the service of KL/CardsRooms with links, which renew both copies under all programs. It scores requests, and may prove a batch by another program than the one asked for. -/
import KL.CardsRooms
import KL.IndexTwoRuns
import KL.Routing
namespace KL.Cards.Rooms
open KL.Klv KL.Bridge KL.Ends KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
section
variable {I : Type} (C : Troupe HashCore.F128.p128 I) (most : ℕ) (J : PairLinks) (first : C.Mode) (blank : C.Secrets)
noncomputable abbrev honestSide := C.best.dressed first blank (fun _ => True) (2 ^ 26)
noncomputable abbrev renewals := C.best.later J first blank (fun _ => True) (2 ^ 26)
noncomputable abbrev linkedAt (m : C.Mode) : LinkedProtocol C.S.model.Weights C.S.Bare ℕ := ⟨C.best.firstAt m, (renewals C J first blank).links m⟩
noncomputable abbrev unruled (budget : LinkBudget) (x : C.Secrets) := ((honestSide C first blank).linkingService (renewals C J first blank) x).within budget
noncomputable abbrev linking (budget : LinkBudget) (x : C.Secrets) := (unruled C J first blank budget x).underRule endRule
noncomputable abbrev linkingSimulator (budget : LinkBudget) := ((honestSide C first blank).linkingSimulator (renewals C J first blank) fun _ => none).within budget
/-- One simulator serves all secrets: in every run whose batches fit their programs, clients are served and bit checks answered, and show only their leaks, the program of each batch, and number and time of the links. -/
def Renews (budget : LinkBudget) : Prop := ∀ turns queries bitChecks x, let limits := Limits.withLinks ⟨C.Fits x, turns, queries, bitChecks⟩
  (HoldsInEveryRun (linking C J first blank budget x) limits fun hash => C.best.Shows J first blank (fun _ => True) (2 ^ 26) x budget (endRule.on hash)) ∧
  ZeroKnowledgeBy (linkingSimulator C J first blank budget) (linking C J first blank budget x) (leakWithLinks (C.best.tells x)) limits (linkBound budget.links turns queries most + 1 / 2 ^ 250)
/-- Clients send no class: the service claims each request's score under the program of its batch. -/
noncomputable def scores (since : C.S.model.Weights → ClientRequest → ℕ) (w : C.S.model.Weights) : Labels (Option C.Mode) (Option ℕ) :=
  { write := fun _ c => withClass (c.getD 0), unwrite := fun _ request => { request with prompt := request.prompt.tail }, Clean := fun _ _ => True
    unwrite_write := fun _ _ _ _ _ => rfl, label := fun mode request => mode.bind fun m => (C.room m.1).scoreFrom since w m.2 request }
/-- The same for a service that scores, and picks for each admitted batch a program that fits and stands for the one asked. Scores and the pick are told. -/
def Routes (budget : LinkBudget) : Prop := ∀ turns queries bitChecks (x : C.Secrets) since (admits : C.Mode → List ClientRequest → Prop) (route : C.Mode → List ClientRequest → C.Mode) (back : C.Mode → C.Mode), let labels := scores C since x.1
  (∀ m requests, admits m requests → C.Fits x (route m requests) (requests.map (labels.tag (route m requests))) ∧ back (route m requests) = m) →
  let pick (m : Option C.Mode) requests := m.map (route · requests); let service := routed pick ((linking C J first blank budget x).grading labels); let limits := Limits.withLinks ⟨admits, turns, queries, bitChecks⟩
  (HoldsInEveryRun service limits fun hash view => C.best.Shows J first blank (fun _ => True) (2 ^ 26) x budget (endRule.on hash) ((asRun view).onRequests labels.tag) ∧ ∀ shown ∈ view.batches, shown.2.1.1.map back = shown.1) ∧
  ZeroKnowledgeBy (routedSimulator ((linkingSimulator C J first blank budget).grading labels.toCarrier)) service (routedLeak pick (labels.leak (leakWithLinks (C.best.tells x)))) limits (linkBound budget.links turns queries most + 1 / 2 ^ 250)
theorem routing {service simulator P e turns queries bitChecks x since} {admits : C.Mode → List ClientRequest → Prop} {route : C.Mode → List ClientRequest → C.Mode} {back : C.Mode → C.Mode} :
    let J := (proofsOnly C.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles); let labels := scores C since x.1; let inner := Limits.withLinks ⟨C.Fits x, turns, queries, bitChecks⟩
    HoldsInEveryRun (I := J) service inner P ∧ ZeroKnowledgeBy (I := J) simulator service (leakWithLinks (C.best.tells x)) inner e →
    (∀ m requests, admits m requests → C.Fits x (route m requests) (requests.map (labels.tag (route m requests))) ∧ back (route m requests) = m) →
    let pick (m : Option C.Mode) requests := m.map (route · requests); let service := routed (I := J) pick (service.grading labels); let limits := Limits.withLinks ⟨admits, turns, queries, bitChecks⟩
    (HoldsInEveryRun service limits fun hash view => P hash ((asRun view).onRequests labels.tag) ∧ ∀ shown ∈ view.batches, shown.2.1.1.map back = shown.1) ∧
    ZeroKnowledgeBy (routedSimulator (simulator.grading labels.toCarrier)) service (routedLeak pick (labels.leak (leakWithLinks (C.best.tells x)))) limits e := by
  intro J labels inner ⟨a, b⟩ fits pick _ limits
  let graded : Limits J.Mode := { inner with admits m requests := inner.admits m (requests.map (labels.tag m)) }
  have keeps : ∀ m requests, limits.admits m requests → graded.admits (pick m requests) requests ∧ (pick m requests).map back = m := fun
    | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
    | some m, l, y => (fits m l y).imp_right (congrArg some)
  exact ⟨Routing.holds (I := J) (limits := graded) keeps (HoldsInEveryRun.onRequests (I := J) (change := labels.tag) a fun _ _ => id),
    Routing.hides (I := J) (limits := graded) keeps (Grading.zeroKnowledge (I := J) labels (limits := inner) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) b)⟩
theorem routes_of {budget} (h : Renews C most J first blank budget) : Routes C most J first blank budget := fun turns queries bitChecks x _ _ _ _ => routing C (h turns queries bitChecks x)
theorem link_closed {H : PairPlans} {budget : LinkBudget} (few : budget.batches ≤ H.serves) (turns queries) :
    hidingErrorWithLinks ⟨H.opens, H.serves, H.spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, most⟩ 1 budget turns queries ≤ linkBound budget.links turns queries most := by
  simp only [hidingErrorWithLinks, System.overload_links (H := H.toPlans) few]
  grw [guess_le]
  refine le_of_eq ?_
  simp only [linkBound, div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = x, ((2 : ℝ≥0∞) ^ 380)⁻¹ = y, ((2 : ℝ≥0∞) ^ 369)⁻¹ = z, ((2 : ℝ≥0∞) ^ 180)⁻¹ = u
  push_cast
  ring
variable {C most J first blank} in
theorem found_of {K} (r : C.best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) (r' : (C.best.atLink J K).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) (q : J.passes C.S.toPair C.H)
    (p : C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48) (idle : ∀ m, C.Fits blank m []) {budget : LinkBudget} (room : budget.links * J.opens ≤ C.H.spare) (few : budget.batches ≤ C.H.serves) :
    ∀ turns queries bitChecks x, let limits := Limits.withLinks ⟨C.Fits x, turns, queries, bitChecks⟩
    (HoldsInEveryRun (unruled C J first blank budget x) limits fun hash view => SearchesFind hash → C.best.Shows J first blank (fun _ => True) (2 ^ 26) x budget hash view) ∧
    ZeroKnowledgeBy (linkingSimulator C J first blank budget) (unruled C J first blank budget x) (leakWithLinks (C.best.tells x)) limits (linkBound budget.links turns queries most) := fun turns queries bitChecks x => by
  refine ⟨Troupe.Steady.servesFound (C := C.best) first blank _ r r' x budget ⟨C.Fits x, turns, queries, bitChecks⟩ fun _ _ => Troupe.Fits.met, fun run => ?_⟩
  have k := Troupe.Steady.hidesWithLinks (C := C.best) first blank (2 ^ 26) r r' q (V := (· = x)) (admits := C.Fits x) (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [a.met, (idle m).met]) (by norm_num)
    p budget room turns queries bitChecks x rfl
  exact (k run).imp_left (·.trans (link_closed most few turns queries))
theorem guess_atLink {S : Guarded HashCore.F128.p128} {H J} : S.atLink.guess (S.after H J) = S.guess H := rfl
end
end KL.Cards.Rooms
