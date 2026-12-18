-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsServed
import Proofs.Earlier.Ahead

/-! The implementation's services as provers with a state, before one verifier. All that a call reveals is in its instance. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open VerifiableInference
open Statements (StatefulProver AnsweringSimulator InstanceView RandomizedAlgorithm)
variable {I : Interface} {N D R V : Type}

/-- An algorithm of the implementation, copied node by node. -/
def copied {α : Type} : RandomizedOracleAlgorithm α → RandomizedAlgorithm α
  | .done result => .done result
  | .query input next => .query input fun answer => copied (next answer)
  | .sample bound next => .sample bound fun draw => copied (next draw)

/-- **An instance.** A turn has a name (a label of any type, which the verifier sees and simulators ignore), its mode, what is declared of it, and the verifier's own requests with their revealed values. A later call names an earlier turn, what is wanted of it, and the value that this reveals. -/
inductive Call (I : Interface) (N D R V : Type) : Type
  | turn (name : N) (mode : I.Mode) (declared : D) (own : List (ClientRequest × R))
  | later (turn : ℕ) (wanted : I.Ask) (value : V)
def Call.named : Call I N D R V → Option (N × I.Mode) | .turn name mode _ _ => some (name, mode) | .later .. => none
/-- A turn's file with the packages of the own requests, or what was wanted. -/
abbrev Answer (I : Interface) : Type := I.BatchFile × List I.Package ⊕ Option I.Part
abbrev View (I : Interface) (N D R V : Type) : Type := InstanceView (Commitment × I.Published) (Call I N D R V) (Answer I)
abbrev Simulator (I : Interface) (N D R V : Type) : Type 1 := AnsweringSimulator (Commitment × I.Published) (Call I N D R V) (Answer I)

/-- **The true values** at the provider's secrets, given a turn's mode and all its requests. -/
structure Values (I : Interface) (D R V : Type) where
  declared : I.Mode → List ClientRequest → D
  request : I.Mode → List ClientRequest → (number : ℕ) → ClientRequest → R
  later : I.Mode → List ClientRequest → I.Ask → V
/-- The marked requests with their values. -/
def Values.own (values : Values I D R V) (mode : I.Mode) (members : List (ClientRequest × Bool)) : List (ClientRequest × R) :=
  (members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, values.request mode (members.map (·.1)) member.2 member.1.1)

/-- **The prover.** Model and constraints are inside the service, so theorems name the simulator before them. It also holds, for each name, all requests of a turn, with a mark on the verifier's own. A call is admitted if it keeps the limits and its values are true. -/
def prover (service : Service I) (limits : Limits I.Mode) (values : Values I D R V) (N : Type) : StatefulProver Unit (Commitment × I.Published) (Call I N D R V) (Answer I) where
  Secrets := N → List (ClientRequest × Bool)
  Witness := Unit
  State := (N → List (ClientRequest × Bool)) × service.State
  start _ members := (copied service.start).bind fun x => .done ((x.1, x.2.1), members, x.2.2)
  prove _ state call _ := match call with
    | .turn name mode _ _ => let members := state.1 name
      (copied (service.batch state.2 mode (members.map (·.1)))).bind fun x => .done (.inl (x.1, (members.zipIdx.filter (·.1.2)).map (x.2.1 ·.2)), state.1, x.2.2)
    | .later turn wanted _ => (copied (service.part state.2 turn wanted)).bind fun x => .done (.inr x.1, state.1, x.2)
  Admits members earlier call _ := let turns := earlier.filterMap Call.named; match call with
    | .turn name mode declared own => let requests := (members name).map (·.1)
      turns.length < limits.batches ∧ limits.admits mode requests ∧ declared = values.declared mode requests ∧ own = values.own mode (members name)
    | .later turn wanted value => earlier.countP (·.named.isNone) < limits.parts ∧ ∃ was ∈ turns[turn]?, value = values.later was.2 ((members was.1).map (·.1)) wanted

section
variable {P X Y : Type} (Z Z' : StatefulProver Unit P X Y)
/-- The property holds of the view in every real session, at every hash function. -/
def Always (property : Hash → InstanceView P X Y → Prop) : Prop := ∀ hash n k (session : Z.Session n k), ∀ view ∈ ((session.real ()).run hash).support, property hash view
/-- Zero knowledge for inputs fixed ahead, with any number of admitted calls. -/
def HidesAhead (simulator : AnsweringSimulator P X Y) (queries : ℕ) (error : ℝ≥0∞) : Prop := ∀ k, Z.ZeroKnowledgeAhead (.done ()) simulator queries k error
/-- One verifier meets two provers, whose environments give equal instances. -/
def LookAlike (queries : ℕ) (error : ℝ≥0∞) : Prop := ∀ k (session : Z.Session queries k) (session' : Z'.Session queries k), session.proofs = session'.proofs → session.verifier = session'.verifier →
  (∀ view, (session.environment view).map (·.1) = (session'.environment view).map (·.1)) → Statements.statisticalDistance (Statements.Prob (session.real ())) (Statements.Prob (session'.real ())) ≤ error
end
/-- Zero knowledge for inputs fixed ahead, by a simulator that doesn't read names. -/
def Hides (Z : StatefulProver Unit (Commitment × I.Published) (Call I N D R V) (Answer I)) (simulator : Simulator I N D R V) (queries : ℕ) (error : ℝ≥0∞) : Prop := HidesAhead Z simulator queries error ∧
  ∀ state name name' mode declared own, simulator.simulateProof state (.turn name mode declared own) = simulator.simulateProof state (.turn name' mode declared own)
/-- The turns of a view, each own request beside its package. -/
def View.turns (view : View I N D R V) : List (I.Mode × I.BatchFile × List (ClientRequest × I.Package)) :=
  view.proofs.filterMap fun | (.turn _ mode _ own, .inl answer) => some (mode, answer.1, (own.map (·.1)).zip answer.2) | _ => none
def View.laters (view : View I N D R V) : List (ℕ × I.Ask × Option I.Part) := view.proofs.filterMap fun | (.later turn wanted _, .inr part) => some (turn, wanted, part) | _ => none

/-! ## Requests with score and bits -/
/-- What a request reveals: its number in the batch, its score, whether it is valid (and so served, unless the whole turn is refused), and then its bits. -/
structure Revealed where
  number : ℕ
  score : Option ℕ
  served : Bool
  bits : Option ℕ
/-- The values of one batch. -/
structure Graded where
  score : ClientRequest → Option ℕ
  served : ClientRequest → Bool
  bits : (slot : ℕ) → Option ℕ
/-- What is declared of a turn, how its file names that, and the values of its batch, if it is one. -/
structure Claims (I : Interface) (D : Type) where
  declared : I.Mode → List ClientRequest → D
  Names : D → I.BatchFile → Prop
  batch : I.Mode → List ClientRequest → Option Graded
namespace Claims
variable (claims : Claims I D) (mode : I.Mode) (requests : List ClientRequest)
def revealed (number : ℕ) (request : ClientRequest) : Option Revealed :=
  (claims.batch mode requests).map fun c => ⟨number, c.score request, c.served request, if c.served request then c.bits number else none⟩
def bits (slot : ℕ) : Option ℕ := (claims.batch mode requests).bind (·.bits slot)
/-- A later call gives a slot with its bits, and no texts. -/
def values : Values (I.withBits SlotOpening) D (Option Revealed) (Option ℕ) := ⟨claims.declared, claims.revealed, claims.bits⟩
/-- A turn shows no package. A later call gives a slot with its bits, or shows a request. -/
def shownLater : Values (I.withBits SlotOpening).later D Unit (Option ℕ ⊕ Option (ClientRequest × Option Revealed)) :=
  ⟨claims.declared, fun _ _ _ _ => (), fun mode requests => Sum.map (claims.bits mode requests) fun number => requests[number]?.map fun request => (request, claims.revealed mode requests number request)⟩
end Claims
abbrev Turn (I : Interface) : Type := I.Mode × I.BatchFile × List (ClientRequest × I.Package)
/-- An opening that was handed out, with its turn: for one own request, which the turn then holds alone, with its revealed values, or for a slot with its bits. -/
abbrev Handed (I : Interface) : Type := Turn I × (Option Revealed ⊕ ℕ × Option ℕ) × Option SlotOpening
/-- What the verifier holds. -/
structure Record (I : Interface) where
  commitment : Commitment
  published : I.Published
  turns : List (Turn I)
  handed : List (Handed I) := []
abbrev BitsView (I : Interface) (N D : Type) : Type := View (I.withBits SlotOpening) N D (Option Revealed) (Option ℕ)
abbrev BitsSimulator (I : Interface) (N D : Type) : Type 1 := Simulator (I.withBits SlotOpening) N D (Option Revealed) (Option ℕ)
abbrev LaterSimulator (I : Interface) (N D : Type) : Type 1 := Simulator (I.withBits SlotOpening).later N D Unit (Option ℕ ⊕ Option (ClientRequest × Option Revealed))
/-- It is read off the view. -/
def record (view : BitsView I N D) : Record I where
  commitment := view.key.1
  published := view.key.2
  turns := view.turns.map fun turn => (turn.1, turn.2.1, turn.2.2.map fun own => (own.1, own.2.1))
  handed := view.proofs.flatMap fun
    | (.turn _ mode _ own, .inl answer) => (own.zip answer.2).map fun x => ((mode, answer.1, [(x.1.1, x.2.1)]), .inl x.1.2, x.2.2)
    | (.later turn slot bits, .inr opening) => view.turns[turn]?.toList.map fun was => ((was.1, was.2.1, []), .inr (slot, bits), opening)
    | _ => []
/-- Each call gets an answer of its kind, a turn with a package for each own request and a file that names what is declared. -/
def Answered (Names : D → I.BatchFile → Prop) (view : View I N D R V) : Prop := ∀ x ∈ view.proofs, match x with
  | (.turn _ _ declared own, .inl answer) => answer.2.length = own.length ∧ Names declared answer.1
  | (.later .., .inr _) => True
  | _ => False
variable (service service' : Service (I.withBits SlotOpening)) (limits : Limits I.Mode) (claims claims' : Claims I D)
/-- **Completeness.** -/
def Completes (N : Type) (Served : Hash → Record I → Prop) : Prop := Always (prover service limits claims.values N) fun hash view => Answered (I := I.withBits SlotOpening) claims.Names view ∧ Served hash (record view)
/-- **Zero knowledge.** -/
def HidesBy (simulator : BitsSimulator I N D) (error : ℝ≥0∞) : Prop := Hides (prover service limits claims.values N) simulator limits.queries error
/-- **Completeness and zero knowledge.** -/
def Serves (Served : Hash → Record I → Prop) (simulator : BitsSimulator I N D) (error : ℝ≥0∞) : Prop := Completes service limits claims N Served ∧ HidesBy service limits claims simulator error
/-- **Zero knowledge where requests are shown at any later time.** -/
def HidesLaterBy (simulator : LaterSimulator I N D) (error : ℝ≥0∞) : Prop := Hides (prover service.later limits claims.shownLater N) simulator limits.queries error
/-- **Alike** at equal instances. -/
def Alike (N : Type) (error : ℝ≥0∞) : Prop := LookAlike (prover service limits claims.values N) (prover service' limits claims'.values N) limits.queries error

/-- **Fair environments exist.** Take any lists of requests by name, and any plan that picks, from the view, a mode with a name or a later call, within the limits. A session follows it. -/
theorem fairEnvironmentsExist (service : Service I) (limits : Limits I.Mode) (values : Values I D R V) {n k} (verifier bounded) (members : N → List (ClientRequest × Bool))
    (plan : View I N D R V → Option (I.Mode × N ⊕ ℕ × I.Ask))
    (keeps : ∀ view, ∀ move ∈ plan view, let earlier := view.proofs.map (·.1); let turns := (earlier.filterMap Call.named).length
      move.elim (fun x => turns < limits.batches ∧ limits.admits x.1 ((members x.2).map (·.1))) fun x => earlier.countP (·.named.isNone) < limits.parts ∧ x.1 < turns) :
    ∃ environment fair, let session : (prover service limits values N).Session n k := ⟨members, k, le_rfl, verifier, bounded, environment, fair⟩
      ∀ view, (session.environment view).map (fun x => match x.1 with | .turn name mode _ _ => .inl (mode, name) | .later turn wanted _ => .inr (turn, wanted)) = plan view := by
  refine ⟨fun view => (plan view).bind (Sum.elim (fun x => some (.turn x.2 x.1 (values.declared x.1 ((members x.2).map (·.1))) (values.own x.1 (members x.2)), ())) fun x =>
    ((view.proofs.map (·.1)).filterMap Call.named)[x.1]?.map fun was => (.later x.1 x.2 (values.later was.2 ((members was.1).map (·.1)) x.2), ())), fun view x u e => ?_, fun view => ?_⟩
  · obtain ⟨move | move, m, e⟩ := Option.bind_eq_some_iff.1 e
    · cases e; exact ⟨(keeps _ _ m).1, (keeps _ _ m).2, rfl, rfl⟩
    · obtain ⟨was, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 e; exact ⟨(keeps _ _ m).1, was, c, rfl⟩
  · dsimp only; rcases e : plan view with _ | move | move; iterate 2 rfl
    simp only [Option.bind_some, Sum.elim_inr, List.getElem?_eq_getElem (keeps _ _ e).2]; rfl
end TwoParty
