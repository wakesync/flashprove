-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRooms.lean: several rooms on one pair of commitments as a preprocessing commit-and-prove argument with links. A key names a room, places in it and a class.
All rooms have one spec and one text of parameters. A first room may have no proof for a right request: its proofs are sound, and the honest provider isn't asked for them.
The indexer's check is a proposition, not a program. Where a rule's batch tables miss the rules, the defined prover takes others, which are got by choice. -/
import KL.KeyedSetup
noncomputable section
namespace KL.Keyed.Rooms
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation Named Claims Scheme)
open OneSetup (Spec Par Pinned)
open scoped ENNReal Classical
variable [Lifetime]

/-! ## Steps 1 and 2 -/

/-- What a planner gives, pins and specs included. -/
structure Planned where
  last : ℕ
  /-- The rooms whose requests share slots. -/
  kinds : ℕ → Bool
  pinned : Fin (last + 1) → Pinned
  files : Fin (last + 1) → Files
  further : Fin (last + 1) → Option (Says.Further × String)
  plans : Fin (last + 1) → Scrolls
  /-- The rooms whose program may refuse. -/
  first : Fin (last + 1) → Bool
/-- **Any function** that is fixed before the hash function. Its own hashing isn't counted. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
abbrev Room : Type := Fin (pp.last + 1)
def room (room : pp.Room) : PublicFiles := ⟨pp.files room, pp.further room, pp.kinds room⟩
/-- The fields of KL.Final.Rooms. -/
structure AreRooms : Prop where
  accepted : ∀ room, (pp.room room).Accepted
  listed : ∀ room, (pp.room room).Listed
  few : pp.last < 32
  apart : ∀ room other : pp.Room, let a := (pp.files room).schedules.describe; let b := (pp.files other).schedules.describe; a = b ∨ pp.kinds room ∧ a <+: b → room = other
  alike : ∀ room, (pp.files room).Alike (pp.files 0)
  settings : ∀ room, (pp.further room).map (·.1) = (pp.further 0).map (·.1)
variable {pp} in
def AreRooms.rooms (are : pp.AreRooms) : Final.Rooms pp.kinds := ⟨pp.last, pp.files, pp.further, are.accepted, are.listed, are.few, are.apart, are.alike, are.settings⟩
/-- **The indexer's check.** It doesn't ask for a room at each key of the parameters. -/
structure Passes : Prop extends pp.AreRooms where
  stated : ∀ room, (pp.pinned room).States (pp.room room) pp.spec pp.par
  /-- Room 0 and all that aren't first are total. -/
  planned : toAreRooms.rooms.Planned pp.plans pp.first
  requests : 1 ≤ pp.par.requests ∧ pp.par.requests ≤ min ((pp.plans 0).serves (pp.files 0).schedules.pair) Lifetime.turns
  links : pp.par.links * Scrolls.reads (pp.files 0).schedules.pair ≤ (pp.plans 0).spare (pp.files 0).schedules.pair ∧ pp.par.links ≤ 2 ^ 15

/-! ## The relation -/

abbrev Weights : Type := (pp.room 0).Weights
abbrev Safeguard : Type := (pp.room 0).Safeguard
abbrev Mode : Type := Σ room, (pp.room room).Places
/-- A room with places, and a class. -/
abbrev Key : Type := pp.Mode × Fin 42
def key (name : pp.Key) : pp.Mode × ℕ := (name.1, name.2)
/-- The same vector is read as weights of the key's room. -/
def Valid (mode : pp.Mode) (weights : pp.Weights) (prompt output : List Token) : Prop :=
  ∃ are : pp.AreRooms, (pp.room mode.1).ValidOutput (Rooms.Weights.at (rooms := are.rooms) weights mode.1) prompt output
def IsVerdict (mode : pp.Mode) (weights : pp.Weights) (safeguard : pp.Safeguard) (prompt output : List Token) (verdict : ℕ) : Prop :=
  ∃ are : pp.AreRooms, (pp.room mode.1).IsVerdict (Rooms.Weights.at (rooms := are.rooms) weights mode.1) (Rooms.Safeguard.at (rooms := are.rooms) safeguard mode.1) prompt output verdict
/-- The room isn't first, and its places have room for the requests. -/
def Admitted (mode : pp.Mode) (requests : List ClientRequest) : Prop := ¬pp.first mode.1 ∧ (pp.room mode.1).Admitted mode.2 requests
def relation : Relation pp.Key pp.Weights pp.Safeguard Request Unit := Keyed.relation pp.key pp.Valid pp.IsVerdict pp.Admitted
end PublicParameters

/-! ## The provider -/

section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds}
/-- A routine for each model and safeguard. It owes nothing on batches. The tables of the model's commitment follow the weights alone. -/
structure Routines (staff : rooms.Staff) where
  model : rooms.Weights → Witness (rooms.setup 0).kernel.model
  routine : ∀ weights safeguard, Rooms.Routine staff safeguard weights
  weightsAlone : ∀ weights safeguard, (routine weights safeguard).tables.model = model weights
variable {staff : rooms.Staff} (routines : Routines staff)
variable (staff) in
/-- The model's committer of KL.Troupe.workers, laid out and salted. It reads no safeguard. -/
def modelProver (tables : Witness (rooms.setup 0).kernel.model) (weights : rooms.Weights) (drawn : (rooms.setup 0).kernel.Both (staff.planned 0) × Salts) : rooms.protocols.model.Prover :=
  let M := (rooms.setup 0).kernel.model
  (Iop.Scheme.Prover.dress (scheme := M.scheme) ⟨weights, M.tailOf _ drawn.1.1 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ drawn.1.1 1) weights.1),
    fun _ => M.attemptOnce _ tables false weights drawn.1.1⟩ M.schemeLayout).salted drawn.2
end
/-- Where there are no weights there is nothing to serve. -/
def nobody {Mode Weights Safeguard A B : Type} (none : ¬Nonempty Weights) : Keyed.Provider Mode Weights Safeguard A B :=
  let no {α} (weights : Weights) : α := absurd ⟨weights⟩ none
  ⟨fun w => absurd ⟨w⟩ none, Unit, .done (), no, no, fun w => absurd ⟨w⟩ none, no, no⟩
namespace PublicParameters.Passes
variable {pp : PublicParameters} (passes : pp.Passes)
include passes in
theorem tabled (some : Nonempty pp.Weights) : ∃ tables, (pp.room 0).kernel.Meets ((pp.plans 0).plans (pp.files 0).schedules.pair) tables :=
  let ⟨staff, ⟨e, _⟩, _⟩ := Rooms.nothingIsEmpty _ _ passes.planned (.inr some) fun _ => []; ⟨staff.tables, e ▸ staff.meets⟩
/-- Places at which the one-time files are made. -/
def first : pp.Mode := ⟨0, (Final.Proof.facts (passes.rooms.setup 0)).2.1.some⟩
/-- **The staff that the public parameters name**: their plans, and tables by choice. -/
def staff (some : Nonempty pp.Weights) : passes.rooms.Staff :=
  ⟨pp.plans, pp.first, passes.planned, (passes.tabled some).choose, (passes.tabled some).choose_spec, 0, fun _ => [], passes.first⟩
abbrev Rule : Type := ∀ some, Routines (passes.staff some)
end PublicParameters.Passes

/-! ## The scheme -/

/-- How the provider fills its tables, at all public parameters that pass. -/
abbrev Rule : Type := ∀ (pp : PublicParameters) (passes : pp.Passes), passes.Rule
def claims : Claims := ⟨Spec, Par, PublicParameters, PublicParameters.Key, PublicParameters.Weights, PublicParameters.Safeguard, fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩

namespace Proof
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} {staff : rooms.Staff} {w : rooms.Weights} {s : rooms.Safeguard} (routine : Rooms.Routine staff s w) (budget : LinkBudget)
theorem right (C : rooms.Staff) {i y p o v} (k : C.troupe.best.right (w, s) ⟨i, y⟩ p o v) : (rooms.setup i).IsVerdict (w.at i) (s.at i) p o v :=
  (Final.Proof.right_iff _ (w.at i) (s.at i) ..).1 ((congrFun₃ (congrFun₂ (Rooms.Proof.same (Rooms.Proof.own C i) (m := y) (m' := y) .rfl (w := w) (w' := w.at i) rfl).2 w.1 s.1) ..).mp k)
theorem slots (C : rooms.Staff) (m) : 0 < (C.troupe.best.firstAt m).slots ∧ (C.troupe.best.firstAt m).slots ≤ 2 ^ 24 := (((Rooms.Proof.steady C).1.1.1 [] C.blank).small.2 m.1).1.1
theorem shownRight (C : rooms.Staff) (m : rooms.Places) {p o} (fits : C.troupe.Fits (w, s) m [⟨0, p, o⟩]) (valid : (rooms.setup m.1).ValidOutput (w.at m.1) p o) :
    C.troupe.best.right (w, s) m p o (C.troupe.best.verdict m (w, s) [(p, o)] 0) := by
  have r := (Rooms.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) (slots C m).1 ((Rooms.Proof.relation_iff C w m.1 m.2 p o).2 valid)
  have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  exact Eq.mp (congrFun₃ e _ _ _).symm this
end
section
open CommitAndProve.Preprocessing
variable {Key Model Safeguards Request : Type} {A : Argument 256 Key Model Safeguards Request} {E : Extractor A}
theorem more {X j W} {ε ε' : ℕ → ℕ → ℝ≥0∞} (le : ∀ a b, ε a b ≤ ε' a b) (k : CheatsAtMost A E (Answer := X) j W ε) : CheatsAtMost A E j W ε' := fun a b c d f g h => (k a b c d f g h).trans (le a b)
end
end Proof
theorem rulesExist : Nonempty Rule := ⟨fun _ passes some => let staff := passes.staff some
  ⟨fun _ => staff.tables.model, fun _ _ => ⟨staff.tables, (staff.meets.at _).less nofun, staff.fill⟩, fun _ _ => rfl⟩⟩
/-- A routine at its own pair of secrets is some rule's. -/
theorem routine_isSomeRule {kinds} {rooms : Final.Rooms kinds} {staff : rooms.Staff} {weights safeguard} (routine : Rooms.Routine staff safeguard weights) :
    ∃ routines : Routines staff, routines.routine weights safeguard = routine := by
  let model := routine.tables.model; let W := staff.tables
  have zero {V : (rooms.setup 0).kernel.Witnesses} {s} (k : (rooms.setup 0).kernel.Owes (staff.planned 0) V (weights, s)) : V.model.branch weights = 0 := Nat.lt_one_iff.1 (k.1.1.trans_eq (Rooms.Proof.oneBranch staff))
  have k (w s) : (rooms.setup 0).kernel.MeetsAt (staff.planned 0) (fun _ _ => False) W (w, s) := (staff.meets.at _).less nofun
  have mixed (s) : (rooms.setup 0).kernel.MeetsAt (staff.planned 0) (fun _ _ => False) { W with model } (weights, s) := ⟨⟨routine.meets.1.1, (k weights s).1.2⟩, fun string m l y =>
    (congrFun₂ (Guarded.same _ (W := W.at string (weights, s)) (W' := Spun.Witnesses.at { W with model } string (weights, s)) (x := W.load string (weights, s))
      ((zero routine.meets.1).trans (zero (k weights s).1).symm) rfl rfl).1 m l).mpr ((k weights s).2 string m l y)⟩
  refine ⟨⟨fun w => if w = weights then model else W.model, fun w s => if e : w = weights then if e' : s = safeguard then e ▸ e' ▸ routine else ⟨{ W with model }, e ▸ mixed s, staff.fill⟩
    else ⟨W, k w s, staff.fill⟩, fun w s => ?_⟩, by simp⟩
  by_cases e : w = weights; swap; · simp only [e, dite_false, if_false]
  subst e; by_cases e' : s = safeguard; · subst e'; simp [model]
  simp only [e', dite_true, dite_false, if_true]
/-- With weights, each room that isn't first has places that take all of its well-formed requests, at all classes. -/
theorem somePlaces_takeAll {pp : PublicParameters} (passes : pp.Passes) (some : Nonempty pp.Weights) (room : pp.Room) (total : ¬pp.first room) :
    ∃ places, ∀ (scoreClass : Fin 42) (request : Request), (pp.room room).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨room, places⟩, scoreClass) request :=
  (Rooms.Proof.total (passes.rooms.setup room) (.inr ⟨Rooms.Weights.at (rooms := passes.rooms) some.some room⟩) (Bool.eq_false_iff.2 total ▸ ((Rooms.Proof.sizes passes.planned).2 room).2)).2.2.imp fun _ k _ _ fit => ⟨total, k _ _ fit⟩
open Klp.Rooms in
/-- **Not empty**, given the tie and that klr accepts each room and all rooms together, if there are weights. -/
theorem checker_givesPasses {kinds} (rooms : Final.Rooms kinds) (pinned : rooms.Room → Pinned) (spec : Spec) (parameters : String)
    (read : ∀ i, let own := pinned i; (rooms.setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement spec parameters).isSome)
    {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line} (runs : ∀ i, let files := rooms.files i; let own := pinned i
      room files.certificates files.oneTimeNames files.batchNames (plans i) (first i) (some own.statement) own.tokens own.pin own.texts = some (lines i))
    (yes : Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines)) (weights : Nonempty rooms.Weights) :
    ∃ checked, (∀ i, (plans i).map Klp.Rooms.wide = some (checked i)) ∧ (2 ^ 13 ≤ (lines 0).serves ∧ 1 ≤ (lines 0).links) ∧ Nonempty rooms.Safeguard ∧
      ∀ requests links, 1 ≤ requests → requests ≤ min (lines 0).serves Lifetime.turns → links ≤ min (lines 0).links (2 ^ 15) →
        let pp : PublicParameters := ⟨⟨rooms.last, kinds, pinned, rooms.files, rooms.further, checked, first⟩, spec, parameters, requests, links⟩
        pp.Passes ∧ ∀ i, (∃ total, ¬first total ∧ (rooms.files total).schedules.terms = (rooms.files i).schedules.terms) ∧ ∃ places,
          (¬first i → ∀ (scoreClass : Fin 42) (request : Request), (pp.room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨i, places⟩, scoreClass) request) ∧ ∀ weights safeguard,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨i, places⟩, scoreClass) weights safeguard request ∧ (¬first i → pp.relation.takes (⟨i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ (pp.room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨i, places⟩, 0) weights safeguard request := by
  obtain ⟨staffed, each⟩ := roomsChecker_givesStaff rooms (first := first) (fun i => ⟨_, _, _, _, (read i).1, runs i⟩) yes
  obtain ⟨staff, ⟨planned, rfl, -⟩, ⟨serves, -, once⟩, renews⟩ := staffed (.inr weights) fun _ => []
  obtain ⟨zero, sized⟩ := Rooms.Proof.sizes staff.accepted
  have all i (total : ¬staff.first i) := Rooms.Proof.total (rooms.setup i) (.inr ⟨weights.some.at i⟩) (Bool.eq_false_iff.2 total ▸ (sized i).2)
  refine ⟨staff.plans, planned, ⟨serves ▸ (all 0 zero).1, once⟩, ⟨staff.tables.blank⟩, fun requests links some few few' => ?_⟩; intro pp
  have are : pp.AreRooms := ⟨rooms.accepted, rooms.listed, rooms.few, rooms.apart, rooms.alike, rooms.settings⟩
  have r := renews ⟨links, requests⟩ few' (le_min_iff.1 few).1
  refine ⟨⟨are, fun i => ⟨(read i).1, (read i).2⟩, staff.accepted, ⟨some, le_min r.2.2 (le_min_iff.1 few).2⟩, r.1, r.2.1⟩, fun i => ⟨(each i).1.1, ?_⟩⟩
  obtain ⟨places, takes⟩ : ∃ places, ¬staff.first i → ∀ p o, (rooms.setup i).WellFormed p o → pp.Admitted ⟨i, places⟩ [⟨0, p, o⟩] :=
    (em _).elim (fun no => ⟨(Final.Proof.facts (rooms.setup i)).2.1.some, (absurd no ·)⟩) fun total => (all i total).2.2.imp fun _ k _ p o fit => ⟨total, k p o fit⟩
  refine ⟨places, fun total _ _ => takes total _ _, fun w s => ?_⟩
  obtain ⟨right, words, reply, fit, wrong⟩ := OneSetup.Proof.both _ _ (Rooms.Safeguard.at (rooms := rooms) s i) ((each i).2.2 (Rooms.Weights.at (rooms := rooms) w i)).2
  exact ⟨fun c => let ⟨p, o, v, valid, is⟩ := right c c.2; ⟨⟨p, o, .some v⟩, rfl, ⟨⟨are, valid⟩, by rintro _ ⟨⟩; exact ⟨are, is⟩⟩, (takes · _ _ valid.1)⟩, ⟨words, reply, none⟩, rfl, fit, fun ⟨⟨_, valid⟩, _⟩ => wrong valid⟩
end KL.Keyed.Rooms
