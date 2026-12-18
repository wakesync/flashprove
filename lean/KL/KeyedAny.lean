-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedAny.lean: any number of setups on one pair of commitments, added at any time, as a preprocessing commit-and-prove argument with links. After KL/KeyedRooms and KL/KeyedTight. -/
import KL.KeyedRooms
import KL.FinalAnyKeys
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation Named Claims Scheme Soundness)
open scoped ENNReal Classical
namespace Any
open OneSetup (Pinned)
variable [Lifetime]

/-! ## Steps 1 and 2 -/

/-- A spec for each number. There is no last number. -/
abbrev Spec : Type := ℕ → OneSetup.Spec
/-- A text of protocol parameters for each number, and one N and number of links for all. -/
structure Par where
  texts : ℕ → String
  (requests links : ℕ)
def Par.at (par : Par) (number : ℕ) : OneSetup.Par := ⟨par.texts number, par.requests, par.links⟩
/-- What a planner gives for each number, pins and statements included. -/
structure Planned where
  /-- The numbers in use, beside 0. -/
  used : ℕ → Bool
  kinds : ℕ → Bool
  pinned : ℕ → Pinned
  files : ℕ → Files
  further : ℕ → Option (Says.Further × String)
  plans : ℕ → Scrolls
  /-- The numbers whose program may refuse. -/
  first : ℕ → Bool
/-- **Any function** that is fixed before the hash function. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
/-- Number 0 makes the commitments. -/
abbrev Name : Type := {number : ℕ // number = 0 ∨ pp.used number}
abbrev base : pp.Name := ⟨0, .inl rfl⟩
def publicFiles (name : pp.Name) : PublicFiles := ⟨pp.files name, pp.further name, pp.kinds name⟩
/-- The fields of KL.Final.Keys. -/
structure AreKeys : Prop where
  accepted : ∀ name, (pp.publicFiles name).Accepted
  listed : ∀ name, (pp.publicFiles name).Listed
  alike : ∀ name : pp.Name, (pp.files name).Alike (pp.files 0)
  settings : ∀ name : pp.Name, (pp.further name).map (·.1) = (pp.further 0).map (·.1)
variable {pp} in
def AreKeys.keys (are : pp.AreKeys) : Final.Keys pp.Name := ⟨pp.base, (pp.files ·), (pp.further ·), (pp.kinds ·), are.accepted, are.listed, are.alike, are.settings⟩
/-- **The indexer's check.** -/
structure Passes : Prop extends pp.AreKeys where
  apart : toAreKeys.keys.Apart
  stated : ∀ name : pp.Name, (pp.pinned name).States (pp.publicFiles name) (pp.spec name) (pp.par.at name)
  /-- Number 0 and all that aren't first are total. -/
  planned : toAreKeys.keys.Planned (pp.plans ·) (pp.first ·)
  requests : 1 ≤ pp.par.requests ∧ pp.par.requests ≤ min ((pp.plans 0).serves (pp.files 0).schedules.pair) Lifetime.turns
  links : pp.par.links * Scrolls.reads (pp.files 0).schedules.pair ≤ (pp.plans 0).spare (pp.files 0).schedules.pair ∧ pp.par.links ≤ 2 ^ 15

/-! ## The relation -/

abbrev Weights : Type := (pp.publicFiles pp.base).Weights
abbrev Safeguard : Type := (pp.publicFiles pp.base).Safeguard
abbrev Mode : Type := Σ name : pp.Name, (pp.publicFiles name).Places
/-- A numbered setup with places, and a class. -/
abbrev Key : Type := pp.Mode × Fin 42
def key (name : pp.Key) : pp.Mode × ℕ := (name.1, name.2)
/-- The same vector is read as weights of the key's setup. -/
def Valid (mode : pp.Mode) (weights : pp.Weights) (prompt output : List Token) : Prop :=
  ∃ are : pp.AreKeys, (pp.publicFiles mode.1).ValidOutput (Keys.Weights.at (keys := are.keys) weights mode.1) prompt output
def IsVerdict (mode : pp.Mode) (weights : pp.Weights) (safeguard : pp.Safeguard) (prompt output : List Token) (verdict : ℕ) : Prop :=
  ∃ are : pp.AreKeys, (pp.publicFiles mode.1).IsVerdict (Keys.Weights.at (keys := are.keys) weights mode.1) (Keys.Safeguard.at (keys := are.keys) safeguard mode.1) prompt output verdict
/-- The room isn't first, and its places have room for the requests. -/
def Admitted (mode : pp.Mode) (requests : List ClientRequest) : Prop := ¬pp.first mode.1 ∧ (pp.publicFiles mode.1).Admitted mode.2 requests
def relation : Relation pp.Key pp.Weights pp.Safeguard Request Unit := Keyed.relation pp.key pp.Valid pp.IsVerdict pp.Admitted
end PublicParameters

/-! ## The provider -/

section
variable {Name : Type} {keys : Final.Keys Name}
/-- A routine for each model and safeguard. It owes nothing on batches. The tables of the model's commitment follow the weights alone. -/
structure Routines (staff : keys.Staff) where
  model : keys.Weights → Witness (keys.setup keys.base).kernel.model
  routine : ∀ weights safeguard, Keys.Routine staff safeguard weights
  weightsAlone : ∀ weights safeguard, (routine weights safeguard).tables.model = model weights
end
namespace PublicParameters.Passes
variable {pp : PublicParameters} (passes : pp.Passes)
include passes in
theorem tabled (some : Nonempty pp.Weights) : ∃ tables, (pp.publicFiles pp.base).kernel.Meets ((pp.plans 0).plans (pp.files 0).schedules.pair) tables :=
  let ⟨staff, ⟨e, _⟩, _⟩ := Keys.nothingIsEmpty _ _ passes.planned (.inr some) fun _ => []; ⟨staff.tables, (congrFun e pp.base : staff.plans pp.base = pp.plans 0) ▸ staff.meets⟩
/-- Places at which the one-time files are made. -/
def first : pp.Mode := ⟨pp.base, (Final.Proof.facts (passes.keys.setup pp.base)).2.1.some⟩
/-- **The staff that the public parameters name**: their plans, and tables by choice. -/
def staff (some : Nonempty pp.Weights) : passes.keys.Staff :=
  ⟨(pp.plans ·), (pp.first ·), passes.planned, (passes.tabled some).choose, (passes.tabled some).choose_spec, 0, fun _ => [], passes.first⟩
abbrev Rule : Type := ∀ some, Routines (passes.staff some)
end PublicParameters.Passes

/-! ## The scheme -/

/-- How the provider fills its tables, at all public parameters that pass. -/
abbrev Rule : Type := ∀ (pp : PublicParameters) (passes : pp.Passes), passes.Rule
def claims : Claims := ⟨Spec, Par, PublicParameters, PublicParameters.Key, PublicParameters.Weights, PublicParameters.Safeguard, fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩

namespace Proof
section
variable {Name : Type} {keys : Final.Keys Name} {staff : keys.Staff} {w : keys.Weights} {s : keys.Safeguard} (routine : Keys.Routine staff s w) (budget : LinkBudget)
theorem right (C : keys.Staff) {i y p o v} (k : C.troupe.best.right (w, s) ⟨i, y⟩ p o v) : (keys.setup i).IsVerdict (w.at i) (s.at i) p o v :=
  (Final.Proof.right_iff _ (w.at i) (s.at i) ..).1 ((congrFun₃ (congrFun₂ (Rooms.Proof.same (Keys.Proof.own C i) (m := y) (m' := y) .rfl (w := w) (w' := w.at i) rfl).2 w.1 s.1) ..).mp k)
theorem slots (C : keys.Staff) (m) : 0 < (C.troupe.best.firstAt m).slots ∧ (C.troupe.best.firstAt m).slots ≤ 2 ^ 24 := (((Keys.Proof.steady C).1.1.1 [] C.blank).small.2 m.1).1.1
theorem shownRight (C : keys.Staff) (m : keys.Places) {p o} (fits : C.troupe.Fits (w, s) m [⟨0, p, o⟩]) (valid : (keys.setup m.1).ValidOutput (w.at m.1) p o) :
    C.troupe.best.right (w, s) m p o (C.troupe.best.verdict m (w, s) [(p, o)] 0) := by
  have r := (Keys.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) (slots C m).1 ((Keys.Proof.relation_iff C w m.1 m.2 p o).2 valid)
  have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  exact Eq.mp (congrFun₃ e _ _ _).symm this
end
end Proof
end Any
end KL.Keyed
