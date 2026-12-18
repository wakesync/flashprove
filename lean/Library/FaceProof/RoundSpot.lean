-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundSpot.lean: the place in the rounds that a chain of transcript steps reaches in a log, the bad event at a new state and its price.
-/
import FaceProof.RoundAsks

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name α : Type} [DecidableEq Name]

/-- The hash input of a cell of the state s. -/
def cellIn (s : Dig) : Cell → Bytes
  | .coin index => tagged 3 (s.bytes ++ littleEndian 8 index)
  | .place index => tagged 8 (s.bytes ++ littleEndian 8 index)
  | .bits stream index => tagged 12 (s.bytes ++ littleEndian 4 stream ++ littleEndian 8 index)

theorem value_eq (s : Dig) (c : Cell) : c.value s.bytes = hash (cellIn s c) := by cases c <;> rfl

variable (g : _root_.HashCore.Game.Fn) (s : Dig)

def tossed (taken count : ℕ) : List Bytes := (List.range count).map fun i => (g (cellIn s (.coin (taken + i)))).bytes
def drawn (cells : List Cell) : List Bytes := cells.map fun cell => (g (cellIn s cell)).bytes

/-- Reads the data of a step "m" as consecutive messages. -/
def feed : Rounds Name α → Bytes → Rounds Name α
  | .message n k, b => feed (k (b.take n)) (b.drop n)
  | r, _ => r

/-- From the state s, after so many coins, to the state that the newest query of τ bears. -/
def advance (τ : Log) : Rounds Name α → List (Name × Oracle) → List ℝ≥0∞ → ℕ → Rounds Name α × List (Name × Oracle) × List ℝ≥0∞
  | .accept a, o, e, _ => (.accept a, o, e)
  | .reject, o, e, _ => (.reject, o, e)
  | .message n k, o, e, c => if n = 0 then advance τ (k []) o e c else (feed (.message n k) ((site τ).drop 37), o, e)
  | .oracle name shape k, o, e, _ => (k, (name, oracleAt τ shape (digAt (site τ) 40)) :: o, e)
  | .coins n k, o, e, c => advance τ (k (tossed g s c n)) o e.tail (c + n)
  | .draw cells k, o, e, _ => (k (drawn g s cells), o, e.tail)
  | .query names places marked k, o, e, c =>
    match answers o names places with
    | some found => if marked then (k found, o, e) else advance τ (k found) o e c
    | none => (.reject, o, e)
  | .work _ k, o, e, _ => (k, o, e)

/-- A toss from the state s leaves the state function. -/
def lostAt (claim : α → Prop) (o : List (Name × Oracle)) : Rounds Name α → List ℝ≥0∞ → ℕ → Prop
  | .message n k, e, c => n = 0 ∧ lostAt claim o (k []) e c
  | .coins n k, e, c => ((Rounds.coins n k).Enforces claim o e ∧ ¬ (k (tossed g s c n)).Enforces claim o e.tail) ∨
      lostAt claim o (k (tossed g s c n)) e.tail (c + n)
  | .draw cells k, e, _ => (Rounds.draw cells k).Enforces claim o e ∧ ¬ (k (drawn g s cells)).Enforces claim o e.tail
  | .query names places marked k, e, c => marked = false ∧ ∃ found, answers o names places = some found ∧ lostAt claim o (k found) e c
  | _, _, _ => False

/-- The errors of the tosses from the state s. -/
def spentAt (o : List (Name × Oracle)) : Rounds Name α → List ℝ≥0∞ → ℕ → ℝ≥0∞
  | .message n k, e, c => if n = 0 then spentAt o (k []) e c else 0
  | .coins n k, e, c => e.headD 0 + spentAt o (k (tossed g s c n)) e.tail (c + n)
  | .draw _ _, e, _ => e.headD 0
  | .query names places marked k, e, c =>
    match answers o names places with
    | some found => if marked then 0 else spentAt o (k found) e c
    | none => 0
  | _, _, _ => 0

/-- The bits of the next step of the transcript, if it is a work's. -/
def awaits (o : List (Name × Oracle)) : Rounds Name α → ℕ → Option ℕ
  | .message n k, c => if n = 0 then awaits o (k []) c else none
  | .coins n k, c => awaits o (k (tossed g s c n)) (c + n)
  | .query names places marked k, c =>
    match answers o names places with
    | some found => if marked then none else awaits o (k found) c
    | none => none
  | .work b _, _ => some b
  | _, _ => none

/-- The first toss from the state s leaves the state function, b bits of work being paid. -/
def firstLost (claim : α → Prop) (o : List (Name × Oracle)) (b : ℕ) : Rounds Name α → List ℝ≥0∞ → Prop
  | .coins n k, e => (Rounds.coins n k).Enforces claim o (e.modifyHead (2 ^ b * ·)) ∧ ¬ (k (tossed g s 0 n)).Enforces claim o e.tail
  | .draw cells k, e => (Rounds.draw cells k).Enforces claim o (e.modifyHead (2 ^ b * ·)) ∧ ¬ (k (drawn g s cells)).Enforces claim o e.tail
  | _, _ => False

/-- What is left at the state s after its first toss. -/
def afterFirst : Rounds Name α → List ℝ≥0∞ → Rounds Name α × List ℝ≥0∞ × ℕ
  | .coins n k, e => (k (tossed g s 0 n), e.tail, n)
  | _, _ => (.reject, [], 0)

/-- Rounds with their claim, oracles and errors. -/
structure Spot (Name : Type) : Type 1 where
  Result : Type
  claim : Result → Prop
  rounds : Rounds Name Result
  oracles : List (Name × Oracle)
  errors : List ℝ≥0∞

def Spot.next (τ : Log) (p : Spot Name) : Spot Name :=
  let r := advance g (name (site τ)) τ p.rounds p.oracles p.errors 0
  ⟨p.Result, p.claim, r.1, r.2.1, r.2.2⟩

/-- The proofs that first steps start, the further digest places, and the bound on the error of one state. -/
structure Family (Name : Type) where
  X : Bytes → List Dig
  bound : ℝ≥0∞
  start : _root_.HashCore.Game.Fn → Log → Spot Name
  string : ∀ g g', (∀ y, use y = 11 → g y = g' y) → start g = start g'

/-- Which tosses a moment answers for: all of the new state's; those of a state behind a work; the first behind a test. -/
inductive JobMode | whole | step | test

/-- What a moment answers for: the place of the state, the bits of work, and the price of the toss behind the work. -/
structure SpotJob (Name : Type) : Type 1 where
  p : Spot Name
  bits : ℕ
  mode : JobMode
  head : ℝ≥0∞

/-- A place behind a work. -/
def Spot.Ready (p : Spot Name) (bound : ℝ≥0∞) (b : ℕ) : Prop := b ≤ 256 ∧ p.rounds.Tosses ∧ p.rounds.Regular bound p.errors 0 0

/-- The tosses from the new state s that the moment answers for without work. -/
def SpotJob.tail (j : SpotJob Name) : Rounds Name j.p.Result × List ℝ≥0∞ × ℕ :=
  match j.mode with
  | .whole => (j.p.rounds, j.p.errors, 0)
  | .step => afterFirst g s j.p.rounds j.p.errors
  | .test => (.reject, [], 0)

namespace Family
variable (Z : Family Name)

def place (L : Log) (s : Dig) : Option (Spot Name) := trace (Z.start g) (Spot.next g) L s
def born (τ : Log) : Option (Spot Name) := birth (Z.start g) (Spot.next g) τ

/-- The bits of the work that the state h asks next. -/
def due (L : Log) (h : Dig) : Option ℕ := if h = 0 then none else (place g Z L h).bind fun p => awaits g h p.oracles p.rounds 0

def job (τ : Log) : Option (SpotJob Name) :=
  if use (site τ) = 44 then
    if ¬ Asked τ.tail (absorbOf (site τ)) ∧ Good Z.X τ.tail then
      (due g Z τ.tail (name (site τ))).bind fun b => (born g Z ((absorbOf (site τ), 0) :: τ.tail)).bind fun p =>
        if p.Ready Z.bound b then some ⟨p, b, .test, p.errors.headD 0⟩ else none
    else none
  else if Good Z.X τ then (born g Z τ).bind fun p =>
    match due g Z τ.tail (name (site τ)) with
    | none => if p.rounds.Regular Z.bound p.errors 0 0 then some ⟨p, 0, .whole, 0⟩ else none
    | some b => if p.Ready Z.bound b then some ⟨p, b, .step, if Asked τ.tail (testOf (site τ)) then 0 else p.errors.headD 0⟩ else none
  else none

/-- The test passes and the toss behind it leaves the state function. -/
def First (τ : Log) (j : SpotJob Name) : Prop :=
  match j.mode with
  | .whole => False
  | .step => ¬ Asked τ.tail (testOf (site τ)) ∧ passes j.bits (g (testOf (site τ))) = true ∧
      firstLost g (out τ) j.p.claim j.p.oracles j.bits j.p.rounds j.p.errors
  | .test => passes j.bits (out τ) = true ∧ Good Z.X ((absorbOf (site τ), g (absorbOf (site τ))) :: τ) ∧
      firstLost g (g (absorbOf (site τ))) j.p.claim j.p.oracles j.bits j.p.rounds j.p.errors

def Bad (τ : Log) : Prop := ∃ j, job g Z τ = some j ∧ (First g Z τ j ∨
  lostAt g (out τ) j.p.claim j.p.oracles (j.tail g (out τ)).1 (j.tail g (out τ)).2.1 (j.tail g (out τ)).2.2)

def price (τ : Log) : ℝ≥0∞ := (job g Z τ).elim 0 fun j =>
  j.head + spentAt g (out τ) j.p.oracles (j.tail g (out τ)).1 (j.tail g (out τ)).2.1 (j.tail g (out τ)).2.2

/-- The price of the moment at which x entered H. -/
def weight (H : Log) (x : Bytes) : ℝ≥0∞ := ⨆ τ, ⨆ _ : τ <:+ H ∧ site τ = x, Z.price g τ

variable {g Z} {τ : Log} {j : SpotJob Name}

/-- The three kinds of job. -/
theorem job_cases (e : job g Z τ = some j) :
    (use (site τ) = 44 ∧ ¬ Asked τ.tail (absorbOf (site τ)) ∧ Good Z.X τ.tail ∧ j.mode = .test ∧ j.p.Ready Z.bound j.bits ∧
      j.head = j.p.errors.headD 0) ∨
    (use (site τ) = 2 ∧ Good Z.X τ ∧ ((j.mode = .whole ∧ j.head = 0 ∧ j.p.rounds.Regular Z.bound j.p.errors 0 0) ∨
      (j.mode = .step ∧ j.p.Ready Z.bound j.bits ∧ j.head = if Asked τ.tail (testOf (site τ)) then 0 else j.p.errors.headD 0))) := by
  unfold job at e
  split at e
  · next u =>
    split at e
    swap; · cases e
    next q =>
    obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨p, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · next r => cases e; exact .inl ⟨u, q.1, q.2, rfl, r, rfl⟩
    · cases e
  · split at e
    swap; · cases e
    next q =>
    obtain ⟨p, b, e⟩ := Option.bind_eq_some_iff.1 e
    have u : use (site τ) = 2 := by
      by_contra n
      cases τ with
      | nil => simp [born, birth] at b
      | cons x L => rw [born, birth, if_neg (show ¬ use x.1 = 2 from n)] at b; cases b
    split at e <;> split at e
    · next r => cases e; exact .inr ⟨u, q, .inl ⟨rfl, rfl, r⟩⟩
    · cases e
    · next r => cases e; exact .inr ⟨u, q, .inr ⟨rfl, r, rfl⟩⟩
    · cases e

variable (g Z)

theorem price_le_weight {H τ : Log} (m : τ <:+ H) : Z.price g τ ≤ Z.weight g H (site τ) :=
  le_iSup₂_of_le τ ⟨m, rfl⟩ le_rfl

theorem price_silent {τ : Log} (u : use (site τ) ≠ 2 ∧ use (site τ) ≠ 44) : Z.price g τ = 0 := by
  unfold price
  cases e : job g Z τ with
  | none => rfl
  | some j => rcases job_cases e with q | q; exacts [absurd q.1 u.2, absurd q.1 u.1]

theorem weight_silent (H : Log) {qs : List Bytes} (u : Silent qs) : (qs.map (Z.weight g H)).sum = 0 := by
  refine List.sum_eq_zero fun x m => ?_
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  exact le_antisymm (iSup₂_le fun τ e => (Z.price_silent g (e.2 ▸ u y m')).le) bot_le

end Family

theorem fresh_of_good {X} {x d L} (good : Good X ((x, d) :: L)) :
    (∀ e ∈ (x, d) :: L, name e.1 ≠ d) ∧ (∀ e ∈ L, e.2 ≠ d) :=
  ⟨fun e m q => good.2.1 (by
      rcases List.mem_cons.1 m with rfl | m
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (q ▸ name_mem _))
      · exact Finset.mem_union_right _ (q ▸ seen_place (x := e.1) (d := e.2) m (name_mem _))),
    fun e m q => good.2.1 (Finset.mem_union_right _ (q ▸ seen_out (x := e.1) (d := e.2) m))⟩

/-- The input of the first step of a transcript. -/
def firstInput (label : String) (statement : Bytes) : Bytes :=
  let label := label.toList.map fun letter => letter.toNat.toUInt8
  tagged 2 (littleEndian 32 0 ++ littleEndian 4 label.length ++ label ++ statement)

end FlashProve.Compiler
