-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RenderStates.lean: the transcript's questions, state by state. For regular moves every entry of attemptA's log after the first is a question
(Tags.StateAsk) at the label of a numbered state; no question is asked twice at one number, and the step from state k has the address of state k + 1.
-/
import Hide.Twin2.RenderWrite

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

variable {A Name α β : Type}

/-- Strategy.Regular's conditions on coins, cells and works, read off the moves. -/
def RegularMoves : List (Move Name) → ℕ → Prop
  | [], _ => True
  | .message bytes :: rest, taken => RegularMoves rest (if bytes = [] then taken else 0)
  | .oracle _ _ :: rest, _ => RegularMoves rest 0
  | .coins count :: rest, taken => taken + count ≤ 2 ^ 64 ∧ RegularMoves rest (taken + count)
  | .draw cells :: rest, taken => cells.Nodup ∧ (∀ cell ∈ cells, cell.Fresh taken) ∧ RegularMoves rest 0
  | .answer _ _ marked _ :: rest, taken => RegularMoves rest (if marked then 0 else taken)
  | .work bits :: rest, _ => bits ≤ 55 ∧ RegularMoves rest 0

theorem regular_moves [DecidableEq Name] (τ : Tosses) (given : Oracles Name) : ∀ (s : Strategy Name α) (trees taken) (moves : List (Move Name)) (sent : Oracles Name),
    s.Regular trees taken → ∃ new, (s.play τ given moves sent).moves = moves ++ new ∧ RegularMoves new taken := by
  intro s
  induction s with
  | done _ => exact fun _ _ _ _ _ => ⟨[], (List.append_nil _).symm, trivial⟩
  | message _ _ ih => exact fun _ _ _ _ r => let ⟨_, e, h⟩ := ih _ _ _ _ r; ⟨_ :: _, e.trans (List.append_assoc ..), h⟩
  | oracle _ _ _ _ ih => exact fun _ _ _ _ r => let ⟨_, e, h⟩ := ih _ _ _ _ r.2.2; ⟨_ :: _, e.trans (List.append_assoc ..), h⟩
  | coins _ _ ih => exact fun _ _ _ _ r => let ⟨_, e, h⟩ := ih _ _ _ _ _ (r.2 _ (coins_values ..)); ⟨_ :: _, e.trans (List.append_assoc ..), r.1, h⟩
  | draw _ _ ih => exact fun _ _ _ _ r => let ⟨_, e, h⟩ := ih _ _ _ _ _ (r.2.2 _ (coins_values ..)); ⟨_ :: _, e.trans (List.append_assoc ..), r.1, r.2.1, h⟩
  | answer _ _ _ _ ih => exact fun _ _ _ _ r => let ⟨_, e, h⟩ := ih _ _ _ _ r.2; ⟨_ :: _, e.trans (List.append_assoc ..), h⟩
  | work _ _ ih => exact fun _ _ _ _ r => let ⟨_, e, h⟩ := ih _ _ _ _ _ r.2; ⟨_ :: _, e.trans (List.append_assoc ..), r.1, h⟩

variable (ω : A → Digest) (i : Ad → A)

def stateAt (k : ℕ) : Bytes := digestBytes (ω (i (.state k)))

/-- An address, the number of a state, and what is asked there. -/
abbrev AtState : Type := Ad × ℕ × StateAsk

def AtState.entry (x : AtState) : Entry A := (i x.1, bits (x.2.2.input (stateAt ω i x.2.1)), ω (i x.1))

variable {ω i}

variable (ω i)

/-- The step to the next state, as a question. -/
def nextAsk (label : String) (data : Bytes) : StateAsk := .next (label.toList.map fun letter => letter.toNat.toUInt8) data

theorem chain_at (k : ℕ) (label : String) (data : Bytes) : labRun ω (chainA i (k + 1) (stateAt ω i k) label data) =
    ({ state := stateAt ω i (k + 1) }, [AtState.entry ω i (.state (k + 1), k, nextAsk label data)]) := rfl

theorem absorb_at {c : Ctr} {k taken : ℕ} (s : c.states = k + 1) (label : String) (data : Bytes) :
    labRun ω (absorbA i ⟨stateAt ω i k, taken, []⟩ c label data) =
      (({ state := stateAt ω i (k + 1) }, { c with states := k + 2 }), [AtState.entry ω i (.state (k + 1), k, nextAsk label data)]) := by
  simp only [absorbA, flushA, if_true, labRun_bind, labRun_pure, s, chain_at, List.append_nil, List.nil_append]

theorem absorb_flush (t : Transcript) (c : Ctr) (label : String) (data : Bytes) (clear : (labRun ω (flushA i t c)).1.1.pending = []) :
    labRun ω (absorbA i t c label data) = ((labRun ω (absorbA i (labRun ω (flushA i t c)).1.1 (labRun ω (flushA i t c)).1.2 label data)).1,
      (labRun ω (flushA i t c)).2 ++ (labRun ω (absorbA i (labRun ω (flushA i t c)).1.1 (labRun ω (flushA i t c)).1.2 label data)).2) := by
  generalize hz : labRun ω (flushA i t c) = z at clear
  have : labRun ω (flushA i z.1.1 z.1.2) = (z.1, []) := by rw [flushA, if_pos clear]; rfl
  simp only [absorbA, labRun_bind, hz, this, List.nil_append]

theorem cell_at (toss j k : ℕ) (cell : Cell) : (labRun ω (cellA i toss j (stateAt ω i k) cell)).2 = [AtState.entry ω i (.cell toss j, k, .cell cell)] := by
  cases cell <;> rfl

theorem search_at (work bits k : ℕ) : ∀ tries first, ∃ n ≤ tries, (labRun ω (searchA i work bits (stateAt ω i k) tries first)).2 =
    (List.range' first n).map fun m => AtState.entry ω i (.try work m, k, .try m)
  | 0, _ => ⟨0, le_rfl, rfl⟩
  | tries + 1, first => by
    simp only [searchA, labRun_bind]
    split_ifs
    · exact ⟨1, by omega, rfl⟩
    · obtain ⟨n, le, e⟩ := search_at work bits k tries (first + 1)
      exact ⟨n + 1, by omega, by rw [e]; rfl⟩

variable [DecidableEq Name]

/-- Its addresses differ and are bounded. -/
theorem attempt_addresses (shows : ℕ → TreeShape → Shown) (label : String) (statement : Bytes) (moves : List (Move Name)) (seen) (N : ℕ)
    (le : moves.length + (labRun ω (attemptA i shows label statement moves seen)).2.length ≤ N) :
    Addressed i (Ad.Within ⟨0, 0, 0, 0⟩ N) (labRun ω (attemptA i shows label statement moves seen)).2 := by
  rw [attemptA, labRun_bind] at le ⊢
  rw [List.length_append] at le
  exact Addressed.states i (lo := 0) ⟨[.state 0], rfl, by simp, fun _ m => ⟨0, List.mem_singleton.1 m, le_rfl, Nat.one_pos⟩⟩
    (replay_addresses ω i shows moves _ seen [] _ _ le_rfl) ⟨rfl, rfl, rfl, rfl⟩ (by omega)

end HashCore.Hide.Twin2
