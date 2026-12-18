-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Cost.lean: the hash queries of the compiled programs, counted from the moves. -/
import KL.Iop
namespace KL
/-- The hash queries of one move, over trees of height at most 35. -/
def Move.queries : Move → ℕ
  | .draw _ counts _ _ => counts.sum + 5
  | .commit .. => 2
  | .query _ _ _ s _ _ => 46 * (s.top + 1) + 1
  | _ => 0
/-- The same for the dearer of two attempts. -/
def queriesOf (ms : Bool → List Move) : ℕ := max ((ms false).map Move.queries).sum ((ms true).map Move.queries).sum
/-- A bound on the hash queries of the client's check (with a link), and of the committer, computed from the programs. -/
def Programs.queries (S : Programs) : ℕ :=
  max (2 * (queriesOf (S.offline · |>.moves) + queriesOf (S.link · |>.moves) + queriesOf S.online) + 328) (41 * S.code.n + 46)
/-- The prover's hash queries for one move. -/
def Move.effort : Move → ℕ
  | .draw work counts _ _ => 2 ^ (work + 9) + counts.sum + 4
  | .commit _ n _ => 41 * n + 2
  | .query .. => 1
  | _ => 0
def effort (ms : List Move) : ℕ := (ms.map Move.effort).sum
def Move.speaks : Move → ℕ | .draw .. | .send .. | .commit .. | .query .. => 1 | _ => 0
/-- The moves that enter the transcript. -/
def spokenIn (ms : List Move) : ℕ := (ms.map Move.speaks).sum
theorem spokenIn_cons (m ms) : spokenIn (m :: ms) = spokenIn ms + m.speaks := Nat.add_comm ..
/-- All moves count, or these behind an open door. -/
def Door.weigh (d : Door) (ms : List Move) : ℕ := if d.lets True then spokenIn ms else ms.length
@[simp] theorem Door.weigh_opened (ms) : Door.opened.weigh ms = spokenIn ms := if_pos (Door.opened_lets.2 trivial)
theorem Door.le_weigh (d : Door) (ms) : spokenIn ms ≤ d.weigh ms := by
  unfold weigh; split; · rfl
  induction ms with | nil => rfl | cons m ms ih => rw [spokenIn_cons]; exact Nat.add_le_add ih (by cases m <;> simp [Move.speaks])
namespace Programs
variable (S : Programs)
def longest : ℕ := max (S.once.door.weigh (S.offline false).moves) (S.batch.door.weigh (S.online false))
/-- The sizes that the error of zero knowledge reads, and the number of trees with salts. -/
def proverSizes : FlashProve.Compiler.ProverSizes := ⟨2 * S.longest + 1, 4 * S.longest + 2, S.longest, S.slots,
  41 * ((S.codeAt false).n + (S.codeAt true).n) + effort (S.offline false).moves + effort (S.offline true).moves + 64, effort (S.online false) + 1⟩
def trees : ℕ := S.longest + S.slots + 2
def works (batch : Bool) (ms : List Move) (bits : ℕ) : Bool := ∀ q ∈ S.tossesOf batch ms, q.1 ≤ bits
/-- A batch has a slot. -/
def small : Bool := 0 < S.slots
/-- No second attempt has a proof of work; or no attempt has one of more than 32 bits. -/
def restful : Bool := S.works false (S.offline true).moves 0 ∧ S.works true (S.online true) 0
def light : Bool := ∀ second, S.works false (S.offline second).moves 32 ∧ S.works true (S.online second) 32
end Programs
end KL
