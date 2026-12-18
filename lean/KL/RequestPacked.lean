-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestPacked.lean: a client's own numbers when requests share slots (spec/ENDS.md, section 5). -/
import KL.Request
namespace KL.Ends
/-- Number i begins at row 32 (i mod spans). If the slot ends too early, G is -1, which no score adds up to. -/
def Request.ownAt (r : Request) (Z : Terms) (spans i : ℕ) (key : String) (l : List ℕ) : ℤ := let o := 32 * (i % spans)
  if key = "G" ∧ ¬r.Valid { Z with rows := Z.rows - o } then -1 else if key = "number" ∨ l = [] then r.own Z i key l
  else if o ≤ l.headD 0 then r.own Z i key ((l.headD 0 - o) :: l.tail) else 0
/-- The same, with the text in an array. -/
def Request.ownFrom (r : Request) (a : Array ℕ) (Z : Terms) (spans i : ℕ) (key : String) (l : List ℕ) : ℤ := let o := 32 * (i % spans); let t := l.headD 0 - o
  if l = [] ∨ l.headD 0 < o then r.ownAt Z spans i key l else if key = "token" then a.getD t 0 else if key = "next" then a.getD (t + 1) 0
  else if key = "judged" then (if r.promptLength - 1 ≤ t ∧ t < a.size - 1 then 1 else 0) else if key = "end" then (if t = a.size - 2 then r.E else 0)
  else if key = "closing" then (if t = a.size + Z.question - 1 then r.closer Z.toManner else 0) else r.ownAt Z spans i key l
theorem Request.ownFrom_eq (r : Request) : r.ownFrom r.text.toArray = r.ownAt := by
  funext Z spans i key l; unfold ownFrom; dsimp only
  split_ifs <;> first | rfl | (subst key; simp_all [ownAt, own, token, length, not_lt.1 (not_or.1 ‹_›).2])
/-- With no spans, the first entry of room is the number of clients, and whoever comes later stands at number 0. -/
def seated (spans : ℕ) (room : Array ℕ) (i : ℕ) : ℕ × ℕ := if spans = 0 ∧ room ≠ #[] then (1, if room[0]! ≤ i then 0 else i) else (spans, i)
/-- The same, and G is -1 if number i has room for too few rows, or is no client's. -/
def Request.ownIn (r : Request) (Z : Terms) (spans : ℕ) (room : Array ℕ) (i : ℕ) (key : String) (l : List ℕ) : ℤ :=
  if key = "G" ∧ (if spans = 0 ∧ room ≠ #[] then room[0]! ≤ i else room[i]?.any (¬r.Valid { Z with rows := · })) then -1 else r.ownAt Z (seated spans room i).1 (seated spans room i).2 key l
@[simp] theorem seated_one (room i) : seated 1 room i = (1, i) := if_neg (by simp)
theorem Request.ownIn_empty (r : Request) (Z spans) : r.ownIn Z spans #[] = r.ownAt Z spans := by funext i key l; simp [ownIn, seated]
def Terms.packedInputs {F : Type} [IntCast F] (Z : Terms) (spans : ℕ) (room : Array ℕ) (ids : List ℕ) (prompt reply : List ℕ) : Option (ℕ → Leaves F) :=
  let r := request prompt reply; if r.Valid Z then some fun i => Z.leaves ids (r.ownIn Z spans room i) else none
theorem Terms.packed_one {F : Type} [IntCast F] (Z : Terms) (ids prompt reply) : Z.packedInputs (F := F) 1 #[] ids prompt reply = Z.inputs ids prompt reply := by
  refine if_ctx_congr .rfl (fun h => congrArg some (funext fun i => congrArg _ (funext fun key => funext fun l => ?_))) fun _ => rfl
  cases l <;> simp [Request.ownIn, Request.ownAt, Nat.mod_one, h]
end KL.Ends
