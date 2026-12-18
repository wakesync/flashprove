-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A client's own leaves: the meaning of the instructions of op_client.rs. -/
import FV.Op.Noise
namespace FV.Op.Client
open KL.Ends

/-- Entry t of the leaf token, next, judged, end or closing. -/
def entry (r : Request) (question marked key t : ℕ) : ℕ :=
  if key = 0 then r.token t else if key = 1 then r.token (t + 1)
  else if key = 2 then (if r.promptLength - 1 ≤ t ∧ t < r.length - 1 then 1 else 0)
  else if key = 3 then (if t = r.length - 2 then r.E else 0)
  else if t = r.length + question - 1 then (if marked = 1 ∧ r.piece then 3 else 1) else 0

/-- The same for a request that begins at row 32 (slot mod spans). The words are the rows, spans, question, marked and key. -/
def shifted (slot : ℕ) (r : Request) (w : List ℕ) (t : ℕ) : ℕ :=
  if 32 * (slot % w.getD 1 0) ≤ t then entry r (w.getD 2 0) (w.getD 3 0) (w.getD 4 0) (t - 32 * (slot % w.getD 1 0)) else 0

def Words (prompt output : List ℕ) (classes : ℕ) : Prop := prompt.headD 0 < classes ∧ 10 < prompt.length ∧ 0 < output.length ∧
  prompt.length + output.length < 2 ^ 32 ∧ (∀ x ∈ prompt, x < 2 ^ 32) ∧ ∀ x ∈ output, x < 2 ^ 32
/-- start is 0, or one more than the token with which texts begin. -/
def Text (prompt output : List ℕ) (vocabulary start : ℕ) : Prop := prompt.getD 9 0 ≤ 320 ∧ (start = 0 ∨ prompt.getD 10 0 + 1 = start) ∧
  (∀ x ∈ prompt.drop 10, x < vocabulary) ∧ ∀ x ∈ output, x < vocabulary
/-- The words are the classes, vocabulary, start, the longest text, spans, the rows that a text may reach, and the number of clients' slots. -/
def Valid (slot : ℕ) (prompt output w : List ℕ) : Prop := Words prompt output (w.getD 0 0) ∧ Text prompt output (w.getD 1 0) (w.getD 2 0) ∧
  (request prompt output).length ≤ w.getD 3 0 ∧ 32 * (slot % w.getD 4 0) + (request prompt output).length ≤ w.getD 5 0 ∧ slot < w.getD 6 0

open Classical in
noncomputable def ofRequest (code slot : ℕ) (prompt output w : List ℕ) : Val :=
  if code = 2 then .table .F (w.getD 0 0) fun i => if i = slot then 1 else 0
  else if code = 3 then .prime [if Valid slot prompt output w then 0 else 1]
  else if code = 4 then .prime [((request prompt output).G : Z)]
  else if code = 5 then .prime [((request prompt output).K : Z)]
  else if code = 7 then .numbers [slot / w.getD 0 0]
  else if code = 8 then .ofBytes [.ofNat slot]
  else .table .F (w.getD 0 0) fun t => (shifted slot (request prompt output) w t : Z)

/-- The first place under n at which all these tables are 0, if there is one. -/
noncomputable def first (x : List Val) (n : ℕ) : Val := .numbers ((List.range n).find? fun v => x.all (·.f v = 0)).toList

/-- But for first, the arguments begin with the slot, the prompt's words and the output, as numbers. -/
noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val :=
  if code = 0 then Noise.eval x w else if code = 1 then first x (w.getD 0 0)
  else ofRequest code ((x.getD 0 .none).nat 0) (x.getD 1 .none).nats (x.getD 2 .none).nats w
end FV.Op.Client
