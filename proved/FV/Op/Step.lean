-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The transcript: the meaning of the instructions of op_step.rs. The steps are those of KL.File.Q.run. -/
import FV.Val
import KL.Hash
namespace FV.Op.Step
open FlashProve.Compiler (Bytes TreeShape LeafRule number tagged)
open KL.Hash (blake)
open Quick.Run (L)

def part (proof : Bytes) (first n : ℕ) : Bytes := (proof.drop first).take n
def chain (state : Bytes) (label : String) (data : Bytes) : Bytes := L (KL.File.chain (blake true) state.toByteArray label data.toByteArray)

variable (proof : Bytes)
def pending (t : Transcript) : Bytes := part proof t.first (t.pos - t.first)
def flushed (t : Transcript) : Bytes := if pending proof t = [] then t.state else chain t.state "m" (pending proof t)

def send (n : ℕ) (t : Transcript) : Option Transcript :=
  if t.first ≤ t.pos ∧ t.pos + n ≤ proof.length then some ⟨t.state, t.first, t.pos + n, part proof t.pos n⟩ else none
def commit (t : Transcript) : Option Transcript :=
  if t.pos + 32 ≤ proof.length then some ⟨chain (flushed proof t) "root" (part proof t.pos 32), t.pos + 32, t.pos + 32, part proof t.pos 32⟩ else none
def draw (t : Transcript) : Option Transcript := some ⟨chain (flushed proof t) "drawn" [], t.pos, t.pos, flushed proof t⟩
abbrev Worked (state nonce : Bytes) (bits : ℕ) : Prop :=
  number nonce < 2 ^ (bits + 9) ∧ number (KL.File.hashL (blake true) (tagged 44 (state ++ nonce))) % 2 ^ bits = 0
def work (bits : ℕ) (t : Transcript) : Option Transcript :=
  if t.pos + 8 ≤ proof.length ∧ Worked (flushed proof t) (part proof t.pos 8) bits
  then some ⟨chain (flushed proof t) "c" (part proof t.pos 8), t.pos + 8, t.pos + 8, []⟩ else none
/-- A message of x / 2 bytes if x is even, and otherwise so many bits of work and a draw. -/
def turn (x : ℕ) (t : Transcript) : Option Transcript :=
  if x % 2 = 0 then send proof (x / 2) t else (if x / 2 = 0 then some t else work proof (x / 2) t).bind (draw proof)
def size (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 32
/-- Each turn adds to got. -/
def turns (l : List ℕ) (t : Transcript) : Option Transcript :=
  l.foldlM (fun t x => ((turn proof x t).filter (·.got.length = size x)).map fun u => { u with got := t.got ++ u.got }) t
/-- The first size bytes of the leaf at each place, where found has each leaf once. -/
def columns (places : List ℕ) (size : ℕ) (found : List Bytes) : List Bytes := places.map fun p => (found.getD (places.dedup.idxOf p) []).take size
def query (shape : TreeShape) (root : Bytes) (places : List ℕ) (size : ℕ) (t : Transcript) : Option Transcript :=
  (KL.File.opening (blake true) proof.toByteArray shape root.toByteArray places.dedup t.pos).bind fun q =>
    if ∀ c ∈ columns places size (q.1.map L), c.length = size then some ⟨flushed proof t, q.2, q.2, (columns places size (q.1.map L)).flatten⟩ else none
def zero (table : ℕ → Z) (n : ℕ) (t : Transcript) : Option Transcript := if ∀ i < n, table i = 0 then some { t with got := [] } else none

def rule (kind n : ℕ) : LeafRule := if kind = 0 then .whole else if kind = 1 then .parts n else .salted n (kind = 3)
/-- Argument 0 is the transcript, and argument 1 the proof. -/
def next (code : ℕ) (x : ℕ → Val) (l : List ℕ) : Transcript → Option Transcript := let w := (l.getD · 0)
  if code = 2 then fun t => turns (x 1).bytes l { t with got := [] }
  else if code = 5 then commit (x 1).bytes
  else if code = 6 then query (x 1).bytes ⟨w 0, w 1, rule (w 2) (w 3), w 4 = 1⟩ (x 2).bytes ((List.range (w 5)).map (x 3).nat) (w 6)
  else zero (x 2).f (w 0)

/-- 0 begins at a state and a position, and 1 ends. -/
def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val :=
  if code = 0 then .transcript ⟨(x.getD 0 .none).bytes, (x.getD 1 .none).nat 0, (x.getD 1 .none).nat 0, []⟩
  else match x.getD 0 .none with
    | .transcript t => if code = 1 then .transcript { t with got := [] } else (next code (x.getD · .none) w t).elim .none .transcript
    | _ => .none
end FV.Op.Step
