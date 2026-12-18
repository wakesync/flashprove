-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's messages in a run. -/
import Direct.HonestGrows
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
/-- Names and choices, by the public values so far. -/
abbrev Naming := List (Values ⊕ (ℕ → ℕ)) → List ℕ
/-- The tree under these names and choices. -/
def Tree.fix : Tree → Naming → Tree
  | any next, g => (next (g [])).fix (g <| .inr 0 :: ·)
  | strings n risk next, g => strings n risk fun y => (next y).fix (g <| .inr y :: ·)
  | send a b c d next, g => send a b c d fun i y => (next i y).fix (g <| .inl y :: ·)
  | commit a b c d next, g => commit a b c d fun i y => (next i y).fix (g <| .inl y :: ·)
  | query a b c d e f s next, g => query a b c d e f s fun i y => (next i y).fix (g <| .inl y :: ·)
  | reveal a b c next, g => reveal a b c fun y => (next y).fix (g <| .inl y :: ·)
  | given a next, g => given a fun y => (next y).fix (g <| .inl y :: ·)
  | pick a b next, g => pick a b fun y => (next y).fix (g <| .inl y :: ·)
  | note a next, g => note a (next.fix g) | foretell a b next, g => foretell a b (next.fix g) | ghost a next, g => ghost a (next.fix g)
  | vouch a next, g => vouch a (next.fix g)
  | own a next, g => own a (next.fix g) | toss next, g => toss (next.fix g) | check a next, g => check a (next.fix g)
  | t, _ => t
/-- The circuit's inputs. All other given arrays follow from their facts. -/
def Script.inputs (last : Script) (x : Point) : Values := last.delegated.elim 0 (x.τ ·.2.inputs.head!)
variable [Setting] (x : Point) (inputs : Values) (h : Hid) (id : ℕ) (keys : ℕ → ℕ)
/-- **The array id** in state h along the values of x: the register next, or the word or the answers of committed rows.
The list has the numbers of the arrays to come, and coins go by toss and run.
The keys of long masks count only if one is unfair, and then the attempt is dropped. -/
def Tree.says : Tree → List ℕ → (now run : ℕ) → Mind → (ℕ → Option Rows) → Option Values
  | send shape narrow sealed cover next, i :: is, now, run, m, W =>
    if i ≠ id then (next i ((if sealed then x.hid else x.τ) i)).says is now run m W else match cover with
      | .answers o z => (W o).map (·.answers h z) | .late z => m.lately narrow z (shape.headD 0) (keys · % 2 ^ 42) h
      | _ => clip (tops shape) (narrowed narrow (m.next h))
  | commit n rows narrow veil next, i :: is, now, run, m, W =>
    let w : Rows := ⟨veil, i, n, rows, narrow, fun h => narrowed narrow (m.next h)⟩
    if i ≠ id then (next i (x.hid i)).says is now run (m.set "rows" i w.value) (update W i w) else w.word h Setting.ground
  | query _ _ _ _ _ _ sealed next, i :: is, now, run, m, W => (next i ((if sealed then x.hid else x.τ) i)).says is now run m W
  | ghost f next, is, now, run, m, W => next.says is now run (f m) W
  | toss next, is, now, _, m, W => next.says is (now + 1) 0 m W
  | strings _ _ next, is, now, run, m, W => (next (x.raw (now - 1, run))).says is now (run + 1) m W
  | given fact next, is, now, run, m, W => (next (if fact inputs then inputs else Classical.epsilon fact)).says is now run m W
  | pick i _ next, is, now, run, m, W => (next (x.hid i)).says is now run m W
  | note _ next, is, now, run, m, W | vouch _ next, is, now, run, m, W | foretell _ _ next, is, now, run, m, W | check _ next, is, now, run, m, W
  | own _ next, is, now, run, m, W => next.says is now run m W
  | _, _, _, _, _, _ => none
end Readable.Direct
