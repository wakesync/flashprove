-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MambaRules.lean: the Mamba block's tables and rules. -/
import KL.SpecOnce
namespace KL.Mamba
open Spec Nemotron Nemotron.Axis

variable (B : Batch) (i : ℕ) (stream : Nm)
def cell (key : String) : Nm := ⟨.cell, i, key⟩
def matrix (key : String) (fs : List Var) : Ex := .leaf ⟨.weight, i, key⟩ (each fs)
def known (key : String) (ixs : List (List Var)) : Ex := .leaf ⟨.data, 0, key⟩ (ixs.map .on)
def truth (p : ℕ → ℕ → ℕ → Bool) (l : List ℕ) : ℤ := if p (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) then 1 else 0
/-- In the planner's shapes: a map has its flat source and target. -/
def data : Data := let n := 32 * B.spans; let m := B.spans - 1
  List.map (fun q => (⟨.data, 0, q.1⟩, q.2)) [
    ("mamba/recent", [4 * n - 1, n - 1], truth fun a j _ => j = a % n + a / n - 3), ("mamba/recent_inside", [3, m, 31], truth fun a s t => 3 ≤ 32 * s + t + a),
    ("mamba/last", [n - 1, n - 1], truth fun t j _ => j = t - 1), ("mamba/last_inside", [m, 31], truth fun s t _ => 1 ≤ 32 * s + t),
    ("mamba/less_span", [m, m], truth fun a b _ => a < b), ("mamba/same_span", [m, m], truth fun a b _ => a = b),
    ("mamba/less", [31, 31], truth fun a b _ => a < b), ("mamba/up_to", [31, 31], truth fun a b _ => a ≤ b),
    ("mamba/count_rows", [m, 31], fun l => 32 * l.getD 0 0 + l.getD 1 0), ("mamba/count_spans", [m], fun l => l.getD 0 0), ("mamba/count", [31], fun l => l.getD 0 0)]
def channels : List Var := [group, head, channel]
def heads : List Var := [group, head]
def inputs (l : List Ex) (k : ℕ) : Ex := l.getD k 0

def product (name : String) (fs : List Var) (rows : List Ix) : Ex := .sum d (.leaf stream rows * matrix i name (fs ++ [d]))
/-- The key lies in the row's own request. -/
def recentInside : Ex := if B.packed then 1 - starts B * .upTo 3 fun a => .upTo (3 - a) fun p => .tie (var tap) (num a) * .tie (var pos) (num p) else known "mamba/recent_inside" [[tap], [B.span], [pos]]
def lastInside : Ex := if B.packed then 1 - starts B * .tie (var pos) (num 0) else known "mamba/last_inside" [[B.span], [pos]]
def convolved (name taps bias : String) (fs : List Var) : Ex :=
  .sums [tap, keyspan B, key] (known "mamba/recent" [[tap, B.span, pos], [keyspan B, key]] * recentInside B *
    matrix i taps (fs ++ [tap]) * product i stream name fs (earlier B [d])) + .num (2 ^ 25) * matrix i bias fs
def previous (a : Ex) : Ex := .sums [keyspan B, key] (known "mamba/last" [[B.span, pos], [keyspan B, key]] * lastInside B * a)
def hot (name : String) (digit : Var) : Cell := ⟨cell i name, tok B [group, head, digit]⟩
def ahead (high low : String) : Ex := .sum (markspan B) ((hot B i high (markspan B)).plane 0 * known "mamba/less_span" [[keyspan B], [markspan B]]) +
  (hot B i high (keyspan B)).plane 0 * .sum mark ((hot B i low mark).plane 0 * known "mamba/less" [[key], [mark]])
def past : Ex := known "mamba/less_span" [[keyspan B], [B.span]] + known "mamba/same_span" [[keyspan B], [B.span]] * known "mamba/up_to" [[key], [pos]]
def matched : Ex := .sum state (.leaf (cell i "mamba/bc/out") (tok B [group] ++ [.num 1, .on [state]]) * .leaf (cell i "mamba/bc/out") (earlier B [group] ++ [.num 0, .on [state]]))
def wide (name : String) : Ex := .leaf (cell i name) (tok B channels)
def outName : Nm := cell i "mamba/gate/out"
end KL.Mamba
