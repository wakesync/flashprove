-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTurns.lean: a frame has no free tables of positions (functions/menu/ranges.py). -/
import KL.Menu
import KL.Broad
namespace KL.Menu
open Spec Nemotron
open Ints (round weight pow2)
open Llama (cA)
open Wide (yA apart keysApart)

/-! ## The families of tables -/
/-- A product of complex numbers, rounded by k bits. -/
def spin (k : ℕ) (a b : ℤ × ℤ) : ℤ × ℤ := (round (a.1 * b.1 - a.2 * b.2) k, round (a.1 * b.2 + a.2 * b.1) k)
/-- Powers of z, in units of 2 ^ -46. -/
def powers (z : ℤ × ℤ) : ℕ → ℤ × ℤ | 0 => (2 ^ 46, 0) | u + 1 => spin 46 (powers z u) z
/-- The turn at the start of each span of 32 positions, times a. -/
def starts (a : ℤ) (z : ℤ × ℤ) : ℕ → ℤ × ℤ | 0 => (a, 0) | s + 1 => spin 46 (starts a z s) (powers z 32)
/-- Cosine and sine at the position t, for the turn z and the amplitude a / 2 ^ 31. -/
def turnAt (a : ℤ) (z : ℤ × ℤ) (t : ℕ) : ℤ × ℤ := spin 77 (starts a z (t / 32)) (powers z (t % 32))
/-- A pair of coordinates is silent, or turns by one angle at each position, at an amplitude from 512. -/
def Turns (n : ℕ) (x : ℕ → ℤ × ℤ) : Prop := (∀ t < n, x t = 0) ∨ ∃ a z, (2 ^ 40 ≤ a ∧ a < 2 ^ 46) ∧ |z.1 ^ 2 + z.2 ^ 2 - 2 ^ 92| ≤ 2 ^ 48 ∧ ∀ t < n, x t = turnAt a z t
/-- What a key outside the window loses. -/
def beyond : ℤ := 11456042155
/-- The table reads the distance 32 d + e - 32, and is a step at some length from the least. -/
def Window (least spans : ℕ) (x : ℕ → ℕ → ℤ) : Prop := ∃ n, least ≤ n ∧ ∀ d < spans, ∀ e < 64, x d e = if 32 + n ≤ 32 * d + e then beyond else 0

/-! ## The rules -/
variable [Reach]
@[simps] def anySpan : Var := ⟨Reach.spans - 1, 2⟩
@[simps] def spanBefore : Var := ⟨Reach.spans - 2, 182⟩
@[simps] def placeBefore : Var := ⟨30, 183⟩
@[simps] def keyBefore : Var := ⟨62, 184⟩
@[simps] def keyLow : Var := ⟨31, 185⟩
def ahead (k : ℕ) (u v : Var) (x : Ex) : Ex := .sum v (.tie (var v) (shift k u) * x)
section
variable (h : String) (on : List Var)
def both' (key : String) (ixs : List Ix) : Ex × Ex := (weight 0 (h ++ "words/" ++ key ++ "cos") (ixs ++ each on), weight 0 (h ++ "words/" ++ key ++ "sin") (ixs ++ each on))
/-- c is a times b, rounded by k bits. -/
def spun (key : String) (us : List Var) (n k : ℕ) (a b c : Ex × Ex) : List Room := let rest (x y : Ex) := pow2 (7 * n - k) * (x + pow2 (k - 1) - pow2 k * y)
  [⟨h ++ key ++ "/cos", us ++ on, n, rest (a.1 * b.1 - a.2 * b.2) c.1⟩, ⟨h ++ key ++ "/sin", us ++ on, n, rest (a.1 * b.2 + a.2 * b.1) c.2⟩]
def turnRooms : List Room := let B x := both' h on "within_" [x]; let A x := both' h on "span_" [x]; let z := B (.num 1); let b := (B (.num 0)).1; let S := both' h on "step_" []
  let next (u v : Var) (x : Ex × Ex) := (ahead 1 u v x.1, ahead 1 u v x.2)
  [⟨h ++ "turns/loud", on, 8, pow2 6 * (A (.num 0)).1 - b⟩, ⟨h ++ "turns/unit", on, 7, z.1 * z.1 + z.2 * z.2 - b * b + pow2 48⟩] ++
  spun h on "turns/within" [placeBefore] 7 46 (B (.on [placeBefore])) z (next placeBefore pos (B (.on [pos]))) ++ spun h on "turns/step" [] 7 46 (B (.num 31)) z S ++
  spun h on "turns/span" [spanBefore] 7 46 (A (.on [spanBefore])) S (next spanBefore anySpan (A (.on [anySpan]))) ++ spun h on "turns/table" [anySpan, pos] 11 77 (A (.on [anySpan])) (B (.on [pos])) (both' h on "" [.on [anySpan, pos]])
def turnRanges : List Range := [("within_", [pos], 47), ("step_", [], 47), ("span_", [anySpan], 46)].flatMap fun q => ["cos", "sin"].map fun k => ⟨h ++ "words/" ++ q.1 ++ k, q.2.1 ++ on, -2 ^ q.2.2, 2 ^ q.2.2 - 1, 0⟩
def turning : Rules := let B := both' h on "within_" [.num 0]
  .all ({zero := [B.1 * (B.1 - pow2 46), B.2, (both' h on "span_" [.num 0]).2]} :: ((turnRanges h on).map (·.rules 0) ++ (turnRooms h on).map (·.rules 0)))
end
def windowed (least i : ℕ) : Rules := let x a b := weight i "wide/words/far" [a, b]; let d := apart Reach.spans; let at' u v := x (.on [u]) (.on [v])
  {zero := [at' d keysApart * (.num beyond - at' d keysApart), at' d keyBefore * (.num beyond - ahead 1 keyBefore keysApart (at' d keysApart)),
    ahead 1 spanBefore d (at' d keyLow) - ahead 32 keyLow keysApart (at' spanBefore keysApart), x (.num ((least - 1) / 32)) (.num (32 + (least - 1) % 32))]}
omit [Reach] in
abbrev broadPairs : List Var := [Broad.angles, yA, cA]
variable [Depth]
def shortest : ℕ := min Depth.least (32 * Reach.spans)
def positionKeys : List String := if Depth.fixed then ((if Depth.ints then turnRooms "" [cA] else []) ++ if Depth.broad ∨ Depth.far then turnRooms "wide/" broadPairs else []).map (·.key) else []
def positions : Rules := if Depth.fixed then .all ((if Depth.ints then [turning "" [cA]] else []) ++ if Depth.broad then turning "wide/" broadPairs :: (List.range layers).map fun i => windowed shortest (i + 1) else if Depth.far then [turning "wide/" broadPairs] else []) else {}
/-- **No table of positions is free**: the angles of ints, the two tables of wide, and wide's windows, in the families that the class has. -/
def Placed (w : Tensors) : Prop := let n := 32 * Reach.spans
  (Depth.ints → ∀ c < 64, Turns n fun t => (w 0 "words/cos" [t, c], w 0 "words/sin" [t, c])) ∧ (Depth.broad → ∀ a < 2, ∀ y < 2, ∀ c < 64, Turns n fun t => (w 0 "wide/words/cos" [t, a, y, c], w 0 "wide/words/sin" [t, a, y, c])) ∧
  (Depth.broad → ∀ i < layers, Window shortest Reach.spans fun d e => w (i + 1) "wide/words/far" [d, e])
end KL.Menu
