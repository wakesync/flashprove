-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldMath.lean: what outside points and tosses make true of a single folded row and of a table that is halved, with the errors. -/
import KL.Math
namespace KL
open Finset Function
open scoped NNRat
def triples (T s : ℕ) : ℕ := s * (s - 1) * (s - T)
/-- The most strays on a line of code words. -/
def strayTop (e e' : ℕ) : ℕ := (e + 1) / (e + 1 - e')
/-- A toss adds cnt rows from lo on, and leaves e places. So many strays may pass, and a share 2 ^ -gap of its coins may spoil the later tosses. -/
structure Lap where
  (lo cnt e pass gap : ℕ)
deriving DecidableEq, Repr
abbrev Code.at (C : Code) (e : ℕ) : Code := { C with e }
def lapsFit (C : Code) : List Lap → Bool
  | [] => C.johnson
  | s :: rest => C.johnson ∧ s.e ≤ C.e ∧ strayTop C.e s.e < s.pass ∧ lapsFit (C.at s.e) rest
def Lap.miss (q : ℕ) (C : Code) (s : Lap) : ℚ≥0 := s.pass / q + (s.cnt * C.line + C.list : ℕ) / q ^ 2
/-- The points are unready with this times the chance that a row vanishes at all of them. -/
def lapsNeed (q : ℕ) (C : Code) : List Lap → ℚ≥0
  | [] => 0
  | s :: rest => (q * (C.at s.e).list : ℕ) ^ 3 / triples (strayTop C.e s.e) s.pass + 2 ^ s.gap * lapsNeed q (C.at s.e) rest

section
variable {F : Type} [Field F] (pt : ℕ → F) {m cnt : ℕ} (z : Fin m → F)
/-- The row w at a point whose powers are X: its columns from skip on, or, if the flag is true, those before. -/
def sided (skip len : ℕ) (X w : ℕ → F) (b : Bool) : F := ∑ c ∈ range len, if decide (c < skip) = b then w c * X c else 0
/-- w fits the answers and the rest, and lies near u. -/
def fitsF (C : Code) (u : ℕ → F) (y : Fin m × Bool → F) (w : ℕ → F) : Prop :=
  (∀ j, y j = sided C.skip C.len (z j.1 ^ ·) w j.2) ∧ ∃ B : Finset ℕ, #B ≤ C.e ∧ ∀ i < C.n, i ∉ B → u i = evalF w C.len (pt i)
def joinF {ι : Type} (k : Fin cnt → F) (b : ι → F) (W : Fin cnt → ι → F) (i : ι) : F := b i + ∑ t, k t * W t i
/-- What fits the fold within e places is the fold of what fits its parts. -/
def splitsF (C : Code) (e : ℕ) (b : ℕ → F) (a : Fin m × Bool → F) (W : Fin cnt → ℕ → F) (Y : Fin cnt → Fin m × Bool → F) (k : Fin cnt → F) : Prop :=
  ∀ w, fitsF pt z (C.at e) (joinF k b W) (joinF k a Y) w →
    ∃ w₀ w₁, fitsF pt z C b a w₀ ∧ (∀ t, fitsF pt z C (W t) (Y t) (w₁ t)) ∧ ∀ c < C.len, w c = joinF k w₀ w₁ c
def Lap.rows (s : Lap) (f : List ℕ → F) (t : Fin s.cnt) (i : ℕ) : F := f [i, s.lo + t]
open Classical in
/-- Whatever the answers, few coins of the next toss fail to split, and few leave the rest unready. -/
def readyF [Fintype F] : Code → (ℕ → F) → List (Lap × (List ℕ → F)) → Prop
  | _, _, [] => True
  | C, b, s :: rest => (∀ a Y, #{k | ¬ splitsF pt z C s.1.e b a (s.1.rows s.2) Y k} ≤ s.1.miss (Fintype.card F) C * Fintype.card F ^ s.1.cnt) ∧
      2 ^ s.1.gap * #{k | ¬ readyF (C.at s.1.e) (joinF k b (s.1.rows s.2)) rest} ≤ Fintype.card F ^ s.1.cnt
end
section
variable {F : Type} [Field F] [Fintype F] (pt : ℕ → F) (z : List ℕ → F) (m : ℕ) (C : Code)
/-- A toss that is done: its coins, and the word, answers, value and rest whose rows it added. -/
structure Lapped (F : Type) where
  (lap : Lap) (k : ℕ → F) (f ans value rest : List ℕ → F)
def Lapped.said {F : Type} (s : Lapped F) (early : Bool) : List ℕ → F := bif early then s.rest else s.ans
def addedF (done : List (Lapped F)) (pick : Lapped F → List ℕ → F) (i : ℕ) : F := (done.map fun s => ∑ t ∈ range s.lap.cnt, s.k t * pick s [i, s.lap.lo + t]).sum
/-- The code after these tosses, the last first. -/
def Code.after (done : List Lap) : Code := C.at (done.head?.elim C.e (·.e))
/-- What fits the fold so far is the fold of the values on the columns that answers read, if there the values are their rows' only members. -/
def unfoldsF (done : List (Lapped F)) : Prop := ∀ w, fitsF pt (fun j : Fin m => z [j]) (C.after (done.map (·.lap))) (addedF done (·.f)) (fun j => addedF done (·.said j.2) j.1) w →
  (∀ s ∈ done, ∀ t < s.lap.cnt, ∃ u, rowF pt u s.f s.ans z (s.lap.lo + t) C) ∧
  ((∀ s ∈ done, ∀ t < s.lap.cnt, ∀ u, rowF pt u s.f s.ans z (s.lap.lo + t) C → C.alike u (s.value [·, s.lap.lo + t])) → C.alike w (addedF done (·.value)))
def lapsF (done : List (Lapped F)) (todo : List (Lap × (List ℕ → F))) : Prop :=
  unfoldsF pt z m C done ∧ readyF pt (fun j : Fin m => z [j]) (C.after (done.map (·.lap))) (addedF done (·.f)) todo
end
def errReady (p g m : ℕ) (C : Code) (laps : List Lap) : ℚ≥0 := slack * lapsNeed p C laps * (((if g = 0 then 1 else 2) * C.len : ℕ) / p) ^ m
def errLap (p : ℕ) (C : Code) (s : Lap) : ℚ≥0 := slack * (s.miss p C + 1 / 2 ^ s.gap)

/-- A line leaves e places, with this slack over Johnson's bound; so many strays may pass. -/
structure Halving where
  (e slack pass : ℕ)
deriving DecidableEq, Repr
/-- The lines of each toss, and its gap as for laps. -/
abbrev Halvings := List (List Halving × ℕ)
abbrev Code.under (C : Code) (s : Halving) : Code := { C with e := s.e, slack := s.slack }
def leftBy (e : ℕ) (l : List Halving) : ℕ := l.foldl (fun _ s => s.e) e
def linesFit (C : Code) (e : ℕ) : List Halving → Bool
  | [] => true
  | s :: rest => (C.under s).johnson ∧ s.e ≤ e ∧ strayTop e s.e < s.pass ∧ linesFit C s.e rest
def linesMiss (C : Code) (l : List Halving) : ℕ := (l.map fun s => s.pass + (C.under s).list).sum
def linesNeed (C : Code) (e : ℕ) : List Halving → ℚ≥0
  | [] => 0
  | s :: rest => ((C.under s).line * (C.under s).list : ℕ) ^ 3 / triples (strayTop e s.e) s.pass + linesNeed C s.e rest
def Halvings.fit (C : Code) (e : ℕ) : Halvings → Bool | [] => true | t :: rest => linesFit C e t.1 ∧ fit C (leftBy e t.1) rest
def Halvings.need (C : Code) (e : ℕ) : Halvings → ℚ≥0 | [] => 0 | t :: rest => linesNeed C e t.1 + 2 ^ t.2 * need C (leftBy e t.1) rest
def Halvings.left (e : ℕ) (plan : Halvings) : ℕ := plan.foldl (leftBy · ·.1) e
def Halvings.bits (plan : Halvings) : ℕ := (plan.map (·.1.length)).sum

namespace Lines
variable {F : Type} [Field F] (X : ℕ → F → F) (pt : ℕ → F) (C : Code) {m : ℕ} (z : Fin m → F)
def enc (w : ℕ → F) (len : ℕ) (v : F) : F := ∑ c ∈ range len, w c * X c v
def line (c : F) (g : ℕ → F) (r : ℕ) : F := (1 - c) * g (2 * r) + c * g (2 * r + 1)
/-- Folds the rows, lowest bit first. -/
def fold (cs : List F) (g : ℕ → F) : ℕ → F := cs.foldl (fun g c => line c g) g
def near (e rows : ℕ) (f w : ℕ → ℕ → F) : Prop := ∃ B : Finset ℕ, #B ≤ e ∧ ∀ i < C.n, i ∉ B → ∀ r < rows, f i r = enc X (w · r) C.len (pt i)
/-- The answers read the columns from skip on. -/
def member (e rows : ℕ) (f : ℕ → ℕ → F) (ans : Fin m → ℕ → F) (w : ℕ → ℕ → F) : Prop := (∀ j, ∀ r < rows, ans j r = sided C.skip C.len (X · (z j)) (w · r) false) ∧ near X pt C e rows f w
/-- A member that fits the answers and, if the flag is true, the rest. -/
def fitting (e rows : ℕ) (f : ℕ → ℕ → F) (ans : Fin m × Bool → ℕ → F) (w : ℕ → ℕ → F) : Prop := (∀ j, ∀ r < rows, ans j r = sided C.skip C.len (X · (z j.1)) (w · r) j.2) ∧ near X pt C e rows f w
/-- A member of the folded table's list within e' is the fold of a member within e. -/
def unfolds (e e' rows : ℕ) (f : ℕ → ℕ → F) (ans : Fin m × Bool → ℕ → F) (ks : List F) : Prop := ∀ w', fitting X pt C z e' rows (fold ks <| f ·) (fold ks <| ans ·) w' →
  ∃ w, fitting X pt C z e (2 ^ ks.length * rows) f ans w ∧ ∀ c < C.len, ∀ r < rows, w' c r = fold ks (w c) r
def tuples (S : Finset F) : ℕ → Finset (List F) | 0 => {[]} | n + 1 => (S ×ˢ tuples S n).map ⟨fun q => q.1 :: q.2, fun _ _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩
open Classical in
/-- Whatever the answers, few coins of the next toss fail to unfold, and few leave the rest unready. -/
def ready (S : Finset F) : ℕ → (ℕ → ℕ → F) → Halvings → Prop
  | _, _, [] => True
  | e, f, t :: rest => (∀ ans, #{ks ∈ tuples S t.1.length | ¬ unfolds X pt C z e (leftBy e t.1) (2 ^ Halvings.bits rest) f ans ks} * #S ≤ linesMiss C t.1 * #S ^ t.1.length) ∧
      2 ^ t.2 * #{ks ∈ tuples S t.1.length | ¬ ready S (leftBy e t.1) (fold ks <| f ·) rest} ≤ #S ^ t.1.length
/-- Rows in the basis are the polynomials of degree under len, one to one. -/
def Spans (len : ℕ) : Prop := (∀ w, ∃ u, ∀ v, enc X w len v = evalF u len v) ∧ (∀ u, ∃ w, ∀ v, enc X w len v = evalF u len v) ∧
  ∀ w w', (∀ v, enc X w len v = enc X w' len v) → ∀ c < len, w c = w' c
end Lines
end KL
