-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaFill.lean: the honest values of a layer's tables and tensors, and that stream and attention meet their rules. -/
import KL.LlamaValid
import KL.LlamaForced
namespace KL.Llama
open Finset Function Spec Ints
open Nemotron (Filled Stored tok row each Axis.tile Axis.key Axis.keyspan row_eq)

abbrev Tables := List (String × (List ℕ → List (ℕ × ℤ)))
abbrev Stores := List (String × (List ℕ → ℤ))
def Made (W : World) (i : ℕ) (ts : Tables) (ss : Stores) : Prop := (∀ q ∈ ts, ∀ l, Laid W ⟨.cell, i, q.1⟩ l (q.2 l)) ∧ ∀ q ∈ ss, ∀ l, Keeps W i q.1 l (q.2 l)
theorem made (i) (ts : Tables) (ss : Stores) {keys} (h : ts.map (·.1) ++ ss.map (·.1) = keys) (hn : keys.Nodup := by decide) : Fills (KeyedAt i keys) (Made · i ts ss) :=
  h ▸ (Nemotron.fills_all ts ss (h ▸ hn)).imp fun _ p => ⟨fun q m => laid_at (p.1 q m), p.2⟩
section
variable (B : Batch) (i : ℕ) (w : Layer) (V : ℕ → ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℕ → Row) (L : Starts)
def streamTables : Tables := [("outer/length", fun | [a, s, t] => (outer i).rootFields w (V a s t) | _ => []), ("outer/scale", fun | [a, s, t] => (outer i).scaleFields w (V a s t) | _ => []),
  ("stream/rest", fun | [a, s, t, c] => (outer i).restFields w (V a s t) c | _ => []), ("stream", fun | [a, s, t, c] => [(14, (outer i).code w (V a s t) c)] | _ => [])]
def streamStores : Stores := [("carry", fun | [a, s, t] => ((outer i).row w (V a s t)).carry | _ => 0), ("stream/x", fun | [a, s, t, c] => sixteenths ((outer i).code w (V a s t) c) | _ => 0),
  ("stream/features", fun | [a, s, t, j, c] => codeFinest.feature ((outer i).code w (V a s t) c / 8) j | _ => 0), ("head/input", fun | [a, s, t, c] => (sixteenths ((outer i).code w (V a s t) c) + 3) / 8 | _ => 0)]
/-! X a s o is the stream of the request that starts at the row o. -/
variable [Dial]
def scoreAt (a s t r g h : ℕ) : ℤ := cross w (X a s (B.start L a s t)) (t - B.start L a s t) (X a s (B.start L a s r)) (r - B.start L a s r) g h
variable [Reach]
open Reach (more)
def either {α : Type} (x : α) (f : Ten.Soft → α) : α := Dial.cells.elim x fun c => f (soft c (topBits i))
def gapAt (a s u p g h j : ℕ) : ℤ := let t := 32 * tileRow u + p; let r := 32 * tileColumn u + j
  either i (gap i) (·.gap) (score w (X a s (B.start L a s t)) (t - B.start L a s t) g h) t (B.start L a s t) r (scoreAt B w X L a s t r g h)
def headTables : Tables := [
  ("queries", fun | [a, s, t, g, h, p, c] => [(turnBits, (w "words/q" [g, h, c] * rotated w (t - B.start L a s t) (fun p => sums w (X a s (B.start L a s t)) "q" (t - B.start L a s t) [g, h, p, c]) p c + 2 ^ (turnBits - 1)) % 2 ^ turnBits)] | _ => []),
  ("keys", fun | [a, s, t, h, p, c] => keyFields turnBits (w "words/k" [h, c] * rotated w (t - B.start L a s t) (fun p => opened w (X a s (B.start L a s t)) "k" (t - B.start L a s t) [h, p, c]) p c) (opened w (X a s (B.start L a s t)) "v" (t - B.start L a s t) [h, p, c]) | _ => []),
  ("scores", fun | [a, s, u, p, g, h, j] => either i (fun x => (expAt i).fields (x + -1) []) (·.fields) (gapAt B i w X L a s u p g h j) | _ => []),
  ("heads", fun | [a, s, t, g, h] => either i (headFields i · · ·) (·.headFields) (w "words/o" [g, h]) (score w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (t - B.start L a s t) B | _ => []),
  ("o/rest", fun | [a, s, t, g, h, p, c] => [(40 + more, (either i averaged (·.averaged) (w "words/o" [g, h]) (score w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) + 2 ^ (39 + more)) % 2 ^ (40 + more))] | _ => []),
  ("o", fun | [a, s, t, g, h, p, c] => [(16, attended (w "words/o" [g, h]) (score w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) + 2 ^ 15)] | _ => [])]
def headStores : Stores := [("q/sum", fun | [a, s, t, g, h, p, c] => sums w (X a s (B.start L a s t)) "q" (t - B.start L a s t) [g, h, p, c] | _ => 0), ("k/sum", fun | [a, s, t, h, p, c] => opened w (X a s (B.start L a s t)) "k" (t - B.start L a s t) [h, p, c] | _ => 0),
  ("q", fun | [a, s, t, g, h, p, c] => query w (X a s (B.start L a s t)) (t - B.start L a s t) g h p c | _ => 0), ("k", fun | [a, s, t, h, p, c] => key w (X a s (B.start L a s t)) (t - B.start L a s t) h p c | _ => 0), ("v", fun | [a, s, t, h, p, c] => value w (X a s (B.start L a s t)) (t - B.start L a s t) h p c | _ => 0),
  ("coarse", fun | [a, s, u, p, g, h, j] => either i (exp.value coarse) (·.step) (gapAt B i w X L a s u p g h j) | _ => 0), ("fine", fun | [a, s, u, p, g, h, j] => either i (exp.value fine) (·.factor) (gapAt B i w X L a s u p g h j) | _ => 0),
  ("at_top", fun | [a, s, u, p, g, h, j] => if gapAt B i w X L a s u p g h j = 0 then 1 else 0 | _ => 0), ("P", fun | [a, s, u, p, g, h, j] => either i power (·.weight) (gapAt B i w X L a s u p g h j) | _ => 0),
  ("mix", fun | [a, s, t, g, h, p, c] => either i mix (·.mix) (score w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) | _ => 0),
  ("o/value", fun | [a, s, t, g, h, p, c] => attended (w "words/o" [g, h]) (score w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) - 128 | _ => 0)]
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {Z : Sizes} {w : Layer} {V : ℕ → ℕ → ℕ → ℕ → ℤ} {n : ℕ}
/-- The world holds these rows of the stream. -/
def Streams (W : World) (i n : ℕ) (X : ℕ → ℕ → ℕ → Row) : Prop := ∀ a s, ∀ t < n, W ⟨.cell, i, "carry"⟩ [a, s, t] = (X a s t).carry ∧ ∀ c, W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = sixteenths ((X a s t).code c) ∧
  ∀ j < codeFinest.length, W ⟨.cell, i, "stream/features"⟩ [a, s, t, j, c] = codeFinest.feature ((X a s t).code c / 8) j
end KL.Llama
