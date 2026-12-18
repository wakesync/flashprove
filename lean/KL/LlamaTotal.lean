-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaTotal.lean: the frame llama-5120 is total on valid weights. -/
import KL.LlamaFill
import KL.LlamaPass
namespace KL.Llama
open Finset Function Spec Ints
open Nemotron (tok row each)
section
variable (i : ℕ) (w : Layer) (V n : ℕ → ℕ → ℕ → ℕ → ℤ) (name : String) (under : ℕ → ℕ → ℕ → List ℕ)
def best (V : ℕ → ℤ) : ℕ := first (logit w (inner.code w V)) 127
def topLogit (V : ℕ → ℤ) : ℤ := largest (logit w (inner.code w V)) 127
def innerTables : Tables := [("inner/length", fun | [a, s, t] => inner.rootFields w (V a s t) | _ => []), ("inner/scale", fun | [a, s, t] => inner.scaleFields w (V a s t) | _ => []),
  ("inner", fun | [a, s, t, c] => inner.innerFields w (V a s t) (sigmoid.value share (topLogit w (V a s t))) c | _ => []),
  ("share", fun | [a, s, t] => sigmoidAt.fields (topLogit w (V a s t) + 2147483648) [] | _ => []),
  ("choice", fun | [a, s, t, E] => [(48, 128 * (topLogit w (V a s t) - logit w (inner.code w (V a s t)) E) + E - best w (V a s t)), (1, if E = best w (V a s t) then 1 else 0)] | _ => [])]
def innerStores : Stores := [("middle", fun | [a, s, t, c] => V a s t c | _ => 0), ("inner/x", fun | [a, s, t, c] => sixteenths (inner.code w (V a s t) c) | _ => 0),
  ("inner/features", fun | [a, s, t, j, c] => codeFine.feature (inner.code w (V a s t) c / 8) j | _ => 0), ("routed/features", fun | [a, s, t, j, c] => codeFine.feature (shared w (inner.code w (V a s t)) c) j | _ => 0),
  ("end", fun | [a, s, t, c] => ending w i (V a s t) c | _ => 0)]
def sumAt (key : String) (a s t g j : ℕ) : ℤ := line codeFine (n a s t) fun k => w (name ++ key) (under a s t ++ g :: j :: k)
def halfTables : Tables := [(name ++ "neurons", fun | [a, s, t, g, j] => neuronFields w name g (sumAt w n name under "gate" a s t g j) (sumAt w n name under "up" a s t g j) | _ => [])]
def halfStores : Stores := let G := sumAt w n name under "gate"; let U := sumAt w n name under "up"
  [(name ++ "gate_sums", fun | [a, s, t, g, j] => G a s t g j | _ => 0), (name ++ "u", fun | [a, s, t, g, j] => U a s t g j | _ => 0),
   (name ++ "a", fun | [a, s, t, g, j] => siluForm w name g (scaled w name g (G a s t g j)) 0 | _ => 0), (name ++ "b", fun | [a, s, t, g, j] => siluForm w name g (scaled w name g (G a s t g j)) 1 | _ => 0),
   (name ++ "s", fun | [a, s, t, g, j] => silu w name g (scaled w name g (G a s t g j)) | _ => 0), (name ++ "h", fun | [a, s, t, g, j] => neuron w name g (G a s t g j) (U a s t g j) | _ => 0)]
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {Z : Sizes} {w : Layer} {V n : ℕ → ℕ → ℕ → ℕ → ℤ}
theorem entry_le {N : Ints.Norm} {V} (h : N.Fits w V) (hr : N.root ≤ 126) {c} (hc : c < N.width) : |V c| ≤ 2 ^ 126 := by
  have q := single_le_sum (f := fun c => V c * V c) (fun _ _ => mul_self_nonneg _) (mem_range.2 hc)
  have r := Norm.sqrt_is (q := N.squares w V) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) h.1)
  exact (abs_le_of_sq_le_sq (b := (N.squares w V).sqrt + 1) (by have := h.1; unfold Norm.squares at *; linarith) (by omega)).trans ((le_max_left ..).trans (h.2.2.1.le.trans (two_pow_le hr)))
section
variable [Reach] [Dial] [Dial.Sound] (S : Sound w i Z) (hw : W.weights i = w) (H : Here B a s t e)
include S hw H
omit S hw H

def halfKeys (name : String) : List String := ["neurons", "gate_sums", "u", "a", "b", "s", "h"].map (name ++ ·)
def streamKeys := ["outer/length", "outer/scale", "stream/rest", "stream", "carry", "stream/x", "stream/features", "head/input"]
def headKeys := ["queries", "keys", "scores", "heads", "o/rest", "o", "q/sum", "k/sum", "q", "k", "v", "coarse", "fine", "at_top", "P", "mix", "o/value"]
def innerKeys := ["inner/length", "inner/scale", "inner", "share", "choice", "middle", "inner/x", "inner/features", "routed/features", "end"]
def layerKeys : List String := streamKeys ++ (headKeys ++ (innerKeys ++ (halfKeys "" ++ halfKeys "routed_")))
def promised (B : Batch) (i : ℕ) : Rules := ⟨[], [], honest ⟨.cell, i, "q"⟩ (tok B [gA, hA, pA, cA]) 15 :: honest ⟨.cell, i, "k"⟩ (tok B [hA, pA, cA]) 15 ::
  (halves i).map (fun name => honest ⟨.cell, i, name ++ "h"⟩ (tok B [group i, member]) 23)⟩
def honest : Body.Honest := ⟨body.Format, layerKeys, onceKeys, fun B => .all ((List.range 48).map fun i => promised B (i + 1)), 27720⟩
/-- The input of the norm that ends layer i. -/
def last (T : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => ending (T (i + 1)) (i + 1) (middle (T (i + 1)) (stream T u i) t)
end
end KL.Llama
