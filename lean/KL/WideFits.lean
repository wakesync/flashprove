-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WideFits.lean: the wide frame's honest tables, if a text's numbers fit their planes. -/
import KL.WideFillRanks
namespace KL.Wide
open Finset Function Spec Ints
open Nemotron hiding Layer Row cell
open Llama (gA pA cA member shares code_bits)
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ}

theorem fills_rows {ts : ℕ → ℕ → ℕ → List (String × (List ℕ → List (ℕ × ℤ)))} {ss : ℕ → ℕ → ℕ → List (String × (List ℕ → ℤ))} {k k' : List String}
    (h : ∀ a s t, (ts a s t).map (·.1) = k ∧ (ss a s t).map (·.1) = k') (n : (k ++ k').Nodup) : Fills (KeyedAt i (k ++ k')) fun W => ∀ a s t,
      (∀ q ∈ ts a s t, ∀ l, Laid W ⟨.cell, i, q.1⟩ (a :: s :: t :: l) (q.2 l)) ∧ ∀ q ∈ ss a s t, ∀ l, Keeps W i q.1 (a :: s :: t :: l) (q.2 l) := by
  have look {α : Type} (l : List (String × α)) (n : (l.map (·.1)).Nodup) (q) (m : q ∈ l) : l.lookup q.1 = some q.2 := by
    induction l with
    | nil => cases m
    | cons p l ih =>
      rcases List.mem_cons.1 m with rfl | m
      · simp [List.lookup]
      · rw [List.lookup, beq_false_of_ne fun x => (List.nodup_cons.1 n).1 (List.mem_map.2 ⟨q, m, x⟩)]; exact ih n.of_cons m
  have := fills_all (i := i) (k.map fun x => (x, fun l => ((ts (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)).lookup x).getD default (l.drop 3)))
    (k'.map fun x => (x, fun l => ((ss (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)).lookup x).getD default (l.drop 3))) (by simpa [comp_def] using n)
  simp only [List.map_map, comp_def, List.map_id', List.forall_mem_map] at this
  refine this.imp fun W p a s t => ⟨fun q m l => ?_, fun q m l => ?_⟩
  · simpa [look _ ((h a s t).1 ▸ n.of_append_left) q m] using laid_at (p.1 q.1 ((h a s t).1 ▸ List.mem_map_of_mem m)) (a :: s :: t :: l)
  · simpa [Keeps, look _ ((h a s t).2 ▸ n.of_append_right) q m] using p.2 q.1 ((h a s t).2 ▸ List.mem_map_of_mem m) (a :: s :: t :: l)

section
variable (w pool : Layer) (X : ℕ → Row) (B i t) (G : List ℕ → ℤ)
abbrev coded : ℕ → ℤ := inner.code w (middle w X t)
def extra (n : ℕ) : ℤ := (if n = 80 then 1 else 0) * squared (output w X "second_o" t) + (if n = 81 then 1 else 0) * squared (second w pool (coded t w X))
def radicand (n : ℕ) : ℤ := squares w X "q" t n + squares w X "k" t n + extra t w pool X n + w "words/norms" [0, n]
/-- A layer's numbers on the row t fit their planes. -/
structure Fits : Prop where
  factors : ∀ n < 82, (0 ≤ radicand t w pool X n ∧ (radicand t w pool X n).sqrt < 2 ^ 51) ∧ 0 ≤ factor w X t n (extra t w pool X n) ∧ factor w X t n (extra t w pool X n) < 2 ^ 20
  heads : ∀ g h y p c, Head g h y p c → |turned w X "q" 0 t g h y p c| ≤ 2 ^ 15 ∧ |turned w X "k" 40 t g h y p c| ≤ 2 ^ 15 ∧ |sums w X "v" t [g, h, y, p, c]| ≤ 8200000 ∧
    0 ≤ w "words/o" [g, h, y] ∧ w "words/o" [g, h, y] + 4236247040 < 32767 * 2 ^ 26
  inner : inner.Fits w (middle w X t)
  ranks : Ranks w (logit w (coded t w X))
  neurons : ∀ b < 18, ∀ g < 8, ∀ j < 128, |scaled w "" (8 * b + g) (both w pool (coded t w X) "gate" b g j)| < 2 ^ 27 ∧ |hidden w pool (coded t w X) b g j| ≤ 2 ^ 23
def five {α} (f : ℕ → ℕ → ℕ → ℕ → ℕ → α) (l : List ℕ) : α := f (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0)
/-- A query on a key that may be another text's, at any distance. -/
def cross (X' : ℕ → Row) (r d d' g h y : ℕ) : ℤ := ∑ z ∈ range 2, w "words/join" [h, y, z] * ∑ p ∈ range 2, ∑ c ∈ range 64, turned w X "q" 0 t g h z p c * turned w X' "k" 40 r g h z p c - w "words/far" [d, d']
def onNeuron {α} (f : ℕ → ℤ → ℤ → α) : List ℕ → α := five fun n j _ _ _ => f n (both w pool (coded t w X) "gate" (n / 8) (n % 8) j) (both w pool (coded t w X) "up" (n / 8) (n % 8) j)
def bodyTables : List (String × (List ℕ → List (ℕ × ℤ))) := [
  ("norms", five fun n _ _ _ _ => let q := radicand t w pool X n; (51, q.sqrt) :: (52, q - q.sqrt * q.sqrt) :: (52, 2 * q.sqrt - (q - q.sqrt * q.sqrt)) :: divided 20 51 (w "words/norms" [1, n]) (q.sqrt + 1)),
  ("queries", five fun g h y p c => [(31, (rotated w X "q" 0 t g h y p c + 2 ^ (31 - 1)) % 2 ^ 31)]), ("keys", five fun g h y p c => keyFields 31 (rotated w X "k" 40 t g h y p c) (sums w X "v" t [g, h, y, p, c])),
  ("heads", five fun g h y _ _ => headFields i (w "words/o" [g, h, y]) (score w X t g h y) t B), ("scores", fun l => (expAt i).fields (G l + -1) []),
  ("o/rest", five fun g h y p c => [(40, (averaged (w "words/o" [g, h, y]) (score w X t g h y) (value w X · g h y p c) t + 2 ^ 39) % 2 ^ 40)]),
  ("o", five fun g h y p c => [(16, attend (w "words/o" [g, h, y]) (score w X t g h y) (value w X · g h y p c) t + 2 ^ 15)]),
  ("inner/length", fun _ => inner.rootFields w (middle w X t)), ("inner/scale", fun _ => inner.scaleFields w (middle w X t)),
  ("inner", fun l => inner.innerFields w (middle w X t) (sigmoid.value share (largest (logit w (coded t w X)) 255)) (l.getD 0 0)), ("neurons", onNeuron t w pool X (neuronFields w ""))] ++ routerTables w (logit w (coded t w X))
def bodyStores : List (String × (List ℕ → ℤ)) := let one (f : ℕ → ℤ) (l : List ℕ) := f (l.getD 0 0); let code := coded t w X; [
  ("q/sum", sums w X "q" t), ("k/sum", sums w X "k" t), ("q", five (turned w X "q" 0 t)), ("k", five (turned w X "k" 40 t)), ("v", five (value w X t)),
  ("coarse", fun l => exp.value coarse (G l)), ("fine", fun l => exp.value fine (G l)), ("at_top", fun l => if G l = 0 then 1 else 0), ("P", fun l => power (G l)),
  ("mix", five fun g h y p c => mix (score w X t g h y) (value w X · g h y p c) t), ("o/value", five fun g h y p c => attend (w "words/o" [g, h, y]) (score w X t g h y) (value w X · g h y p c) t - 128),
  ("second_o/sums", one (output w X "second_o" t)), ("middle", one (middle w X t)), ("inner/x", one fun c => sixteenths (code c)), ("logits", one (logit w code)), ("powers", one (powerOf (logit w code))),
  ("block_shares", one (blockShare w (logit w code))), ("inner/features", five fun j c _ _ _ => codeFine.feature (input (code · / 8) c) j), ("routed/features", five fun j c _ _ _ => codeFine.feature (input (shared w code) c) j),
  ("gate_sums", onNeuron t w pool X fun _ G _ => G), ("u", onNeuron t w pool X fun _ _ U => U), ("a", onNeuron t w pool X fun n G _ => siluForm w "" n (scaled w "" n G) 0),
  ("b", onNeuron t w pool X fun n G _ => siluForm w "" n (scaled w "" n G) 1), ("s", onNeuron t w pool X fun n G _ => silu w "" n (scaled w "" n G)), ("h", onNeuron t w pool X (neuron w "")),
  ("second_down/sums", one (second w pool code)), ("end", one (ending w pool X t))]
variable (V : ℕ → ℤ) (L : Starts) (Y : ℕ → ℕ → Row) (a s)
def scoreAt (r g h y : ℕ) : ℤ := cross (t - B.start L a s t) w (Y t) (Y r) (r - B.start L a s r) (t / 32 - r / 32) (32 + t % 32 - r % 32) g h y
def tileGap : List ℕ → ℤ := five fun p g h y j => let u := 32 * tileRow t + p; let r := 32 * tileColumn t + j
  Ints.gap i (score w (Y u) (u - B.start L a s u) g h y) u (B.start L a s u) r (scoreAt B a s u w L Y r g h y)
def normTables : List (String × (List ℕ → List (ℕ × ℤ))) := [("outer/length", fun _ => (outer i).rootFields w V), ("outer/scale", fun _ => (outer i).scaleFields w V),
  ("stream/rest", fun l => (outer i).restFields w V (l.getD 0 0)), ("stream", fun l => [(14, (outer i).code w V (l.getD 0 0))])]
def normStores : List (String × (List ℕ → ℤ)) := [("stream/x", fun l => sixteenths ((outer i).code w V (l.getD 0 0))), ("carry", fun _ => ((outer i).row w V).carry),
  ("stream/features", five fun j c _ _ _ => codeFinest.feature (input ((outer i).code w V · / 8) c) j), ("head/input", fun l => if l.getD 0 0 < 5344 then (sixteenths ((outer i).code w V (l.getD 0 0)) + 3) / 8 else 1024)]
def promisedAt : Rules := {within := [honest ⟨.cell, i, "q"⟩ (tok B Q) 15, honest ⟨.cell, i, "k"⟩ (tok B Q) 15, honest ⟨.cell, i, "h"⟩ (B.token ++ [.on [block, group], .on [member]]) 23]}
end
attribute [local irreducible] Curve.value Curve.gate first sums rotated attend both neuron

def entering (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => ending (w (i + 1)) (w (poolOf (i + 1))) (stream w u i) t
/-- The weights pass the one-time proof, and the numbers of every text fit their planes. The filler (widen.py, worst.py) answers for the second. -/
def Valid (w : Tensors) : Prop := Format w ∧ (∀ i < 49, i ≠ 0 → Roomed (w i) "" 143) ∧ ∀ u, (∀ t c, |u t c| ≤ 2 ^ 22) → ∀ i < 49, ∀ t < 1024,
  ((outer i).Fits (w i) (entering w u i t) ∧ round (word (w i) "words/gain" * (outer i).length (w i) (entering w u i t)) 32 < 2 ^ (outer i).spill) ∧
  (i ≠ 0 → Fits t (w i) (w (poolOf i)) (stream w u (i - 1)) ∧ ∀ u', (∀ t c, |u' t c| ≤ 2 ^ 22) → ∀ r < 1024, ∀ d < 32, ∀ d' < 64, ∀ g h y, Head g h y 0 0 →
    |cross t (w i) (stream w u (i - 1)) (stream w u' (i - 1)) r d d' g h y| ≤ Ints.most i)
end KL.Wide
