-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFramed.lean: the tight frame and the wide frame are the meanings of programs. -/
import KL.SaysTen
namespace KL.Says
open Finset Spec KL.Ints Ints
open StatementLanguage hiding Model
open KL.Ends (Model)
open KL.Ten (Coding halfSteps)
def worded (N : KL.Ints.Norm) (w : KL.Ints.Layer) (K : Coding) : Scale :=
  { N with eps := word w ("words/" ++ N.name ++ "_eps"), gain := word w "words/gain", floor := word w ("words/" ++ N.name ++ "_floor"), less := 0, lower := 0, coding := K }
theorem worded_row {N : KL.Ints.Norm} {w K s f n} (h : Coding.bits K = 11) (hf : N.floored = f) (hn : N.width = n) : (normed (Ints.norm f) n (worded N w K) s).toRow = N.row w s.V := by
  subst hf hn
  have l (x y : ℤ) (b : Bool) : (if b then max (Int.sqrt x + 1) y else Int.sqrt x + 1) = max (Int.sqrt x + 1) (if b then y else 0) := by have := Int.sqrt_nonneg x; cases b <;> simp; omega
  simp only [normed, worded, h, Ints.norm, Option.any, l, pow_zero, one_mul]; rfl
theorem steps (c) : halfSteps (11 + 3) 0 c = sixteenths c := by simp [halfSteps, KL.Ten.sixteenths, sixteenths]
/-- A group's curve, from its words. -/
def curve (w : KL.Ints.Layer) (half : String) (g : ℕ) (gate : ℤ) : ℤ :=
  let form f := w ("words/" ++ half ++ "silu") [g, f, 0] + ∑ k ∈ range 42, w ("words/" ++ half ++ "silu") [g, f, k + 1] * stepPlane stages (96 * gate / (1 + w ("words/" ++ half ++ "times") [g])) k
  form 0 * form 1 + form 2
def route (w : KL.Ints.Layer) : Route := ⟨(w "router" [·, ·]), sigmoid.value share, 15, false⟩
theorem pairs (f : ℕ → ℕ → ℤ) : ∑ e ∈ range 128, f (e % 2) (e / 2) = ∑ p ∈ range 2, ∑ c ∈ range 64, f p c := (split 64 2 fun c p => f p c).trans sum_comm

namespace Llama
open KL.Llama
variable [D : Dial] (w : Tensors)
def neurons (groups : ℕ) : Neurons := { count := groups * 128, curve := .table }
def mixer := forties (.table true 1 .position)
def second (i : ℕ) := Ints.block (if routes (i + 1) then [.dense (neurons 64), .experts (Ints.routed (neurons 64))] else [.dense (neurons 128)])
def program (M : Model) : Architecture := shape M 1024 fun i => [Ints.block [.attention mixer], second i]
def lines (w : KL.Ints.Layer) (name : String) (under : ℕ → List ℕ) : Half := let lines key e n k := w (name ++ key) (under e ++ n / 128 :: n % 128 :: k)
  ⟨lines "gate", lines "up", fun e c n => w (name ++ "down") (under e ++ [c, n / 128, n % 128]), curve w name, (w ("words/" ++ name ++ "counts") [·]), 22, 0⟩
/-- Entry 2 c + p is coordinate p of pair c. -/
def layer (i : ℕ) : Ints.Layer := let x := w (i + 1); let key name n e k := x name ([n, e % 2, e / 2] ++ k)
  { norm b := if b = 0 then worded (outer i) (w i) .finest else worded inner x .fine, keep := word x "words/keep", gain b := if b = 0 then word x "words/weight" else 1
    heads := { q n e k := x "q" ([n % 5, n / 5, e % 2, e / 2] ++ k), k := key "k", v := key "v", firstKey := (key "first_k" · · []), firstValue := (key "first_v" · · [])
               qScale n j := x "words/q" [n % 5, n / 5, j], kScale := (x "words/k" [·, ·]), qShift := turnBits, kShift := turnBits, shift := 40, fine := false, value := ⟨8, 15, 6, 0, 0⟩
               boost := word x "words/boost", near := 1, curve := D.cells.elim power (soft · 0 |>.weight), scale n := x "words/o" [n % 5, n / 5], out c n e := x "o" [c, n % 5, n / 5, e % 2, e / 2] }
    half k := if k = 0 then lines x "" fun _ => [] else lines x "routed_" ([·]), route := route x }
def numbers (M : Model) : Numbers := { endsOf M w with layer := layer w, cos i _ t c := w (i + 1) "words/cos" [t, c], sin i _ t c := w (i + 1) "words/sin" [t, c], last := worded (outer 48) (w 48) .finest, fine := true }
end Llama

namespace Wide
open KL.Wide
variable (w : Tensors)
def mixer : Attention := { forties (.table true 2 .position) with
  keyHeads := 40, queryBias := .vector, keyBias := .vector, valueBias := .vector, queryNorm := mapped, keyNorm := mapped, mask := { span := .byDistance }, mixedScores := true }
def opening : Block := { Ints.block [.attention mixer] true with after := Ints.norm false .map, mapAgain := true }
def tiles : PooledTiles := ⟨18, { count := 1024, curve := .table, inputBias := .vector }, Ints.norm false .map, 256, 12, 320⟩
def closing : Block := Ints.block [.pooledTiles tiles] true
def program (M : Model) : Architecture := shape M 1024 (fun _ => [opening, closing]) (Ints.norm true) .vector
def number : Mapped → ℕ | .query n => n | .key n => 40 + n | .output => 80 | .tiles => 81
/-- Head 8 g + 2 h + y, and entry 2 c + p. -/
def layer (i : ℕ) : Ints.Layer := let x := w (i + 1); let pool := w (poolOf (i + 1))
  let on name n e k := x name ([n / 2 / 4, n / 2 % 4, n % 2, e % 2, e / 2] ++ k); let head name n j := x name [n / 2 / 4, n / 2 % 4, n % 2, j]; let back name c n e := x name [c, n / 2 / 4, n / 2 % 4, n % 2, e % 2, e / 2]
  let own (key : String) : Half := ⟨fun b n k => x "gate" (b :: n / 128 :: n % 128 :: k), fun b n k => x "up" (b :: n / 128 :: n % 128 :: k), fun b c n => x key [c, b, n / 128, n % 128], curve x "", (x "words/loudness" [·]), 22, 0⟩
  let lent key a n k := pool key (a / 8 :: a % 8 :: n / 128 :: n % 128 :: k)
  { norm b := if b = 0 then worded (outer i) (w i) .finest else worded inner x .fine, keep := word x "words/keep", gain _ := 1, aside := word x "words/aside"
    target m := x "words/norms" [1, number m], eps m := x "words/norms" [0, number m], words := x, route := route x
    heads := { q := on "q", k := on "k", v := on "v", firstKey := (on "first_k" · · []), firstValue := (on "first_v" · · []), qScale := head "words/q", kScale := head "words/k"
               qShift := 31, kShift := 31, shift := 40, fine := false, value := ⟨8, 15, 6, 0, 0⟩, boost := 0, near := 1, curve := power, scale n := x "words/o" [n / 2 / 4, n / 2 % 4, n % 2]
               out := back "o", again := back "second_o", mix n z := x "words/join" [n / 2 % 4, n % 2, z], far := (x "words/far" [·, ·])
               qSquares m n e := head "words/q_together" n (number m) * on "words/q_weights" n e [], kSquares m n e := head "words/k_together" n (number m) * on "words/k_weights" n e [] }
    half k := if k = 0 then own "down" else if k = 1 then { own "" with gate := lent "routed_gate", up := lent "routed_up", down a c n := pool "routed_down" [a / 8, c, a % 8, n / 128, n % 128] } else own "second_down" }
def numbers (M : Model) : Numbers := { endsOf M w with layer := layer w, cos i y t c := w (i + 1) "words/cos" [t, y, c], sin i y t c := w (i + 1) "words/sin" [t, y, c], last := worded (outer 48) (w 48) .finest, fine := true }
end Wide
end KL.Says
