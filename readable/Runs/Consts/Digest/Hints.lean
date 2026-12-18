-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers and states between the kernel's steps. -/
import Consts.Digest.Files
open Lean KL.Dsl Run.Blake2b
namespace Consts.Digest
instance : ToExpr UInt64 := ⟨fun a => mkApp (mkConst ``word) (mkRawNatLit a.toNat), mkConst ``UInt64⟩
deriving instance ToExpr for ChainingValue
deriving instance ToExpr for State
def numberIn (b : ByteArray) : (fuel first n : ℕ) → ℕ
  | f + 1, i, n + 2 => let k := (n + 2) / 2; numberIn b f i k + numberIn b f (i + k) (n + 2 - k) <<< (8 * k)
  | _, i, n => n * b[i]!.toNat
/-- For the file whose entries begin at that place of the contents: fields, pieces, numbers, and the state behind each step of blocks. -/
def hints (file : String) (contents : Name) (place step : ℕ) : CoreM Unit := do
  let ns ← getCurrNamespace; let n (s : String) := ns.str s; let nat (s : String) (x : ℕ) := define (n s) (mkConst ``Nat) (mkRawNatLit x)
  let text ← IO.FS.readFile s!"../examples/{file}.constants"; let d := fileDigest text; let v := readFile text
  let coded (s : String) := 2 ^ (8 * s.utf8ByteSize) + numberIn s.toUTF8 64 0 s.utf8ByteSize
  let entry := toTypeExpr (String × Value); let all := toTypeExpr (List (String × Value)); let cut (f : Name) (k : ℕ) := mkApp3 (mkConst f [0]) entry (mkRawNatLit k)
  quoted (n "digits") d; nat "whole" (coded text)
  let mut at' := place + 1; let mut ys := []
  for (f, i) in v.fields.zipIdx do
    let k := (entries d (.node "" [f])).length; nat s!"code{i}" (coded (f.2.json ""))
    ys := ys ++ [mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) all (mkConst (n s!"code{i}")) (cut ``List.take k (cut ``List.drop at' (mkConst contents)))]; at' := at' + k
  define (n "pieces") (toTypeExpr (List (ℕ × List (String × Value)))) (listOf (toTypeExpr (ℕ × List (String × Value))) ys)
  let bytes := (FlashProve.Compiler.tagged 9 text.toUTF8.toList).toByteArray; let last := (bytes.size - 1) / 128
  nat "size" bytes.size; nat "hashed" (numberIn bytes 64 0 bytes.size); nat "last" last
  let mut S := firstState 0 64
  for c in [0:last / step + 1] do
    S := updateBlocks (MessageBlock.ofBytes bytes <| 128 * ·) (min step (last - step * c)) (step * c) S; quoted (n s!"state{c}") S
def fieldsAt (contents : List (String × Value)) (place : ℕ) := (contents.getD place default).2.fields
theorem pieces_of {d l ys} (e : l.length = ys.length) (h : ∀ i < l.length, Piece d (l.getD i default) (ys.getD i default)) : List.Forall₂ (Piece d) l ys :=
  List.forall₂_of_length_eq_of_get e fun i a b => by simpa [a, b] using h i a
end Consts.Digest
