-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.NamedStrings
import Proofs.Surface.Digests

/-! The page's hash of named byte strings is the implementation's. -/

namespace Proofs.Surface
open Statements
open Quick.Run (L)

theorem L_fold (l : List (Task ByteArray)) (a) : L (l.foldl (· ++ ·.get) a) = L a ++ l.flatMap (L ·.get) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp [L]

theorem hashOfStrings_eq : hashOfStrings = KL.Main.pinOf := by
  funext src
  have names : KL.Main.further = "batch.index" :: ((List.range 24).map ("tape" ++ toString ·)).take 8 ++
    ["once.bound", "gonce.bound"] ++ ((List.range 24).map ("tape" ++ toString ·)).drop 8 ++ ["batch.keyed", "once.keyed", "gonce.keyed"] := by decide +kernel
  rw [hashOfStrings, KL.Main.pinOf, blake_eq, toList_eq, L_fold, ← names]
  refine congrArg (List.toByteArray <| concreteHash ·) ?_
  simp only [concreteHash_toList]
  generalize KL.Hash.blake false = f
  show List.flatMap _ KL.Main.roles ++ _ = List.flatMap _ _
  rw [List.flatMap_append, List.flatMap_map, List.mapIdx_eq_zipIdx_map, List.flatMap_map, List.zipIdx_eq_map_add (i := 2), List.flatMap_map]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun x _ => ?_) (List.flatMap_congr fun x _ => ?_)
  · simp only [Task.spawn]; cases src x <;> simp [L]
  · simp only [Task.spawn]; cases src x.1 <;> simp [L]

theorem hashed {src pin} (e : L (KL.Main.pinOf src) = L pin) : hashOfStrings src = pin :=
  hashOfStrings_eq ▸ ByteArray.ext (Array.toList_inj.1 e)

end Proofs.Surface
