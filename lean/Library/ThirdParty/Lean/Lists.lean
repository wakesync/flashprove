/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
/-
Adapted from Lean (https://github.com/leanprover/lean4), file src/lean/Init/Data/List/Basic.lean, version 4.33.1.
Licence: Apache-2.0, see ThirdParty/Lean/LICENSE.
Modified by Anthropic, December 2026 (renamed and marked for specialization).
-/
/- ThirdParty/Lean/Lists.lean: List.beq, elem, erase and isPerm, written out again. -/
import Mathlib
universe u
namespace KL.Quicker
@[specialize] def alike {α : Type u} [DecidableEq α] : List α → List α → Bool | a :: as, b :: bs => a = b && alike as bs | [], [] => true | _, _ => false
@[specialize] def among {α : Type u} [BEq α] (a : α) : List α → Bool | [] => false | b :: l => a == b || among a l
@[specialize] def minus {α : Type u} [BEq α] (a : α) : List α → List α | [] => [] | b :: l => if b == a then l else b :: minus a l
@[specialize] def shuffled {α : Type u} [BEq α] : List α → List α → Bool | [], l => l.isEmpty | a :: as, l => among a l && shuffled as (minus a l)
end KL.Quicker
