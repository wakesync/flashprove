-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Derive
#derive Decidable.byTest := @decidable_of_bool
#derive Int.same := Int.beq'
#derive strict List.countP.quick := @List.countP
#derive strict List.length.quick := @List.lengthTR
#derive strict Quick.most.quick := (fun (l : List Nat) n => l.foldl (fun m k => m + (k - m)) n)
#derive late Quick.seen := @List.any
#derive Quick.before := (fun l m => @List.lex Nat ⟨Nat.beq⟩ l m Nat.blt)
#derive Quick.sameList := (@List.beq Nat ⟨Nat.beq⟩)
namespace Consts
#derive sub' := Int.subNatNat
#derive neg' := Int.negOfNat
#derive add := Int.add sub'.eq
#derive mul := Int.mul neg'.eq
#derive neg := Int.neg neg'.eq
#derive sub := Int.sub add.eq neg.eq
#derive decLe := Int.decLe sub.eq
#derive decLt := Int.decLt sub.eq add.eq
#derive most := (@max Int _) decLe.eq
#derive least := (@min Int _) decLe.eq
#derive at? := @List.get?Internal
#derive nth := (fun {α} (l : List α) d i => l.getD i d) at?.eq
#derive every := @List.all
#derive mapped := @List.map
#derive summed := @List.sum
#derive folded := @List.foldl
#derive strict counted := (fun n s => List.range' s n)
namespace Rec
#derive append := @List.append
#derive filter := @List.filter
#derive flatMap := @List.flatMap append.eq mapped.eq
#derive find := @List.find?
#derive lookup := @List.lookup
#derive some' := @List.any
#derive foldr := @List.foldr
#derive within := @List.isSublist
#derive both := and
#derive either := or
end Rec
end Consts
