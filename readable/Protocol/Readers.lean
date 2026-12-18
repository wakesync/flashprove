-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checks that the readers of a batch make with their own arrays (spec/ENDS.md, sections 4 and 6). -/
import Protocol.Transcript
namespace Readable
open List

/-- A check of the reader whose array holder has its 1 at one of these places: its mask, plus coin x bits if there is a coin, plus
the rest is 0. The rest can read neither mask nor bits, so that these follow from the checks. -/
structure OwnCheck where
  (holder : Own) (first size : ℕ) (coin : Coin)
  rest : (Own → Leaf) → Ex
namespace OwnCheck
variable (x : OwnCheck) (bits : Own) (read : Own → Leaf)
def hold : Ex := sum i < x.size; read x.holder [x.first + i]
def whole : Ex := x.hold read * (read ⟨0, []⟩ [] + if x.coin.size = 0 then 0 else x.coin.pow * read bits []) +
  x.rest fun o => read (if 0 < o.number ∧ o.number < bits.number then o else x.holder)
end OwnCheck
/-- A reader also checks that it holds just one place, and that it has bits only if it reads bits. -/
def readersChecks (bits : Own) (all : List OwnCheck) : List ((Own → Leaf) → Ex) :=
  all.map (·.whole bits) ++ (fun read => total (all.map (·.hold read)) - 1) ::
    (all.filter (0 < ·.coin.size)).map fun x read => x.hold read * read bits [] - read bits []
def checkReaders (bits : Own) (all : List OwnCheck) : P Unit := do
  require (bits.number = (← parameters).owns ∧ bits.number < 2 ^ 20 ∧ all.any (0 < ·.coin.size) ∧
    all.all fun x => 0 < x.size ∧ 0 < x.holder.number ∧ x.holder.number < bits.number) "readers"
  (readersChecks bits all).forM fun e => checkOwn fun read => arr ; e read
end Readable
