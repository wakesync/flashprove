-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnRules.lean: the one-time rules that make a layer's tables of turns equal to one row of a public menu, and the factors on late queries. -/
import KL.Bf16Rules
import KL.TurnWords
import KL.SpecPass
import KL.SpecLate
namespace KL.Bf16
open Finset Spec Nemotron Says Says.Fix
open StatementLanguage (Position)

/-- A number in units of 2 ^ -unit, modulo the prime. -/
def Whole.counted (i : ℕ) (key : String) (ixs : List Ix) (unit : ℕ) : Ex := .upTo 4 fun h => .num (2 ^ (64 * h + unit) * ((prime + 1) / 2) ^ 133 % prime) * .leaf ⟨.weight, i, key⟩ (ixs ++ [.num h])
/-- Side 0 is k, and side 1 is q. -/
def turnKey (j : ℕ) : String := if j = 0 then "turn_k" else "turn_q"
/-- What a side's table of a turning row depends on. -/
def kindOf (j : ℕ) (r : Row) : Position × ℕ := (r.position, if j = 0 then 0 else r.head)
/-- The columns have threads of their own. -/
def tableOf (rows j : ℕ) (x : Position × ℕ) : Array (Option (Array ℤ)) :=
  (((List.range 64).map fun p => Task.spawn (prio := .dedicated) fun _ => columnOf rows (angleTerm p x.1) (if j = 0 then .num 1 else Row.gain ⟨x.1, x.2, 1, none⟩ p)).map (·.get)).toArray
/-- q's scale in a row without turns, by step. -/
def stillOf (rows : ℕ) (r : Row) : Array (Option ℤ) := (Array.range (r.stepOf rows + 1)).map fun k => numberOf (r.gain 0 * r.lateTerm k)
def heatTerm (q : Option StatementLanguage.QueryFactor) (k : ℕ) : Re := Row.lateTerm ⟨.none, 128, 1, q⟩ k
/-- The factor on the queries of chunk k, in units of 2 ^ -16. -/
def heatOf (q : Option StatementLanguage.QueryFactor) (k : ℕ) : ℕ := let y := ((numberOf (heatTerm q k)).getD 0 / 2 ^ 37).toNat; if q ≠ none ∧ k ≠ 0 ∧ 2 ^ 15 ≤ y ∧ y < 2 ^ 16 then 2 * y else 2 ^ 16
def heated (q : Option StatementLanguage.QueryFactor) : Bool := (List.range 17).all fun k => q = none ∨ k = 0 ∨ numberOf (heatTerm q k) = some (heatOf q k * 2 ^ 36 : ℤ)
theorem heat_even (q k) : ∃ y, heatOf q k = 2 * y ∧ 2 ^ 15 ≤ y ∧ y < 2 ^ 16 := by unfold heatOf; dsimp only; split_ifs with h; exacts [⟨_, rfl, h.2.2⟩, ⟨2 ^ 15, by omega⟩]
theorem heat_one {q k} (h : q = none ∨ k = 0) : heatOf q k = 2 ^ 16 := if_neg fun c => h.elim c.1 c.2.1
/-- **The factors are the word's numbers, rounded to 16 bits**, where heated passes, up to chunk 16. -/
theorem heat_is {q k} (h : heated q) (m : k ≤ 16) : (heatOf q k / 2 ^ 16 : ℚ) = rounded (heatTerm q k).val := by
  rcases or_assoc.2 (of_decide_eq_true (List.all_eq_true.1 h k (List.mem_range.2 (by omega)))) with c | c; swap; · rw [(number_ok c).1]; push_cast; ring
  rw [heat_one c, show (heatTerm q k).val = 1 by unfold heatTerm Row.lateTerm; rcases c with rfl | rfl <;> (try split) <;> simp_all [Re.val], rounded_one]; norm_num
structure Made where
  tables : List (List (Array (Option (Array ℤ))))
  stills : List (Array (Option ℤ))
namespace Frame
variable (Z : Frame)
def rows : List Row := rowsOf Z.fixes
/-- The factor on late queries, in the layers that see all keys. -/
def late (offset : ℕ) : Option StatementLanguage.QueryFactor := if Z.warm = [] then none else some { slope := .value (.of false (Z.warm.getD 0 0) (-Z.warm.getD 1 0)), step := Z.turns, offset }
abbrev heat : ℕ → ℕ := heatOf (Z.late 1)
@[simps] def menu : Var := ⟨(Z.rows.length + 7) / 8 * 8 - 1, 70⟩
def kinds (j : ℕ) : List (Position × ℕ) := ((Z.rows.filter (·.position ≠ .none)).map (kindOf j)).eraseDups
def moving (j : ℕ) : Bool := j = 1 ∧ Z.rows.any (·.factor.isSome)
/-- One row, which turns, needs no pick. -/
def lone : Bool := Z.rows.length = 1 ∧ ∀ r ∈ Z.rows, r.position ≠ .none
def made : Made := ⟨[0, 1].map fun j => (Z.kinds j).map (tableOf Z.turns j), Z.rows.map (stillOf Z.turns)⟩
/-- The public numbers, by name and place. A name's layer is its side plus twice its table. -/
def turnAt (rows : List Row) (M : Thunk Made) (n : Nm) (l : List ℕ) : ℤ := let j := n.layer % 2
  let x : ℤ := if n.key = "turn/table" then ((((M.get.tables.getD j []).getD (n.layer / 2) #[]).getD (l.getD 1 0) none).getD #[]).getD (2 * l.getD 0 0 + l.getD 2 0) 0
    else rows[l.getD 0 0]?.elim 0 fun r => if n.key = "turn/live" then 1 else if n.key = "turn/uses" then if r.position ≠ .none ∧ (Z.kinds j).idxOf (kindOf j r) = n.layer / 2 then 1 else 0
    else if r.position ≠ .none then 0 else if j = 0 then 2 ^ 52 else ((M.get.stills.getD (l.getD 0 0) #[]).getD (r.stepOf (l.getD 1 0)) none).getD 0
  if |x| ≤ 2 ^ 55 then x else 0
def stillAxes (j : ℕ) : List Var := Z.menu :: if Z.moving j then [Z.turn] else []
def turnNames : List (Nm × List Var) := if Z.fixes = [] then [] else if Z.lone then [0, 1].map (⟨.data, ·, "turn/table"⟩, [Z.turn, pair, trig]) else (⟨.data, 0, "turn/live"⟩, [Z.menu]) :: [0, 1].flatMap fun j => (⟨.data, j, "turn/still"⟩, Z.stillAxes j) ::
  (List.range (Z.kinds j).length).flatMap fun k => [(⟨.data, j + 2 * k, "turn/uses"⟩, [Z.menu]), (⟨.data, j + 2 * k, "turn/table"⟩, [Z.turn, pair, trig])]
@[noinline] def turnDataBy (rows : List Row) (M : Thunk Made) : Data := Z.turnNames.map fun q => (q.1, tops q.2, Z.turnAt rows M q.1)
/-- The tables are computed when they are first read. -/
def turnData : Data := Z.turnDataBy Z.rows (.mk fun _ => Z.made)
variable (i : ℕ)
def hot : Ex := .leaf ⟨.cell, i, "turn/hot"⟩ [.num 0, .on [Z.menu]]
def picked (n : Nm) (vs : List Var) : Ex := .sum Z.menu (.leaf n (each vs) * Z.hot i)
def total (j : ℕ) : Ex := .sum half (Whole.counted i (turnKey j) (each [Z.turn, pair, trig, half]) 52)
def turnRule (j : ℕ) : Ex := Z.total i j - .upTo (Z.kinds j).length (fun k => Z.picked i ⟨.data, j + 2 * k, "turn/uses"⟩ [Z.menu] * .leaf ⟨.data, j + 2 * k, "turn/table"⟩ (each [Z.turn, pair, trig])) -
  .tie (var trig) (num 0) * Z.picked i ⟨.data, j, "turn/still"⟩ (Z.stillAxes j)
/-- **The rules**: a secret row, unless there is just one, and both tables equal that row's. -/
def turnRules : Rules := if Z.fixes = [] then {} else if Z.lone then { zero := [0, 1].map fun j => Z.total i j - .leaf ⟨.data, j, "turn/table"⟩ (each [Z.turn, pair, trig]) } else
  { zero := [Z.picked i ⟨.data, 0, "turn/live"⟩ [Z.menu] - 1, Z.turnRule i 0, Z.turnRule i 1], within := [(⟨.cell, i, "turn/hot"⟩, each [Axis.limb 1, Z.menu], 0, 1)] }
/-- In a bound frame all rows turn, with heads of 128. -/
abbrev turning : Prop := Z.bound → ∀ r ∈ Z.rows, r.position ≠ .none ∧ r.head = 128
/-- That, and all numbers of the menu are decided. -/
def turnsOk : Bool := Z.fixes ≠ [] → Z.turning ∧ let M := Z.made; (∀ a ∈ M.tables, ∀ b ∈ a, ∀ x ∈ b.toList, x.isSome) ∧ ∀ a ∈ M.stills, ∀ x ∈ a.toList, x.isSome

/-- Row r's number on side j. -/
def valueBy (rows : List Row) (M : Thunk Made) (j r table : ℕ) (moving : Bool) (t p k : ℕ) : ℤ := rows[r]?.elim 0 fun x => if x.position ≠ .none then Z.turnAt rows M ⟨.data, table, "turn/table"⟩ [t, p, k]
  else if k = 0 then Z.turnAt rows M ⟨.data, j, "turn/still"⟩ (r :: if moving then [t] else []) else 0
def tableAt (rows : List Row) (j r : ℕ) : ℕ := j + 2 * rows[r]?.elim 0 fun x => (Z.kinds j).idxOf (kindOf j x)
def valueAt (rows : List Row) (M : Thunk Made) (j r t p k : ℕ) : ℤ := Z.valueBy rows M j r (Z.tableAt rows j r) (Z.moving j) t p k

def LaidBy (rows : List Row) (M : Thunk Made) (w : Layer) (r : ℕ) : Prop := ∀ t < Z.turns, ∀ p < 64, ∀ k < 2, ∀ j < 2, w (turnKey j) [t, p, k, 0] + w (turnKey j) [t, p, k, 1] = Z.valueAt rows M j r t p k / 2 ^ 52
instance (rows M w r) : Decidable (Z.LaidBy rows M w r) := by unfold LaidBy; infer_instance
/-- The layer's tables hold the numbers of row r. -/
def Laid (w : Layer) (r : ℕ) : Prop := Z.LaidBy Z.rows (.mk fun _ => Z.made) w r
@[noinline] def rowBy (rows : List Row) (M : Thunk Made) (w : Layer) : Option Row := ((List.range rows.length).find? (Z.LaidBy rows M w ·)).bind (rows[·]?)
/-- The first such row. All begin with cos 0. -/
def rowOf (w : Layer) : Option Row := if w "turn_k" [0, 0, 0, 0] + w "turn_k" [0, 0, 0, 1] = 1 then Z.rowBy Z.rows (.mk fun _ => Z.made) w else none

/-! ## The words of all rows, as a text lists them -/
def positions : List Position := (if Z.rows.any (·.position = .none) then [.none] else []) ++ ((Z.rows.map (·.position)).filter (· ≠ .none)).eraseDups
def scales : List Fix.Factor := (if Z.rows.any fun r => r.boost ≠ 1 ∨ r.position matches .rotary _ _ _ _ _ (.yarn ..) then [.scalar] else []) ++ ((Z.rows.map (·.head)).eraseDups.mergeSort).map .inverseRoot
def factors : List (Option StatementLanguage.QueryFactor) := none :: ((Z.rows.map (·.factor)).filter (·.isSome)).eraseDups

/-! ## Tables that pass: those of any row -/
def wordOf (y : ℕ) : ℕ := if y = 0 then 0 else 128 * (y.log2 + 74) + (y <<< 7) >>> y.log2
/-- Untrusted: a number's first eight bits, or the others. -/
def pieceOf (x : ℤ) (h : ℕ) : ℕ := let y := x.natAbs; let low := y % 1 <<< (y.log2 - 7); let w := wordOf (if h = 0 then y - low else low); if x < 0 ∧ w ≠ 0 then w + 2 ^ 15 else w
def splits (top x : ℤ) : Bool := (∀ h < 2, pieceOf x h < 2 ^ 16 ∧ Among.has ⟨0, "", [], -top, top, 52⟩ (pieceOf x h)) ∧ limbed (limbOf (pieceOf x 0)) + limbed (limbOf (pieceOf x 1)) = x * 2 ^ 81
def worths (top : ℤ) (n : ℕ) : Array (Option ℤ) := (Array.range n).map fun w => if Among.has ⟨0, "", [], -top, top, 52⟩ w then some (limbed (limbOf w) / 2 ^ 81) else none
def splitsBy (a : Array (Option ℤ)) (x : ℤ) : Bool := match a.getD (pieceOf x 0) none, a.getD (pieceOf x 1) none with | some u, some v => u + v = x | _, _ => false
theorem splits_of {top x n} (s : n ≤ 2 ^ 16) (h : splitsBy (worths top n) x) : splits top x := by
  have one {w u} (h : (worths top n).getD w none = some u) : (w < 2 ^ 16 ∧ Among.has ⟨0, "", [], -top, top, 52⟩ w) ∧ limbed (limbOf w) = u * 2 ^ 81 := by
    by_cases c : w < n; swap; · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa [worths] using c)] at h; cases h
    rw [Array.getD_eq_getD_getElem?, worths, Array.getElem?_map, Array.getElem?_range, if_pos c, Option.map_some, Option.getD_some] at h
    obtain ⟨a, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨⟨c.trans_le s, a⟩, (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (of_decide_eq_true a).2.2)).symm⟩
  unfold splitsBy at h; split at h; swap; cases h
  rename_i a b; exact decide_eq_true ⟨fun k two => by interval_cases k; exacts [(one a).1, (one b).1], by rw [(one a).2, (one b).2, ← add_mul, of_decide_eq_true h]⟩
@[noinline] def columnsSplit (rows : List Row) (M : Thunk Made) (j r table : ℕ) (moving : Bool) (a : Array (Option ℤ)) : List (Task Bool) := (List.range 64).map fun p => Task.spawn fun _ =>
  (List.range Z.turns).all fun t => splitsBy a (Z.valueBy rows M j r table moving t p 0) && splitsBy a (Z.valueBy rows M j r table moving t p 1)
@[noinline] def rowsSplit (rows : List Row) (M : Thunk Made) (j : ℕ) (a : Array (Option ℤ)) : List (Task Bool) := (List.range rows.length).flatMap fun r => Z.columnsSplit rows M j r (Z.tableAt rows j r) (Z.moving j) a
def piecedBy (rows : List Row) (M : Thunk Made) (top : ℕ → ℤ) : Bool := (([0, 1].flatMap fun j => Z.rowsSplit rows M j (worths (top j) (2 ^ 16))).map (·.get)).all id
/-- Each number has two pieces up to the side's top. -/
def pieced (top : ℕ → ℤ) : Bool := Z.fixes ≠ [] → Z.rows ≠ [] ∧ Z.piecedBy Z.rows (.pure Z.made) top
variable {Z}
theorem named (a : Z.fixes ≠ []) (b : ¬Z.lone) {j} (two : j < 2) : (⟨.data, j, "turn/still"⟩, Z.stillAxes j) ∈ Z.turnNames ∧ ∀ k < (Z.kinds j).length,
    (⟨.data, j + 2 * k, "turn/uses"⟩, [Z.menu]) ∈ Z.turnNames ∧ (⟨.data, j + 2 * k, "turn/table"⟩, [Z.turn, pair, trig]) ∈ Z.turnNames := by
  rw [turnNames, if_neg a, if_neg b]; have m : j ∈ [0, 1] := by simp; omega
  exact ⟨.tail _ (List.mem_flatMap.2 ⟨j, m, .head _⟩), fun k x => ⟨.tail _ (List.mem_flatMap.2 ⟨j, m, .tail _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 x, .head _⟩)⟩),
    .tail _ (List.mem_flatMap.2 ⟨j, m, .tail _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 x, .tail _ (.head _)⟩)⟩)⟩⟩
theorem turn_reads {keys D} (k : "turn/hot" ∈ keys) (s : Z.turnData ⊆ D) : (Z.turnRules i).reads keys D := by
  have up (n f) : (Ex.upTo n f).reads keys D = (List.range n).all fun k => (f k).reads keys D := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.reads]
  have add (a b : Ex) : (a * b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a - b).reads keys D = (a.reads keys D && b.reads keys D) := ⟨rfl, rfl⟩
  have d {n vs} (m : (n, vs) ∈ Z.turnNames) : seen keys D n (each vs) := decide_eq_true (.inr (.inr ⟨_, s (List.mem_map_of_mem m), rfl, by simp [each, tops, Ix.top, List.forall₂_same]⟩))
  have c (j) : (Z.total i j).reads keys D := by simp [total, Whole.counted, up, Ex.reads, Spec.seen]
  have h (ixs) : seen keys D ⟨.cell, i, "turn/hot"⟩ ixs := by simp [Spec.seen, k]
  unfold turnRules; split_ifs with a b; · rfl
  · simp only [Rules.reads, List.map, List.all_cons, List.all_nil, add, c, Ex.reads]; rw [d, d] <;> simp [turnNames, a, b]
  have m {j} (two : j < 2) := @named Z a b j two
  have r (j) (two : j < 2) : (Z.turnRule i j).reads keys D := by
    simp only [turnRule, picked, hot, add, up, c, Ex.reads, h, d ((m two).1), Bool.and_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true]
    exact fun k x => ((m two).2 k (List.mem_range.1 x)).imp d d
  simp only [Rules.reads, List.all_cons, List.all_nil, r 0 two_pos, r 1 one_lt_two, picked, hot, add, Ex.reads, h]; rw [d] <;> simp [turnNames, a, b]
theorem row_words {r} (m : r ∈ Z.rows) : r.position ∈ Z.positions ∧ r.scale ∈ Z.scales ∧ r.factor ∈ Z.factors := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases c : r.position = .none; · exact List.mem_append_left _ (by rw [if_pos (List.any_eq_true.2 ⟨r, m, by simpa⟩), c]; exact .head _)
    exact List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_map_of_mem m, by simpa⟩))
  · unfold Row.scale; split; · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_mergeSort.2 (List.mem_eraseDups.2 (List.mem_map_of_mem m))))
    exact List.mem_append_left _ (by rw [if_pos (List.any_eq_true.2 ⟨r, m, by simp [*]⟩)]; exact .head _)
  · cases c : r.factor; · exact .head _
    exact .tail _ (List.mem_eraseDups.2 (List.mem_filter.2 ⟨c ▸ List.mem_map_of_mem m, rfl⟩))
end Frame
end KL.Bf16
