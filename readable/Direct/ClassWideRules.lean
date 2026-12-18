-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The one-time rules of the family wide, in groups. -/
import Direct.ClassTold
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Broad (normedKinds switch single bounds shareRooms normRooms)
variable {W : KL.Spec.World}
namespace Wide
open KL.Broad (Q H awake expert firsts reachRooms blockRooms)
open KL.Sized (group copy)
open KL.Ints (curveZeros gaugeFine gaugeFinest three planeAxis pow2)
open KL.Llama (member cA)
attribute [local instance] KL.Broad.rooms
variable [R : KL.Spec.Reach] (j : ℕ)
abbrev P := cut true
abbrev block (g : KL.Spec.Ex) := under true false j g
abbrev experts (g : KL.Spec.Ex) := under true true j g
local macro "either" : tactic => `(tactic| (obtain ⟨_ | _⟩ := R <;> evident))
def items : List Item := (P.rules (.all ((KL.Broad.ranges j).map (·.rules j)))).within
def isWord (q : Item) : Bool := q.1.key.startsWith "wide/words/"
def told : List Rules := (KL.Broad.singles j).map (toldAs "wide/" j)
def lastZero := (KL.Broad.ties 0).zero.tail.map ("last", ·)
def startRooms := gatedAsks P (block 0 1) (switch 0 "family") (bounds 0)
def startAsks := noughts P Once.unmasked lastZero ++ startRooms
def startGroup : Group := { core := .all (P.rules (KL.Broad.ties 0) :: { within := items 0 } :: told 0), asks := startRooms }
def tieZeros (k : String) : List (String × KL.Spec.Ex) := [("in/" ++ k, KL.Broad.inBlock j k), ("plain/" ++ k, switch j k * single j ("plain_" ++ k))]
def curving (half : String) (g : Var) := (["zero0", "zero1", "zero2"].map (half ++ ·)).zip (curveZeros j half g)
def zeros : List (Masks × List (String × KL.Spec.Ex)) := normedKinds.map (Once.unmasked, tieZeros j ·) ++
  [(block j (awake j), ("angles", .sum KL.Broad.angles (KL.Broad.wordAt j "pick" [KL.Broad.angles]) + single j "still" - 1) :: curving j "" KL.Sized.dense),
    (experts j (switch j "experts"), ("flat", single j "flat" * (single j "by_sigmoid" + .sum expert (KL.Broad.wordAt j "bonus" [expert]))) :: curving j "routed_" group)]
def gated : List (Masks × KL.Spec.Ex × List Room) := normedKinds.map (fun k => (Once.unmasked, switch j k, normRooms j k)) ++
  [(block j 1, awake j, bounds j), (experts j (switch j "experts"), awake j, [KL.Broad.routedLine j]), (experts j 1, switch j "experts", shareRooms j),
    (block j (switch j "o"), awake j, [KL.Broad.secondLine j])]
def rooms : List Ask := (gated j).flatMap (fun q => gatedAsks P q.1 q.2.1 q.2.2) ++ ((blockRooms j).take 2).map (P.ask (block j (awake j)) ·)
/-- All that reads words and weights alone. -/
def asks : List Ask := (zeros j).flatMap (fun q => noughts P q.1 q.2) ++ rooms j
def firstAsks : List Ask := firsts.flatMap fun r => (rangeRooms j r).map (P.ask (block j (awake j)) ·)
def copyRoom (key : String) (us : List Var) (n : ℕ) (more : KL.Spec.Ex) : Room := ⟨key ++ "/copy", us, n, KL.Ints.weight j ("words/" ++ key) (each us) + more⟩
def copyRooms : List Room := copyRoom j "silu" [KL.Sized.dense, three, planeAxis] 4 (pow2 24) :: ["q", "k"].flatMap fun k =>
  [copyRoom j k (H ++ [cA]) 3 0, copyRoom j (k ++ "_weights") Q 4 0, copyRoom j (k ++ "_least") Q 3 0]
def copyAsks : List Ask := P.ask (experts j 1) (copyRoom j "routed_silu" [group, three, planeAxis] 4 (pow2 24)) :: (copyRooms j).map (P.ask (block j 1) ·)
def plainGroup : Group := { core := .all ({ within := items j } :: told j ++ (zeros j).map fun q => P.rules (q.1.rules { zero := q.2.map (·.2) }))
                            asks := rooms j ++ (firstAsks j ++ copyAsks j) }
def gauged : List Group := let K := block j (switch j "block"); let roots := (KL.Broad.heads j).map (·.limbs j)
  [gaugeGroup P K j 1 "words/cap" gaugeFinest Q "q" (roots.take 1) ((reachRooms j).take 2), gaugeGroup P K j 1 "words/cap" gaugeFinest Q "k" roots.tail ((reachRooms j).drop 2),
    gaugeGroup P K j 1 "words/cap" gaugeFinest Q "v" [] []] ++ ["gate", "up"].map (gaugeGroup P K j 1 "words/inner_cap" gaugeFine [KL.Sized.dense, member] · [] []) ++
  ["routed_gate", "routed_up"].map (gaugeGroup P (experts j (switch j "experts")) j 1 "words/inner_cap" gaugeFine [expert, group, member] · [] [])
variable {j}
omit R in
theorem name_own {l s : String} (m : l ∈ ["ints/", "words/"]) : ∀ p ∈ P, p.split ⟨.weight, j, l ++ s⟩ = false ∧ p.name ⟨.weight, j, l ++ s⟩ = ⟨.weight, j, "wide/" ++ l ++ s⟩ := by
  have a : ∀ t ∈ ["stream", "stream/x", "stream/features", "embedded", "mask/", "model/", "mask/wide/dense*"], t.toList.head? ≠ l.toList.head? ∧ t.toList ≠ [] ∧ l.toList ≠ [] := by
    revert l; decide +kernel
  have b t (k : t ∈ ["stream", "stream/x", "stream/features", "embedded", "mask/", "model/", "mask/wide/dense*"]) : ¬ t.toList <+: (l ++ s).toList := fun ⟨r, e⟩ => by
    obtain ⟨x, y, z⟩ := a t k; apply x; have := congrArg List.head? e
    rwa [String.toList_append, List.head?_append_of_ne_nil _ y, List.head?_append_of_ne_nil _ z] at this
  have d : KL.Menu.Parts.shared (l ++ s) = false := by
    simp only [KL.Menu.Parts.shared, decide_eq_false_iff_not, String.startsWith_string_iff]
    rintro ⟨-, h | h | h⟩; exacts [b _ (List.mem_append_left [_, _, _] h) List.prefix_rfl, b _ (by simp) h, b _ (by simp) h]
  have e : ¬ l ++ s = "mask/wide/dense*" := fun e => b "mask/wide/dense*" (by simp) (e ▸ List.prefix_rfl)
  simp [cut, KL.Menu.Parts.name, KL.Menu.Parts.split, KL.Menu.Parts.key, d, e, String.append_assoc]
omit R in
/-- A single word's rules, for any key. -/
theorem rules_told (q : String × ℕ) : P.rules (KL.Sized.told j q) = toldAs "wide/" j q := by
  have n l s m := name_own (j := j) (l := l) (s := s) m _ (.head _)
  have a s := n "ints/" s (by simp); have b s := n "words/" s (by simp)
  simp only [if_true] at a b
  have c (x y : KL.Spec.Ex) : x - y = .add x (.mul (.num (-1)) y) ∧ x + y = .add x y ∧ x * y = .mul x y := ⟨rfl, rfl, rfl⟩
  unfold KL.Sized.told toldAs
  split_ifs <;> simp only [cut, if_true, Cutting.rules, List.foldl, KL.Menu.Parts.rules, List.map, c, KL.Menu.Parts.ex, KL.Sized.raw, KL.Menu.word, KL.Ints.weight, KL.Ints.is, pow2,
    a, b, Bool.false_eq_true, if_false, String.append_assoc] <;> rfl
theorem plain_iff : (P.rules (.all ((KL.Broad.singles j).map (KL.Sized.told j) ++ (KL.Broad.ranges j).map (·.rules j)))).Hold W ↔
    (Rules.all ({ within := items j } :: told j)).Hold W := by
  have a : ((KL.Broad.singles j).map (KL.Sized.told j)).map P.rules = told j := List.map_map.trans (List.map_congr_left fun q _ => rules_told q)
  have b : P.rules (.all ((KL.Broad.ranges j).map (·.rules j))) = { within := items j } := by cases j <;> evident
  rw [Cutting.rules_all, List.map_append, a, hold_all, List.forall_mem_append, ← hold_all (l := List.map _ _), ← Cutting.rules_all, b, hold_all, List.forall_mem_cons, and_comm]
variable [Depth] (i : ℕ)
theorem once_at : (P.rules (KL.Broad.onceAt j)).Hold W ↔ (P.rules (KL.Broad.ties j)).Hold W ∧ (Rules.all ({ within := items j } :: told j)).Hold W ∧
    ∀ q ∈ KL.Broad.onceKinds j, (P.rules (q.1.rules q.2)).Hold W := by
  rw [← plain_iff]; simp only [and_assoc, KL.Broad.onceAt, Cutting.rules_all, hold_all, List.cons_append, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
theorem start_split : (P.rules (KL.Broad.onceAt 0)).Hold W ↔ startGroup.Hold 0 W := by
  rw [once_at, Group.Hold, startGroup, hold_all (l := _ :: _ :: _), List.forall_mem_cons, ← hold_all, and_assoc]
  exact and_congr_right' (and_congr_right' (List.forall_mem_singleton.trans (switched_iff (by either))))
theorem start_apart : Apart (blockData true) 0 [startGroup] := ⟨by either, by evident⟩
theorem layer_apart : Apart (blockData true) (i + 1) (plainGroup (i + 1) :: gauged (i + 1)) := by
  have e : (plainGroup (i + 1) :: gauged (i + 1)).flatMap (·.all) = (plainGroup 1 :: gauged 1).flatMap (·.all) := by either
  refine ⟨Bool.and_eq_true_iff.2 ⟨by either, decide_eq_true ((congrArg List.Nodup e).mpr (.of_map spelling ?_))⟩, by either⟩
  obtain ⟨_ | _⟩ := R <;> decide +kernel
theorem gated_fit : (gated (i + 1)).all fun x => x.2.2.all fun q => P.fits x.1 { q with a := x.2.1 * q.a } := by either
theorem layer_split : (P.rules (KL.Broad.onceAt (i + 1))).Hold W ↔ ∀ g ∈ plainGroup (i + 1) :: gauged (i + 1), g.Hold (i + 1) W := by
  have a q m := switched_iff (W := W) (j := i + 1) (List.all_eq_true.1 (gated_fit i) q m)
  have f : firsts.all fun r => (rangeRooms (i + 1) r).all (P.fits (block (i + 1) (awake (i + 1))) ·) := by evident
  have b {K} {qs : List Room} := Cutting.rooms_iff (P := P) (K := K) (i := i + 1) (W := W) (qs := qs)
  have e : (P.rules { within := [] }).Hold W := (hold_iff rfl).2 ⟨nofun, nofun⟩
  have z (x y : Item) : (P.rules { within := [x, y] }).Hold W ↔ (P.rules { within := [x] }).Hold W ∧ (P.rules { within := [y] }).Hold W := 
    (hold_all (l := [P.rules { within := [x] }, P.rules { within := [y] }])).trans (by simp)
  have s {K l x y} := Cutting.split_iff (P := P) (K := K) (W := W) (R := { zero := l, within := [x, y] }) rfl
  have u h g : (curving (i + 1) h g).map (·.2) = curveZeros (i + 1) h g := rfl
  rw [once_at, KL.Broad.ties, KL.Broad.onceKinds, show KL.Broad.aimed = KL.Broad.rooms from rfl, if_neg i.succ_ne_zero, if_neg i.succ_ne_zero, unmasked_iff rfl, List.forall_mem_cons (a := plainGroup _), Group.Hold]
  simp only [plainGroup, rooms, firstAsks, copyAsks, gauged, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons (a := P.ask ..), List.map_cons, List.map_nil,
    List.forall_mem_cons (a := gaugeGroup ..)]
  rw [← forall₂_congr a, ← b (by evident), ← b (by evident), ← Cutting.room_iff (by evident), ← forall₂_congr fun r m => b (List.all_eq_true.1 f r m)]
  iterate 7 rw [gauge_iff (by evident)]
  simp only [gated, zeros, KL.Broad.blockOnce, KL.Broad.routedOnce, firsts, blockRooms, reachRooms, KL.Broad.heads, copyRooms, copyRoom, copy, tieZeros, under, u, if_true, Bool.false_eq_true, if_false,
    show awake (i + 1) = switch (i + 1) "block" from rfl, range_rules, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.take, List.drop, List.tail, List.forall_mem_cons, List.forall_mem_append,
    Cutting.masks_all, Cutting.rules_all, hold_all, s, z, e, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> with_reducible assumption
end Wide
end Readable.Menu.Said
