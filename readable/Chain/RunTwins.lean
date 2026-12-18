-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the run. -/
import Chain.Play
import Chain.Only
import Chain.HashEnds
import Chain.RepeatTrees
import Chain.OnCells
import Chain.NetVaults
import Chain.Squares
import Chain.Moves
import Chain.Tiling
import Third.Tables
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct Thd.Chain
open Model (layers)
local notation "𝔽" => Direct.F
variable [Setting] {ω : World} {α β : Type}
abbrev TV := StateT Third.V LV
def inG.V (v : Thd.GV β) : TV β := fun G => .lift (.lift (fromP (Thd.runG.V v G)))
theorem den_inG [Thd.Sem α β] {x : G α} {v} (h : Thd.den ω x v) : den ω (inG x) (inG.V v) := fun _ l _ _ d =>
  den_monadLift (M' := L) (Thd.den_runG h _ l _ _ d)
@[den] theorem den_last {a : InG Switch} {b} : den ω a b → den ω a.get b := id
variable [M : Far]
@[den] theorem den_powerRules {S S' a a' v v' x} (h : den ω S S') (g : den ω a a') (u : den ω v v') :
    den ω (inG (Sums.powerRules S (some a) v x)) (inG.V (Sums.powerRules.V S' (some (.of a')) v' x)) :=
  den_inG (Sums.powerRules.den _ le_rfl _ _ h _ le_rfl _ _ (.some (Thd.den_of g)) _ le_rfl _ _ u _ le_rfl _ _ rfl)
@[den] theorem den_sumAll {a a' b b'} (h : den ω a a') (g : den ω b b') : den ω (inG (sumAll a b)) (inG.V (sumAll.V a' b')) :=
  den_inG (sumAll.den _ le_rfl _ _ h _ le_rfl _ _ g)
@[den] theorem den_ending {a a' b b' c c' d d'} (h : den ω a a') (g : den ω b b') (u : den ω c c') (v : den ω d d') :
    den ω (inG (ending a b c d)) (inG.V (ending.V a' b' c' d')) := den_inG (ending.den _ le_rfl _ _ h _ le_rfl _ _ g _ le_rfl _ _ u _ le_rfl _ _ v)
twin openTrees starting sumEnds runFrom run
def joining (w : OnPairs.V) (rs : List (Region.V × ℕ)) (θ : Tabs 𝔽) : 𝔽 := (rs.map fun q => w.term (q.1.bits θ) q.2).sum
theorem joining_sum {w θ} {rs : List _} (h : rs.length = layers) : joining w rs.zipIdx θ = ∑ i ∈ range layers, w.term (rs.map (·.bits θ))[i]! i := by
  rw [← h, joining, ← List.ofFn_getElem (xs := rs.zipIdx), List.map_ofFn, List.sum_ofFn, sum_range]
  exact Fintype.sum_equiv (finCongr List.length_zipIdx) _ _ fun x => by simp [x.2.trans_eq List.length_zipIdx]
theorem ends_term (e : OnEnds.V) (T P) : e.term T P = ∑ p ∈ range page, e.onPlace p * { e with onPlace := 0 }.byPlace T P p :=
  sum_congr rfl fun _ _ => rfl
/-- The pool stays. -/
def Third.V.Like (G G' : Third.V) : Prop := G'.poolTable = G.poolTable ∧ G'.masks = G.masks
structure Start.V.Fine (x : Start.V) : Prop where
  (tiles : x.tiling.Tiles) (S : x.S.Fine x.tiling) (ruled : List.Forall₂ (Thd.Ruled x.S) x.tiling.lots x.terms)
  (limbs : ∀ l, (x.limbs l).val < 2 ^ 42)
def Among (groups : List (List Table.V)) (l : List Switched.V) (_ : Thd.State) : Prop :=
  ∀ y ∈ l, y.W.Short ∧ ∃ t ∈ groups.flatten, y.table = Table.asHashed.V t
def Over (G : Third.V) (tables : List Switched.V) (ts : List Table.V) (y : Switch.V) (t : Thd.State) : Prop :=
  ∃ more, more.map (·.table) ⊆ ts.map Table.asHashed.V ∧ Thd.Ends G (tables ++ more) y t
abbrev Start.V.onBits (x : Start.V) := Thd.onBits (x.terms.map (·.1))
variable {θ θ' : Tabs 𝔽} {x : Start.V} {G G' : Third.V} {S : Sums.V} {T : Tiling}
theorem Sums.V.Fine.plain (h : S.Fine T) : S.table.coded = [] ∧ S.table.Plain ∧ S.table.hashed := by
  rw [h.table]; exact ⟨rfl, ⟨rfl, (absurd rfl ·), four_pos, zero_le, nofun⟩, rfl⟩
theorem Start.V.Fine.onBits_congr (h : x.Fine) (e : θ' x.S.table.id = θ x.S.table.id) : x.onBits θ' = x.onBits θ :=
  congrArg List.sum <| List.map_congr_left <| List.forall_mem_map.2 fun y m => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
    simp only [OnBits.V.worth, OnBits.V.byBit, Sieve.bit, Sieve.bitAt, show x.terms[i].1.sums = _ from (h.ruled.get (h.ruled.length_eq ▸ lt) lt).1,
      Sums.V.sieve, e]
omit M in
theorem weighed_congr {t : Hashed} (e : θ' t.id = θ t.id) : t.weighed θ' = t.weighed θ := by unfold Hashed.weighed Hashed.pairBit; rw [e]
omit M in
theorem Third.V.Like.ρ (h : G.Like G') (e : θ' G.poolTable.id = θ G.poolTable.id) : G'.ρ θ' = G.ρ θ := by
  unfold Third.V.ρ Hashed.pool Hashed.pair; rw [h.1, h.2, weighed_congr (t := Table.asHashed.V _) e]
omit M in
theorem worthAll_congr {l u} (e : ∀ y ∈ l, θ' y.table.id = θ y.table.id) : Thd.worthAll l u θ' = Thd.worthAll l u θ :=
  congrArg List.sum (List.map_congr_left fun y m => by unfold Switched.V.worth; rw [weighed_congr (e y m)])
theorem endsIn_congr {Y} (e : ∀ y ∈ Y, θ' y.id = θ y.id) : endsIn T Y θ' = endsIn T Y θ := funext fun _ => congrArg List.sum <|
  List.map_congr_left fun q m => by unfold Hashed.pair; dsimp only; rw [weighed_congr (t := Table.asHashed.V _) (e _ (List.of_mem_zip m).2)]
/-- The pieces have the tables of the rounds. -/
theorem Played.added {y f ys drawn own} (h : Played x y f ys drawn) (cards : cardCount = M.cards) (laid : List.Forall₂ (·.Laid) y.2 own) :
    let groups := own.map (·.map (·[2]!)); (groups.length = pushes ∧ ∀ l ∈ groups, l.length = g / 32 ∧ l ⊆ own.flatten.flatten) ∧
    ∀ θ (U : Trees.V → _) (V : ℕ → ℕ → ℕ → Gf) (L : Logs), (∀ z ∈ y.2.zip own, z.1.Repeats z.2 θ (U z.1)) → (∀ r < rounds, let i := r % pushes
      ∀ card < cardCount, ∀ j < (f i).size, U (shelf f ys rounds i) (ys r) card j = V r card j) →
      L.added (tableIn groups[·]! θ) = ∑ r ∈ range rounds, L.adds r fun e => V r (cardOfEntry e) (placeOfEntry e) := by
  have len : own.length = pushes := by simpa [h.trees] using laid.length_eq.symm
  have mem i (m : i < own.length) : (shelf f ys rounds i, own[i]) ∈ y.2.zip own := List.mem_iff_getElem.2 ⟨i, by simp [h.trees, ← len, m], by simp [h.trees]⟩
  have size i (m : i < own.length) : 32 * own[i].length = g := by simpa [shelf_end (len ▸ m)] using (List.forall₂_zip laid (mem i m)).1
  refine ⟨⟨by simpa, List.forall_mem_map.2 fun l m => ?_⟩, fun θ U V L e v => sum_congr rfl fun r a => sum_congr rfl fun n b => congrArg (· * _) ?_⟩
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
    refine ⟨by simp [← size i lt], List.forall_mem_map.2 fun z u => List.mem_flatten_of_mem (List.mem_flatten_of_mem m u) ?_⟩
    obtain ⟨_, _, _, rfl⟩ := (List.forall₂_zip laid (mem i lt)).2.2 z u; simp
  have i := Nat.mod_lt r pushes_le.1; have m := Nat.div_lt_of_lt_mul (mem_range.1 a); have long := size _ (i.trans_eq len.symm)
  obtain ⟨k, whole⟩ := List.dvd_sum (h.tabular _ i); rw [mem_range, whole] at b
  have pos : 0 < M.cards := Nat.pos_of_ne_zero fun z => by simp [z] at b
  have : n / 64 / M.cards < k := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by rwa [← mul_assoc]))
  have p : placeOfEntry n < (f (r % pushes)).size := by rw [(h.empty _ i).2, whole, mul_right_comm, Nat.mul_div_cancel _ pos, placeOfEntry]; omega
  have q : cardOfEntry n < cardCount := (Nat.mod_lt _ pos).trans_eq cards.symm
  dsimp only; rw [← v r (mem_range.1 a) _ q _ p, ← e _ (mem _ (len ▸ i)) (r / pushes) _ (by simp [shelf_end i, m, Nat.div_add_mod]) _ q _ p]
  simp [tableIn, len, i, Nat.div_lt_of_lt_mul (m.trans_eq long.symm)]
end Readable.Chain
