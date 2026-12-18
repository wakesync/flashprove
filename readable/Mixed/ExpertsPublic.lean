-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public tensors of the half with several experts. -/
import Mixed.ExpertsKit
import Dyadic.SafeguardTokens
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Readable.Model Readable.Bfloat Bfloat Readable.Mixed Function
open KL.Bf16.Mix (Experts)
open Nemotron (tok each)
variable [M : Mixed] {i : ℕ} {z : Spec.Dy} [Setting] [Booked] [S : Short] [Manifold] {name : String} {n : Normed.V}
local notation "Z" => M.frame
local notation "E" => several
attribute [local irreducible] Spec.Dy.val Tensor.summed.V
variable {x : Both} {a : Atom.V} {W : Spec.World} {e : Env}
theorem longs_have : let D := longData Z batch ++ Experts.longs E Z batch
    Bf16.powers (Experts.member E).top ∈ D ∧ Bf16.powers (Experts.seat E).top ∈ D ∧ Experts.ones ∈ D ∧
    Bf16.powers 31 :: (Experts.rankWords batch i).data ⊆ D ∧ Bf16.powers 31 :: (Experts.pickWords E batch i).data ⊆ D := by
  have p (n) (m : n ∈ [(Experts.seat E).top, (Experts.member E).top]) : Bf16.powers n ∈ longData Z batch ++ Experts.longs E Z batch :=
    if c : n ∈ [31, (Frame.seat Z).top, (Frame.expert Z).top] then List.mem_append_left _ (by
      simp only [longData, List.append_assoc]; exact List.mem_append_left _ (List.mem_map_of_mem (f := Bf16.powers) c))
    else List.mem_append_right _ (List.mem_append_left _ (.tail _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_eraseDups.2 m, decide_eq_true c⟩))))
  exact ⟨p _ (.tail _ (.head _)), p _ (.head _), List.mem_append_right _ (.head _),
    List.cons_subset.2 ⟨.head _, fun _ m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))⟩,
    List.cons_subset.2 ⟨.head _, fun _ m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m))⟩⟩
theorem told (d : Based (Experts.data E) W) (o : Ok e) :
    (Experts.first E).val W e = (if e (Experts.pick E) = e Experts.turn then 1 else 0) ∧
    (datum "experts/before" [Experts.pick E, Experts.before E]).val W e = (if e (Experts.pick E) = e (Experts.before E) + 1 then 1 else 0) ∧
    (datum "experts/number" [Experts.member E]).val W e = e (Experts.member E) := by
  have p := d.data _ (.head _) [_, e Experts.turn] (.cons (o (Experts.pick E)) (.cons (o _) .nil))
  have q := d.data _ (.tail _ (.head _)) [_, _] (.cons (o (Experts.pick E)) (.cons (o (Experts.before E)) .nil))
  have r := d.data _ (.tail _ (.tail _ (.head _))) [_] (.cons (o (Experts.member E)) .nil)
  simp [Experts.first, datum, p, q, r]
theorem seated_is (h : Shows a (pool ++ places) fun η => if index places η = (List.range (Readable.volume pool)).getD (index pool η) 0 then 1 else 0) :
    Equals x [(Experts.member E, pool), (Experts.seat E, places)] a ((Experts.seated E).val x.W) := .shows h fun η e m => by
  have := index_lt (A := pool) m.range (volume_pool ▸ pool_pos)
  simp [Experts.seated, this, m.get (.head _), m.get (.tail _ (.head _)), eq_comm, apply_ite Dya.rat]
theorem first_is (d : Based (Experts.data E) x.W) (h : Shows a (pick :: Mixed.turns.drop 2) fun η =>
      if decide (index (pick :: Mixed.turns.drop 2) η / 32 = index (pick :: Mixed.turns.drop 2) η % 32) then 1 else 0) :
    Equals x [(Experts.pick E, [pick]), (Experts.turn, Mixed.turns.drop 2)] a ((Experts.first E).val x.W) := .shows h fun η e m => by
  have : e Experts.turn ≤ 31 := m.ok _
  rw [(told d m.ok).1, index, ← m.get (.tail _ (.head _)), m.one (Experts.pick E) pick, show Readable.volume (Mixed.turns.drop 2) = 32 by decide]
  simp only [decide_eq_true_eq, apply_ite Dya.rat, map_one, map_zero]; congr 1; apply propext; omega
theorem before_is (d : Based (Experts.data E) x.W) (h : Shows a [pick, earlierPick] fun η =>
      if decide (index [pick, earlierPick] η / pick.size = index [pick, earlierPick] η % pick.size + 1) then 1 else 0) :
    Equals x [(Experts.pick E, [pick]), (Experts.before E, [earlierPick])] a
      ((Spec.Dy.whole (datum "experts/before" [Experts.pick E, Experts.before E])).val x.W) := .shows h fun η e m => by
  have lt : η earlierPick < pick.size := m.range earlierPick (Manifold.ok.1.1)
  rw [Dy.val_whole, (told d m.ok).2.1, ← m.one (Experts.before E) earlierPick, ← m.one (Experts.pick E) pick, index, index_one, volume_cons, volume_nil,
    mul_one, show earlierPick.size = pick.size from rfl, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
  simp [apply_ite Dya.rat]
theorem number_is (d : Based (Experts.data E) x.W) (h : Shows a pool fun η => index pool η) :
    Equals x [(Experts.member E, pool)] a ((Spec.Dy.whole (datum "experts/number" [Experts.member E])).val x.W) := .shows h fun η e m => by
  rw [Dy.val_whole, (told d m.ok).2.2, m.get (.head _)]; simp
theorem lap_is {a : Tensor.V} (h : Has a x.θ fun η => (if 0 ≤ index (Mixed.turns.take 2) η then [1].getD (index (Mixed.turns.take 2) η - 0) 0 else 0 : ℚ)) :
    Equals x [(Experts.lap, Mixed.turns.take 2)] a ((Spec.Dy.whole (Ends.Model.is Experts.lap 0)).val x.W) := .of h fun η e m => by
  rw [← m.get (.head _)]; cases k : e Experts.lap <;> simp [Ends.Model.is, k]
theorem Worded.pick {D g A w t key} {a : Tensor.V} (h : Worded D g A w t) (k : x.Words g w t)
    (u : Equals x ((Bf16.word w.n, [wordAxis w.n]) :: (Bf16.lane, [bitLane]) :: D) a ((Bf16.long 0 key [.on [Bf16.word w.n, Bf16.lane]]).val x.W)) :
    Equals x D (Tensor.summed.V (Grid.field.V t "on" * a) (t.slots ++ t.lanes)) ((w.pick key).val x.W) := by
  rw [h.slots, h.lanes]
  unfold Words.pick
  exact .sums [(Bf16.word w.n, [wordAxis w.n]), (Bf16.lane, [bitLane])] (((h.on k).equals.mul u).congr fun _ _ _ => by valued) h.valid .rfl
theorem ones_is {t} {a : Tensor.V} {l : List ℚ} (w : Worded tokDict tokGroups (tokens ++ []) (Experts.rankWords batch i) t)
    (d : Based (longData Z batch ++ Experts.longs E Z batch) x.W) (k : x.Words tokGroups (Experts.rankWords batch i) t)
    (h : Has a x.θ fun η => (if 1024 ≤ index (t.slots ++ t.lanes) η then l.getD (index (t.slots ++ t.lanes) η - 1024) 0 else 0 : ℚ))
    (u : ∀ j, l.getD j 0 = if j < 1024 then 1 else 0) :
    Equals x tokDict (Tensor.summed.V (Grid.field.V t "on" * a) (t.slots ++ t.lanes)) (((Experts.rankWords batch i).pick "rank/ones").val x.W) := by
  refine w.pick k (.of h fun η e y => ?_)
  have s : vals e [.on [Bf16.word 160, Bf16.lane]] = [index [wordAxis 160, bitLane] η] :=
    Spells.two (A := [_]) (B := [_]) (.head _) (.tail _ (.head _)) .nil η e y
  have := index_lt (A := [wordAxis 160, bitLane]) y.range (by decide)
  have v : x.W ⟨.long, 0, "rank/ones"⟩ _ = if 1024 ≤ _ ∧ _ < 2048 then 1 else 0 :=
    d.data _ (longs_have (i := i)).2.2.1 [index [wordAxis 160, bitLane] η] (.cons (Nat.le_of_lt_succ this) .nil)
  erw [Bf16.long, Dy.val_leaf, s, v]; rw [u, w.slots, w.lanes, List.headD_cons, show [wordAxis (Experts.rankWords batch i).n] ++ [bitLane] = [wordAxis 160, bitLane] from rfl]
  generalize index _ η = j; split_ifs <;> simp <;> omega
end Readable.Direct.Dy
