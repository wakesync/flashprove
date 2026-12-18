-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- nest_loops.rs reads a nest's loops as FV.Op.Sum does, and lists the places that they go through. -/
import FV.Gen.Funs
import FV.Proof.FieldLoop
import FV.Sound.Through
open Aeneas Aeneas.Std Result Tie fv Finset

def fv.nest_loops.At.abs (p : nest_loops.At) (W : Usize) : FV.Op.Sum.At :=
  (p.out.val, p.a.val, if 2 < W.val then p.b.val else 0, if 3 < W.val then p.g.val else 0)
def fv.nest_loops.Loop.abs (l : nest_loops.Loop) (W : Usize) : ℕ × FV.Op.Sum.At := (l.n.val, l.d.abs W)

namespace FV.Nests
open Op.Sum (through readAt readLoop)
open Field (nats)
variable (W : Usize)

theorem origin_abs : nest_loops.ORIGIN.abs W = 0 := by simp [nest_loops.ORIGIN, nest_loops.At.abs]

theorem word_spec {ty} (w : Slice (UScalar ty)) (k : Usize) : w.index_usize k ⦃ x => x.val = nats w.val k.val ⦄ok :=
  ospec_mono (o_sidx _ _) fun _ h => by simp [nats, h]

theorem moved_spec (p d) : nest_loops.moved W p d ⦃ r => r.abs W = p.abs W + d.abs W ⦄ok := by
  unfold nest_loops.moved
  refine ospec_bind (P := fun r => r.1 = p ∧ r.2.1 = d ∧ (2 < W.val → r.2.2.val = p.b.val + d.b.val)) ?_ ?_
  · split
    · ob (o_add _ _) => _ h; oend; exact ⟨rfl, rfl, fun _ => h⟩
    · oend; exact ⟨rfl, rfl, fun h => absurd h ‹_›⟩
  rintro ⟨p, d, b⟩ ⟨rfl, rfl, hb⟩; simp only [uncurry_apply_pair]
  refine ospec_bind (P := fun r => r.1 = p ∧ r.2.1 = d ∧ (3 < W.val → r.2.2.val = p.g.val + d.g.val)) ?_ ?_
  · split
    · ob (o_add _ _) => _ h; oend; exact ⟨rfl, rfl, fun _ => h⟩
    · oend; exact ⟨rfl, rfl, fun h => absurd h ‹_›⟩
  rintro ⟨p, d, g⟩ ⟨rfl, rfl, hg⟩; simp only [uncurry_apply_pair]
  ob (o_add _ _) => _ ho; ob (o_add _ _) => _ ha; oend
  simp only [nest_loops.At.abs, Prod.mk_add_mk, Prod.mk.injEq]
  exact ⟨ho, ha, by split; exacts [hb ‹_›, rfl], by split; exacts [hg ‹_›, rfl]⟩

/-- The place of the next turn. -/
theorem next_spec {p d : nest_loops.At} {first} {i : ℕ} (h : p.abs W = first + i • d.abs W) :
    nest_loops.moved W p d ⦃ r => r.abs W = first + (i + 1) • d.abs W ⦄ok :=
  ospec_mono (moved_spec W p d) fun _ e => by rw [e, h, succ_nsmul, add_assoc]

theorem read_at_spec (w k) : nest_loops.read_at W w k ⦃ r => r.abs W = readAt (nats w.val) W.val k.val ⦄ok := by
  have maybe (n : Usize) : (if W > n then do let i ← k + n; w.index_usize i else ok 0#usize) ⦃ x => n.val < W.val → x.val = nats w.val (k.val + n.val) ⦄ok := by
    split
    · ob (o_add _ _) => _ h; exact ospec_mono (word_spec _ _) fun _ e _ => h ▸ e
    · oend; exact fun h => absurd h ‹_›
  unfold nest_loops.read_at
  ob (maybe _) => _ hb; ob (maybe _) => _ hg; ob (word_spec _ _) => _ ho; ob (o_add _ _) => _ e; ob (word_spec _ _) => _ ha; oend
  simp only [nest_loops.At.abs, readAt, Prod.mk.injEq]
  exact ⟨ho, ha.trans (congrArg _ e), ite_congr rfl hb fun _ => rfl, ite_congr rfl hg fun _ => rfl⟩

theorem read_loop_spec (w k j) : nest_loops.read_loop W w k j ⦃ r => r.abs W = readLoop (nats w.val) W.val k.val j.val ⦄ok := by
  unfold nest_loops.read_loop
  ob (o_add _ _) => _ e₁; ob (o_mul _ _) => _ e₂; ob (o_add _ _) => _ e₃; ob (word_spec _ _) => _ hn
  ob (o_add _ _) => _ e₄; ob (read_at_spec _ _ _) => _ hd; oend
  simp only [nest_loops.Loop.abs, hn, hd, e₄, e₃, e₂, e₁]; rfl

/-- The sum of f over a list of places. -/
def listSum {K : Type} [AddCommMonoid K] (f : Op.Sum.At → K) (l : List nest_loops.At) : K := (l.map fun p => f (p.abs W)).sum
variable {K : Type} [AddCommMonoid K] (f : Op.Sum.At → K)
theorem listSum_take {l : List nest_loops.At} {i p} (h : l[i]? = some p) : listSum W f (l.take (i + 1)) = listSum W f (l.take i) + f (p.abs W) := by
  rw [List.take_add_one, h, listSum, List.map_append, List.sum_append]; simp [listSum]

theorem push_line_spec (list first l) : nest_loops.push_line W list first l ⦃ r =>
    listSum W f r.val = listSum W f list.val + through f [l.abs W] (first.abs W) ⦄ok := by
  unfold nest_loops.push_line nest_loops.push_line_loop
  refine for_inv (fun i s => s.2.abs W = first.abs W + i • l.d.abs W ∧
    listSum W f s.1.val = listSum W f list.val + through f [(i, l.d.abs W)] (first.abs W)) (by simp [through]) ?_
  rintro i ⟨s, p⟩ - le ⟨hp, hs⟩
  unfold nest_loops.push_line_loop.body; for_next hi
  · ob (o_push _ _) => r hr; ob (next_spec W hp) => q hq; oend
    refine ⟨hi, ‹_›, rfl, hq, ?_⟩
    simp only [through, sum_range_succ, ← add_assoc] at hs ⊢
    rw [← hs, ← hp, hr]; simp [listSum]
  · oend; rwa [nest_loops.Loop.abs, show l.n.val = i.val by scalar_tac]

theorem widened_spec (old l) : nest_loops.widened W old l ⦃ r => listSum W f r.val = listSum W (through f [l.abs W]) old.val ⦄ok := by
  unfold nest_loops.widened nest_loops.widened_loop
  ob (o_mul _ _) => _ -
  refine for_inv (fun i s => listSum W f s.val = listSum W (through f [l.abs W]) (old.val.take i)) (by simp [listSum]) ?_
  rintro i s - - hs
  unfold nest_loops.widened_loop.body; for_next hi
  · ob (o_sidx _ _) => p hp; ob (push_line_spec W f _ _ _) => r hr; oend
    exact ⟨hi, ‹_›, rfl, by rw [hr, hs, listSum_take W _ hp]⟩
  · oend; rwa [List.take_of_length_le (by simpa using hi)] at hs

theorem listed_spec (K : Type) [AddCommMonoid K] (w k lo n first) : nest_loops.listed W w k lo n first ⦃ r => ∀ f : Op.Sum.At → K,
    listSum W f r.val = through f ((List.range' lo.val n.val).map (readLoop (nats w.val) W.val k.val)) (first.abs W) ⦄ok := by
  unfold nest_loops.listed nest_loops.listed_loop
  ob (o_push _ _) => one h
  refine for_inv (fun i s => ∀ f : Op.Sum.At → K, listSum W f s.val = through f ((List.range' lo.val i).map (readLoop (nats w.val) W.val k.val)) (first.abs W))
    (by simp [h, listSum, through]) ?_
  rintro i s - le hs
  unfold nest_loops.listed_loop.body; for_next hi
  · ob (o_add _ _) => _ e; ob (read_loop_spec _ _ _ _) => l hl; ob (o_any _) => r hr; oend
    refine ⟨hi, ‹_›, rfl, fun f => ?_⟩
    rw [widened_spec W f _ _ _ hr, o_deref, hs, hl, e, List.range'_1_concat, List.map_append, Op.Sum.through_append]; rfl
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem check_summed_spec (list) : nest_loops.check_summed list ⦃ _ => ∀ p ∈ list.val, p.out = 0#usize ⦄ok := by
  unfold nest_loops.check_summed nest_loops.check_summed_loop
  refine for_inv0 (fun i => ∀ p ∈ list.val.take i, p.out = 0#usize) (by simp) ?_
  rintro i - - hs
  unfold nest_loops.check_summed_loop.body; for_next hi
  · ob (o_sidx _ _) => p hp; ob (o_assert _) => _ h; oend
    exact ⟨hi, ‹_›, rfl, by rw [List.take_add_one, hp]; exact List.forall_mem_append.2 ⟨hs, by simpa using h⟩⟩
  · oend; rwa [List.take_of_length_le (by simpa using hi)] at hs
end FV.Nests
