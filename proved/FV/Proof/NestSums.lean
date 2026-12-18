-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- nest_sums.rs: each way of doing a block of rows and columns adds its terms to the output. -/
import FV.Gen.Funs
import FV.Proof.Scalar
import FV.Proof.NestLoops
open Aeneas Aeneas.Std Result Tie fv Finset
namespace FV.Nests
open Op.Sum (through At)
open Field (nats)
variable {T S P C : Type} {I : scalar.Scalar T S P C} {m : C} {R : Base} (L : Lawful I m R) (W : Usize) (x : nest_sums.Factors T)

namespace Lawful
noncomputable def tab (l : List T) (i : ℕ) : R.K := (l.map L.val).getD i 0
theorem index_spec (s : Slice T) (i : Usize) : s.index_usize i ⦃ a => L.val a = L.tab s.val i.val ⦄ok :=
  ospec_mono (o_sidx _ _) fun _ h => by simp [tab, h]

/-- new is old with g k added at each place k. -/
structure Added (old new : List T) (g : ℕ → R.K) : Prop where
  length : new.length = old.length
  entry : ∀ k, L.tab new k = L.tab old k + g k
variable {L} {a b c : List T} {f g t : ℕ → R.K} in
theorem Added.trans (h : L.Added a b f) (h' : L.Added b c g) (e : ∀ k, f k + g k = t k) : L.Added a c t :=
  ⟨h'.length.trans h.length, fun k => by rw [h'.entry, h.entry, add_assoc, e]⟩
variable {L} {a b : List T} {f g : ℕ → R.K} in
theorem Added.congr (h : L.Added a b f) (e : ∀ k, f k = g k) : L.Added a b g := funext e ▸ h
theorem nothing (a : List T) {g} (e : ∀ k, g k = 0) : L.Added a a g := ⟨rfl, fun k => by rw [e, add_zero]⟩
theorem update_spec {out : Slice T} {i : Usize} {y d} (h : L.val y = d + L.tab out.val i.val) {g : ℕ → R.K} (e : ∀ k, (if i.val = k then d else 0) = g k) :
    out.update i y ⦃ r => L.Added out.val r.val g ⦄ok := by
  refine ospec_mono (o_supdate _ _ _) fun r ⟨lt, hr⟩ => ⟨by simp [hr], fun k => ?_⟩
  rw [← e, hr]
  by_cases same : i.val = k
  · subst same; rw [if_pos rfl, add_comm, ← h]; simp [tab, lt]
  · simp [tab, same]

/-- The second factor at a place, the product of both, and what the place adds to entry k. -/
noncomputable def second (p : At) : R.K := L.tab x.b.val (p.2.2.1 + if 3 < W.val then x.step.val * (nats x.bytes.val p.2.2.2 &&& x.mask.val) else 0)
noncomputable def both (p : At) : R.K := L.tab x.a.val p.2.1 * L.second W x p
noncomputable def term (k : ℕ) : At → R.K := Op.Sum.term W.val x.step.val x.mask.val (L.tab x.a.val) (L.tab x.b.val) (nats x.bytes.val) k
variable {W} in
theorem term_two (two : 2 < W.val) (k p) : L.term W x k p = if p.1 = k then L.both W x p else 0 := by simp only [term, Op.Sum.term, if_pos two]; rfl
/-- The same with the listed places around it, if there is a list. -/
noncomputable def terms (listed : Prop) [Decidable listed] (list : List nest_loops.At) (k : ℕ) (p : At) : R.K :=
  if listed then listSum W (fun d => L.term W x k (p + d)) list else L.term W x k p
end Lawful

variable {W} in
theorem second_spec (two : 2 < W.val) (p) : nest_sums.second W I.coremarkerCopyInst x p ⦃ b => L.val b = L.second W x (p.abs W) ⦄ok := by
  unfold nest_sums.second; split <;> rename_i three
  · replace three : 3 < W.val := three
    simp only [lift, bind_tc_ok]
    ob (word_spec _ _) => _ e₁; ob (o_mul _ _) => _ e₂; ob (o_add _ _) => _ e₃
    refine ospec_mono (L.index_spec _ _) fun _ h => ?_
    simp [h, e₃, e₂, e₁, Lawful.second, nest_loops.At.abs, two, three]
  · replace three : ¬3 < W.val := three
    exact ospec_mono (L.index_spec _ _) fun _ h => by simp [h, Lawful.second, nest_loops.At.abs, two, three]

theorem one_spec (out p) : nest_sums.one W I m out x p ⦃ r => L.Added out.val r.val (L.term W x · (p.abs W)) ⦄ok := by
  unfold nest_sums.one
  ob (L.index_spec _ _) => a ha; ob (L.index_spec _ _) => c hc
  refine ospec_bind (P := fun y => L.val y = L.val a * (if 2 < W.val then L.second W x (p.abs W) else 1) + L.val c) ?_
    fun y hy => L.update_spec (hc ▸ hy) fun k => by rw [ha]; rfl
  split <;> rename_i two
  · ob (second_spec L x two p) => b hb
    exact ospec_mono (L.times_plus _ _ _) fun _ h => by rw [h, if_pos (by exact two), hb]
  · exact ospec_mono (L.plus _ _) fun _ h => by rw [h, if_neg (by exact two), mul_one]

section
variable {W} (two : 2 < W.val)
include two

theorem list_total_spec {t c} (h : L.total t c 0 0) (p) {list : Slice nest_loops.At} (summed : ∀ d ∈ list.val, d.out = 0#usize) :
    nest_sums.list_total W I m t x p list ⦃ u => ∃ n, L.total u c n (listSum W (fun d => L.both W x (p.abs W + d)) list.val) ⦄ok := by
  unfold nest_sums.list_total nest_sums.list_total_loop
  ob (o_assert _) => _ (few : list.len.val < 268435456)
  refine for_inv (fun i u => L.total u c i (listSum W (fun d => L.both W x (p.abs W + d)) (list.val.take i))) h ?_
  rintro i u - - hu
  unfold nest_sums.list_total_loop.body; for_next hi
  · ob (o_sidx _ _) => d hd
    rw [← summed d (List.mem_of_getElem? hd)]
    ob (moved_spec W p d) => q hq; ob (L.index_spec _ _) => a ha; ob (second_spec L x two q) => b hb
    ob (L.more hu (by omega) _ _) => v hv; oend
    exact ⟨hi, ‹_›, rfl, by rw [listSum_take W _ hd, ← hq]; rwa [ha, hb] at hv⟩
  · oend; exact ⟨_, by rwa [List.take_of_length_le (by simpa using hi)] at hu⟩

theorem some_of_spec (out p) {list : Slice nest_loops.At} (summed : ∀ d ∈ list.val, d.out = 0#usize) :
    nest_sums.some_of W I m out x p list ⦃ r => L.Added out.val r.val fun k => listSum W (fun d => L.term W x k (p.abs W + d)) list.val ⦄ok := by
  unfold nest_sums.some_of
  ob (L.index_spec _ _) => c hc; ob (L.begin _) => t ht; ob (list_total_spec L x two ht p summed) => u ⟨n, hu⟩; ob (L.finish hu) => y hy
  refine L.update_spec (hc ▸ hy) fun k => ?_
  have : listSum W (fun d => L.term W x k (p.abs W + d)) list.val = listSum W (fun d => if p.out.val = k then L.both W x (p.abs W + d) else 0) list.val :=
    congrArg List.sum (List.map_congr_left fun d hd => (L.term_two x two ..).trans (if_congr (by simp [nest_loops.At.abs, summed d hd]) rfl rfl))
  rw [this]; split_ifs <;> simp [listSum]

theorem line_total_spec {t c} (h : L.total t c 0 0) (first col) :
    nest_sums.line_total W I m t x first col ⦃ u => ∃ n, L.total u c n (through (L.both W x) [col.abs W] (first.abs W)) ⦄ok := by
  unfold nest_sums.line_total nest_sums.line_total_loop
  ob (o_assert _) => _ (few : col.n.val < 268435456)
  refine for_inv (fun i s => s.2.abs W = first.abs W + i • col.d.abs W ∧ L.total s.1 c i (through (L.both W x) [(i, col.d.abs W)] (first.abs W))) ⟨by simp, h⟩ ?_
  rintro i ⟨u, p⟩ - le ⟨hp, hu⟩
  unfold nest_sums.line_total_loop.body; for_next hi
  · ob (L.index_spec _ _) => a ha; ob (second_spec L x two p) => b hb
    ob (L.more hu (by omega) _ _) => v hv; ob (next_spec W hp) => q hq; oend
    exact ⟨hi, ‹_›, rfl, hq, by rw [through, sum_range_succ, ← hp]; rwa [ha, hb] at hv⟩
  · oend; exact ⟨i.val, by rwa [nest_loops.Loop.abs, show col.n.val = i.val by scalar_tac]⟩

omit two in
theorem near_spec (a b : Slice T) (first step : Usize) (c) : nest_sums.near I m a first step b c ⦃ r =>
    L.val r = ∑ j ∈ range b.val.length, L.tab a.val (first.val + j * step.val) * L.tab b.val j + L.val c ⦄ok := by
  unfold nest_sums.near
  ob (o_assert _) => _ (few : b.len.val < 268435456); ob (L.begin _) => t ht
  refine ospec_bind (P := (L.total · c b.val.length _)) (for_inv (fun i s => s.2.val = first.val + i * step.val ∧
    L.total s.1 c i (∑ j ∈ range i, L.tab a.val (first.val + j * step.val) * L.tab b.val j)) ⟨by simp, ht⟩ ?_) fun _ => L.finish
  rintro i ⟨u, p⟩ - le ⟨hp, hu⟩
  unfold nest_sums.near_total_loop.body; for_next hi
  · ob (L.index_spec _ _) => y hy; ob (L.index_spec _ _) => z hz; ob (L.more hu (by omega) _ _) => v hv; ob (o_add _ _) => q hq; oend
    exact ⟨hi, ‹_›, rfl, by rw [hq, hp]; ring, by rw [sum_range_succ, ← hp]; rwa [hy, hz] at hv⟩
  · oend; rwa [show b.val.length = i.val by scalar_tac]

theorem dot_spec (p col c) : nest_sums.dot W I m x p col c ⦃ r => L.val r = through (L.both W x) [col.abs W] (p.abs W) + L.val c ⦄ok := by
  unfold nest_sums.dot; ob (o_any _) => _ -; split; swap
  · ob (L.begin _) => t ht; ob (line_total_spec L x two ht p col) => u ⟨n, hu⟩; exact L.finish hu
  obtain ⟨rfl, one⟩ : W = 3#usize ∧ col.d.b = 1#usize := (Bool.and_eq_true_iff.1 ‹_›).imp (of_decide_eq_true <| Bool.and_elim_right ·) of_decide_eq_true
  ob (o_add _ _) => last hlast; ob (o_srange' _ _) => s ⟨-, room, hs⟩
  simp only [hlast, Nat.add_sub_cancel_left] at room hs
  refine ospec_mono (near_spec L _ _ _ _ _) fun r h => h.trans (congrArg (· + _) (sum_congr (congrArg range (by simp [hs, nest_loops.Loop.abs]; omega)) fun j hj => ?_))
  simp [through, Lawful.both, Lawful.second, Lawful.tab, nest_loops.At.abs, nest_loops.Loop.abs, one, hs, List.getElem?_take_of_lt (show j < col.n.val from mem_range.1 hj)]

theorem dot_line_spec (out p) {col : nest_loops.Loop} (stays : col.d.out = 0#usize) :
    nest_sums.dot_line W I m out x p col ⦃ r => L.Added out.val r.val fun k => through (L.term W x k) [col.abs W] (p.abs W) ⦄ok := by
  unfold nest_sums.dot_line
  ob (L.index_spec _ _) => c hc; ob (dot_spec L x two _ _ _) => y hy
  refine L.update_spec (hc ▸ hy) fun k => ?_
  have (i : ℕ) : (p.abs W + i • (col.abs W).2).1 = p.out.val := by simp [nest_loops.At.abs, nest_loops.Loop.abs, stays]
  simp only [through, L.term_two x two, this, sum_ite_irrel, sum_const_zero]

theorem scaled_line_spec (out) (first : nest_loops.At) {col : nest_loops.Loop} (stays : col.d.a = 0#usize) {f} (hf : L.factor f (L.tab x.a.val first.a.val)) :
    nest_sums.scaled_line W I m out x first col f ⦃ r => L.Added out.val r.val fun k => through (L.term W x k) [col.abs W] (first.abs W) ⦄ok := by
  unfold nest_sums.scaled_line nest_sums.scaled_line_loop
  refine for_inv (fun i s => s.2.abs W = first.abs W + i • col.d.abs W ∧ L.Added out.val s.1.val fun k => through (L.term W x k) [(i, col.d.abs W)] (first.abs W))
    ⟨by simp, L.nothing _ fun _ => rfl⟩ ?_
  rintro i ⟨s, p⟩ - le ⟨hp, hs⟩
  unfold nest_sums.scaled_line_loop.body; for_next hi
  · ob (second_spec L x two p) => b hb; ob (L.index_spec _ _) => c hc; ob (L.scaled hf _ _) => y hy
    have same : first.a.val = (p.abs W).2.1 := by rw [hp]; simp [nest_loops.At.abs, stays]
    ob (L.update_spec (hc ▸ hy) (g := (L.term W x · (p.abs W))) fun k => by rw [L.term_two x two, same, hb]; rfl) => r hr
    ob (next_spec W hp) => q hq; oend
    exact ⟨hi, ‹_›, rfl, hq, hs.trans hr fun k => by simp only [through, sum_range_succ, ← hp]⟩
  · oend; rwa [nest_loops.Loop.abs, show col.n.val = i.val by scalar_tac]
end

variable {W} {HOW : Usize} {list : Slice nest_loops.At} (two : HOW ≠ 0#usize → 2 < W.val) (summed : ∀ d ∈ list.val, d.out = 0#usize)
include summed
section
include two

theorem entry_spec (out p) : nest_sums.entry W HOW I m out x p list ⦃ r => L.Added out.val r.val (L.terms W x (HOW = 1#usize) list.val · (p.abs W)) ⦄ok := by
  unfold nest_sums.entry nest_sums.LISTED; split <;> rename_i h
  · simp only [Lawful.terms, if_pos h]; exact some_of_spec L x (two (by simp [h])) out p summed
  · simp only [Lawful.terms, if_neg h]; exact one_spec L W x out p

theorem each_line_spec (out first col) : nest_sums.each_line W HOW I m out x first col list ⦃ r =>
    L.Added out.val r.val fun k => through (L.terms W x (HOW = 1#usize) list.val k) [col.abs W] (first.abs W) ⦄ok := by
  unfold nest_sums.each_line nest_sums.each_line_loop
  refine for_inv (fun i s => s.2.abs W = first.abs W + i • col.d.abs W ∧
    L.Added out.val s.1.val fun k => through (L.terms W x (HOW = 1#usize) list.val k) [(i, col.d.abs W)] (first.abs W)) ⟨by simp, L.nothing _ fun _ => rfl⟩ ?_
  rintro i ⟨s, p⟩ - le ⟨hp, hs⟩
  unfold nest_sums.each_line_loop.body; for_next hi
  · ob (entry_spec L x two summed s p) => r hr; ob (next_spec W hp) => q hq; oend
    exact ⟨hi, ‹_›, rfl, hq, hs.trans hr fun k => by simp only [through, sum_range_succ, ← hp]⟩
  · oend; rwa [nest_loops.Loop.abs, show col.n.val = i.val by scalar_tac]

theorem line_spec (out p col) : nest_sums.line W HOW I m out x p col list ⦃ r =>
    L.Added out.val r.val fun k => through (L.terms W x (HOW = 1#usize) list.val k) [col.abs W] (p.abs W) ⦄ok := by
  have plain (h : HOW ≠ 1#usize) : L.terms W x (HOW = 1#usize) list.val = L.term W x := funext₂ fun _ _ => if_neg h
  unfold nest_sums.line nest_sums.DOT nest_sums.SCALED
  ob (o_assert _) => _ stays; split <;> rename_i h
  · rw [plain (by simp [h])]; exact dot_line_spec L x (two (by simp [h])) out p (by simpa [h] using stays)
  ob (o_assert _) => _ stays; split <;> rename_i h
  · ob (L.index_spec _ _) => a ha; ob (L.prepare _ _) => f hf
    rw [plain (by simp [h])]; exact scaled_line_spec L x (two (by simp [h])) out p (by simpa [h] using stays) (ha ▸ hf)
  · exact each_line_spec L x two summed out p col

theorem rows_spec (out first row col) : nest_sums.rows W HOW I m out x first row col list ⦃ r =>
    L.Added out.val r.val fun k => through (L.terms W x (HOW = 1#usize) list.val k) [row.abs W, col.abs W] (first.abs W) ⦄ok := by
  unfold nest_sums.rows nest_sums.rows_loop
  refine for_inv (fun i s => s.2.abs W = first.abs W + i • row.d.abs W ∧
    L.Added out.val s.1.val fun k => through (L.terms W x (HOW = 1#usize) list.val k) [(i, row.d.abs W), col.abs W] (first.abs W)) ⟨by simp, L.nothing _ fun _ => rfl⟩ ?_
  rintro i ⟨s, p⟩ - le ⟨hp, hs⟩
  unfold nest_sums.rows_loop.body; for_next hi
  · ob (line_spec L x two summed s p col) => r hr; ob (next_spec W hp) => q hq; oend
    exact ⟨hi, ‹_›, rfl, hq, hs.trans hr fun k => by simp only [through, sum_range_succ, ← hp]⟩
  · oend; rwa [show i.val = row.n.val by scalar_tac] at hs
end

theorem upright_spec (out first row col) : nest_sums.upright W I m out x first row col list ⦃ r =>
    L.Added out.val r.val fun k => through (L.terms W x (list.val ≠ []) list.val k) [row.abs W, col.abs W] (first.abs W) ⦄ok := by
  have rows (HOW : Usize) (two : HOW ≠ 0#usize → 2 < W.val) (same : HOW = 1#usize ↔ list.val ≠ []) : nest_sums.rows W HOW I m out x first row col list ⦃ r =>
      L.Added out.val r.val fun k => through (L.terms W x (list.val ≠ []) list.val k) [row.abs W, col.abs W] (first.abs W) ⦄ok := by
    have e : L.terms W x (HOW = 1#usize) list.val = L.terms W x (list.val ≠ []) list.val := funext₂ fun _ _ => if_congr same rfl rfl
    exact e ▸ rows_spec L x two summed out first row col
  have some : (list.len != 0#usize) ↔ list.val ≠ [] := by simp [UScalar.eq_equiv]
  unfold nest_sums.upright
  ob (o_assert _) => _ wide; split <;> rename_i h
  · exact rows _ (fun _ => by simpa [h] using wide) (iff_of_true rfl (some.1 h))
  split <;> rename_i c
  · exact rows _ (fun _ => by simp at c; exact c.1) (iff_of_false (by simp) (mt some.2 h))
  split <;> rename_i c
  · exact rows _ (fun _ => by simp at c; exact c.1) (iff_of_false (by simp) (mt some.2 h))
  · exact rows _ (absurd rfl) (iff_of_false (by simp) (mt some.2 h))

theorem block_spec (out first outer inner) : nest_sums.block W I m out x first outer inner list ⦃ r =>
    L.Added out.val r.val fun k => through (L.terms W x (list.val ≠ []) list.val k) [outer.abs W, inner.abs W] (first.abs W) ⦄ok := by
  unfold nest_sums.block
  ob o_any _ => _ -; ob o_any _ => _ -; ob o_any _ => _ -; ob o_any _ => _ -
  refine ospec_bind (P := fun r => ∀ (f : At → R.K) p, through f [outer.abs W, inner.abs W] p = through f [r.1.abs W, r.2.abs W] p) ?_ ?_
  · unfold nest_sums.ordered; split <;> oend; exacts [fun _ _ => Op.Sum.through_swap .., fun _ _ => rfl]
  rintro ⟨row, col⟩ e; simp only [uncurry_apply_pair, e]
  split; swap; exact upright_spec L x summed _ _ _ _
  obtain ⟨none, rfl⟩ : list.val = [] ∧ W = 3#usize := by simp_all [UScalar.eq_equiv]
  simp only [nest_sums.turned, bind_tc_ok]
  refine ospec_mono (upright_spec L _ summed _ _ _ _) fun r h => h.congr fun k => ?_
  simp [through, Lawful.terms, none, Lawful.term, Op.Sum.term, nest_loops.At.abs, nest_loops.Loop.abs, mul_comm]

theorem blocks_spec (out firsts row col) : nest_sums.blocks W I m out x firsts row col list ⦃ r =>
    L.Added out.val r.val fun k => listSum W (through (L.terms W x (list.val ≠ []) list.val k) [row.abs W, col.abs W]) firsts.val ⦄ok := by
  unfold nest_sums.blocks nest_sums.blocks_loop
  refine for_inv (fun i s => L.Added out.val s.val fun k => listSum W (through (L.terms W x (list.val ≠ []) list.val k) [row.abs W, col.abs W]) (firsts.val.take i))
    (L.nothing _ fun _ => rfl) ?_
  rintro i s - - hs
  unfold nest_sums.blocks_loop.body; for_next hi
  · ob (o_sidx _ _) => p hp; ob (block_spec L x summed s p row col) => r hr; oend
    exact ⟨hi, ‹_›, rfl, hs.trans hr fun k => (listSum_take W _ hp).symm⟩
  · oend; rwa [List.take_of_length_le (by simpa using hi)] at hs
end FV.Nests
