-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- distinct.rs removes repeats as List.eraseDups and List.dedup do. -/
import FV.Gen.Funs
import FV.Ok
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Distinct

/-- A list of usize as numbers. -/
abbrev nums (l : List Usize) : List ℕ := l.map (·.val)
/-- Each key stands in seen at its rank. -/
abbrev Ranked (keys seen ranks : List ℕ) : Prop := List.Forall₂ (fun k r => seen[r]? = some k) keys ranks

theorem eraseDups_snoc (l : List ℕ) (x : ℕ) : (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  split <;> simp [List.removeAll, List.eraseDups_cons, *]

theorem dedup_eq (l : List ℕ) : l.reverse.eraseDups.reverse = l.dedup := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.reverse_cons, eraseDups_snoc]; by_cases h : x ∈ l <;> simp [h, ih]

open List in
theorem take_snoc {α i} {x : α} {l : List α} : l[i]? = some x → take (i + 1) l = take i l ++ [x] :=
  fun found => take_add_one.trans (congrArg (take i l ++ ·.toList) found)

theorem get_append {α} {l : List α} {i : ℕ} {x} (h : l[i]? = some x) (m) : (l ++ m)[i]? = some x := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]

/-- The chain from entry e leads to the key. -/
inductive Reach (seen next : List Usize) (key : Usize) : ℕ → Prop
  | here {e} : seen[e]? = some key → Reach seen next key (e + 1)
  | on {e f} : next[e]? = some f → Reach seen next key f.val → Reach seen next key (e + 1)

theorem Reach.grow {seen next key e} (r : Reach seen next key e) (s n) : Reach (seen ++ s) (next ++ n) key e := by
  induction r with
  | here h => exact .here (get_append h _)
  | on h _ ih => exact .on (get_append h _) ih

@[step] theorem seek_spec (seen next : Slice Usize) (e key : Usize) : distinct.seek seen next e key
    ⦃ r => (r.val = 0 → ¬ Reach seen.val next.val key e.val) ∧ (r.val ≠ 0 → seen.val[r.val - 1]? = some key) ⦄ok := by
  refine loop_inv (fun f => Reach seen.val next.val key e.val → Reach seen.val next.val key f.val) id fun f inv => ?_
  unfold distinct.seek_loop.body
  split
  · step as ⟨i, _, hi⟩
    step as ⟨x, hx⟩
    split
    · step as ⟨g, hg⟩
      intro r
      have r := inv r
      rw [show f.val = i.val + 1 by omega] at r
      cases r <;> simp_all
    · oend; simp_all; exact UScalar.eq_of_val_eq ‹_›
  · have z : f.val = 0 := by simp_all
    oend
    exact ⟨fun _ r => (by cases z ▸ inv r), fun h => (h z).elim⟩

@[step] theorem firsts_spec (K : Usize) (places : Slice Usize) : distinct.firsts K places
    ⦃ seen ranks => nums seen.val = ((nums places.val).map (· / K.val)).eraseDups ∧
      Ranked ((nums places.val).map (· / K.val)) (nums seen.val) (nums ranks.val) ⦄ok := by
  unfold distinct.firsts
  ob o_any _ => mask -
  ob o_any _ => n -
  ob o_any _ => heads -
  set keys := (nums places.val).map (· / K.val) with hk
  refine for_inv (fun i s => nums s.2.1.val = (keys.take i).eraseDups ∧ Ranked (keys.take i) (nums s.2.1.val) (nums s.2.2.2.val) ∧
    s.2.2.1.val.length = s.2.1.val.length ∧
    ∀ key ∈ s.2.1.val, ∀ e, s.1.val[key.val &&& mask.val]? = some e → Reach s.2.1.val s.2.2.1.val key e.val) (by simp) ?_
  rintro i ⟨heads, seen, next, ranks⟩ - - ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold distinct.firsts_loop.body
  for_next lt
  swap
  · rw [List.take_of_length_le (by simpa [hk] using lt)] at h1 h2
    oend; exact ⟨h1, h2⟩
  rename_i j hj
  ob o_sidx _ _ => p hp
  ob o_div _ _ => key ⟨-, hkey⟩
  simp only [lift, bind_tc_ok]
  ob o_vidx _ _ => head hh
  rw [UScalar.val_and] at hh
  ob seek_spec _ _ _ _ => e ⟨e0, e1⟩
  simp only [o_deref] at e0 e1
  have tk : keys.take (i.val + 1) = keys.take i.val ++ [key.val] := take_snoc (by simp [hk, hp, hkey])
  have mem : key.val ∈ keys.take i.val ↔ key ∈ seen.val := by
    rw [← List.mem_eraseDups, ← h1]; exact List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq
  split
  · rename_i z
    have new : key ∉ seen.val := fun m => e0 (by simp [z]) (h4 key m head hh)
    ob o_push _ _ => ranks' hr
    ob o_push _ _ => seen' hs
    ob o_push _ _ => next' hn
    ob o_vidxm _ _ => ⟨_, put⟩ ⟨-, hput⟩
    oend
    refine ⟨lt, hj, rfl, ?_, ?_, by simp [hs, hn, h3], ?_⟩
    · simp [tk, eraseDups_snoc, mem, new, hs, ← h1]
    · simp only [tk, hs, hr, nums, List.map_append]
      exact List.rel_append (h2.imp fun _ _ h => get_append h _) (.cons (by simp) .nil)
    · intro k m f hf
      rw [hs] at m
      simp only [hput, UScalar.val_and, List.getElem?_set] at hf
      simp only [hs, hn]
      split at hf
      · rename_i same
        have : f.val = seen.val.length + 1 := by split at hf <;> cases hf; simp [hs]
        rw [this]
        rcases List.mem_append.1 m with m | m
        · exact .on (f := head) (by simp [← h3]) ((h4 k m head (same ▸ hh)).grow _ _)
        · exact .here (by simp [List.mem_singleton.1 m])
      · rename_i other
        rcases List.mem_append.1 m with m | m
        · exact (h4 k m f hf).grow _ _
        · exact (other (by rw [List.mem_singleton.1 m])).elim
  · rename_i z
    have old := e1 fun h => z (UScalar.eq_of_val_eq h)
    ob o_sub _ _ => r ⟨-, hr⟩
    ob o_push _ _ => ranks' hranks
    oend
    refine ⟨lt, hj, rfl, ?_, ?_, h3, h4⟩
    · simp [tk, eraseDups_snoc, mem, List.mem_of_getElem? old, ← h1]
    · simp only [tk, hranks, nums, List.map_append]
      exact List.rel_append h2 (.cons (by simp [hr, old]) .nil)

@[step] theorem reversed_spec (l : Slice Usize) : distinct.reversed l ⦃ r => r.val = l.val.reverse ⦄ok := by
  refine for_inv (fun i s => s.val = l.val.reverse.take i) (by simp) fun i s _ _ h => ?_
  unfold distinct.reversed_loop.body
  for_next lt
  · step as ⟨a, _, ha⟩
    step as ⟨b, _, hb⟩
    step as ⟨x, hx⟩
    step as ⟨t, ht⟩
    refine ⟨lt, ‹_›, ?_⟩
    rw [ht, h, take_snoc]
    rw [List.getElem?_reverse (by simpa using lt), ← hx, hb, ha]; simp
  · oend; exact h.trans (List.take_of_length_le (by simpa using lt))

@[step] theorem lasts_spec (all : Slice Usize) : distinct.lasts all
    ⦃ places ranks => nums places.val = (nums all.val).dedup ∧ Ranked (nums all.val) (nums places.val) (nums ranks.val) ⦄ok := by
  unfold distinct.lasts
  ob reversed_spec _ => v hv
  ob firsts_spec _ _ => ⟨seen, turned⟩ ⟨hs, ht⟩
  simp only [o_deref, hv, show (1#usize).val = 1 from rfl, Nat.div_one, List.map_id', nums, List.map_reverse] at hs ht
  refine ospec_bind (P := fun r : alloc.vec.Vec Usize => nums r.val = (nums turned.val).reverse.map (seen.val.length - 1 - ·)) ?_ fun ranks hr => ?_
  · refine for_inv (fun i s => nums s.val = ((nums turned.val).reverse.map (seen.val.length - 1 - ·)).take i) (by simp) fun i s _ _ h => ?_
    unfold distinct.lasts_loop.body
    for_next lt
    · step as ⟨c, _, hc⟩
      step as ⟨a, _, ha⟩
      step as ⟨b, _, hb⟩
      step as ⟨x, hx⟩
      step as ⟨y, _, hy⟩
      step as ⟨t, ht⟩
      refine ⟨lt, ‹_›, ?_⟩
      rw [take_snoc (x := y.val), ← h, ht]; simp
      simp only [hb, ha, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hx
      rw [List.getElem?_map, List.getElem?_reverse (by simpa using lt)]; simp [hx, hy, hc]
    · oend; exact h.trans (List.take_of_length_le (by simpa using lt))
  ob reversed_spec _ => places hp
  oend
  simp only [WP.uncurry'_pair, hp, o_deref, hr]
  refine ⟨by rw [nums, List.map_reverse, hs, dedup_eq], ?_⟩
  rw [Ranked, List.forall₂_map_right_iff, ← List.forall₂_reverse_iff, List.reverse_reverse]
  refine ht.imp fun k r h => ?_
  have := (List.getElem?_eq_some_iff.1 h).1
  rw [List.length_map] at this
  rw [nums, List.map_reverse, List.getElem?_reverse (by simp; omega), ← h]; congr 1; simp; omega

end FV.Distinct
