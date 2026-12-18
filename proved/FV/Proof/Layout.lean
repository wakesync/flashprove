-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- layout.rs reads a layout as Papers.entries does, checks it, and makes its two tables. -/
import FV.Gen.Funs
import FV.Sound.Batch
import FV.Proof.TreeKit
import FV.Proof.FieldLoop
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo FV.TreeKit FV.Low.Batch
open FV.Field (zs z)
open KL.Klv (Papers)
open FlashProve.Compiler (number)
open Quick.Run (L)
namespace FV.Layout

theorem entry_spec (b : Slice U8) (o : Usize) : layout.entry b o ⦃ r => r.val = number (((bytes b.val).drop o.val).take 4) ⦄ok := by
  have four {l : List U8} {o a b c d} (h0 : l[o]? = some a) (h1 : l[o + 1]? = some b) (h2 : l[o + 2]? = some c) (h3 : l[o + 3]? = some d) :
      (l.drop o).take 4 = [a, b, c, d] := by simp [List.take_add_one, *]
  simp only [layout.entry, lift, bind_tc_ok]
  ob o_sidx _ _ => x0 h0
  ob o_add _ _ => o1 e1
  ob o_sidx _ _ => x1 h1
  ob o_add _ _ => o2 e2
  ob o_sidx _ _ => x2 h2
  ob o_add _ _ => o3 e3
  ob o_sidx _ _ => x3 h3
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [← bytes_drop, ← bytes_take, four h0 h1 h2 h3]
  ob o_mul _ _ => a ha
  ob o_add _ _ => b hb
  ob o_mul _ _ => c hc
  ob o_add _ _ => d hd
  ob o_mul _ _ => e he
  refine ospec_mono (o_add _ _) fun r hr => ?_
  simp [hr, he, hd, hc, hb, ha, number]

@[step] theorem entries_spec (b : Slice U8) : layout.entries b ⦃ r => r.val.map (·.val) = (Papers.entries (arr b.val)).toList ⦄ok := by
  have same : (Papers.entries (arr b.val)).toList = (List.range (b.val.length / 4)).map fun j => number (((bytes b.val).drop (4 * j)).take 4) := by
    have (a : ByteArray) (o) : L (a.extract o (o + 4)) = ((L a).drop o).take 4 := by simp [L]
    simp [Papers.entries, this]
  rw [same]
  unfold layout.entries
  ob o_div _ _ => n hn
  replace hn : n.val = b.val.length / 4 := by simp_all
  refine for_inv (fun j r => r.val.map (·.val) = (List.range j).map fun j => number (((bytes b.val).drop (4 * j)).take 4)) rfl fun j r _ le inv => ?_
  unfold layout.entries_loop.body
  for_next lt
  swap
  · oend; rwa [show j.val = b.val.length / 4 by simp at le lt; omega] at inv
  rename_i k hk
  ob o_mul _ _ => o ho
  ob entry_spec _ _ => x hx
  ob o_push _ _ => r' hr
  oend
  simp [hr, hk, List.range_succ, inv, hx, ho, lt]

theorem getD_val {l : List Usize} {j x} (h : l[j]? = some x) : (l.map (·.val)).getD j 0 = x.val := by simp [h]

theorem check_entry_spec (e least : Slice Usize) (j spans : Usize) : layout.check_entry e j spans least
    ⦃ _ => Good ((e.val.map (·.val)).getD · 0) ((least.val.map (·.val)).getD · 0) spans.val j.val ⦄ok := by
  unfold layout.check_entry
  ob o_rem _ _ => span hs
  replace hs : span.val = j.val % spans.val := by simp_all
  ob o_sidx _ _ => x hx
  ob o_sidx _ _ => low hl
  ob o_assert _ => _ le
  ob o_assert _ => _ pos
  simp only [Good, ← hs, getD_val hx, getD_val hl]
  split <;> rename_i c
  · ob o_sub _ _ => i hi
    ob o_sidx _ _ => y hy
    refine ospec_mono (o_assert _) fun _ same => ⟨le, .inr ⟨by simp_all, ?_⟩⟩
    rw [show j.val - 1 = i.val by simp_all, getD_val hy, same]
  · oend; exact ⟨le, .inl (by simp_all)⟩

theorem check_entries_spec (e least : Slice Usize) (spans : Usize) : layout.check_entries e spans least
    ⦃ _ => ∀ j < e.val.length, Good ((e.val.map (·.val)).getD · 0) ((least.val.map (·.val)).getD · 0) spans.val j ⦄ok := by
  refine for_inv0 (fun n => ∀ j < n, Good ((e.val.map (·.val)).getD · 0) ((least.val.map (·.val)).getD · 0) spans.val j) (by simp) fun j _ le inv => ?_
  unfold layout.check_entries_loop.body
  for_next lt
  swap
  · oend; exact fun i hi => inv i (by simp at lt; omega)
  rename_i k hk
  ob check_entry_spec _ _ _ _ => _ good
  oend
  simp only [hk, Nat.forall_lt_succ_right, true_and]
  exact ⟨lt, inv, good⟩

@[step] theorem checked_spec (b : Slice U8) (slots spans : Usize) (least : Slice Usize) : layout.checked b slots spans least ⦃ e =>
    e.val.map (·.val) = (Papers.entries (arr b.val)).toList ∧ Fit (arr b.val) slots.val spans.val (least.val.map (·.val)) ⦄ok := by
  unfold layout.checked
  ob entries_spec _ => e he
  ob check_entries_spec _ _ _ => _ good
  simp only [o_deref] at good
  simp only [Fit, ← he, List.length_map, size_arr]
  split <;> rename_i c
  · ob o_assert _ => _ h
    oend; exact ⟨rfl, by simpa [c] using congrArg UScalar.val h, good⟩
  · ob o_mul _ _ => n hn
    ob o_assert _ => _ h
    oend; exact ⟨rfl, by rw [if_neg (by scalar_tac)]; scalar_tac, good⟩

theorem place_spec (e : Slice Usize) (j spans : Usize) (depth : Bool) : layout.place e j spans depth ⦃ s =>
    s.val = if depth then j.val % spans.val - (e.val.map (·.val)).getD j.val 0 else (e.val.map (·.val)).getD j.val 0 ⦄ok := by
  unfold layout.place
  split <;> step* <;> simp_all

@[step] theorem table_spec (e : Slice Usize) (spans : Usize) (depth : Bool) :
    layout.table e spans depth ⦃ r => Tabled (e.val.map (·.val)) spans.val depth (zs r.val) ⦄ok := by
  unfold layout.table Tabled
  have place := place_spec e (spans := spans) (depth := depth)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ j, (if depth then j % spans.val - (e.val.map (·.val)).getD j 0 else (e.val.map (·.val)).getD j 0) = p j := ⟨_, fun _ => rfl⟩
  simp only [hp, List.length_map] at place ⊢
  ob o_mul _ _ => n hn
  step as ⟨out, zero, _⟩
  · rfl
  refine for_inv (fun n (r : alloc.vec.Vec field.F) => ∀ j, ∀ s < spans.val, zs r.val (j * spans.val + s) = if j < n ∧ s = p j then 1 else 0) ?_ fun j r _ le inv => ?_
  · intro j s _
    simp only [zs, zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp [z]
  unfold layout.table_loop.body
  for_next lt
  swap
  · oend; intro i hi s hs; simp [inv i s hs, show i < j.val by simp at lt; omega]
  rename_i k hk
  ob place _ => t ht
  ob o_assert _ => _ small
  ob o_mul _ _ => a ha
  ob o_add _ _ => b hb
  ob o_vidxm _ _ => ⟨old, back⟩ ⟨was, set⟩
  oend
  simp only [hk, lt, true_and]
  intro i s hs
  replace small : t.val < spans.val := small
  have same : b.val = i * spans.val + s ↔ i = j.val ∧ s = t.val := by
    rw [hb, ha]
    refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
    obtain c | c | c := lt_trichotomy i j.val
    exacts [by nlinarith, ⟨c, by rw [c] at h; omega⟩, by nlinarith]
  have := inv i s hs
  simp only [zs, set, List.getD_eq_getElem?_getD, List.getElem?_set, (List.getElem?_eq_some_iff.1 was).1, if_true, same] at this ⊢
  split <;> rename_i c
  · simp [c.1, c.2, ht, z]
  · rw [this]; exact if_congr (by grind) rfl rfl
end FV.Layout
