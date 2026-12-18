-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Requests
import Proofs.Serves.Page

/-! An opening that passes among all passes alone. -/

noncomputable section
open scoped Classical
namespace Proofs.Serves
open Statements Proofs.Prover DeterministicAlgorithm
variable {P : HolographicProtocol}

theorem mem_of_lookup {l : List (ℕ × ℕ)} {a b} (e : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨x, y, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp

theorem mapM_from {α β : Type} {h} {f : α → Check β} {y} : ∀ {l z}, Check.at h (List.mapM f l) = some z → y ∈ z → ∃ x, Check.at h (f x) = some y
  | [], z, e, m => by cases e; cases m
  | a :: l, z, e, m => by
    simp only [List.mapM_cons, Check.at_bind, Check.at_pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨y, one, w, rest, rfl⟩ := e
    obtain rfl | m := List.mem_cons.1 m
    exacts [⟨a, one⟩, mapM_from rest m]

theorem opening_names {h p root second outcome file y} (one : Check.at h (P.readOpening p root second outcome file) = some y) : y.1 = number (file.take 4) := by
  simp only [HolographicProtocol.readOpening, Reading.at_whole, FlashProve.Compiler.finished, Reading.at_bind, Reading.at_read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at one
  obtain ⟨_, ⟨_, ⟨-, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, k⟩, -, rfl⟩ := one
  split at k
  · cases k; rfl
  · cases k

theorem read_small {hash C proof evidence all slot v} (e : (P.readOpenings C proof evidence all).evaluate hash slot = some v) : slot < P.maxBatchSize proof.1 ∧ slot < 256 ^ 4 := by
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, evaluate_bind, evaluate_pure] at e
  obtain ⟨l, e, found⟩ := Option.bind_eq_some_iff.1 e
  replace e : Check.at _ _ = _ := e
  simp only [HolographicProtocol.checkOpenings, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨x, -, z, each, _, -, rfl⟩ := e
  obtain ⟨file, one⟩ := mapM_from each (mem_of_lookup found)
  refine ⟨readOpening_lt one, (opening_names one).trans_lt ((Nat.ofDigits_lt_base_pow_length (by norm_num) fun d m => ?_).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp)))⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 m; exact b.toNat_lt

theorem mapM_mem {α β : Type} {h} {f : α → Check β} {x} : ∀ {l z}, Check.at h (List.mapM f l) = some z → x ∈ l → ∃ y ∈ z, Check.at h (f x) = some y
  | a :: l, z, e, m => by
    simp only [List.mapM_cons, Check.at_bind, Check.at_pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨y, one, w, rest, rfl⟩ := e
    obtain rfl | m := List.mem_cons.1 m
    · exact ⟨y, .head _, one⟩
    · exact (mapM_mem rest m).imp fun _ k => ⟨.tail _ k.1, k.2⟩

/-- It is read at the slot that it names. -/
theorem read_one {hash C proof evidence file slot v} (mem : file ∈ evidence) (named : number (List.take 4 file) = slot)
    (e : (P.readOpenings C proof evidence).evaluate hash slot = some v) : (P.readOpenings C proof [file] false).evaluate hash slot = some v := by
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, evaluate_bind, evaluate_pure] at e ⊢
  obtain ⟨l, e, found⟩ := Option.bind_eq_some_iff.1 e
  replace e : Check.at _ _ = _ := e
  show (Check.at _ _).bind _ = _
  simp only [HolographicProtocol.checkOpenings, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff, Option.some.injEq,
    Option.ite_none_right_eq_some, if_true] at e
  obtain ⟨x, batch, z, each, _, ⟨all, -⟩, rfl⟩ := e
  obtain ⟨y, my, one⟩ := mapM_mem each mem
  have own : y.1 = slot := (opening_names one).trans named
  have pos : 1 ≤ P.maxBatchSize proof.1 := by
    have := all.length_eq; have := List.length_pos_of_mem my; simp only [List.length_map, List.length_range] at *; omega
  simp only [HolographicProtocol.checkOpenings, List.mapM_cons, List.mapM_nil, Check.at_bind, Check.at_pure, Check.at_guard, batch, one, Option.bind_some, Bool.false_eq_true, if_false,
    List.length_singleton, pos, if_true]
  obtain rfl : y = (slot, v) := List.inj_on_of_nodup_map (all.nodup_iff.2 List.nodup_range) my (mem_of_lookup found) own
  simp [List.lookup]

end Proofs.Serves
