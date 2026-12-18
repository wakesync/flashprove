-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- slots.rs and value_copy.rs. -/
import FV.Gen.Funs
import FV.Proof.Value
import FV.Sound.Compile
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Slots

/-- What each slot holds. -/
def held (l : List value.Val) : Values := fun k => (l.getD k .Freed).abs

theorem held_append (a b : List value.Val) (k) : held (a ++ b) k = if k < a.length then held a k else held b (k - a.length) := by unfold held; grind

theorem clone_spec {T : Type} {c : core.clone.Clone T} (h : ∀ x, c.clone x = ok x) (v) : alloc.vec.CloneVec.clone c v ⦃ r => r = v ⦄ok := by
  unfold alloc.vec.CloneVec.clone
  ob oo (Slice.clone_spec fun x _ => h x) => _ rfl
  oend; rfl

@[step] theorem copy_spec (v : value.Val) : value_copy.copy v ⦃ r => r = v ⦄ok := by
  cases v; exact (ospec_ok _).2 rfl
  all_goals exact ospec_bind (clone_spec (fun _ => rfl) _) fun _ e => (ospec_ok _).2 (by rw [e])

theorem widened_spec (inputs : alloc.vec.Vec value.Val) (more) : slots.widened inputs more ⦃ r => held r.val = held inputs.val ∧ r.val.length = inputs.val.length + more.val ⦄ok := by
  refine for_inv (fun i all => held all.val = held inputs.val ∧ all.val.length = inputs.val.length + i) ⟨rfl, rfl⟩ fun i all _ _ ⟨same, n⟩ => ?_
  unfold slots.widened_loop.body
  for_next lt
  · ob o_push _ _ => longer e
    oend
    refine ⟨lt, ‹_›, rfl, .trans (funext fun k => congrArg value.Val.abs ?_) same, by simp [e, n, Nat.add_assoc]⟩
    rw [e]; grind
  · oend; exact ⟨same, by scalar_tac⟩

theorem store_spec (registers : Slice value.Val) (k : Usize) (v) :
    slots.store registers k v ⦃ r => r.val.length = registers.val.length ∧ held r.val = fun j => if j = k.val then v.abs else held registers.val j ⦄ok := by
  unfold slots.store
  ob o_sidxm _ _ => ⟨old, back⟩ ⟨there, put⟩
  refine ospec_mono (o_supdate _ _ _) fun r ⟨_, e⟩ => ⟨by simp [e, put], funext fun j => ?_⟩
  have := (List.getElem?_eq_some_iff.1 there).1
  rw [held, held, e, put, List.set_set]; grind

theorem release_spec (registers : Slice value.Val) (which : Slice Usize) :
    slots.release registers which ⦃ r => r.val.length = registers.val.length ∧ held r.val = fun j => if j ∈ which.val.map (·.val) then .none else held registers.val j ⦄ok := by
  refine for_inv (fun i r => r.val.length = registers.val.length ∧ held r.val = fun j => if j ∈ (which.val.map (·.val)).take i then .none else held registers.val j) (by simp) fun i r _ _ done => ?_
  unfold slots.release_loop.body
  for_next lt
  · ob o_sidx _ _ => k read
    ob store_spec _ _ _ => out ⟨n, e⟩
    oend
    refine ⟨lt, ‹_›, rfl, n.trans done.1, funext fun j => ?_⟩
    simp only [e, done.2, List.take_add_one, List.getElem?_map, read, List.mem_append]
    by_cases same : j = k.val <;> simp [same, value.Val.abs]
  · oend; rwa [List.take_of_length_le (by simpa using lt)] at done

theorem copies_spec (registers : Slice value.Val) (which : Slice Usize) :
    slots.copies registers which ⦃ r => r.val.map (·.abs) = (which.val.map (·.val)).map (held registers.val) ⦄ok := by
  refine for_inv (fun i r => r.val.map (·.abs) = ((which.val.take i).map (·.val)).map (held registers.val)) (by simp) fun i r _ _ done => ?_
  unfold slots.copies_loop.body
  for_next lt
  · ob o_sidx _ _ => k read
    ob o_sidx _ _ => v there
    ob copy_spec _ => _ rfl
    ob o_push _ _ => out e
    oend
    refine ⟨lt, ‹_›, rfl, ?_⟩
    simp only [e, List.take_add_one, read, List.map_append, done]
    simp [held, there]
  · oend; rwa [List.take_of_length_le (by simpa using lt)] at done

open Low.Encode (given)
def abs (d : slots.Done) : Values × ℕ × List ℕ := (held d.registers.val, d.first.val, d.onto.val.map (·.val))

theorem hand_spec (shared registers : Slice value.Val) (first : Usize) (onto : Slice Usize) :
    slots.hand shared registers first onto ⦃ r => held r.1.val = given (held shared.val) (held registers.val, first.val, onto.val.map (·.val)) ⦄ok := by
  refine for_inv (fun i r => held r.1.val = given (held shared.val) (held registers.val, first.val, (onto.val.take i).map (·.val)) ∧
    ∀ k ≥ first.val + i, r.2.val[k]? = registers.val[k]?) ⟨rfl, fun _ _ => rfl⟩ ?_
  rintro i ⟨g, own⟩ - - ⟨done, kept⟩
  unfold slots.hand_loop.body
  for_next lt
  · ob o_add _ _ => k hk
    ob o_sidxm _ _ => ⟨v, back⟩ ⟨there, put⟩
    ob o_any _ => _ -
    ob o_sidx _ _ => x read
    ob store_spec _ _ _ => out ⟨-, e⟩
    oend
    refine ⟨lt, ‹_›, rfl, ?_, fun j later => by rw [put, List.getElem?_set_ne (by omega), kept j (by omega)]⟩
    rw [hk, kept _ le_rfl] at there
    have n : min i.val onto.val.length = i.val := by scalar_tac
    simp only [e, done, List.take_add_one, read, given, List.map_append, List.zipIdx_append, List.foldl_append]
    simp [held, there, n]
  · oend; rwa [List.take_of_length_le (by simpa using lt)] at done

theorem give_spec (shared : Slice value.Val) (ended : Slice slots.Done) :
    slots.give shared ended ⦃ r => held r.1.val = (ended.val.map abs).foldl given (held shared.val) ⦄ok := by
  refine for_inv (fun i r => held r.1.val = ((ended.val.take i).map abs).foldl given (held shared.val) ∧ ∀ k ≥ i, r.2.val[k]? = ended.val[k]?) ⟨rfl, fun _ _ => rfl⟩ ?_
  rintro i ⟨g, left⟩ - - ⟨done, kept⟩
  unfold slots.give_loop.body slots.hand_all
  for_next lt
  · ob o_sidxm _ _ => ⟨d, back⟩ ⟨there, put⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, bind_assoc]
    ob hand_spec _ _ _ _ => ⟨out, _⟩ e
    simp only [bind_tc_ok, uncurry_apply_pair]; oend
    refine ⟨lt, ‹_›, rfl, ?_, fun j later => by rw [put, List.getElem?_set_ne (by omega), kept j (by omega)]⟩
    rw [kept _ le_rfl] at there
    rw [List.take_add_one, there, List.map_append, List.foldl_append, ← done, e, o_deref]; rfl
  · oend; rwa [List.take_of_length_le (by simpa using lt)] at done
end FV.Slots
