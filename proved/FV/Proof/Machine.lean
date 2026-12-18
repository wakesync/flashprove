-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- machine.rs runs what Low.compile wrote. Sections.lean has section_spec. -/
import FV.Gen.Funs
import FV.Proof.Par
import FV.Proof.Sections
import FV.Proof.Slots
import FV.Proof.OpSum
import FV.Proof.OpTable
import FV.Proof.OpBits
import FV.Proof.OpView
import FV.Proof.OpCoin
import FV.Proof.OpStep
import FV.Proof.OpClient
import FV.Proof.OpLate
import FV.Proof.OpFar
open Aeneas Aeneas.Std Result Tie fv
open Quick.Run (L)
open FV.Numbers (Ahead)
open FV.Slots (held)
namespace FV.Machine
open Low.Encode (counted digits places text Task after stageNumbers)

theorem dispatch_spec {g : OpGroup} {group : Usize} (h : group.val = g.number) (code : Usize) (x : value.Args) (w : Slice Usize) :
    dispatch.run group code x w ⦃ v => v.abs = g.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  have same (k : Usize) : group = k ↔ g.number = k.val := by rw [← h]; exact ⟨congrArg _, UScalar.eq_of_val_eq⟩
  unfold dispatch.run; ob o_assert _ => _ _
  simp only [same, UScalar.ofNatCore_val_eq]
  cases g <;> simp only [OpGroup.number, Nat.reduceEqDiff, ↓reduceIte]
  exacts [OpSum.run_spec _ _ _, OpTable.run_spec _ _ _, OpBits.run_spec _ _ _, OpView.run_spec _ _ _,
    OpCoin.run_spec _ _ _, OpStep.run_spec _ _ _, OpClient.run_spec _ _ _, OpLate.run_spec _ _ _, OpFar.run_spec _ _ _]

theorem entry {l : List Usize} {xs} (h : l.map (·.val) = xs) {k : ℕ} {x} (e : l[k]? = some x) {n} (g : xs[k]? = some n) : x.val = n := by
  simpa [← h, e] using g

variable {code : Slice U8} {pos start : Usize} {l : List ℕ} {s : Low.Encode.Step} {forms : Slice Usize} (g registers : Slice value.Val) (which own : Slice Usize)
  {table : Slice Usize} {names : _root_.Array ℕ} (looked : table.val.map (·.val) = names.toList)

include looked in
theorem perform_spec {form : Slice Usize} (same : form.val.map (·.val) = s.form) (named : s.names.map (names.getD · 0) = s.slots) (ahead : Ahead code pos (s.names ++ l)) :
    machine.perform registers which form table ⟨g, forms, code, start⟩ pos
      ⦃ r => Ahead code r.1 l ∧ r.2.1.val.length = registers.val.length ∧ held r.2.1.val = s.run registers.val.length (held g.val) (held registers.val) ⦄ok := by
  unfold machine.perform
  ob o_sidx _ _ => args count
  replace count : args.val = s.instr.args.length := entry same count rfl
  ob o_sidx _ _ => all total
  ob Numbers.look_up_spec ahead ((entry same total rfl).trans (by simp [← named])) _ looked => ⟨next, buffer⟩ ⟨filled, ahead⟩
  rw [named] at filled
  ob o_sidx _ _ => group hg
  ob o_sidx _ _ => op ho
  ob o_srange' _ _ => read ⟨-, -, hr⟩
  ob o_srange' _ _ => words ⟨-, -, hw⟩
  ob dispatch_spec (g := s.instr.group) (entry same hg rfl) _ _ _ => v hv
  ob o_sidx _ _ => result ht
  ob Slots.store_spec _ _ _ => stored ⟨n, hs⟩
  ob o_add _ _ => after ha
  ob o_srange' _ _ => frees ⟨room, -, hf⟩
  ob Slots.release_spec _ _ => released ⟨n', e⟩
  oend
  refine ⟨ahead, n'.trans n, ?_⟩
  dsimp only at hr hw hf room ⊢
  replace ha : after.val = args.val + 1 := ha
  have reads : read.val.map (·.val) = s.instr.args := by
    have := congrArg (List.take args.val) filled
    rw [List.take_take, Nat.min_eq_left (by omega), Low.Encode.Step.slots, List.take_left' count.symm] at this
    rw [hr, ← this]; simp
  have writes : result.val = s.result := by
    have := congrArg (·[args.val]?) filled
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_map, ht] at this
    simpa [Low.Encode.Step.slots, count] using this
  have empties : frees.val.map (·.val) = s.frees := by
    rw [hf, ← List.drop_take, List.map_drop, List.map_take, filled, ha, count]; simp [Low.Encode.Step.slots]
  have tail : words.val.map (·.val) = s.instr.words := by
    rw [hw, List.take_of_length_le (by simp), List.map_drop, same]; rfl
  rw [e, hs, hv, empties, writes, tail, entry same ho rfl]
  unfold Low.Encode.Step.run Instr.eval
  rw [← reads, List.map_map, value.Args.vals]
  simp only [← Slots.held_append]; rfl

variable {shared : _root_.Array ℕ} (same : forms.val.map (·.val) = shared.toList)
include same

include looked in
theorem step_spec (listed : s.listed shared) (named : s.names.map (names.getD · 0) = s.slots) (ahead : Ahead code pos (s.numbers ++ l)) :
    machine.step registers which own table ⟨g, forms, code, start⟩ pos
      ⦃ r => Ahead code r.1 l ∧ r.2.1.val.length = registers.val.length ∧ held r.2.1.val = s.run registers.val.length (held g.val) (held registers.val) ⦄ok := by
  unfold machine.step
  rw [Low.Encode.Step.numbers, List.cons_append, List.append_assoc] at ahead
  ob Numbers.number_spec ahead => ⟨place, next⟩ ⟨hp, ahead⟩
  split <;> rename_i zero
  · rw [if_pos (by rw [← hp, zero]; rfl)] at ahead
    ob Numbers.number_spec ahead => ⟨n, first⟩ ⟨hn, ahead⟩
    ob Numbers.fill_spec ahead hn _ => ⟨last, buffer⟩ ⟨filled, ahead, -⟩
    ob o_srange' _ _ => form ⟨-, -, e⟩
    ob perform_spec _ _ _ looked (by rw [e, ← filled]; simp) named ahead => ⟨_, _, _⟩ h
    oend; exact h
  · have positive : s.shared ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (hp.trans h))
    rw [if_neg positive] at ahead
    obtain ⟨length, entries⟩ := (of_decide_eq_true listed).resolve_left positive
    ob o_sub _ _ => before hb
    ob o_sidx _ _ => n hn
    ob o_add _ _ => last hl
    ob o_srange' _ _ => form ⟨-, -, e⟩
    rw [show before.val = s.shared - 1 by scalar_tac] at hn
    replace hn := entry same hn (Array.getElem?_toList.trans length)
    ob perform_spec _ _ _ looked (by rw [e, List.map_take, List.map_drop, same, ← entries]; simp [hl, hp, hn]) named ahead => ⟨_, _, _⟩ h
    oend; exact h

include looked in
theorem steps_spec {steps : List Low.Encode.Step} (listed : ∀ s ∈ steps, s.listed shared ∧ s.names.map (names.getD · 0) = s.slots)
    (ahead : Ahead code pos (steps.flatMap (·.numbers) ++ l))
    {count : Usize} (length : count.val = steps.length) {n} (size : registers.val.length = n) :
    machine.steps registers which own table count ⟨g, forms, code, start⟩ pos 
      ⦃ r => held r.1.val = steps.foldl (Low.Encode.Step.run n (held g.val)) (held registers.val) ∧ r.1.val.length = n ⦄ok := by
  refine for_inv (fun i r => held r.1.val = (steps.take i).foldl (Low.Encode.Step.run n (held g.val)) (held registers.val) ∧ r.1.val.length = n ∧
    Ahead code r.2.2.2 ((steps.drop i).flatMap (·.numbers) ++ l)) ⟨rfl, size, ahead⟩ ?_
  rintro i ⟨old, _, _, here⟩ - - ⟨done, rfl, ahead⟩
  unfold machine.steps_loop.body
  for_next lt
  · have lt' : i.val < steps.length := by omega
    rw [List.drop_eq_getElem_cons lt', List.flatMap_cons, List.append_assoc] at ahead
    ob step_spec _ _ _ _ looked same (listed _ (List.getElem_mem lt')).1 (listed _ (List.getElem_mem lt')).2 ahead => ⟨next, new, _, _⟩ ⟨ahead, n, e⟩
    oend
    refine ⟨lt, ‹_›, rfl, ?_, n, ahead⟩
    rw [List.take_succ_eq_append_getElem lt', List.foldl_append, ← done]; exact e
  · oend; exact ⟨by rwa [List.take_of_length_le (by omega)] at done, rfl⟩

omit same in
theorem skipped {parts : List (List ℕ)} (ahead : Ahead code pos (parts.flatten ++ l)) {t : ℕ} {x next : Usize}
    (place : (places parts)[t]? = some x.val) (e : next.val = pos.val + x.val) : Ahead code next ((parts.drop t).flatten ++ l) := by
  have sum (l : List (List ℕ)) (n) : l.foldl (fun n l => n + (l.flatMap digits).length) n = n + (l.flatten.flatMap digits).length := by
    induction l generalizing n <;> simp_all [Nat.add_assoc]
  rw [places, List.getElem?_scanl] at place
  split at place; swap; cases place
  rw [← List.take_append_drop t parts, List.flatten_append, List.append_assoc, Ahead, List.flatMap_append] at ahead
  rw [Ahead, Numbers.rest, e, ← List.drop_drop, ← Numbers.rest, ahead, ← Option.some.inj place, sum, Nat.zero_add, List.drop_left]

variable {texts : List (List ℕ)} {rest : List ℕ} (laid : Ahead code start (texts.flatten ++ rest))
include laid

omit same in
theorem found {k : ℕ} {text} {x here : Usize} (there : texts.toArray[k]? = some text) (place : (places texts).toArray[k]? = some x.val) (e : here.val = start.val + x.val) :
    ∃ l, Ahead code here (text ++ l) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (List.getElem?_toArray ▸ there)
  have := skipped laid (List.getElem?_toArray ▸ place) e
  exact ⟨_, by rwa [List.drop_eq_getElem_cons lt, List.flatten_cons, List.append_assoc] at this⟩

include looked in
theorem parts_spec {parts : List (ℕ × ℕ × List Low.Encode.Step)} (told : ∀ p ∈ parts, texts.toArray[p.1]? = some (text p.2.2) ∧ (places texts).toArray[p.1]? = some p.2.1 ∧
    ∀ s ∈ p.2.2, s.listed shared ∧ s.names.map (names.getD · 0) = s.slots) {starts : Slice Usize} (hp : starts.val.map (·.val) = parts.map (·.2.1)) {n} (size : registers.val.length = n) :
    machine.parts registers which own table starts ⟨g, forms, code, start⟩ ⦃ r => held r.1.val = (parts.flatMap (·.2.2)).foldl (Low.Encode.Step.run n (held g.val)) (held registers.val) ⦄ok := by
  have length : starts.len.val = parts.length := by simpa using congrArg List.length hp
  refine for_inv (fun i r => held r.1.val = ((parts.take i).flatMap (·.2.2)).foldl (Low.Encode.Step.run n (held g.val)) (held registers.val) ∧ r.1.val.length = n) ⟨rfl, size⟩ ?_
  rintro i ⟨old, _, _⟩ - - ⟨done, size⟩
  unfold machine.parts_loop.body
  for_next lt
  · have lt' : i.val < parts.length := by omega
    obtain ⟨there, place, listed⟩ := told _ (List.getElem_mem lt')
    ob o_sidx _ _ => x hx; ob o_add _ _ => here e
    obtain ⟨_, ahead⟩ := found laid there (place.trans (congrArg some (entry hp hx (by simp [lt'])).symm)) e
    ob Numbers.number_spec ahead => ⟨count, first⟩ ⟨hc, ahead⟩
    ob steps_spec _ _ _ _ looked same listed ahead hc size => ⟨new, _, _⟩ ⟨e, size⟩
    oend
    refine ⟨lt, ‹_›, rfl, ?_, size⟩
    rw [List.take_succ_eq_append_getElem lt', List.flatMap_append, List.foldl_append, ← done, List.flatMap_singleton]; exact e
  · oend; rwa [List.take_of_length_le (by omega)] at done

theorem task_spec {t : Task} (told : t.told shared texts.toArray (places texts).toArray) (ahead : Ahead code pos (counted t.call ++ l)) :
    machine.task ⟨g, forms, code, start⟩ pos ⦃ r => Slots.abs r = (t.own (held g.val), t.first, t.onto) ⦄ok := by
  obtain ⟨there, place, gives, listed⟩ := of_decide_eq_true told
  unfold machine.task
  ob Numbers.list_spec ahead => ⟨call, _⟩ ⟨hb, -⟩
  ob o_vidx _ _ => x hx
  ob o_add _ _ => here e
  obtain ⟨_, ahead⟩ := found laid there (by simpa [← hb, show call.val[0]? = _ from hx] using place) e
  simp only [Task.text, List.append_assoc] at ahead
  ob Numbers.list_spec (xs := [_, _, _, _]) ahead => ⟨sizes, _⟩ ⟨hs, ahead⟩
  ob Numbers.list_spec ahead => ⟨onto, _⟩ ⟨ho, ahead⟩
  ob Numbers.list_spec ahead => ⟨named, _⟩ ⟨ht, ahead⟩
  ob o_vidx _ _ => size hn
  ob Slots.widened_spec _ _ => empty ⟨widened, n⟩
  iterate 4 ob o_any _ => _ -
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  ob Numbers.spread_spec _ _ => table looked
  ob Numbers.list_spec ahead => ⟨starts, _⟩ ⟨hp, -⟩
  ob parts_spec _ _ _ _ (by simpa only [o_deref, hb, ht] using looked) same laid listed (by rwa [o_deref]) (n.trans ((Nat.zero_add _).trans (entry hs hn rfl))) => ⟨last, _, _⟩ ran
  ob o_vidx _ _ => first hf
  ob Numbers.spread_spec _ _ => slots given
  oend
  exact Prod.ext (ran.trans (congrArg (List.foldl _ · _) widened)) (Prod.ext (entry hs hf rfl) (given.trans (by rw [o_deref, o_deref, hb, ho, gives])))

theorem stage_spec {stage : List Task} (listed : ∀ t ∈ stage, t.told shared texts.toArray (places texts).toArray) (ahead : Ahead code pos (stageNumbers stage ++ l)) :
    machine.stage g forms code start pos ⦃ r => Ahead code r.1 l ∧ held r.2.val = after (held g.val) stage ⦄ok := by
  unfold machine.stage
  rw [stageNumbers, List.append_assoc] at ahead
  ob Numbers.list_spec ahead => ⟨calls, first⟩ ⟨hp, ahead⟩
  ob o_sub _ _ => n ⟨-, hn⟩
  replace hn : n.val = stage.length := by have := congrArg List.length hp; simp [places] at this; scalar_tac
  let ran (t : Task) := (t.own (held g.val), t.first, t.onto)
  refine ospec_bind (Par.map_eq (some <| Slots.abs ·) ((stage.map ran)[·]?) fun i lt => ?_) fun ended he => ?_
  · closure; ob o_sidx _ _ => x hx; ob o_add _ _ => next e
    have := skipped ahead (t := i.val) (by simp [← hp, o_deref calls ▸ hx]) e
    rw [← List.map_drop, List.drop_eq_getElem_cons (hn ▸ lt), List.map_cons, List.flatten_cons, List.append_assoc] at this
    exact ospec_mono (task_spec _ same laid (listed _ (List.getElem_mem _)) this) fun _ h => by simp [h, hn ▸ lt, ran]
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  ob Slots.give_spec _ _ => ⟨out, _⟩ gave
  ob o_vidx _ _ => x hx
  ob o_add _ _ => next e
  oend
  have all : ended.val.map Slots.abs = stage.map ran := List.map_injective_iff.2 (Option.some_injective _) <|
    (List.map_map.trans he).trans (List.ext_getElem (by simp [hn]) (by simp +contextual))
  exact ⟨by simpa [hn, ← List.map_drop] using skipped ahead (t := n.val) (by simp [← hp, hx]) e, gave.trans ((congrArg (List.foldl _ _) all).trans List.foldl_map)⟩

theorem stages_spec {stages : List (List Task)} (listed : ∀ stage ∈ stages, ∀ t ∈ stage, t.told shared texts.toArray (places texts).toArray)
    (ahead : Ahead code pos (stages.flatMap stageNumbers)) {count : Usize} (length : count.val = stages.length) :
    machine.stages g forms count code start pos ⦃ r => held r.val = stages.foldl after (held g.val) ⦄ok := by
  refine for_inv (fun i r => held r.1.val = (stages.take i).foldl after (held g.val) ∧ Ahead code r.2 ((stages.drop i).flatMap stageNumbers)) ⟨rfl, ahead⟩ ?_
  rintro i ⟨old, here⟩ - - ⟨done, ahead⟩
  unfold machine.stages_loop.body
  for_next lt
  · have lt' : i.val < stages.length := by omega
    rw [List.drop_eq_getElem_cons lt', List.flatMap_cons] at ahead
    ob stage_spec _ same laid (listed _ (List.getElem_mem lt')) ahead => ⟨next, new⟩ ⟨ahead, e⟩
    oend
    refine ⟨lt, ‹_›, rfl, ?_, ahead⟩
    rw [List.take_succ_eq_append_getElem lt', List.foldl_append, ← done]; exact e
  · oend; rwa [List.take_of_length_le (by omega)] at done

omit same laid in
theorem run_spec {α : Type} {n} {m : Low.M (List Reg × α)} {code a} (compiled : Low.compile n m = .ok (code, a))
    {s : Slice U8} (same : ByteIo.bytes s.val = L code) (inputs : alloc.vec.Vec value.Val) :
    machine.run s inputs ⦃ outputs => ∃ ν rs, m.Returns ν (rs, a) ∧
      inputs.val.map (·.abs) = (List.range n).map ν ∧ outputs.val.map (·.abs) = rs.map ν ⦄ok := by
  obtain ⟨l, rfl, listed, sound⟩ := Low.Encode.compile_ok compiled
  have ahead : Ahead s 0#usize l.numbers := same.trans (Quick.Run.L_toByteArray _)
  unfold machine.run
  ob Numbers.list_spec (xs := [_, _, _, _]) ahead => ⟨sizes, _⟩ ⟨hs, ahead⟩
  ob Numbers.list_spec ahead => ⟨outputs, _⟩ ⟨ho, ahead⟩
  ob Numbers.list_spec ahead => ⟨forms, _⟩ ⟨hf, ahead⟩
  ob o_vidx _ _ => given hg
  ob o_assert _ => _ rfl
  ob o_vidx _ _ => _ -
  ob Slots.widened_spec _ _ => first ⟨widened, -⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  ob o_vidx _ _ => count hc
  ob o_vidx _ _ => length hl
  ob o_add _ _ => here e
  have := skipped (parts := [_]) (by rwa [List.flatten_singleton]) (t := 1) (by simp [places, entry hs hl rfl]) e
  ob stages_spec _ (by rwa [o_deref]) ahead (fun _ a _ b => List.all_eq_true.1 listed _ (List.mem_flatten_of_mem a b)) this (entry hs hc rfl) => last ran
  refine ospec_mono (Slots.copies_spec _ _) fun out e => ?_
  obtain ⟨ν, rs, returns, begins, ends⟩ := sound (inputs.val.map (·.abs)) (by simpa using entry hs hg rfl)
  refine ⟨ν, rs, returns, begins, ?_⟩
  have start : held inputs.val = ((inputs.val.map (·.abs)).getD · .none) := funext fun k => (List.getD_map _ value.Val.Freed value.Val.abs).symm
  rw [e, ← ends, o_deref, o_deref, ho, Low.Encode.Listing.eval, ← start, ← widened]
  exact congrArg l.outputs.map ran
end FV.Machine
