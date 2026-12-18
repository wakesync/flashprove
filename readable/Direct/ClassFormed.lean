-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The form of a class's key. -/
import Direct.ClassRun
namespace Readable
open KL List Model Direct
theorem class_owns {x : Inputs} {C lines K passes} (m : x.menu = some (C, lines)) (h : key x passes = .ok K) :
    K.batch.Owns C.own ∧ K.slots = C.own.head!.shape.prod ∧ K.terms = C.terms ∧ C.own.map (·.number) = range' 1 C.terms.keys.length := by
  obtain ⟨T, o⟩ := key_opened h; obtain ⟨_, -, k, -⟩ := x.ofClass m h
  exact ⟨k.owns, (congrArg (·.slots) o.is).trans (by dsimp only; rw [k.owns.1]; cases C.own <;> rfl), k.terms,
    ext_getElem (by simp [Menu.Class.own, ownOn, ownArrays]; rfl) (by simp [Menu.Class.own, ownOn, ownArrays, add_comm])⟩
/-- **The key is in form.** -/
theorem class_formed {x : Inputs} {C lines passes K} {H : Hiding} (m : x.menu = some (C, lines)) (twins : x.Classed) (e : key x passes = .ok K) (small : K.small)
    (sized : ∀ g, (K.side g).Sized ∧ (K.side g).Rare) (none : ∀ t, H.batch.watch t = []) : let L := K.listing.blinded
    (L.Tidy ∧ L.Coded ∧ L.batch.index.isSome ∧ L.Budgeted H) ∧
    (∀ N, C.terms.question ≠ 0 → C.terms.keys[(L.slim N).own.idxOf L.batch.told]? = some "verdict") ∧ L.batch.Laid := by
  obtain ⟨-, -, t, i, k, -⟩ := twins.tidy e; obtain ⟨a, -, -, d⟩ := class_owns m e
  simp only [forall_mem_cons] at k
  refine ⟨⟨t, ?_, i, Key.hides_blinded.2.1.trans small, fun g => ?_, ⟨k.1.1, _, t.batch.1⟩, none⟩, fun N q => ?_, k.1.2⟩
  · simp only [Key.Coded, forall_mem_cons]; exact ⟨(k.2.1.2.near · · |>.2), (k.2.2.2.1.2.near · · |>.2), (k.1.2.near · · |>.2), nofun⟩
  · have s := sized g; have u := t.each g
    cases g <;> refine ⟨s.1, s.2, fun l => ⟨?_, _, (u l).1⟩⟩ <;> cases l; exacts [k.2.1.1, k.2.2.1.1, k.2.2.2.1.1, k.2.2.2.2.1.1]
  · rw [show (K.listing.blinded.slim N).own = K.batch.own.map (·.id) from map_map]
    have : C.terms.keys.getLast? = some "verdict" := by rw [Ends.Terms.keys, if_neg q]; rfl
    exact (a.told d fun e => by simp [e] at this).trans this
end Readable
