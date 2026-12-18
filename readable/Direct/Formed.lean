-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The form of the text's key. -/
import Direct.TidyKey
import Direct.Owned
import Direct.Counted
import Direct.ScopedPapers
namespace Readable
open KL List
theorem Program.Laid.near {P : Program} (h : P.Laid) : ∀ x ∈ P.near, x.2 = codeOf (2 ^ 31) (2 ^ 27) 0 ∧ x.2.johnson ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140 := fun _ m => by
  obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨a, b, c⟩ := h.2 q e
  have k : (codeOf (2 ^ 31) (2 ^ 27) 0).johnson ∧ errSample (2 * 4096) (codeOf (2 ^ 31) (2 ^ 27) 0) ≤ 1 / 2 ^ 140 := by decide +kernel
  rw [a, b]; exact ⟨rfl, k.1, le_trans (by unfold errSample; gcongr) k.2⟩
def listOf : List ℕ × Main.Given → Option (List ℕ × Bool × Array ℕ) | (s, .first l) => some (s, false, l) | (s, .depth l) => some (s, true, l) | _ => none
/-- The layout lists, with their shapes. -/
theorem Program.Laid.lists {P : Program} (h : P.Laid) : Forall₂ (fun q y => q.2 = y.2 ∧ (q.1, tops y.1) ∈ P.shapes) P.lists (P.laid.filterMap listOf) := by
  rw [← h.1, Program.lists, shapes]; clear h
  induction P.data with
  | nil => exact .nil
  | cons x l ih =>
    replace ih := ih.imp fun _ _ => And.imp_right (mem_cons_of_mem (x.1, tops x.2.1))
    obtain ⟨_, _, _ | _ | _ | _ | _⟩ := x <;> first | exact ih | exact .cons ⟨rfl, .head _⟩ ih
/-- **The key is in form.** The premises on numbers are closed by evaluation. -/
theorem key_formed {x passes K} {H : Hiding} (plain : x.Seated) (twins : x.Twinned) (e : key x passes = .ok K) (small : K.small) (sized : ∀ g, (K.side g).Sized ∧ (K.side g).Rare)
    (none : ∀ t, H.batch.watch t = []) : let L := K.listing
    (L.Tidy ∧ L.Coded ∧ L.batch.index.isSome ∧ L.Budgeted H) ∧
    (∀ g, let C := K.side g; C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.near.map (·.2) = some (codeOf (2 ^ 31) (2 ^ 27) 0)) ∧
    (L.batch.Owns x.own ∧ L.slots = x.own.head!.shape.prod ∧ L.terms = x.terms ∧ ∀ N, x.terms.question ≠ 0 → x.terms.keys[(L.slim N).own.idxOf L.batch.told]? = some "verdict") ∧ L.batch.Laid := by
  obtain ⟨-, t, i, k, o⟩ := twins.tidy e; obtain ⟨a, b, c, d⟩ := key_owns plain e
  simp only [forall_mem_cons] at k o
  have near {P : Program} (h : P.Laid) (i : P.index.isSome) : P.near.map (·.2) = some (codeOf (2 ^ 31) (2 ^ 27) 0) :=
    let ⟨y, m⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.trans i : P.near.isSome); by rw [Program.near, m, ← (h.near y m).1]; rfl
  refine ⟨⟨t, ?_, i, small, fun g => ?_, ⟨k.1.1, _, t.batch.1⟩, none⟩, fun g => ?_, ⟨a, b, c, fun N q => ?_⟩, k.1.2⟩
  · simp only [Key.Coded, forall_mem_cons]; exact ⟨(k.2.1.2.near · · |>.2), (k.2.2.2.1.2.near · · |>.2), (k.1.2.near · · |>.2), nofun⟩
  · have s := sized g; have u := t.each g
    cases g <;> refine ⟨s.1, s.2, fun l => ⟨?_, _, (u l).1⟩⟩ <;> cases l; exacts [k.2.1.1, k.2.2.1.1, k.2.2.2.1.1, k.2.2.2.2.1.1]
  · cases g; exacts [⟨o.1.1, o.1.2.1, near k.2.1.2 o.1.2.2⟩, ⟨o.2.1.1, o.2.1.2.1, near k.2.2.2.1.2 o.2.1.2.2⟩]
  · rw [show (K.listing.slim N).own = K.batch.own.map (·.id) from map_map]
    have : x.terms.keys.getLast? = some "verdict" := by rw [Ends.Terms.keys, if_neg q]; rfl
    exact (a.told d fun e => by simp [e] at this).trans this
end Readable
