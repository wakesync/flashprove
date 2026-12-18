-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Own
import Sets.Fastest.Laid
import Consts.Roomed
open KL KL.Klv KL.Bridge Readable Readable.Roll Consts Fastest
theorem Fastest256K.constant {r : Room} {passes K files d Y k} (h : r.Ran passes K) (m : k ∈ keys) (U : r.inputs.lineup = .every chunked k.2.2.1 k.2.2.2) (room : Texts.Room d Y r.inputs.lineup r.text false)
    (c : r.inputs.Counts Y ((ending k.2.2.1 k.2.2.2).at (across Y.terms Y.slots) Y.terms.toManner) 256) (q : Y.terms = terms k.1 ∧ Y.slots = k.2.1) (flat : r.inputs.packed = false) : let N := r.labels files K.listing
    (∀ H A, tied (K.listing.papers N H A) r.setup) ∧ K.listing.Constant N r.setup (.ofEvery Z k.2.2.1 k.2.2.2) (honest k.2.2.1) d r.text := by
  intro N
  obtain ⟨_, -, plain, e, tied, w⟩ := h.tie (files := files) c fine tests room (.inr ⟨_, _, _, U⟩); obtain ⟨z, v, s, o⟩ := h.counts (files := files) plain c (e ▸ rfl)
  obtain ⟨⟨x, -, y⟩, u, -⟩ := w (K.listing.job N r.setup (.ofEvery Z k.2.2.1 k.2.2.2) (honest k.2.2.1)) (pairMeaning (K.listing.slim N).unfed r.setup)
  have a : K.terms = terms k.1 := z.same.1.trans q.1; have b : K.slots = k.2.1 := z.same.2.1.trans q.2
  rw [flat, c.1.1, q.1] at s; replace s : K.listing.shared = false := s; replace o := o N; rw [← model m, ← z.same.1, ← z.same.2.1] at o
  rw [U] at e; obtain ⟨E, e⟩ : ∃ E, r.setup = spread chunked k.2.2.1 k.2.2.2 E := ⟨_, e⟩
  refine ⟨tied, ?_⟩; clear tied w; rw [e] at x y u ⊢; unfold Key.Constant; intro J V T W
  obtain ⟨⟨f, g⟩, ⟨i, -⟩, -⟩ := meets m W E ⟨a, b, v⟩; have door : W.part.door.lets True := Door.opened_lets.2 trivial
  refine ⟨⟨y, single_every, nofun⟩, ?_, ⟨congrArg (·.prompted) a, congrArg (·.test.told) a⟩, i, by rw [s]; exact g, ?_, x.blank g.1, u⟩
  · simp only [s, cond, flatSizes, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open door]; exact ⟨⟨if_pos (h.formed plain).1.2.2, f⟩, trivial⟩
  · generalize g : W.part.own = own; unfold J Key.job; rw [s]; subst g
    exact kept m (K.listing.slim N).unfed E ⟨a, b, v⟩ (own := W.part.own) (by rw [show W.part.own = _ from o, ← show _ = K.terms from (f.2.2.2.2.1 _ (.head _)).1]; exact cut_numbered fun _ _ => rfl)
