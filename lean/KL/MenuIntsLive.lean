-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsLive.lean: the live layers of an integer model have honest values at their own sizes. -/
import KL.MenuIntsPass
import KL.MenuIntsBlock
namespace KL.Sized
open Finset Function Spec KL.Ints
open Nemotron (tok row)
open Llama (Dial pA cA member made)
attribute [local irreducible] Menu.Mask.live
theorem filled [Reach] [Dial] [Menu.Depth] [Dial.Sound] {B : Batch} [Halved B] (hB : B.tiled) (c : fits B) (k : tame) {w d L} (T : family.Tidy w) (f : family.Format w) (deep : family.Deep w d) (hA : B.admits L)
    {u : ℕ → ℕ → ℕ → ℕ → ℤ} (hu : ∀ a s t c, |u a s t c| ≤ (Menu.most : ℤ)) : Fills (Keyed layerKeys) fun W => Based (tiles B ++ numbers ++ B.layout L) W → W.weights = w →
    (∀ a < B.cards, ∀ s < B.slots, ∀ t < 32 * B.spans, ∀ c ≤ Menu.channel.top, W embedded [a, s, t, c] = u a s t c) → family.Streamed B W →
    (∀ i ≤ d, ∀ e, Ok e → e Menu.channel < Menu.width w → let o := B.start L (e B.card) (e B.slot) (row B e)
      spell ((Menu.stream B i).bits W e) 0 14 = family.code w (fun r => u (e B.card) (e B.slot) (o + r)) i (row B e - o) (e Menu.channel)) → ∀ i ≤ d, ∀ e, Ok e → let _ := shape i w
    (layer B i).At W e ∧ (i ≠ 0 → ((promisedWhole B i).At W e ∧ (inner.inner B i none).own.At W e) ∧ (w i "mask/ints/experts" [0] = 1 → (routing B i).At W e ∧ (promisedPart B i).At W e)) := by
  let X (i a s o) := rows w (fun r => u a s (o + r)) (i - 1)
  let V (i a s t) := middle (Z := shape i w) (w 0) (w i) (X i a s (B.start L a s t)) (t - B.start L a s t)
  let E (i a s t) := last w (fun r => u a s (B.start L a s t + r)) i (t - B.start L a s t)
  have lt {a s r} (m : r < 32 * B.spans) : r - B.start L a s r < 32 * Reach.spans := by have := hA.reach (a := a) (s := s) hB m; omega
  refine (Fills.layers fun i => letI := shape i w; (made (keys := closingKeys) i (closingTables i (w i) (E i)) (closingStores i (w i) (E i)) rfl).appendAt
    ((made (keys := headKeys) i (headTables B i (w 0) (w i) (X i) L) (headStores B i (w 0) (w i) (X i) L) rfl).appendAt ((made (keys := innerKeys) i (innerTables (w 0) (w i) (V i)) (innerStores (w 0) (w i) (V i)) rfl).appendAt
    ((made (keys := halfKeys "") i (halfTables (w i) (fun a s t c => inner.code (w i) (V i a s t) c / 8) "" fun _ _ _ => []) (halfStores (w i) (fun a s t c => inner.code (w i) (V i a s t) c / 8) "" fun _ _ _ => []) rfl).appendAt
    (made (keys := halfKeys "routed_") i (halfTables (w i) (fun a s t => shared (w 0) (w i) (inner.code (w i) (V i a s t))) "routed_" fun a s t => [best (w 0) (w i) (V i a s t)])
      (halfStores (w i) (fun a s t => shared (w 0) (w i) (inner.code (w i) (V i a s t))) "routed_" fun a s t => [best (w 0) (w i) (V i a s t)]) rfl))))).imp ?_
  rintro W M both rfl start S code i hi e he Z
  have based := both.mono (List.subset_append_left ..)
  have H : Here B _ _ _ e := ⟨he, rfl, rfl, rfl⟩
  have ht : row B e < 32 * B.spans := by have := H.span hB; omega
  generalize e B.card = a, e B.slot = s, row B e = t at H ht
  have up (i) (hi : i ≤ d) := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  have cl (i) (hi : i ≤ d) := (good c k T f deep hi).elim fun _ g => closing_fill (Z := shape i W.weights) (B := B) (a := a) (s := s) (M i).1 rfl g.1 (roots T i) (g.2 _ (fun _ => hu a s _) _ (lt ht)).1
  have st (j) (hj : j ≤ d) {e} (H : Here B a s t e) : let b := planes W ⟨.cell, j, "stream"⟩ [a, s, t, e channel]; let x := (X (j + 1) a s (B.start L a s t) (t - B.start L a s t)).code (e channel)
      Bits b 14 ∧ spell b 0 14 = x ∧ W ⟨.cell, j, "stream/x"⟩ [a, s, t, e channel] = sixteenths x ∧ W ⟨.cell, j, "stream/features"⟩ [a, s, t, e three, e channel] = codeFinest.feature (x / 8) (e three) := by
    have p := streamed T S (hj.trans deep.1) i H.ok
    have l : e channel ≤ Menu.width W.weights - 1 := H.ok channel
    have H' := H.update Menu.channel (i := e channel) (Nat.le_of_lt_succ (l.trans_lt (shape_ok i _).1))
    have q := code j hj _ H'.ok (by have := T.width.2; rw [update_self]; omega)
    values [show Menu.stream B j = cell j "stream" _ from rfl, H'.tok, H'.card, H'.slot, H'.row] at q
    values [Norm.stream, Norm.x, show (outer j).channel = channel from rfl, H.tok, q] at p
    exact ⟨p.1, q, p.2⟩
  have cs v := have p := st i hi H; (cl i hi).2 H v p.1 (p.2.1.trans (congrArg (Row.code · _) (rows_eq ..))) (p.2.2.1.trans (congrArg (sixteenths <| Row.code · _) (rows_eq ..)))
  obtain _ | i := i
  · exact ⟨.all (List.forall_mem_singleton.2 (cs fun c hc => (start _ (H.card ▸ Nat.lt_of_le_sub_one hB.broad.1 (he B.card)) _ (H.slot ▸ Nat.lt_of_le_sub_one hB.broad.2.2.1 (he B.slot)) _ ht c
      (Nat.le_of_lt_succ (hc.trans_le (shape_ok 0 _).1))).trans (by simp only [E, last, Nat.add_sub_cancel' start_le]))), nofun⟩
  have A := sound c k (hi.trans deep.1) T f (up _ hi) i.succ_ne_zero
  have G (a s o t ht) : Good _ (X (i + 1) a s o t) := ((good c k T f deep (Nat.le_of_succ_le hi)).choose_spec.2 (fun r => u a s (o + r)) (fun _ => hu a s _) t ht).2
  obtain ⟨p1, p2, p3, p4, p5⟩ := heads_fill hB (based.mono (List.subset_append_left ..)) ⟨both.mono (List.subset_append_right ..), hA⟩ A rfl rfl (fun e => (val_awake e).trans (up i (by omega))) (M _).2.1 G H
    ⟨(cl i (by omega)).1.trans (congrArg Row.carry (rows_eq ..).symm), fun c hc => ⟨by simpa using (st i (by omega) (H.update channel (Nat.le_of_lt_succ hc))).2.2.1,
      fun j hj => by simpa using (st i (by omega) ((H.update three (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hc))).2.2.2⟩⟩ rfl rfl
  obtain ⟨q1, q2, q3, q4, q5⟩ := block_fill H A rfl rfl (based.mono (List.subset_append_right ..)) (M _).2.2.1 (M _).2.2.2.1 (M _).2.2.2.2 (A.middle (G _ _ _ _ (lt ht)) (lt ht))
  refine ⟨.all ?_, fun _ => ⟨⟨⟨nofun, nofun, List.forall_mem_cons.2 ⟨abs_le.1 p4, List.forall_mem_cons.2 ⟨abs_le.1 p5, List.forall_mem_singleton.2 (abs_le.1 q3)⟩⟩⟩, q4⟩,
    q5⟩⟩
  simp only [if_neg i.succ_ne_zero, List.forall_mem_cons]
  exact ⟨cs fun c hc => (q2 c hc).2, p1.1, p1.2.1, p1.2.2, p2, q1.1, q1.2.1, q1.2.2 (p3 (q2 _ (Nat.lt_succ_of_le (he _))).1), nofun⟩
end KL.Sized
