-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadLive.lean: the live layers of a model of the family wide have honest values at their own sizes (after MenuIntsLive). -/
import KL.BroadRuns
import KL.BroadFill
import KL.LlamaFill
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron (tok row)
open Llama (made Tables Stores)
open Sized (channel source)
section
variable [Z : Shape] [Reach] (i : ℕ) (w : Layer) (V : ℕ → ℕ → ℕ → ℕ → ℤ)
def closingTables : Tables := [("outer/length", fun | [a, s, t] => (outer i).rootFields w (V a s t) | _ => []), ("outer/scale", fun | [a, s, t] => (outer i).scaleFields w (V a s t) | _ => []),
  ("stream/rest", fun | [a, s, t, c] => (outer i).restFields w (V a s t) c | _ => [])]
def closingStores : Stores := [("carry", fun | [a, s, t] => ((outer i).row w (V a s t)).carry | _ => 0)]
variable {i V}
theorem closing_fill {W : World} {B : Batch} {a s t e} (M : Llama.Made W i (closingTables i (W.weights i) V) (closingStores i (W.weights i) V)) (H : Here B a s t e) (c : W ⟨.cell, i, "carry"⟩ [a, s, t] = ((outer i).row (W.weights i) (V a s t)).carry)
    (f : (outer i).Fits (W.weights i) (V a s t) ∧ 0 ≤ word (W.weights i) "words/gain" ∧ round (word (W.weights i) "words/gain" * (outer i).length (W.weights i) (V a s t)) 32 < 2 ^ (outer i).spill)
    (v : ∀ c < Z.c + 1, W ⟨.cell, i, source i⟩ [a, s, t, c] = V a s t c) : let b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, e channel]; let x := (outer i).code (W.weights i) (V a s t) (e channel)
    Bits b 14 → spell b 0 14 = x → W ⟨.cell, i, "stream/x"⟩ [a, s, t, e channel] = sixteenths x → (closing B i).At W e := fun b d x => by
  simp only [Llama.Made, closingTables, List.forall_mem_cons] at M
  obtain ⟨⟨T1, T2, T3, -⟩, -⟩ := M
  have := Norm.outer_bits (spacious i).1.1 f.1 rfl H v (by cases i <;> exact T1 _) (by cases i <;> exact T2 _) f.2 (T3 _) b d x c
  exact ⟨fun _ m => this.zero _ (List.mem_of_mem_eraseIdx m), fun _ m => this.bits _ (List.mem_of_mem_take m), this.within⟩
end
attribute [local irreducible] Menu.Mask.live
theorem lived [Reach] [Menu.Depth] {B : Batch} [Sized.Halved B] (hB : B.tiled) (c : fits B) {w d L} (T : family.Tidy w) (f : family.Format w) (deep : family.Deep w d) (A : Solid w d) (hA : B.admits L)
    {u : ℕ → ℕ → ℕ → ℕ → ℤ} (hu : ∀ a s t c, |u a s t c| ≤ (Menu.most : ℤ)) : Fills (Keyed layerKeys) fun W => Based (Sized.tiles B ++ data B ++ B.layout L) W → W.weights = w →
    (∀ a < B.cards, ∀ s < B.slots, ∀ t < 32 * B.spans, ∀ c ≤ Menu.channel.top, W embedded [a, s, t, c] = u a s t c) → family.Streamed B W →
    (∀ i ≤ d, ∀ e, Ok e → e Menu.channel < Menu.width w → let o := B.start L (e B.card) (e B.slot) (row B e)
      spell ((Menu.stream B i).bits W e) 0 14 = family.code w (fun r => u (e B.card) (e B.slot) (o + r)) i (row B e - o) (e Menu.channel)) → ∀ i ≤ d, ∀ e, Ok e → let _ := shape i w
    (layer B i).At W e ∧ (i ≠ 0 → ((promisedWhole B i).At W e ∧ (inner.inner B i none).own.At W e) ∧ (lit (w i) "experts" = 1 → (routing B i).At W e ∧ (promisedPart B i).At W e) ∧ ∀ k ∈ normedKinds, lit (w i) k = 1 → (further B i k).At W e) := by
  let X (i a s t) := rows w (fun r => u a s (B.start L a s t + r)) (i - 1)
  let E (i a s t) := entering w (fun r => u a s (B.start L a s t + r)) i (t - B.start L a s t)
  have s32 : B.spans ≤ Reach.spans := (@Folds.out _ (Sized.folded B) B _ rfl).2
  have lt {a s r} (m : r < 32 * B.spans) : r - B.start L a s r < 32 * Reach.spans := by omega
  refine (Fills.layers fun i => letI := shape i w; ((made (keys := Sized.closingKeys) i (closingTables i (w i) (E i)) (closingStores i (w i) (E i)) rfl).appendAt
    ((body_made B i (w 0) (w i) L (X i)).appendAt (routed_made i (w 0) (w i) fun a s t => middle (w 0) (w i) (X i a s t) (t - B.start L a s t)))).more).imp ?_
  rintro W M both rfl start S code i hi e he Z
  have H : Here B _ _ _ e := ⟨he, rfl, rfl, rfl⟩
  have ht : row B e < 32 * B.spans := by have := H.span hB; omega
  generalize e B.card = a, e B.slot = s, row B e = t at H ht
  have G (i) (hi : i ≤ d) := A.good hi (u := fun r => u a s (B.start L a s t + r)) (fun _ => hu a s _) (lt (a := a) (s := s) ht)
  have ca (i) (hi : i ≤ d) := (M i).1.2 _ (.head _) [a, s, t] (((congrArg (|Row.carry ·|) (rows_eq ..)).symm.trans_le (G i hi).2.2.2.2).trans (by norm_num))
  have st (j) (hj : j ≤ d) {e} (H : Here B a s t e) : let b := planes W ⟨.cell, j, "stream"⟩ [a, s, t, e channel]; let x := (X (j + 1) a s t (t - B.start L a s t)).code
      Bits b 14 ∧ spell b 0 14 = x (e channel) ∧ W ⟨.cell, j, "stream/x"⟩ [a, s, t, e channel] = sixteenths (x (e channel)) ∧
      W ⟨.cell, j, "stream/features"⟩ [a, s, t, e three, e channel] = codeFinest.feature (input (W.weights 0) (x · / 8) (e channel)) (e three) := by
    have p := streamed c T f S (hj.trans deep.1) i H.ok
    have l : e channel ≤ Menu.width W.weights - 1 := H.ok channel
    have H' := H.update Menu.channel (i := e channel) (Nat.le_of_lt_succ (l.trans_lt (shape_ok i _).1))
    have q := code j hj _ H'.ok (by have := T.width.2; rw [update_self]; omega)
    values [show Menu.stream B j = cell j "stream" _ from rfl, H'.tok, H'.card, H'.slot, H'.row] at q
    values [Norm.stream, Norm.x, show (outer j).channel = channel from rfl, H.tok, q] at p
    exact ⟨p.1, q, p.2⟩
  have cs v := have p := st i hi H; closing_fill (M i).1 H (ca i hi) (G i hi).1 v p.1 (p.2.1.trans (congrArg (Row.code · _) (rows_eq ..))) (p.2.2.1.trans (congrArg (sixteenths <| Row.code · _) (rows_eq ..)))
  obtain _ | i := i
  · exact ⟨.all (List.forall_mem_singleton.2 (cs fun c hc => (start _ (H.card ▸ Nat.lt_of_le_sub_one hB.broad.1 (he B.card)) _ (H.slot ▸ Nat.lt_of_le_sub_one hB.broad.2.2.1 (he B.slot)) _ ht c
      (Nat.le_of_lt_succ (hc.trans_le (shape_ok 0 _).1))).trans (by simp only [E, entering, Nat.add_sub_cancel' start_le]))), nofun⟩
  have R (a s t) (m : t < 32 * B.spans) := (A.runs hi (fun r => u a s (B.start L a s t + r)) (fun _ => hu a s _) _ (lt (a := a) (s := s) m)).2 i.succ_ne_zero
  exact (layer_fill (X := X (i + 1)) hB (both.mono (List.subset_append_left ..)) ⟨both.mono (List.subset_append_right ..), hA⟩ (A.2 _ hi i.succ_ne_zero).facts i.succ_ne_zero
    (fun e => (val_awake e).trans ((deep.2 i (by have := deep.1; omega)).trans (if_pos (by omega)))) (fun a s t r h => by simp only [X, h])
    (fun a s t m r m' _ _ h => (R a s t m).2 _ (fun _ => hu a s _) _ (lt m') _ _ h _ (by split_ifs; exacts [.inl rfl, .inr ⟨_, by omega, _, by omega, rfl⟩])) (fun a s t m => (R a s t m).1) (M _).2.1 ((M _).2.2 a s t) H
    ⟨(ca i (by omega)).trans (congrArg Row.carry (rows_eq ..).symm), fun j hj c hc => by simpa using (st i (by omega) ((H.update three (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hc))).2.2.2,
      (st i (by omega) H).2.2.1⟩ cs).imp_right fun k _ => k
end KL.Broad
