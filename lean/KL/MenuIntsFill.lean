-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsFill.lean: the honest values of an integer layer's norm and attention meet their rules, at a model's sizes (after LlamaFill). -/
import KL.MenuIntsValid
import KL.LlamaTotal
set_option linter.unusedSectionVars false
namespace KL.Sized
open Finset Function Spec KL.Ints
open Nemotron (tok row each Axis.tile Axis.key Axis.keyspan)
open Llama (Dial Dial.cells Dial.Sound turnBits soft attended spare pA cA Packed sum_tile Tables Stores)
variable [Z : Shape] [Reach] [Dial]
open Reach (more)
section
variable (B : Batch) (i : ℕ) (w₀ w : Layer) (V : ℕ → ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℕ → Row) (L : Starts)
def closingTables : Tables := [("outer/length", fun | [a, s, t] => (outer i).rootFields w (V a s t) | _ => []), ("outer/scale", fun | [a, s, t] => (outer i).scaleFields w (V a s t) | _ => []),
  ("stream/rest", fun | [a, s, t, c] => (outer i).restFields w (V a s t) c | _ => [])]
def closingStores : Stores := [("carry", fun | [a, s, t] => ((outer i).row w (V a s t)).carry | _ => 0)]
/-! X a s o is the stream of the request that starts at the row o. -/
def scoreAt (a s t r g h : ℕ) : ℤ := cross w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) (X a s (B.start L a s r)) (r - B.start L a s r) g h
def either {α : Type} (x : α) (f : Ten.Soft → α) : α := letI := folded B; Dial.cells.elim x fun c => f (soft c (topBits i))
def gapAt (a s u p g h j : ℕ) : ℤ := letI := folded B; let t := 32 * tileRow u + p; let r := 32 * tileColumn u + j
  either B i (gap i) (·.gap) (score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h) t (B.start L a s t) r (scoreAt B w₀ w X L a s t r g h)
def headTables : Tables := letI := folded B; [
  ("queries", fun | [a, s, t, g, h, p, c] => [(turnBits, (w "words/q" [g, h, c] * rotated w₀ w (t - B.start L a s t) (fun p => sums w (X a s (B.start L a s t)) "q" (t - B.start L a s t) [g, h, p, c]) p c + 2 ^ (turnBits - 1)) % 2 ^ turnBits)] | _ => []),
  ("keys", fun | [a, s, t, h, p, c] => keyFields turnBits (w "words/k" [h, c] * rotated w₀ w (t - B.start L a s t) (fun p => opened w (X a s (B.start L a s t)) "k" (t - B.start L a s t) [h, p, c]) p c) (opened w (X a s (B.start L a s t)) "v" (t - B.start L a s t) [h, p, c]) | _ => []),
  ("scores", fun | [a, s, u, p, g, h, j] => either B i (fun x => (expAt i).fields (x + -1) []) (·.fields) (gapAt B i w₀ w X L a s u p g h j) | _ => []),
  ("heads", fun | [a, s, t, g, h] => either B i (headFields i · · ·) (·.headFields) (w "words/o" [g, h]) (score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (t - B.start L a s t) B | _ => []),
  ("o/rest", fun | [a, s, t, g, h, p, c] => [(40 + more, (either B i averaged (·.averaged) (w "words/o" [g, h]) (score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) + 2 ^ (39 + more)) % 2 ^ (40 + more))] | _ => []),
  ("o", fun | [a, s, t, g, h, p, c] => [(16, attended (w "words/o" [g, h]) (score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) + 2 ^ 15)] | _ => [])]
def headStores : Stores := letI := folded B; [("q/sum", fun | [a, s, t, g, h, p, c] => sums w (X a s (B.start L a s t)) "q" (t - B.start L a s t) [g, h, p, c] | _ => 0), ("k/sum", fun | [a, s, t, h, p, c] => opened w (X a s (B.start L a s t)) "k" (t - B.start L a s t) [h, p, c] | _ => 0),
  ("q", fun | [a, s, t, g, h, p, c] => query w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h p c | _ => 0), ("k", fun | [a, s, t, h, p, c] => key w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) h p c | _ => 0), ("v", fun | [a, s, t, h, p, c] => value w (X a s (B.start L a s t)) (t - B.start L a s t) h p c | _ => 0),
  ("coarse", fun | [a, s, u, p, g, h, j] => either B i (exp.value coarse) (·.step) (gapAt B i w₀ w X L a s u p g h j) | _ => 0), ("fine", fun | [a, s, u, p, g, h, j] => either B i (exp.value fine) (·.factor) (gapAt B i w₀ w X L a s u p g h j) | _ => 0),
  ("at_top", fun | [a, s, u, p, g, h, j] => if gapAt B i w₀ w X L a s u p g h j = 0 then 1 else 0 | _ => 0), ("P", fun | [a, s, u, p, g, h, j] => either B i power (·.weight) (gapAt B i w₀ w X L a s u p g h j) | _ => 0),
  ("mix", fun | [a, s, t, g, h, p, c] => either B i mix (·.mix) (score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) | _ => 0),
  ("o/value", fun | [a, s, t, g, h, p, c] => attended (w "words/o" [g, h]) (score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) - 128 | _ => 0)]
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {w₀ w : Layer} {V : ℕ → ℕ → ℕ → ℕ → ℤ}
/-- The world holds this row of the stream. -/
def Streams (W : World) (i a s t : ℕ) (X : Row) : Prop := W ⟨.cell, i, "carry"⟩ [a, s, t] = X.carry ∧ ∀ c < Z.c + 1, W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = sixteenths (X.code c) ∧
  ∀ j < codeFinest.length, W ⟨.cell, i, "stream/features"⟩ [a, s, t, j, c] = codeFinest.feature (X.code c / 8) j
theorem closing_fill {L} (M : Llama.Made W i (closingTables i w V) (closingStores i w V)) (hw : W.weights i = w) (h : Closes w i L) (R : Roots w₀) (hV : ∑ c ∈ range (Z.c + 1), V a s t c ^ 2 ≤ L ^ 2) :
    W ⟨.cell, i, "carry"⟩ [a, s, t] = ((outer i).row w (V a s t)).carry ∧ ∀ {e}, Here B a s t e → (∀ c < Z.c + 1, W ⟨.cell, i, source i⟩ [a, s, t, c] = V a s t c) → let b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, e channel]
      Bits b 14 → spell b 0 14 = (outer i).code w (V a s t) (e channel) → W ⟨.cell, i, "stream/x"⟩ [a, s, t, e channel] = sixteenths ((outer i).code w (V a s t) (e channel)) → (closing B i).At W e := by
  simp only [Llama.Made, closingTables, closingStores, List.forall_mem_cons] at M
  obtain ⟨⟨T1, T2, T3, -⟩, U, -⟩ := M
  have f := h.fits R hV; have c := U [a, s, t] (f.2.2.2.2.2.trans (by norm_num))
  refine ⟨c, fun H v b d x => ?_⟩
  have := Norm.outer_bits (roomy i).1 f.1 hw H v (by cases i <;> exact T1 _) (by cases i <;> exact T2 _) f.2.1 (T3 _) b d x c
  exact ⟨fun _ m => this.zero _ (List.mem_of_mem_eraseIdx m), fun _ m => this.bits _ (List.mem_of_mem_take m), this.within⟩
variable [Dial.Sound] [Halved B]
theorem heads_fill (hB : B.tiled) (hW : Based (tiles B) W) {L} (hL : Lays B L W) {X : ℕ → ℕ → ℕ → ℕ → Row} (S : Sound w₀ w) (hw₀ : W.weights 0 = w₀) (hw : W.weights i = w) (up : ∀ e, (awake (i - 1)).val W e = 1) (M : Llama.Made W i (headTables B i w₀ w X L) (headStores B i w₀ w X L)) (G : ∀ a s o, ∀ t < 32 * Reach.spans, Good w₀ (X a s o t))
    (H : Here B a s t e) {o τ} (st : Streams W (i - 1) a s t (X a s o τ)) (so : B.start L a s t = o) (hτ : t - o = τ) : ((queryTable B i).own.At W e ∧ (keyTable B i).own.At W e ∧ (project B i).At W e) ∧ (attends B i).At W e ∧
      (W ⟨.cell, i, "middle"⟩ [a, s, t, e channel] = middle w₀ w (X a s o) τ (e channel) → prime ∣ (output B i).val W e) ∧
      |W ⟨.cell, i, "q"⟩ (vals e (tok B [gA, hA, pA, cA]))| ≤ 2 ^ 15 ∧ |W ⟨.cell, i, "k"⟩ (vals e (tok B [hA, pA, cA]))| ≤ 2 ^ 15 := by
  letI := folded B
  simp only [Llama.Made, headTables, headStores, List.forall_mem_cons] at M
  obtain ⟨⟨T1, T2, T3, T4, T5, T6, -⟩, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, -⟩ := M
  have sp := H.span hB; have sp' := H.start hB hL.admits so; have ht : τ < 32 * Reach.spans := by omega
  have lt {a s r} (m : r < 32 * B.spans) : r - B.start L a s r < 32 * Reach.spans := by have := hL.admits.reach (a := a) (s := s) hB m; omega
  have P : Packed B L W a s t τ := ⟨hB, hL, so ▸ hτ⟩
  have ot : o ≤ t := so ▸ start_le
  have hg : e gA < Z.g + 1 := Nat.lt_succ_of_le (H.ok _); have hh : e hA < Z.h + 1 := Nat.lt_succ_of_le (H.ok _); have hp : e pA < 2 := Nat.lt_succ_of_le (H.ok _); have hc : e cA < 64 := Nat.lt_succ_of_le (H.ok _)
  have sm (key) {us} (ho) : (sumsOf B i key us).val W e = sums w (X a s o) key τ (us.map e) := hw ▸ val_line H (by decide) ho fun j hj c hc => (st.2 c hc).2 j hj
  have op (key) : (openedOf B i key).val W e = opened w (X a s o) key τ [e hA, e pA, e cA] := by
    values [openedOf, (P.vals H).1, (P.vals H).2.1, sm key (us := [hA, pA, cA]) (by simp), opened, hw]
    split_ifs <;> simp
  have su (p) (hp : p < 2) : W ⟨.cell, i, "q/sum"⟩ [a, s, t, e gA, e hA, p, e cA] = sums w (X a s o) "q" τ [e gA, e hA, p, e cA] ∧ W ⟨.cell, i, "k/sum"⟩ [a, s, t, e hA, p, e cA] = opened w (X a s o) "k" τ [e hA, p, e cA] :=
    have b := S.sums (G a s o τ ht) hg hh hp hc; by subst hτ so; exact ⟨U1 _ (b.1.trans (by norm_num)), U2 _ (b.2.1.trans (by norm_num))⟩
  have qk (r) (hr : r < 32 * B.spans) (p) (hp : p < 2) (c) (hc : c < 64) : W ⟨.cell, i, "q"⟩ [a, s, r, e gA, e hA, p, c] = query w₀ w (X a s (B.start L a s r)) (r - B.start L a s r) (e gA) (e hA) p c ∧ W ⟨.cell, i, "k"⟩ [a, s, r, e hA, p, c] = key w₀ w (X a s (B.start L a s r)) (r - B.start L a s r) (e hA) p c :=
    have b := (S.heads (G a s _ _ (lt hr)) (lt hr) hg hh).1 p hp c hc; ⟨U3 _ (b.1.trans (by norm_num)), U4 _ (b.2.trans (by norm_num))⟩
  have v (r) : W ⟨.cell, i, "v"⟩ [a, s, r, e hA, e pA, e cA] = value w (X a s (B.start L a s r)) (r - B.start L a s r) (e hA) (e pA) (e cA) := U5 _ (value_le.trans (by norm_num))
  have ov (g) (hg : g < Z.g + 1) (h) (hh : h < Z.h + 1) (p c) : W ⟨.cell, i, "o/value"⟩ [a, s, t, g, h, p, c] = attended (w "words/o" [g, h]) (score w₀ w (X a s o) τ g h) (value w (X a s o) · h p c) τ - 128 := by
    subst hτ so; exact U11 _ (by have := abs_le.1 (S.attended (X := X a s (B.start L a s t)) (p := p) (c := c) ht hg hh); have := S.output.1; simp only [abs_le]; omega)
  have b := (S.heads (G a s o τ ht) ht hg hh).1 _ hp _ hc
  have qt := qk t (by omega) _ hp _ hc; have vt := v t
  rw [so, hτ] at qt vt
  have T1 := T1 [a, s, t, e gA, e hA, e pA, e cA]; have T2 := T2 [a, s, t, e hA, e pA, e cA]; have T5 := T5 [a, s, t, e gA, e hA, e pA, e cA]; have T6 := T6 [a, s, t, e gA, e hA, e pA, e cA]; have U10 := U10 [a, s, t, e gA, e hA, e pA, e cA]
  simp only [so, hτ] at T1 T2 T5 T6 U10
  have p2 : e pA = 0 ∨ e pA = 1 := by omega
  have q := queries_fill (y := turned B i "q" [gA, hA]) (Q := [gA, hA, pA, cA]) (H.tok _) T1 (by
    values [turned, val_still P H, mul_one, String.reduceAppend, H.tok, (P.vals H).2.2 0 _ [cA] (by simp), rotated, (su _ hp).1, (su 0 (by omega)).1, (su 1 (by omega)).1, hw, hw₀]
    rcases p2 with p | p <;> simp [p]) qt.1 (b.1.trans (by norm_num))
  have k := keys_fill (y := turned B i "k" [hA]) (K := [hA, pA, cA]) (H.tok _) T2 (by
    values [turned, val_still P H, mul_one, String.reduceAppend, H.tok, (P.vals H).2.2 0 _ [cA] (by simp), rotated, (su _ hp).2, (su 0 (by omega)).2, (su 1 (by omega)).2, hw, hw₀]
    rcases p2 with p | p <;> simp [p]) (op "v") qt.2 (b.2.trans (by norm_num)) ((S.sums (G a s o τ ht) hg hh hp hc).2.2.trans (by norm_num))
  refine ⟨⟨q, k.1, show Zero _ W e from ?_, nofun, nofun⟩, ?_, fun m => ?_,
    by rw [H.tok]; exact qt.1 ▸ b.1, by rw [H.tok]; exact qt.2 ▸ b.2⟩
  · have k2 := k.2
    values [project, H.tok, op, sm "q" (us := [gA, hA, pA, cA]) (by simp), keyTable, keys, tab, Nat.reduceAdd, su _ hp, vt] at k2 ⊢
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq (k2 ▸ rfl)⟩
  · have tl (e : Env) : vals e (tiled B [gA, hA]) = [e B.card, e B.slot, e (Axis.tile B), e pos, e gA, e hA, e Axis.key] := by simp [tiled]
    have bd (e) (he : Ok e) (t) (m : t < 32 * B.spans) (r) (m' : Ints.Near (t / 32) (r / 32)) : |scoreAt B w₀ w X L (e B.card) (e B.slot) t r (e gA) (e hA)| ≤ Ints.most i := have : r / 32 < B.spans := most_lt (by omega) m'.2
      (S.score (G _ _ _ _ (lt m)) (G _ _ _ _ (lt (by omega))) (lt m) (lt (by omega)) (Nat.lt_succ_of_le (he gA)) (Nat.lt_succ_of_le (he hA))).trans_eq (by rw [Ints.most, topBits, if_pos (.inr rfl)])
    have same (a s g h t r) (m : r ≤ t - B.start L a s t) : scoreAt B w₀ w X L a s t (B.start L a s t + r) g h = score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) g h r := by
      have : B.start L a s t ≤ t := start_le; rw [scoreAt, start_between (t := t) (Nat.le_add_right ..) (by omega), Nat.add_sub_cancel_left]; rfl
    have vs (r) (m : r ≤ τ) : W ⟨.cell, i, "v"⟩ [a, s, o + r, e hA, e pA, e cA] = value w (X a s o) r (e hA) (e pA) (e cA) ∧ |value w (X a s o) r (e hA) (e pA) (e cA)| ≤ 2 ^ 14 := ⟨by have := v (o + r); rwa [start_between (t := t) (by omega) (by omega), so, Nat.add_sub_cancel_left] at this, value_le⟩
    have sc := S.scale hg hh; have ov := ov _ hg _ hh (e pA) (e cA)
    suffices y : (scoreOf B i).val W e = scoreAt B w₀ w X L a s (32 * tileRow (e (Axis.tile B)) + e pos) (32 * tileColumn (e (Axis.tile B)) + e Axis.key) (e gA) (e hA) by
      rcases u : Dial.cells with _ | x <;> simp only [attends, attended, gapAt, either, spare, u, Option.elim] at T3 T4 T5 T6 U6 U7 U8 U9 U10 ov sc ⊢
      · exact attention_fill hB hW hL (by simp) (S := fun a s l t r => scoreAt B w₀ w X L a s t r (l.getD 0 0) (l.getD 1 0)) (Y := fun a s l t => score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) (l.getD 0 0) (l.getD 1 0))
          bd (fun _ _ _ _ => same _ _ _ _ _) (fun e _ => tl e ▸ ⟨T3 _, U6 _, U7 _, U8 _, U9 _⟩) (fun e _ => by rw [Nemotron.vals_tok, hw]; exact T4 _) H (by omega) so y vs (congrFun₂ hw ..) (by rw [so, hτ]; rfl) sc (H.tok _) T5 T6 U10 ov
      · exact Ten.Soft.attention_fill (soft_ok u i).1 (soft_ok u i).2 hB hW hL (σs := w "words/o") (by simp) (S := fun a s l t r => scoreAt B w₀ w X L a s t r (l.getD 0 0) (l.getD 1 0)) (Y := fun a s l t => score w₀ w (X a s (B.start L a s t)) (t - B.start L a s t) (l.getD 0 0) (l.getD 1 0))
          bd (fun _ _ _ _ => same _ _ _ _ _) (fun e _ => tl e ▸ ⟨T3 _, U6 _, U7 _, U8 _, U9 _⟩) (fun e _ => by rw [Nemotron.vals_tok]; exact T4 _) H (by omega) so y vs rfl (by values [hw]) (by rw [so, hτ]; rfl) (S.suits u _ hg hh).1 (H.tok _)
          (by rwa [show 39 + Reach.more = 40 + Reach.more - 1 by omega] at T5) T6 U10 ov
    have t2 := tile_from hB (H.ok _); have hj : e Axis.key < 32 := Nat.lt_succ_of_le (H.ok _)
    have H1 : Here B a s (32 * tileRow (e (Axis.tile B)) + e pos) (update e B.span (tileRow (e (Axis.tile B)))) := ⟨H.ok.update (by simp; omega), by simp [H.card], by simp [H.slot], by simp [row]⟩
    have u := sum_tile hB hW H1 (k := tileColumn (e (Axis.tile B))) (by simpa [Ints.Near] using And.intro t2.2.2.2.1 t2.2.2.1) hj (x := (held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (Nemotron.earlier B [hA, pA, cA])).sums [pA, cA])
    rw [atKey, update_self, ← t2.2.1, update_eq_self_iff.2 (by simp), update_eq_self_iff.2 (by simp)] at u
    have H' := H1.update (Axis.keyspan B) (i := tileColumn (e (Axis.tile B))) (by simp; omega)
    rw [scoreOf, Ex.val_mul, val_wordOf, hw]
    refine congrArg _ ((Eq.trans (by simp [triangle, mul_sum, mul_assoc]) u).trans (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun c hc H' => ?_))
    values [List.foldr_nil, H'.tok, Nemotron.vals_earlier, H'.card, H'.slot]
    simp [(qk (32 * tileRow (e (Axis.tile B)) + e pos) (by omega) p hp c hc).1, (qk (32 * tileColumn (e (Axis.tile B)) + e Axis.key) (by omega) p hp c hc).2]
  · have sm : (((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W e = ∑ g ∈ range (Z.g + 1), ∑ h ∈ range (Z.h + 1), ∑ p ∈ range 2, ∑ k ∈ range 64,
        attended (w "words/o" [g, h]) (score w₀ w (X a s o) τ g h) (value w (X a s o) · h p k) τ * w "o" [e channel, g, h, p, k] :=
      H.sum gA rfl fun g hg H => H.sum hA rfl fun k hk H => H.sum pA rfl fun p _ H => H.sum cA rfl fun d _ H => by
        values [List.foldr_nil, H.tok, hw]
        simp [ov g hg k hk]
    values [output, up, one_mul, sm, H.tok, st.1, (st.2 _ (Nat.lt_succ_of_le (H.ok channel))).1, m, hw]
    exact dvd_eq rfl
end KL.Sized
