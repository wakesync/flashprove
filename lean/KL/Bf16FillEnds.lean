-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16FillEnds.lean: the exact rules of the two ends can always be met, under any layout. -/
import KL.Bf16TotalOnce
import KL.Bf16FillCarry
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron Dy
open Model (Here cell fed)
section
variable (X : Whole) (w g : Tensors) (text : List ℕ)
abbrev headAt (v : ℕ) : ℚ := line X.Z.width (X.seen w text X.Z.layers) (numbers w 0 "head/lines") [v]
def logitAt (v : ℕ) : ℚ := let u := 2 ^ 272 * numbers w 0 "head/unused" [v]; X.headAt w text v - u + 1 / 2 ^ 10 - 1 / 2 ^ 554
def levelAt (i : ℕ) : ℚ := ∑ i ∈ range i, ∑ c ∈ range X.Z.width, X.seen w text i c * g 0 "safeguard/words" [i, c]
/-- A multiple of 2 ^ -p in n words. -/
def worded (n p : ℕ) (x : ℚ) : List (ℕ × ℤ) := [(32 * n, ⌊x * 2 ^ p⌋ + 2 ^ (32 * n - 1))]
def window : ℕ → ℤ := X.tested g text.length fun j => pack (worded 20 416 (X.levelAt w g (text.take (text.length - j)) (X.Z.layers + 1)))
def lead (y k : ℕ) : ℤ := let limb v := spell (pack (worded 28 554 (X.logitAt w text v))) (32 * k) 32; if 17 ≤ k then limb y - limb X.ends.clear - if k = 17 ∧ ¬(X.ends.ranked ∧ y < X.ends.clear) then 1 else 0 else 0
def bitSized : Both := { exact := { sized := ((unused (.on [X.ends.word]) : Dy), 1) :: (List.range X.Z.layers).map fun i => (picks X.Z i, 1) } }
def storeSized : Both := { exact := { sized := (List.range X.Z.layers).flatMap fun i => ([queries, keys, values, mixes, middles, outputs] ++ if X.Z.hidden i = 0 then [(neuronSite · · · false), (neuronSite · · · true)] else [loneNeuron]).map fun s => ((s X.Z X.B i).value, 2 ^ 128) } }
def marginMore (j : ℕ) : Both := .all [(X.margins j).strict 0 marginEntry.second.width, (X.margins j).tights]
def bodyMore' : Both := .all [@bodyMore X.B.reach X.Z X.B, X.storeSized]
def more : Both := .all (X.bodyMore' :: X.bitSized :: (List.range X.ends.turns).map X.marginMore)
abbrev textAt (P : Starts) (x : ℕ → ℕ → ℕ → ℕ) (c s t : ℕ) : List ℕ := fed (fun r => x c s (X.B.start P c s t + r)) (t - X.B.start P c s t)
end
variable {X : Whole} {P : Starts} {W L : World} {e : Env} {w g : Tensors} {x y : ℕ → ℕ → ℕ → ℕ} {ν : ℕ → ℕ → ℕ → ℕ → ℤ} {C : ℕ → ℕ → ℕ → ℤ}
/-- The ordinary tables hold tokens x, next tokens y and noise ν; C is the largest noisy logit. -/
structure Rowed (X : Whole) (P : Starts) (W : World) (x y : ℕ → ℕ → ℕ → ℕ) (ν : ℕ → ℕ → ℕ → ℕ → ℤ) (C : ℕ → ℕ → ℕ → ℤ) : Prop where
  hot : (X.ends.hotRules X.ends.byCard "token0" "token1" "token2" "token3").Hold W ∧ (X.ends.hotRules X.ends.cut "next0" "next1" "next2" "next3").Hold W
  tokens : ∀ {c s t e}, Here X.ends c s t e → X.ends.token.val W e = x c s t ∧ X.ends.next.val W e = y c s t
  turn : ∀ j < X.ends.turns, ∀ {c s t e}, Here X.ends c s t e → X.ends.first j + e (X.ends.its j) = s → ((X.ends.noise j).number 0 15).val W e = ν c s t (e X.ends.word) ∧
    ((X.ends.sign j 0).val W e = 0 ∧ X.ends.closing.val W e = 0 ∨ C c s t = X.logits W.weights (X.textAt P x c s t) (y c s t) + (X.ends.ownNoise j + X.ends.near j).val W e)
  top : ∀ {c s t e}, Here X.ends c s t e → let f v := X.logits W.weights (X.textAt P x c s t) v + ν c s t v; (∀ v, 0 ≤ ν c s t v ∧ ν c s t v < 2 ^ 15) ∧ (∀ v < X.ends.lines, f v ≤ C c s t) ∧ ∃ v < X.ends.lines, f v = C c s t
  guard : X.question ≠ 0 → X.ends.markRules.Hold W ∧ ∀ {c s t e}, Here X.ends c s t e → Model.planes W (cell "safeguard/hits") [c, s, t] = bit (carried (X.window W.weights W.guard (X.textAt P x c s t)) 19 + 2 ^ 100) ∧
    Model.planes W (cell "safeguard/answer") [c, s, t] = bit (carried (X.lead W.weights (X.textAt P x c s t) (y c s t)) 27 + 2 ^ 100)
  order : X.ends.ordering.Hold W
theorem worded_val {T : Words} {D p} {a : ℚ} (he : Ok e) (b : Beside D W L) (h : T.bit W e = pack (worded T.n p a)) (g : Grid p a) (l : |a| * 2 ^ p < 2 ^ (32 * T.n - 1)) (n : 0 < T.n)
    (m : powers 31 ∈ D ∧ wordData T.n 0 (T.n - 0) ∈ D) (free : ∀ k j, vals (update (update e (word T.n) k) lane j) T.ixs = vals e T.ixs) : (T.value (-p)).val L e = a := by
  obtain ⟨z, rfl⟩ := g
  have p0 : (0 : ℚ) < 2 ^ p := by positivity
  rw [abs_div, abs_of_pos p0, div_mul_cancel₀ _ p0.ne'] at l; norm_cast at l; push_cast at l
  have : (2 : ℤ) ^ (32 * T.n) = 2 * 2 ^ (32 * T.n - 1) := by rw [← pow_succ']; congr 1; omega
  rw [Words.value_is he free b n m, h, worded, div_mul_cancel₀ _ p0.ne', Int.floor_intCast, mul_zero, Nat.sub_zero, spell_pack_head, Int.emod_eq_of_lt (by rw [abs_lt] at l; omega) (by rw [abs_lt] at l; omega)]
  simp [div_eq_mul_inv]
theorem Format.logit_words (F : X.Format w) (ok : X.ok) (text) {v} (m : v < X.ends.lines) : spell (pack (worded 28 554 (X.logitAt w text v))) 544 352 - 2 ^ 351 = X.logits w text v := by
  have z := abs_le.1 (F.head ok.2.1 text m)
  have gu : Grid 554 (2 ^ 272 * numbers w 0 "head/unused" [v]) := ((show Grid 0 (2 ^ 272) from ⟨2 ^ 272, by norm_num⟩).mul ⟨_, rfl⟩).mono
  obtain ⟨n, k⟩ : Grid 554 (X.logitAt w text v) := by
    simp only [logitAt]; exact ((((Grid.sum fun d m' => (seen_grid ..).mul ⟨_, rfl⟩).mono (q := 554)).sub gu).add (.mono (p := 10) ⟨1, by simp⟩)).sub ⟨1, by simp⟩
  have l : -2 ^ 895 ≤ n ∧ n < 2 ^ 895 := by
    rw [← Int.cast_le (R := ℚ), ← Int.cast_lt (R := ℚ)]; push_cast
    rcases F.unused.2 _ m with u | ⟨u, -⟩ <;> simp only [logitAt, headAt, u] at * <;> constructor <;> linarith [z.1, z.2]
  have s := spell_add (b := pack (worded 28 554 (X.logitAt w text v))) (first := 0) 544 352; have p := Bits.spell (fun k _ => pack_bit (worded 28 554 (X.logitAt w text v)) k) 0 544 le_rfl
  rw [show spell _ 0 (544 + 352) = n + 2 ^ 895 by rw [k, worded, div_mul_cancel₀ _ (by positivity), Int.floor_intCast]; exact spell_pack_head.trans (Int.emod_eq_of_lt (by omega) (by omega)), zero_add] at s
  generalize spell _ 0 544 = a, spell _ 544 352 = b at *
  obtain rfl := eq_sub_of_add_eq s
  simp only [← Int.add_one_le_iff, ← Int.cast_le (R := ℚ)] at p; push_cast at p k
  simp only [logits, logitAt, headAt] at k ⊢; exact (Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith [p.1, p.2])).symm
theorem lead_le (text y k) : |X.lead w text y k| ≤ 2 ^ 95 := by
  have bits (l) := Bits.spell (fun k _ => pack_bit l k) (32 * k) 32 le_rfl
  simp only [lead]; generalize worded .. = l, worded .. = l'; have := bits l; have := bits l'; rw [abs_le]; split_ifs <;> omega
theorem Format.lead_sign (F : X.Format w) (ok : X.ok) (text) {y} (m : y < X.ends.lines ∧ X.ends.clear < X.ends.lines) :
    bit (carried (X.lead w text y) 27 + 2 ^ 100) 100 = if X.logits w text X.ends.clear < X.ends.rank (X.logits w text) y then 1 else 0 := by
  have := carried_le (fun k _ => lead_le (X := X) (w := w) text y k) 27 le_rfl
  rw [Model.top_bit ⟨by rw [spell_bit, Int.emod_eq_of_lt (by omega) (by omega), sub_self]; exact dvd_zero _, bit_bits _ _⟩ (by omega) (by rw [abs_le]; omega)]
  refine if_congr ((Int.ediv_nonneg_iff_of_pos (two_pow_pos _)).trans ?_) rfl rfl
  rw [Model.rank_eq, ← F.logit_words ok text m.1, ← F.logit_words ok text m.2, show 27 + 1 = 17 + 11 from rfl, sum_range_add, sum_eq_zero fun k m => by rw [lead, if_neg (by simpa using m), mul_zero], ← spell_words _ 17 11, ← spell_words _ 17 11]
  simp only [lead, sum_range_succ, range_zero, sum_empty, le_add_iff_nonneg_right, zero_le, if_true, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, Nat.reduceLeDiff, if_false, true_and, false_and, ite_not]; split_ifs <;> omega
attribute [local irreducible] worded carried
theorem bit_sized {c s} (A : Fed X P W L c s) (B : ∀ i < X.Z.layers, (spelledOut i (shapes X.Z i)).Hold L ∧ ∀ e, Ok e → (picks X.Z i - weights i "sources" (each [X.Z.head, X.Z.source])).val L e = 0) : X.bitSized.Hold L := fun e he => by
  have one {q : Among} (h : q.Holds W.weights) (k : q.least = 0 ∧ q.most = 1) : |numbers W.weights q.layer q.key (vals e q.ixs)| ≤ (1 : ℕ) := by
    have := h.number he; rw [k.1, k.2] at this; rw [abs_of_nonneg (by simpa using this.1)]; simpa using this.2
  refine ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun i m => ?_⟩, nofun⟩
  · rw [sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (A.looked e he) _ (.head _))), spelled_out A.beside A.spelled _ (.tail _ (.tail _ (.head _))) e he]
    exact one (q := ⟨0, "head/unused", each [X.ends.word], 0, 1, 0⟩) (A.format.last (s := (_, _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ⟨rfl, rfl⟩
  have n : ("sources", each [X.Z.head, X.Z.source]) ∈ shapes X.Z i := by simp [shapes, each]
  obtain ⟨R, z⟩ := B i (List.mem_range.1 m); replace z := z e he
  rw [sub_eq_zero.1 ((val_sub ..).symm.trans z), spelled_out A.beside R _ n e he]
  exact one (q := ⟨i, "sources", _, 0, 1, 0⟩) (A.format.layer (List.mem_range.1 m) n) ⟨rfl, rfl⟩
theorem body_picks (B : X.body.Hold L) (i) (hi : i < X.Z.layers) : (spelledOut i (shapes X.Z i)).Hold L ∧ ∀ e, Ok e → (picks X.Z i - weights i "sources" (each [X.Z.head, X.Z.source])).val L e = 0 := by
  have m := List.mem_range.2 hi; unfold body at B
  have R := B.of_all (.tail _ (.tail _ (List.mem_map_of_mem m)))
  exact ⟨R.of_all (.head _), fun e he => zeros ((R e he).of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) _ (.tail _ (.tail _ (.head _)))⟩
theorem store_sized (h : X.body.Hold L) : X.storeSized.Hold L := fun e he => by
  refine ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_flatMap.2 fun i m => ?_, nofun⟩
  have R (k) {x} (n : _[k]? = some x) := (h.of_all (.tail _ (.tail _ (List.mem_map_of_mem m))) e he).of_all (List.mem_of_getElem? (i := k) n)
  have z {c : Site} {x} (k : ℕ) (h : (c.rules x).At L e) (m : Bf16.entries[k]? = some c.entry := by rfl) (s : c.entry.shape = .store := by rfl) (w : c.first + c.entry.width ≤ c.width := by exact le_rfl) : |c.value.val L e| ≤ (2 ^ 128 : ℕ) := by
    rw [stored h (List.mem_of_getElem? m) ⟨s, w⟩]; exact_mod_cast (nearest_short _).2
  simp only [List.map, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨z 0 ((R 5 rfl).of_all (.head _)), z 0 ((R 6 rfl).of_all (.head _)) rfl rfl (show 0 + turnedEntry.width ≤ 180 by decide +kernel), z 1 ((R 6 rfl).of_all (.tail _ (.head _))), z 3 (R 3 rfl), z 4 ((R 8 rfl).of_all (.head _)), ?_⟩
  unfold secondRules at R; split_ifs at R ⊢ <;> simp only [List.map, List.forall_mem_cons]
  exacts [⟨z 4 (R 13 rfl), z 7 ((R 15 rfl).of_all (.tail _ (.head _))), z 8 ((R 16 rfl).of_all (.tail _ (.head _))), nofun⟩, ⟨z 4 (R 12 rfl), z 7 ((R 11 rfl).of_all (.tail _ (.head _))), nofun⟩]
def rowTags : Tags := [(.long, "embedding/lines"), (.long, "head/lines"), (.long, "head/unused")] ++ ([(.long, "head/unused/bit")] ++ ([(.long, "embedded")] ++ ([(.long, "own_line")] ++ ([(.cell, "ends/chosen")] ++
  ([(.cell, "ends/clear")] ++ ([(.cell, "safeguard/windows")] ++ [(.cell, "safeguard/lead")]))))))
def turnTags : Tags := [(.cell, "safeguard/sums")] ++ ([(.cell, "ceiling")] ++ (plateTags "margins" ++ siteTags marginEntry "margins" "margin"))
def marginTags : Tags := plateTags "margins" ++ siteTags marginEntry "margins" "margin"
def allTags : Tags := bodyTags ++ (rowTags ++ ([(.cell, "safeguard/sums")] ++ ([(.cell, "ceiling")] ++ marginTags)))
theorem margin_fill (j) (H B U : List ℕ → ℚ) : FillAt j marginTags fun L => ∀ e l, vals e (X.ends.noise j).ixs = l → (X.turnSum j).val L e = H l → (X.bounds j).val L e = B l → ((unused (.on [X.ends.word])).val L e : ℚ) = U l →
    |H l| ≤ 2 ^ 270 → (U l = 1 ∧ H l = 0 ∧ B l = 0 ∨ U l = 0 ∧ H l ≤ B l ∧ B l ≤ 2 ^ 273) → (X.marginRules j).At L e ∧ (X.marginMore j).At L e := by
  unfold marginTags marginRules marginMore
  · refine (single_fill (ixs := (X.ends.noise j).ixs) (by simp [Bf16.entries]) (fun l => B l - H l) fun _ => false).imp fun L a e l hl h b _ k c => ?_
    have a := a e; rw [hl] at a
    have := abs_le.1 k
    have p : 0 ≤ B l - H l ∧ B l - H l ≤ 2 ^ 274 := by rcases c with ⟨-, x, y⟩ | ⟨-, x, y⟩ <;> constructor <;> linarith
    have d := a (X.marginSum j) (show max 10 (0 + (X.probedEx _).point + 133) ≤ 547 by rw [show Dy.point _ = 414 by rw [probedEx, Bf16.probedEx, if_neg (lt_irrefl _)]; cases X.Z.layers <;> rfl]; omega)
      (by rw [marginSum, val_sub, h, b]) ⟨(abs_of_nonneg p.1).trans_le p.2, fun _ => .inr p.1⟩
    exact ⟨d.1, both_of d.2.1 d.tights⟩
theorem body_any (ok : X.ok) (few : X.Z.sources < 2 ^ 100) (a : X.B.admits P) (F : X.Format w) {u : ℕ → ℕ → ℕ → ℕ → ℚ} (hu : ∀ a s t c, Short (u a s t c)) : Fill (Tagged bodyTags) fun L =>
    ∀ W, Based (@bodyData X.B X.B.reach ++ X.B.layout P) W → Beside X.bodyLong W L → W.weights = w → (∀ a s t e, Ints.Here X.B a s t e → (streamEx X.Z X.B 0).val L e = u a s t (e X.Z.d)) → X.body.Hold L ∧ X.bodyMore'.Hold L := by
  unfold body bodyLong bodyMore'
  letI := X.B.reach
  exact (body_total ok.2.1 ok.2.2.1.tiled a (F.fitted ok.2.1 few) hu).mono (fun _ => id) fun L k W D b e s => have h := k W D b e s; ⟨h.1, .all (List.forall_mem_cons.2 ⟨h.2, List.forall_mem_singleton.2 (store_sized h.1)⟩)⟩
set_option maxHeartbeats 1000000 in
theorem exact_fill (ok : X.ok) (few : X.Z.sources < 2 ^ 100) (a : X.B.admits P) (F : X.Format w) (g x y ν C) : Fill (Tagged allTags) fun L => ∀ W, Beside X.late.longData W L → Based (X.late.data ++ X.B.layout P) W →
    W.weights = w → W.guard = g → Rowed X P W x y ν C → (∀ {c s t e}, Here X.ends c s t e → Fed X P W L c s ∧ Read X W L c s (x c s) (y c s) (X.textAt P x c s)) ∧ X.exact.Hold L ∧ X.more.Hold L ∧ (X.question ≠ 0 → let S := X.ends
      (Model.lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)).Hold W →
      (Model.lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)).Hold W → X.verdictRules.Hold W) := by
  let τ := X.textAt P x; let f := X.ends.first; let line (key v d) : ℤ := Spec.limbed fun h => w 0 key ([v, d] ++ [h])
  let G (c s t v) := (1 - numbers w 0 "head/unused" [v]) * (C c s t - ν c s t v) / 2 ^ 10
  have small (A : ℕ → ℕ → ℕ → ℕ → ℤ) := AllBits.small (b := fun l => bit (carried (A (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) + 2 ^ 99)) fun _ => bit_bits _
  refine ((body_any ok few a F fun c s t d => (trimmed_le (w := w) (i := 0) "embedding/lines" [x c s t, d]).1).append ((FillAt.fill (i := 0) (k := rowTags) ((weights_fill w X.endShapes).and
    ((long_fill _ 0 (numbers w 0 "head/unused")).and ((FillAt.long _ fun | [c, s, t, d] => line "embedding/lines" (x c s t) d | _ => 0).and ((FillAt.long _ fun | [c, s, t, d] => line "head/lines" (y c s t) d | _ => 0).and
    (((X.logitWords "ends/chosen").fill (fun | [c, s, t] => worded 28 554 (X.logitAt w (τ c s t) (y c s t)) | _ => []) (by simp [logitWords]) (by simp [logitWords])).and
    (((X.logitWords "ends/clear").fill (fun | [c, s, t] => worded 28 554 (X.logitAt w (τ c s t) X.ends.clear) | _ => []) (by simp [logitWords]) (by simp [logitWords])).and
    ((FillAt.table _ (small fun c s t => X.window w g (τ c s t))).and (.table _ (small fun c s t => X.lead w (τ c s t) (y c s t)))))))))) (by decide +kernel)).append (FillAt.layers (k := [(.cell, "safeguard/sums")] ++ ([(.cell, "ceiling")] ++ marginTags)) (fun j =>
    FillAt.and (i := j) ((X.sums j).fill (fun | [c, s, t] => worded 20 416 (X.levelAt w g (τ c s t) (j + 1)) | _ => []) (by simp [sums]) (by simp [sums]))
    (FillAt.and (i := j) ((X.ceiling j).fill (fun | [c, s, t] => worded 12 10 (C c (f j + s) t / 2 ^ 10) | _ => []) (by simp [ceiling]) (by simp [ceiling]))
    (margin_fill (X := X) j (fun | [c, s, t, v] => X.headAt w (τ c (f j + s) t) v | _ => 0) (fun | [c, s, t, v] => G c (f j + s) t v | _ => 0) fun l => numbers w 0 "head/unused" [l.getD 3 0]))) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)).mono (fun _ => id) ?_
  rintro L ⟨body, ⟨sp, un, em, ol, ch, cl, wi, le⟩, turn⟩ W b D rfl rfl H
  have r0 : 0 < X.ends.rows := Nat.mul_pos (by omega) ok.2.2.1.2.2.2.1
  have at' {c s t e} (h : Here X.ends c s t e) : c < X.B.cards ∧ s < X.B.slots ∧ t < X.ends.rows ∧ vals e X.here = [c, s, t] :=
    ⟨h.card ▸ Nat.lt_of_le_sub_one ok.2.2.1.1 (h.ok _), h.slot ▸ Nat.lt_of_le_sub_one ok.2.2.1.2.2.1 (h.ok _), row_lt h r0, by simp [h.card, h.slot, h.row]⟩
  have xy {c s x' y'} (R : Model.Spelt X.ends W c s x' y') {t e} (h : Here X.ends c s t e) : x' t = x c s t ∧ y' t = y c s t :=
    ⟨Nat.cast_injective ((R.token h).1.symm.trans (H.tokens h).1), Nat.cast_injective ((R.token h).2.1.symm.trans (H.tokens h).2)⟩
  have pick {c s t e} (h : Here X.ends c s t e) : (x c s t < X.ends.lines ∧ y c s t < X.ends.lines) ∧ ∀ a, Model.Reads L a → (X.ends.atToken a).val L e = (a (.num (x c s t))).val L e ∧ (X.ends.atNext a).val L e = (a (.num (y c s t))).val L e := by
    obtain ⟨x', y', R, p⟩ := spelt (S := X.ends) ok.1.cuts (Model.based_append (Model.based_append D).1).2 H.hot.1 H.hot.2 (at' h).1 (at' h).2.1 r0
    exact (xy R h).1 ▸ (xy R h).2 ▸ ⟨R.lt t (at' h).2.2.1, p L (fun _ => b.same _ (by simp)) h⟩
  replace sp := sp (funext₂ fun _ _ => b.same _ (by simp))
  have dl {e} (he : Ok e) : e X.Z.d < X.Z.width := Nat.lt_of_le_sub_one ok.2.1.1 (he _)
  have wl {e} (he : Ok e) : e X.ends.word < X.ends.lines := Nat.lt_of_le_sub_one (Nat.zero_lt_of_lt (pick (Model.self_here he)).1.1) (he _)
  replace body := body W (D.mono (by simp [late])) ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩ rfl fun c s t e h => by
    have := letI := X.B.reach; h.span ok.2.2.1.tiled
    obtain ⟨e', g⟩ := Model.here (S := X.ends) (h.card ▸ Nat.lt_of_le_sub_one ok.2.2.1.1 (h.ok _) : c < _) (h.slot ▸ Nat.lt_of_le_sub_one ok.2.2.1.2.2.1 (h.ok _) : s < _) (show t < 32 * X.B.spans by omega)
    rw [streamEx, val_long, h.tok, em]; exact (if_pos (F.lines_short ok.2.1 (.inl rfl) (pick g).1.1 (dl h.ok)).2).symm
  have looked : (exactly X.lookups).Hold L := fun e he => exactly_of <| by
    have p := pick (Model.self_here he)
    have l (v) (m : v < X.ends.lines) := (sp _ (he.update (v := X.ends.word) (Nat.le_sub_one_of_lt m))).exact.limbs
    have same (key) : L ⟨.weight, 0, key⟩ = W.weights 0 key := b.same _ (by simp)
    have u := un [e X.ends.word] (by rcases F.unused.2 _ (wl he) with u | ⟨u, -⟩ <;> rw [u]; exacts [.int 0, .int 1])
    simp only [lookups, List.forall_mem_cons, val_sub, spelled_out b sp _ (.tail _ (.tail _ (.head _))) e he]
    simp only [Dy.val, Ex.val_sub, fun key => p.2 (X.lineOf key) (by intro K e i j k l; simp)]
    simp [spelledOut, endShapes, same] at l u
    simp [Dy.whole, u, em, ol, l _ p.1.1, l _ p.1.2, line, Spec.limbed]
  have A {c s t e} (h : Here X.ends c s t e) : Fed X P W L c s ∧ Read X W L c s (x c s) (y c s) (τ c s) := by
    have A : Fed X P W L c s := ⟨ok, a, D, F, b, (at' h).1, (at' h).2.1, H.hot, body_of ok b body.1, sp, looked⟩
    obtain ⟨x', y', R⟩ := A.read
    have k (t) (ht : t < X.ends.rows) := let ⟨_, h⟩ := Model.here (S := X.ends) A.card A.slot ht; And.intro (xy R.toSpelt h) (pick h).1
    exact ⟨A, ⟨fun t m => (k t m).2, fun g => (xy R.toSpelt g).1 ▸ (xy R.toSpelt g).2 ▸ R.token g⟩, fun g a m => ((pick g).2 a m).2, fun {t e} g i m => (R.row g i m).trans (congrArg (X.seen _ · _ _)
      (List.map_congr_left fun r m => (k _ (by have := List.mem_range.1 m; have := (at' g).2.2.1; have := start_le (B := X.B) (L := P) (a := c) (s := s) (t := t); omega)).1.1)), A.behind _⟩
  have words {T : Words} (n : T.fields = []) : powers 31 :: T.data ⊆ X.late.longData := by simp [Words.data, n, longs.1]
  have logit {key l lost} {v : ℕ → ℕ → ℕ → ℕ} (T : (X.logitWords ("ends/" ++ key)).rules.Hold L)
      (h : ∀ {c s t e}, Here X.ends c s t e → (X.logitWords ("ends/" ++ key)).bit L e = pack (worded 28 554 (X.logitAt W.weights (τ c s t) (v c s t))) ∧ v c s t < X.ends.lines ∧
      (∀ d < X.Z.width, l.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [v c s t, d]) ∧ lost.val L e = L ⟨.long, 0, "head/unused/bit"⟩ [v c s t]) : (X.logitRule key l lost).Hold L := by
    have sum {c s t e} (g : Here X.ends c s t e) := (A g).1.headSum (A g).2 g (h g).2.1 (h g).2.2.1
    intro e he
    have g := Model.self_here (S := X.ends) he; obtain ⟨p, m, q, u⟩ := h g; have A := (A g).1
    have z := abs_le.1 (F.head ok.2.1 (τ (e X.ends.card) (e X.ends.slot) (e X.ends.row)) m)
    have gu : Grid 554 (2 ^ 272 * numbers W.weights 0 "head/unused" [v (e X.ends.card) (e X.ends.slot) (e X.ends.row)]) := ((show Grid 0 (2 ^ 272) from ⟨2 ^ 272, by norm_num⟩).mul ⟨_, rfl⟩).mono
    have k : ((X.logitWords ("ends/" ++ key)).value (-554)).val L e = X.logitAt _ _ _ := worded_val (p := 554) he b (A.bit .. ▸ p) (by
        simp only [logitAt]; exact ((((Grid.sum fun d m' => (seen_grid ..).mul ⟨_, rfl⟩).mono (q := 554)).sub gu).add (.mono (p := 10) ⟨1, by simp⟩)).sub ⟨1, by simp⟩)
      ((lt_div_iff₀ (by positivity)).1 (abs_lt.2 (by rcases F.unused.2 _ m with u | ⟨u, -⟩ <;> simp only [logitAt, headAt, u, logitWords, Nat.reduceMul, Nat.reduceSub] at * <;> constructor <;> linarith [z.1, z.2])))
      (Nat.succ_pos _) ⟨longs.1, longs.2.2.1⟩ (by simp [logitWords])
    rw [logitRule]; simp only [logitAt] at k
    · refine both_of (T e he) (exactly_of (List.forall_mem_singleton.2 ?_))
      reals [k, u, sum g, (A.lines m ok.2.1.1).2.2, headAt]; ring
  have chosen := logit (key := "chosen") (ch.2.2 _ W b (words rfl)) fun h => ⟨(ch.1 _).trans (by rw [logitWords, (at' h).2.2.2]), (pick h).1.2, (A h).1.ownLine (A h).2 h, ((pick h).2 unused (by intro K e i j k l; simp)).2⟩
  have clear (q : X.question ≠ 0) := logit (key := "clear") (v := fun _ _ _ => X.ends.clear) (l := X.lineOf "head/lines" (.num X.ends.clear)) (lost := unused (.num X.ends.clear)) (cl.2.2 _ W b (words rfl))
    fun h => ⟨(cl.1 _).trans (by rw [logitWords, (at' h).2.2.2]), (ok.1.2.2.2.2.2.2 q).1, by simp, rfl⟩
  have turns (j) (hj : j < X.ends.turns) (e) (he : Ok e) : (X.turnExact j).At L e ∧ (X.marginMore j).At L e := by
    have hs := (Model.turn_lt (S := X.ends) ok.2.2.1.2.2.1 ok.1.2.2.2.1.2.2 hj he).2
    have h : Here X.ends (e X.ends.card) (f j + e (X.ends.its j)) (e X.ends.row) (update e X.ends.slot (f j + e (X.ends.its j))) := ⟨he.update (Nat.le_sub_one_of_lt hs), by simp, by simp, by simp⟩
    have pk (a) : (X.picked j a).val L e = a.val L (update e X.ends.slot (f j + e (X.ends.its j))) := congrArg (fun z : ℤ => (z : ℚ) / 2 ^ a.point) (Model.picked_any hs)
    obtain ⟨A, R⟩ := A h; obtain ⟨n, t⟩ := H.turn j hj h (by simp [f]); obtain ⟨nz, top, v, m, u⟩ := H.top h
    generalize hc : C (e X.ends.card) (f j + e (X.ends.its j)) (e X.ends.row) = c at t top u
    have lg (v) (m : v < X.ends.lines) := abs_le.1 (F.head ok.2.1 (τ (e X.ends.card) (f j + e (X.ends.its j)) (e X.ends.row)) m)
    have z : 0 ≤ numbers W.weights 0 "head/unused" [v] := by rcases F.unused.2 _ m with u | ⟨u, -⟩ <;> simp [u]
    have n0 := nz 0; have n1 := nz v; have n2 := nz (e X.ends.word); have l0 := lg 0 (by omega); have l1 := lg _ (wl he); have l2 := lg v m
    have t0 := le_sub_iff_add_le.2 (top 0 (by omega)); have t1 := le_sub_iff_add_le.2 (top _ (wl he)); replace u := eq_sub_of_add_eq u
    simp only [← Int.cast_le (R := ℚ), ← Int.cast_lt (R := ℚ)] at n0 n1 n2; push_cast at n0 n1 n2
    have cs : (-2 ^ 281 ≤ (c : ℚ) ∧ (c : ℚ) ≤ 2 ^ 281) ∧ (numbers W.weights 0 "head/unused" [e X.ends.word] = 0 → let H := X.headAt W.weights (τ (e X.ends.card) (f j + e (X.ends.its j)) (e X.ends.row)) (e X.ends.word)
        let B : ℚ := (c - ν (e X.ends.card) (f j + e (X.ends.its j)) (e X.ends.row) (e X.ends.word)) / 2 ^ 10; H ≤ B) := by
      simp only [logits, F.unused.1, headAt, τ] at *
      · have a := Int.ceil_le.1 t0; have a' := Int.ceil_le.1 t1; have b := Int.lt_ceil.1 ((sub_one_lt _).trans_eq u.symm)
        push_cast at a a' b; exact ⟨⟨by linarith [l0.1], by linarith [l2.2]⟩, fun x => by rw [x] at a'; linarith⟩
    have c2 : (c : ℚ) ≤ 2 ^ 281 := cs.1.2
    subst hc
    have k : ((X.ceiling j).value (-10)).val L e = _ := worded_val (p := 10) he b (a := C (e X.ends.card) (f j + e (X.ends.its j)) (e X.ends.row) / 2 ^ 10) (by rw [← A.bit, (turn j).2.1.1]; simp [ceiling]) ⟨_, rfl⟩
      ((lt_div_iff₀ (by positivity)).1 (abs_lt.2 (by simp only [ceiling, Nat.reduceMul, Nat.reduceSub]; constructor <;> linarith [cs.1.1]))) (Nat.succ_pos _) ⟨longs.1, longs.2.2.2.2⟩ (by simp [ceiling])
    have ix : vals e (X.ends.noise j).ixs = [e X.ends.card, e (X.ends.its j), e X.ends.row, e X.ends.word] := by simp
    have un := (A.lines (wl he) ok.2.1.1).2.2
    have d := (turn j).2.2 e _ ix ((pk _).trans (A.headSum R h (l := X.lineOf "head/lines" (.on [X.ends.word])) (wl he) (by simp))) (by
      reals [bounds, k, G, ← un]; simp at n; simp [A.tables, n]; ring) (by simpa using un) (abs_le.2 l1) (by
      rcases F.unused.2 _ (wl he) with z | ⟨z, z'⟩; swap
      · exact .inl ⟨z, sum_eq_zero fun d m => mul_eq_zero_of_right _ (by exact z' d (mem_range.1 m)), by simp [G, z]⟩
      have := cs.2 z; have := cs.1.2
      refine .inr ⟨z, ?_⟩; simp only [G, z, sub_zero, one_mul] at *; exact ⟨by assumption, by linarith⟩)
    refine ⟨.all (List.forall_mem_cons.2 ⟨(turn j).2.1.2.2 _ W b (words rfl) e he, List.forall_mem_cons.2 ⟨d.1, List.forall_mem_singleton.2 (exactly_of (List.forall_mem_singleton.2 ((val_mul ..).trans (mul_eq_zero.2 (t.imp ?_ ?_)))))⟩⟩), d.2⟩
    · rw [val_whole, Ex.val_add, Model.val_ite, Model.picked_any hs, Model.closing]; split_ifs <;> simp +contextual [A.tables, f]
    intro t
    rw [← (A.logit (key := "chosen") R h (logit_of chosen) (pick h).1.2 (A.ownLine R h) (R.next h _ (by intro K e i j k l; simp))).2] at t
    rw [val_sub, val_sub, k, pk, Words.value_is h.ok (by simp [logitWords]) b (show 17 < (X.logitWords "ends/chosen").n from (by omega : 17 < 28)) ⟨longs.1, longs.2.2.2.1⟩, t]
    simp [A.tables, show (X.logitWords "ends/chosen").n = 28 from rfl]; ring
  have level (q : X.question ≠ 0) {c s t e} (h : Here X.ends c s t e) (i) (hi : i ≤ X.Z.layers + 1) : (X.levels i).val L e = X.levelAt W.weights W.guard (τ c s t) i := by
    cases i; · exact val_zero
    refine worded_val (p := 416) h.ok b (by rw [← (A h).1.bit, (turn _).1.1, sums, (at' h).2.2.2]) (.sum fun _ _ => .sum fun _ _ => ((seen_grid ..).mul (.int _)).mono) ((lt_div_iff₀ (by positivity)).1 ((sum_le (fun k m =>
      F.seen_le ok.2.1 _ _ (A := 2 ^ 16) fun d m' => ?_) (hi.trans (ok.1.2.2.2.2.2.2 q).2.2.2.2.2.1)).trans_lt (by norm_num [sums]))) (Nat.succ_pos _) ⟨longs.1, longs.2.1⟩ (by simp [sums])
    exact_mod_cast (Model.word_bits D.1 (H.guard q).1 (show k ≤ X.Z.layers + 1 + 0 by omega) (Nat.lt_succ_of_le (Nat.le_sub_one_of_lt m'))).2
  refine ⟨A, .all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨body.1, List.forall_mem_cons.2 ⟨.all (by simp [sp, chosen, looked]), List.forall_mem_map.2 fun j m e he => (turns j (List.mem_range.1 m) e he).1⟩⟩, ?_⟩),
    .all (List.forall_mem_cons.2 ⟨body.2, List.forall_mem_cons.2 ⟨bit_sized (A (Model.self_here ok_zero)).1 (body_picks body.1), List.forall_mem_map.2 fun j m e he => (turns j (List.mem_range.1 m) e he).2⟩⟩), fun q n v e he => ?_⟩
  · split_ifs with q; · nofun
    refine List.forall_mem_cons.2 ⟨clear q,
      List.forall_mem_map.2 fun i m e he => both_of ((turn i).1.2.2 _ W b (words rfl) e he) (exactly_of (List.forall_mem_singleton.2 ?_))⟩
    have h := Model.self_here (S := X.ends) he; have m := List.mem_range.1 m
    rw [val_sub, val_sub, level q h _ m, level q h _ m.le, levelAt, levelAt, sum_range_succ, add_sub_cancel_left, sub_eq_zero, val_sum, Frame.d_top, Nat.sub_add_cancel ok.2.1.1]
    refine sum_congr rfl fun d l => ?_
    have l := Nat.le_sub_one_of_lt (mem_range.1 l)
    rw [val_mul, (A h).2.row (h.set l) _ (by omega), update_self, (Model.word_bits D.1 (H.guard q).1 (show i ≤ X.Z.layers + 1 + 0 by omega) (Nat.lt_succ_of_le l)).1]; simp [(A h).1.tables]
  have h := Model.self_here (S := X.ends) he
  have tw := (A h).1.testing (A h).2 h q (H.guard q).1 (B := fun j => let l := τ (e X.ends.card) (e X.ends.slot) (e X.ends.row); pack (worded 20 416 (X.levelAt W.weights W.guard (l.take (l.length - j)) (X.Z.layers + 1)))) fun j m u g => ⟨(((A h).1.bit ..).symm.trans ((turn _).1.1 u)).trans (by dsimp only; rw [sums, (at' g).2.2.2, ← ((A h).2.back h).2.2 j m]), fun k _ => pack_bit _ k⟩
  have A := (A h).1; have G := (H.guard q).2 h
  have l {T : Words} {x} (p : T.bit L e = x) (free : ∀ k j, vals (update (update e (word T.n) k) lane j) T.ixs = vals e T.ixs) := by have := Words.limbs_is (T := T) (W := W) (e := e) free (e (word T.n)); rw [update_eq_self, ← A.bit, p] at this; exact this
  have u (a p) := carries_of (total := "safeguard/windows") (a := a) (n := 19) h (fun k m => (tw k m).2) p (fun k => (A.tables ..).symm.trans (by have := wi [.num (e X.ends.card), .num (e X.ends.slot), .num (e X.ends.row), .num k] e; simp only [vals_cons, vals_nil, Ix.val_num, List.getD_cons_zero, List.getD_cons_succ] at this; exact this)) G.1
  have u' (a p) := carries_of (total := "safeguard/lead") (a := a) (n := 27) h (fun k _ => lead_le ..) p (fun k => (A.tables ..).symm.trans (by have := le [.num (e X.ends.card), .num (e X.ends.slot), .num (e X.ends.row), .num k] e; simp only [vals_cons, vals_nil, Ix.val_num, List.getD_cons_zero, List.getD_cons_succ] at this; exact this)) G.2
  simp only [verdictRules, Model.all_at, List.forall_mem_cons]
  refine ⟨(u _ ?_).1, (u (.num _) rfl).2, (u' _ ?_).1, (u' (.num _) rfl).2, n e he, v e he, H.order e he, nofun⟩
  · have := (tw _ (he (word 20))).1; rwa [update_eq_self] at this
  have so a := sooner_val (a := a) (k := e (word 28)) ok (H.order e he) (H.tokens h).2 (pick h).1.2; rw [update_eq_self] at so
  rw [so, Ex.val_sub, Ex.val_mul, Ex.val_sub, l (ch.1 e) (by simp [logitWords]), l (cl.1 e) (by simp [logitWords])]
  simp only [Ex.val_upTo, Ex.val_tie, val_var, val_num, logitWords, (at' h).2.2.2, lead, τ, Nat.reduceAdd,
    (show ∀ k ≤ 27, ∑ i ∈ range 11, (if k = 17 + i then (1 : ℤ) else 0) = if 17 ≤ k then 1 else 0 by decide +kernel) _ (he (word 28))]
  generalize X.ends.ranked = z; cases z <;> simp <;> split_ifs <;> omega
end KL.Bf16.Whole
