-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarRows.lean: what the far function's format gives, and what its ends read of a row. After KL/Bf16Once, Bf16Long, Bf16Top. -/
import KL.FarTwin
import KL.FarBody
import KL.Bf16Long
set_option exponentiation.threshold 900
namespace KL.Far.Whole
open Finset Function Spec Ends Nemotron Dy Bf16
open Model (Here fed Spelt lay_at planes)
variable {X : Whole} {w : Tensors} {W L : World} {e : Env} {c s t i j : ℕ} {x y : ℕ → ℕ} {P : Plan} {ρ : ℕ → ℕ → ℕ → ℚ}
theorem ok.bound (h : X.ok) : X.Z.bound := h.2.1.2.2.2.2.2.2.2.2.2.2.2
theorem ok.width (h : X.ok) : 0 < X.Z.width ∧ X.Z.width < 2 ^ 14 := ⟨h.2.1.1.1, h.2.1.1.2.1⟩
namespace Format
variable (F : X.Format w)
include F
theorem layer (hi : i < X.Z.layers) {s} (m : s ∈ Bf16.shapes X.Z i) : (X.near.among i s).Holds w := Bf16.Whole.Format.layer (X := X.near) F hi m
theorem read (hi : i < X.Z.layers) (bound : X.Z.bound) {s} (m : s ∈ Far.shapes X.Z i) : (X.near.among i s).Holds w :=
  (List.mem_append.1 m).elim (fun m => F.layer hi (List.mem_of_mem_filter m)) (Bf16.Whole.Format.further (X := X.near) F hi bound)
theorem last {s} (m : s ∈ lastShapes X.Z ++ X.near.endShapes) : (X.near.among 0 s).Holds w := Bf16.Whole.Format.last (X := X.near) F m
theorem unused : numbers w 0 "head/unused" [0] = 0 ∧ ∀ v < X.S.lines, numbers w 0 "head/unused" [v] = 0 ∨ numbers w 0 "head/unused" [v] = 1 ∧ ∀ c < X.Z.width, numbers w 0 "head/lines" [v, c] = 0 :=
  Bf16.Whole.Format.unused (X := X.near) F
theorem norms (ok : X.Z.width < 2 ^ 14) {key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") : let N k := ∑ j ∈ range 4, numbers w i key [k, j]
    1 ≤ N 0 ∧ N 0 ≤ 1 + (X.Z.width - 1 : ℕ) ∧ 1 / 2 ^ 64 ≤ N 1 ∧ N 1 ≤ 1 / 2 ^ 64 + (X.Z.width - 1 : ℕ) := Bf16.Whole.Format.norms (X := X.near) F ok h
theorem head (ok : X.ok) (tokens) {v} (hv : v < X.S.lines) : |Bf16.line X.Z.width (X.seen w tokens X.Z.layers) (numbers w 0 "head/lines") [v]| ≤ 2 ^ 270 := by
  have n := F.norms ok.width.2 (.inr ⟨rfl, rfl⟩); have := ok.width.1; have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.width.2.le
  rw [seen, Far.probed, if_neg (lt_irrefl _)]
  refine (normed_le (A := 2 ^ 128 * 2 ^ 128) ⟨zero_le_one.trans n.1, n.2.1.trans (by norm_cast; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd => ?_).trans (by linarith)
  have o := (ok_zero.update (v := X.S.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have a := (F.last (.tail _ (.head _))).number o; have b := (F.last (.tail _ (.tail _ (.tail _ (.head _))))).number o
  simp [Bf16.Whole.among, show X.near.Z = X.Z from rfl] at a b
  rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_nonneg _) (by positivity)
end Format
theorem cuts (ok : X.ok) : X.S.Cuts X.S.byCard ∧ X.S.Cuts X.S.cut := ok.1.cuts
/-- The two worlds of a batch. -/
structure Fed (X : Whole) (P : Plan) (W L : World) : Prop extends Laid X P W where
  (format : X.Format W.weights) (beside : Beside X.late.longData W L)
  hot : (X.S.hotRules X.S.byCard "token0" "token1" "token2" "token3").Hold W ∧ (X.S.hotRules X.S.cut "next0" "next1" "next2" "next3").Hold W
  (spelled : (spelledOut 0 X.near.endShapes).Hold L) (looked : (exactly X.near.lookups).Hold L)
/-- A slot's tokens, and the rows that the ends read. -/
structure Read (X : Whole) (W L : World) (c s : ℕ) (x y : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℚ) : Prop extends Spelt X.S W c s x y where
  next : ∀ {t e}, Here X.S c s t e → ∀ a, Model.Reads L a → (X.S.atNext a).val L e = (a (.num (y t))).val L e
  row : ∀ {t e}, Here X.S c s t e → ∀ i ≤ X.Z.layers, (X.atRow i).val L e = ρ t i (e X.Z.d)
theorem longs : powers 31 ∈ X.late.longData ∧ wordData 20 0 20 ∈ X.late.longData ∧ wordData 28 0 28 ∈ X.late.longData ∧ wordData 28 17 11 ∈ X.late.longData ∧ wordData 12 0 12 ∈ X.late.longData := by
  unfold late bodyLong; simp [Far.longData, Bf16.longData]
/-- What a logit's rules say. -/
def Logit (X : Whole) (L : World) (key : String) (line lost : Ex) : Prop := let t := X.near.logitWords ("ends/" ++ key); t.rules.Hold L ∧
  (exactly [X.headSum line - .two 272 * lost + .two (-10) - .two (-554) - t.value (-554)]).Hold L
def Margin (X : Whole) (L : World) (j : ℕ) (e : Env) : Prop := 0 ≤ (X.marginSum j).val L e
def Bodied (X : Whole) (W L : World) : Prop := ∀ Y (u : ℕ → ℕ → ℚ) e n, X.B.admits Y → Ok e → Based (bodyData X.K X.B ++ seatData X.K X.B Y) W → let f := X.B.request Y (e X.B.card) (e X.B.slot); X.B.Holds Y f n →
    (∀ t < n, ∀ d < X.Z.width, L ⟨.long, 0, "embedded"⟩ (X.B.at' f t ++ [d]) / 2 ^ 133 = u t d) → let t := X.B.part Y (e X.B.card) (e X.B.slot) * X.B.rows + Nemotron.row X.B.toBatch e
    t < n → ∀ i ≤ X.Z.layers, (X.probedEx i).val L e = probed X.Z X.B.rows (numbers W.weights) u i t (e X.Z.d)
/-- **What the exact rules say**. -/
structure Says (X : Whole) (W L : World) : Prop where
  body : X.Bodied W L
  (spelled : (spelledOut 0 X.near.endShapes).Hold L) (looked : (exactly X.near.lookups).Hold L)
  chosen : X.Logit L "chosen" X.near.ownLine (X.S.atNext Bf16.Whole.unused)
  turn : ∀ j < X.turns, (X.ceiling j).rules.Hold L ∧ (∀ e, Ok e → X.Margin L j e) ∧ (exactly [(X.sign j 0 + if X.question = 0 then 0 else X.allClear j : Ex) *
    ((X.ceiling j).value (-10) - X.pickedDy j ((X.near.logitWords "ends/chosen").value (-554) 17) - (X.ownNoise j + X.nearBy j : Ex) * Dy.two (-10))]).Hold L
  guard : X.question ≠ 0 → X.Logit L "clear" (X.near.lineOf "head/lines" (.num X.S.clear)) (Bf16.Whole.unused (.num X.S.clear)) ∧ ∀ i < X.Z.layers + 1, (X.probeExact i).Hold L
theorem logit_of {key l lost} (H : (X.logitRule key l lost).Hold L) : X.Logit L key l lost := ⟨H.of_all (.head _), H.of_all (.tail _ (.head _))⟩
theorem margin_of {j} (M : (X.marginRules j).At L e) : X.Margin L j e := by
  have ok : (X.margins j).entry.ok := show marginEntry.ok by decide +kernel
  exact ((Site.loose (s := X.margins j) ok le_rfl M).1.sign rfl ok).1
theorem body_of (ok : X.ok) (b : Beside X.late.longData W L) (h : X.body.Hold L) : X.Bodied W L := fun Y u e n a he D =>
  forces ok.2.1 Y W L u e n a he D ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩ h
theorem said_of (ok : X.ok) (b : Beside X.late.longData W L) (E : X.exact.Hold L) : X.Says W L := have T := E.of_all (.tail _ (.head _))
  ⟨body_of ok b (E.of_all (.head _)),
   T.of_all (.head _), T.of_all (.tail _ (.tail _ (.head _))), logit_of (T.of_all (.tail _ (.head _))), fun j hj => have t := E.of_all (List.mem_append_left _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj)))))
    ⟨t.of_all (.head _), fun e he => margin_of ((t e he).of_all (.tail _ (.head _))), t.of_all (.tail _ (.tail _ (.head _)))⟩,
   fun q => ⟨logit_of (E.of_all (List.mem_append_right _ (by rw [if_neg q]; exact .head _))), fun i hi => E.of_all (List.mem_append_right _ (by rw [if_neg q]; exact .tail _ (List.mem_map_of_mem (List.mem_range.2 hi))))⟩⟩
theorem _root_.KL.Ends.Model.earlier_val {S : Model} {v : ℕ} (l : S.lines ≤ 2 ^ 20) (k : S.clear < S.lines) (hv : v < S.lines) (n : S.next.val W e = v)
    (h : (Model.lay S.earlier (Nat.clog 2 S.lines + 1) (.num (S.clear - 1) - S.next + Model.power (Nat.clog 2 S.lines))).At W e) : S.earlier.bits W e (Nat.clog 2 S.lines) = if v < S.clear then 1 else 0 := by
  have := lay_at.1 h; simp only [Ex.val_add, Ex.val_sub, Ex.val_num, n] at this
  rw [Model.top_bit this ((Model.clog_le l).trans (by omega)) (by rw [abs_le]; omega)]; exact if_congr (by omega) rfl rfl
def way (X : Whole) : ℤ := if X.S.test.compared ≤ 1 then 1 else -1
theorem sense_val (a : Ex) : (X.sense a).val W e = X.way * a.val W e := by unfold sense way; split <;> simp
theorem barEx_val : X.barEx.val W e = X.bar W.guard := by
  unfold barEx bar Model.bias; rw [show (X.S.probeAt 0).biased = X.S.test.biased from rfl]; split <;> simp [Model.numberEx_val, Model.figureEx_val, show X.S.many = 1 from rfl]
/-- The row says whether its next token comes before the all-clear word. -/
def Sooner (X : Whole) (W : World) (c s t v : ℕ) : Prop := X.ends.ranked → planes W (Model.cell "safeguard/earlier") [c, s, t] (Nat.clog 2 X.S.lines) = if v < X.S.clear then 1 else 0
abbrev tie (X : Whole) (v : ℕ) : ℤ := if X.ends.ranked ∧ v < X.S.clear then 1 else 0
theorem Sooner.val {v} (h : Here X.S c s t e) (k : X.Sooner W c s t v) (a b : Ex) : (X.ranking a (b * X.sooner)).val W e = a.val W e + b.val W e * X.tie v := by
  unfold ranking; by_cases z : X.ends.ranked <;> simp [z, tie]; simp [h.card, h.slot, h.row, k z]
namespace Fed
variable (A : Fed X P W L)
include A
theorem bit (T : Words) (e) : T.bit L e = T.bit W e := funext fun _ => congrFun (A.beside.same _ (by simp)) _
theorem tables (key : String) (i : ℕ) (l) : planes L (Model.cell key i) l = planes W (Model.cell key i) l := funext fun _ => congrFun (A.beside.same _ (by simp)) _
theorem lines {v d} (hv : v < X.S.lines) (hd : d < X.Z.width) : L ⟨.long, 0, "embedding/lines"⟩ [v, d] / 2 ^ 133 = numbers W.weights 0 "embedding/lines" [v, d] ∧
    L ⟨.long, 0, "head/lines"⟩ [v, d] / 2 ^ 133 = numbers W.weights 0 "head/lines" [v, d] ∧ L ⟨.long, 0, "head/unused/bit"⟩ [v] = numbers W.weights 0 "head/unused" [v] := by
  have o := (ok_zero.update (v := X.S.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have p := (A.spelled _ o).exact.limbs; have z := zeros (A.looked _ o) _ (.head _)
  have same (key) : L ⟨.weight, 0, key⟩ = W.weights 0 key := A.beside.same _ (by simp)
  simp [spelledOut, Bf16.Whole.endShapes, Bf16.weights, sub_eq_zero, same, show X.near.Z = X.Z from rfl] at p z
  simp [numbers, p, z]
/-- All slots' tokens, and their lines of the embedding. -/
theorem tokens : ∃ x y : ℕ → ℕ → ℕ → ℕ, ∀ c < X.B.cards, ∀ s < X.B.slots, Spelt X.S W c s (x c s) (y c s) ∧ (∀ {t e}, Here X.S c s t e → ∀ a, Model.Reads L a → (X.S.atNext a).val L e = (a (.num (y c s t))).val L e) ∧
    ∀ t < X.B.rows, ∀ d < X.Z.width, L ⟨.long, 0, "embedded"⟩ [c, s, t, d] / 2 ^ 133 = numbers W.weights 0 "embedding/lines" [x c s t, d] := by
  choose! x y R p using fun c (hc : c < X.B.cards) s (hs : s < X.B.slots) => Bf16.spelt (S := X.S) (cuts A.ok) A.known A.hot.1 A.hot.2 hc hs A.seats.rows_pos
  refine ⟨x, y, fun c hc s hs => ⟨R c hc s hs, fun h a m => (p c hc s hs L (fun key => A.beside.same _ (by simp)) h a m).2, fun t ht d hd => ?_⟩⟩
  obtain ⟨e', g⟩ := Model.here (S := X.S) hc hs ht
  replace g := g.set (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have z := zeros (A.looked _ g.ok) _ (.tail _ (.head _))
  rw [Dy.val, Ex.val_sub, (p c hc s hs L (fun key => A.beside.same _ (by simp)) g _ (by intro K e i j k l; simp)).1] at z
  simp only [Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, Ix.val_num, g.card, g.slot, g.row, show X.near.Z = X.Z from rfl, update_self, Int.cast_sub, sub_div, sub_eq_zero] at z
  rw [z, (A.lines ((R c hc s hs).lt t ht).1 hd).1]
variable (R : Read X W L c s x y ρ) (h : Here X.S c s t e)
include R h
theorem headSum {l : Ex} {v} (hv : v < X.S.lines) (hl : ∀ d < X.Z.width, l.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [v, d]) :
    (X.headSum l).val L e = Bf16.line X.Z.width (ρ t X.Z.layers) (numbers W.weights 0 "head/lines") [v] := by
  rw [Whole.headSum, val_sum, Frame.d_top, Nat.sub_add_cancel A.ok.width.1]
  exact sum_congr rfl fun d m => by have m := mem_range.1 m; rw [val_mul, R.row (h.set (Nat.le_sub_one_of_lt m)) _ le_rfl, update_self, Dy.val, hl d m, (A.lines hv m).2.1]; rfl
/-- The upper words are the logit. -/
theorem logit {key l lost v} (H : X.Logit L key l lost) (hv : v < X.S.lines) (hl : ∀ d < X.Z.width, l.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [v, d])
    (hu : lost.val L e = L ⟨.long, 0, "head/unused/bit"⟩ [v]) : let b := (X.near.logitWords ("ends/" ++ key)).bit W e; Bits b 896 ∧ spell b 544 352 - 2 ^ 351 = X.logitsOf W.weights (ρ t X.Z.layers) v := by
  intro b
  have B : Bits ((X.near.logitWords ("ends/" ++ key)).bit W e) 896 := A.bit .. ▸ Words.bits H.1 h.ok (Nat.succ_pos _) (by simp [Bf16.Whole.logitWords])
  have p : 0 ≤ spell b 0 544 ∧ spell b 0 544 < 2 ^ 544 := B.spell 0 544
  have w : ((X.near.logitWords ("ends/" ++ key)).value (-554)).val L e = (spell b 0 544 + 2 ^ 544 * spell b 544 352 - 2 ^ 895 : ℤ) / 2 ^ 554 := by
    rw [Words.value_is h.ok (by simp [Bf16.Whole.logitWords]) A.beside (Nat.succ_pos _) ⟨longs.1, longs.2.2.1⟩, show spell ((X.near.logitWords _).bit W e) (32 * 0) (32 * ((X.near.logitWords _).n - 0)) = _ from spell_add (b := b) (first := 0) 544 352]
    simp [Bf16.Whole.logitWords, zpow_neg, div_eq_mul_inv]
  simp only [← Int.add_one_le_iff, ← Int.cast_le (R := ℚ)] at p; push_cast at p w
  have z := zeros (H.2 e h.ok) _ (.head _)
  simp only [val_sub, val_add, val_mul, Dy.val_two, val_whole, hu, w, A.headSum R h hv hl, (A.lines hv A.ok.width.1).2.2, zpow_neg, zpow_ofNat] at z
  refine ⟨B, (Int.ceil_eq_iff.2 ?_).symm⟩
  push_cast; constructor <;> linarith [p.1, p.2]
theorem ownLine (d) (hd : d < X.Z.width) : X.near.ownLine.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [y t, d] := by
  have g := h.set (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have z := zeros (A.looked _ g.ok) _ (.tail _ (.tail _ (.head _)))
  rw [Dy.val, Ex.val_sub, R.next g _ (by intro K e i j k l; simp)] at z
  simpa [sub_eq_zero, show X.near.Z = X.Z from rfl] using z
theorem sooner (N : X.namedRule.Hold W) : X.Sooner W c s t (y t) := fun z => by
  have := N.of_all (.tail _ (.head _)) e h.ok; rw [Model.tieRules, if_pos z] at this
  simpa [h.card, h.slot, h.row] using Model.earlier_val (S := X.S) A.ok.1.2.2.1.2.2.2.1 (Model.ranked_is z).2.2 (R.lt t (row_lt h A.seats.rows_pos)).2 (R.token h).2.1 (Model.all_at.1 this _ (.head _))
variable (E : X.Says W L)
include E
theorem chosen : let b := (X.near.logitWords "ends/chosen").bit W e; Bits b 896 ∧ spell b 544 352 - 2 ^ 351 = X.logitsOf W.weights (ρ t X.Z.layers) (y t) :=
  A.logit (key := "chosen") R h E.chosen (R.lt t (row_lt h A.seats.rows_pos)).2 (A.ownLine R h) (R.next h _ (by intro K e i j k l; simp))
variable (G : (Rules.all X.signRules).Hold W) (q : X.question ≠ 0)
include G q
theorem answer (N : X.Sooner W c s t (y t)) : planes W (Model.cell "safeguard/answer") [c, s, t] 100 = if X.logitsOf W.weights (ρ t X.Z.layers) X.S.clear < X.ends.rank (X.logitsOf W.weights (ρ t X.Z.layers)) (y t) then 1 else 0 := by
  have n : 0 ≤ X.tie (y t) ∧ X.tie (y t) ≤ 1 := by unfold tie; split_ifs <;> omega
  rw [show X.ends.rank _ _ = _ + X.tie (y t) from Model.rank_eq ..]
  obtain ⟨a, p⟩ := A.chosen R h E
  obtain ⟨b, u⟩ := A.logit (key := "clear") (v := X.S.clear) R h (E.guard q).1 (A.ok.1.2.2.2.2.2.2 q).1 (by simp [show X.near.Z = X.Z from rfl]) rfl
  rw [show "ends/" ++ "clear" = "ends/clear" from rfl] at b u
  refine (sign_is (n := 27) (A := fun k => if 17 ≤ k then spell ((X.near.logitWords "ends/chosen").bit W e) (32 * k) 32 - spell ((X.near.logitWords "ends/clear").bit W e) (32 * k) 32 - if k = 17 then 1 - X.tie (y t) else 0 else 0)
    (G.of_all (.tail _ (.tail _ (.head _)))) (G.of_all (.tail _ (.tail _ (.tail _ (.head _))))) h fun k hk => ⟨?_, ?_⟩).trans (if_congr ?_ rfl rfl)
  · have l (key) : (X.near.logitWords key).limbs.val W (update e (word 28) k) = _ := Words.limbs_is (T := X.near.logitWords key) (by simp [Bf16.Whole.logitWords]) k
    rw [N.val (h.set (v := word 28) hk)]; generalize X.tie (y t) = n
    simp only [Ex.val_sub, Ex.val_mul, l, Ex.val_upTo, Ex.val_tie, val_var, val_num, update_self, show ∀ key, (X.near.logitWords key).n = 28 from fun _ => rfl,
      (show ∀ k ≤ 27, ∑ i ∈ range 11, (if k = 17 + i then (1 : ℤ) else 0) = if 17 ≤ k then 1 else 0 by decide +kernel) k hk]
    split_ifs <;> omega
  · have := a.spell (32 * k) 32; have := b.spell (32 * k) 32; generalize X.tie (y t) = n at *; rw [abs_le]; omega
  generalize X.tie (y t) = n
  rw [← p, ← u, show 27 + 1 = 17 + 11 from rfl, sum_range_add, sum_eq_zero fun k m => by rw [if_neg (by simpa using m), mul_zero], ← spell_words _ 17 11, ← spell_words _ 17 11]
  simp only [sum_range_succ, range_zero, sum_empty, le_add_iff_nonneg_right, zero_le, if_true, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, if_false]; omega
theorem hit (M : ∀ i ≤ X.Z.layers + 1, ∀ d < X.Z.width, W.guard 0 "safeguard/words" [i, d] = spell (planes W (Model.cell "safeguard/words") [i, d]) 0 16 - 32896) (n : |X.bar W.guard| ≤ 2 ^ 84) :
    planes W (Model.cell "safeguard/hits") [c, s, t] 100 = if X.Passes W.guard (X.levelOf W.guard (ρ t) (X.Z.layers + 1)) then 1 else 0 := by
  have P (i) (hi : i < X.Z.layers + 1) : (X.probeExact i).Hold L := (E.guard q).2 i hi
  have p (i) (hi : i ≤ X.Z.layers + 1) : (X.near.levels i).val L e = X.levelOf W.guard (ρ t) i := by
    induction i with
    | zero => exact val_zero
    | succ i ih =>
      have z := zeros ((P i hi e h.ok).of_all (.tail _ (.head _))) _ (.head _)
      rw [val_sub, val_sub, ih (by omega), sub_sub, sub_eq_zero, val_sum, Frame.d_top, Nat.sub_add_cancel A.ok.width.1] at z
      rw [z, levelOf, levelOf, sum_range_succ]
      refine congrArg _ (sum_congr rfl fun d m => ?_)
      have m := mem_range.1 m
      rw [val_mul, R.row (h.set (Nat.le_sub_one_of_lt m)) _ (by omega), update_self, M i (by omega) d m]; simp [A.tables]
  have b : Bits ((X.near.sums X.Z.layers).bit W e) 640 := A.bit .. ▸ Words.bits ((P _ (by omega)).of_all (.head _)) h.ok (Nat.succ_pos _) (by simp [Bf16.Whole.sums])
  have n := abs_le.1 n; have v := p _ le_rfl
  rw [Bf16.Whole.levels, Words.value_is h.ok (by simp [Bf16.Whole.sums]) A.beside (Nat.succ_pos _) ⟨longs.1, longs.2.1⟩] at v
  refine (sign_is (n := 19) (A := fun k => X.way * (spell ((X.near.sums X.Z.layers).bit W e) (32 * (0 + k)) 32 - (if k = 19 then 2 ^ 31 else 0) - if k = 12 then X.bar W.guard else 0))
    (G.of_all (.head _)) (G.of_all (.tail _ (.head _))) h fun k hk => ⟨?_, ?_⟩).trans (if_congr ?_ rfl rfl)
  · have l : (X.near.sums X.Z.layers).limbs.val W (update e (word 20) k) = _ := Words.limbs_is (T := X.near.sums X.Z.layers) (by simp [Bf16.Whole.sums]) k
    simp [l, sense_val, barEx_val, show (X.near.sums X.Z.layers).n = 20 from rfl]
  · have := b.spell (32 * (0 + k)) 32; rw [abs_le, way]; split_ifs <;> omega
  simp only [mul_left_comm _ X.way, ← mul_sum]
  simp only [mul_sub, sum_sub_distrib, spell_words, mul_ite, mul_zero, sum_ite_eq', mem_range, ← v, show (X.near.sums X.Z.layers).n = 20 from rfl, zpow_neg, zpow_ofNat, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceLT, if_true, ← Int.cast_le (R := ℚ)]
  rw [Passes, way]; split_ifs <;> push_cast <;> constructor <;> intro <;> linarith
end Fed
end KL.Far.Whole
