-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixLong.lean: what the format gives the ends, and what they read of a row. After Bf16Once and Bf16Long. -/
import KL.TurnHolds
import KL.MixEnds
import KL.Bf16TotalOnce
import KL.Bf16Long
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix
open Finset Function Spec Ends Nemotron Dy _root_.KL.Bf16.Whole
open Model (Here cell fed Spelt Marked lay_at)
variable {X : Whole} {w : Tensors} {W L : World} {e : Env} {c s t i : ℕ} {x y : ℕ → ℕ} {P : Starts} {text : ℕ → List ℕ}
theorem _root_.KL.Spec.Rules.Hold.without {R : Rules} {p} (h : R.Hold W) : (R.without p).Hold W := fun e o =>
  ⟨fun a m => (h e o).zero a (List.mem_filter.1 m).1, fun a m => (h e o).bits a (List.mem_filter.1 m).1, fun a m => (h e o).within a (List.mem_filter.1 m).1⟩
theorem _root_.KL.Spec.Rules.Hold.part {l : List Rules} {R p} (h : ((Rules.all l).without p).Hold W) (m : R ∈ l) : (R.without p).Hold W := fun e o =>
  ⟨fun a k => (h e o).zero a (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨R, m, (List.mem_filter.1 k).1⟩, (List.mem_filter.1 k).2⟩), fun a k => (h e o).bits a (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨R, m, (List.mem_filter.1 k).1⟩, (List.mem_filter.1 k).2⟩),
    fun a k => (h e o).within a (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨R, m, (List.mem_filter.1 k).1⟩, (List.mem_filter.1 k).2⟩)⟩
theorem _root_.KL.Spec.Rules.Hold.whole {R : Rules} {p : Nm → Bool} (h : (R.without p).Hold W) (b : R.bits = []) (c : ∀ n ∈ R.names, p n = false) : R.Hold W := fun e o =>
  ⟨fun a k => (h e o).zero a (List.mem_filter.2 ⟨k, List.all_eq_true.2 fun n x => by simp [c n (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, k, x⟩))]⟩), by simp [b],
    fun a k => (h e o).within a (List.mem_filter.2 ⟨k, by simp [c _ (List.mem_append_right _ (List.mem_map_of_mem k))]⟩)⟩
namespace Core
variable {C : Core} {X : Bf16.Whole}
theorem present_iff {q} : q ∈ C.present X ↔ q ∈ X.sets ∧ C.lacks ⟨.weight, q.layer, q.key⟩ = false := by unfold present; split; exacts [by simp [lacks, *], by simp]
theorem kept_iff : (C.kept X).Hold W ↔ (X.once.without C.lacks).Hold W := by
  unfold kept; split; swap; · rfl
  rename_i e; rw [show X.once.without C.lacks = X.once by simp [Rules.without, lacks, e, show ∀ l : List Nm, (l.all fun _ => true) = true by simp]]
theorem keeps {k i key} (m : key ∈ lastingKeys) : C.lacks ⟨k, i, key⟩ = false := by unfold lacks; cases C.lacking <;> simp [m]
theorem Format.frame (F : C.Format X w) (none : C.lacking = none := by rfl) : X.Format w := by
  unfold Format present kept at F; rw [none] at F; exact ⟨(List.forall_mem_append.1 F.1).1, F.2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.of_all (.head _)⟩⟩
/-- The two ends alone. -/
theorem Format.rim (F : C.Format X w) : Bf16.Whole.Format { X with Z := { X.Z with layers := 0, fixes := [], strict := (false, false, false) } } w := by
  obtain ⟨S, W, D, rfl, R⟩ := F; replace R := kept_iff.1 (R.of_all (.head _))
  have up (n f) : (Ex.upTo n f).names = (List.range n).flatMap fun k => (f k).names := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.names]
  have add (a b : Ex) : (a + b).names = a.names ++ b.names ∧ (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names ∧ (1 : Ex).names = [] := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨List.forall_mem_map.2 fun s m => ?_, W, D.mono ?_, rfl, .all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (by rw [(Bf16.Whole.lax_once rfl).1]; exact fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩)⟩
  · have := S (X.among 0 s) (List.mem_append_left _ (present_iff.2 ⟨List.mem_append_right _ (List.mem_map_of_mem m), by rw [(Bf16.Whole.among_is ..).2.1]; exact keeps (by revert s; simp [lastShapes, Bf16.Whole.endShapes, lastingKeys])⟩))
    revert this s; simp [lastShapes, Bf16.Whole.endShapes, Bf16.Whole.among]
  · rw [Bf16.Whole.onceData, (Bf16.Whole.lax_once rfl).2]; exact List.cons_subset.2 ⟨.head _, by simp [Frame.turnData, Frame.turnDataBy, Frame.turnNames]⟩
  · exact (R.part (.head _)).whole rfl (by simp +contextual [Bf16.Whole.vocabularyOnce, Rules.names, Bf16.Whole.counted, up, add, Ex.names, datum, or_imp, forall_and, keeps, lastingKeys])
  exact (R.part (R := X.normOnce 0 "last/numbers") (by simp)).whole rfl (by simp +contextual [Bf16.Whole.normOnce, Rules.names, Rules.all, room, Bf16.Whole.counted, up, add, Ex.names, Model.is, or_imp, forall_and, keeps, lastingKeys])
end Core
namespace Whole.Format
variable (F : X.Format w)
include F
theorem last {s} (m : s ∈ X.endShapes) : (X.among 0 s).Holds w := F.1 _ (List.mem_append_left _ (Core.present_iff.2 ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ m)),
  by rw [(Bf16.Whole.among_is ..).2.1]; exact Core.keeps (by revert s; simp [Bf16.Whole.endShapes, lastingKeys])⟩))
theorem unused : numbers w 0 "head/unused" [0] = 0 ∧ ∀ v < X.ends.lines, numbers w 0 "head/unused" [v] = 0 ∨ numbers w 0 "head/unused" [v] = 1 ∧ ∀ c < X.Z.width, numbers w 0 "head/lines" [v, c] = 0 := (Core.Format.rim F).unused
theorem lines_short (ok : X.ok) {key} (k : key = "embedding/lines" ∨ key = "head/lines") {v c} (hv : v < X.ends.lines) (hc : c < X.Z.width) : Short (numbers w 0 key [v, c]) := ⟨⟨_, rfl⟩, by
  have := among_le ok.2.1.2.1 (F.last (s := (key, each [X.ends.word, X.Z.d])) (by rcases k with rfl | rfl <;> simp [endShapes])) ((ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hc))
  rcases k with rfl | rfl <;> simpa using this⟩
theorem seen_le (ok : X.ok) (tokens i) {u : ℕ → ℚ} {A} (hu : ∀ c < X.Z.width, |u c| ≤ A) : |∑ c ∈ range X.Z.width, X.seen w tokens i c * u c| ≤ 2 ^ 142 * A := ok.2.1.2.2.short _ _ _ _ _ _ F hu
theorem head (ok : X.ok) (tokens) {v} (hv : v < X.ends.lines) : |line X.Z.width (X.seen w tokens X.Z.layers) (numbers w 0 "head/lines") [v]| ≤ 2 ^ 270 :=
  (F.seen_le ok tokens _ fun _ hc => (F.lines_short ok (.inr rfl) hv hc).2).trans (by norm_num)
end Whole.Format
theorem sooner_val {a k} {v : ℕ} (ok : X.ok) (H : X.ends.ordering.At W e) (n : X.ends.next.val W e = v) (hv : v < X.ends.lines) :
    (X.sooner a).val W (update e (word 28) k) = a.val W (update e (word 28) k) + if k = 17 ∧ X.ends.ranked ∧ v < X.ends.clear then 1 else 0 := by
  unfold Whole.sooner; by_cases z : X.ends.ranked; swap; simp [z]
  have l : X.ends.lines ≤ 2 ^ 20 := ok.1.2.2.1.2.2.2.1; have c : X.ends.clear < X.ends.lines := (Model.ranked_is z).2.2
  rw [Model.ordering, if_pos z] at H; replace H := lay_at.1 H; simp only [Ex.val_add, Ex.val_sub, Ex.val_num, n] at H
  have := Model.top_bit H (((Nat.clog_le_iff_le_pow one_lt_two).2 l).trans (by omega)) (by rw [abs_le]; omega)
  simp at this; simp [z, this]; split_ifs <;> first | rfl | omega

theorem Whole.longs (ok : X.ok) : powers 31 ∈ X.late.longData ∧ wordData 20 0 20 ∈ X.late.longData ∧ wordData 28 0 28 ∈ X.late.longData ∧ wordData 28 17 11 ∈ X.late.longData ∧ wordData 12 0 12 ∈ X.late.longData := by
  simp [Whole.late, ok.2.1.2.2.powers]
namespace Whole
/-- What a logit's rules say. -/
def Logit (X : Whole) (L : World) (key : String) (line lost : Ex) : Prop := let t := X.logitWords ("ends/" ++ key); t.rules.Hold L ∧
  (exactly [X.headSum line - two 272 * lost + two (-10) - two (-554) - t.value (-554)]).Hold L
def Margin (X : Whole) (L : World) (j : ℕ) (e : Env) : Prop := 0 ≤ (X.marginSum j).val L e
def Bodied (X : Whole) (W L : World) : Prop := ∀ S (u : ℕ → ℕ → ℚ) e n, X.B.admits S → Ok e → Based (X.core.data X.B ++ X.B.layout S) W → X.Format W.weights → n ≤ 32 * X.B.spans →
  (∀ t < n, ∀ c < X.Z.width, L ⟨.long, 0, "embedded"⟩ [e X.B.card, e X.B.slot, t, c] / 2 ^ 133 = u t c) → let o := X.B.start S (e X.B.card) (e X.B.slot) (row X.B e); row X.B e < n → ∀ i ≤ X.Z.layers,
  (X.core.probedEx X.B i).val L e = X.core.probed W.weights (fun r => u (o + r)) i (row X.B e - o) (e X.Z.d)
/-- **What the exact rules say**, with entries of any kind. -/
structure Says (X : Whole) (W L : World) : Prop where
  body : X.Bodied W L
  (spelled : (spelledOut 0 X.endShapes).Hold L) (looked : (exactly X.lookups).Hold L)
  chosen : X.Logit L "chosen" X.ownLine (X.ends.atNext unused)
  turn : ∀ j < X.ends.turns, (X.ceiling j).rules.Hold L ∧ (∀ e, Ok e → X.Margin L j e) ∧ (X.atGap j).Hold L
  guard : X.question ≠ 0 → X.Logit L "clear" (X.lineOf "head/lines" (.num X.ends.clear)) (unused (.num X.ends.clear)) ∧ ∀ i < X.Z.layers + 1, (X.probeExact i).Hold L
def Met (X : Whole) (W : World) : Prop := ∃ L, Beside X.late.longData W L ∧ X.Says W L
theorem logit_of {key l lost} (H : (X.logitRule key l lost).Hold L) : X.Logit L key l lost := ⟨H.of_all (.head _), H.of_all (.tail _ (.head _))⟩
theorem margin_of {j} (M : (X.marginRules j).At L e) : X.Margin L j e := by
  have ok : (X.margins j).entry.ok := show marginEntry.ok by decide +kernel
  exact ((Site.loose (s := X.margins j) ok le_rfl M).1.sign rfl ok).1
theorem body_of (ok : X.ok) (b : Beside X.late.longData W L) (h : (X.core.rules X.B).Hold L) : X.Bodied W L := fun S u e n a he D F =>
  ok.2.1.2.2.forces S W L u e n a he D F ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩ h
theorem says_of (ok : X.ok) (b : Beside X.late.longData W L) (E : X.exact.Hold L) : X.Says W L := have T := E.of_all (.tail _ (.head _))
  ⟨body_of ok b (E.of_all (.head _)), T.of_all (.head _), T.of_all (.tail _ (.tail _ (.head _))), logit_of (T.of_all (.tail _ (.head _))), fun j hj =>
    have t := E.of_all (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hj))))); ⟨t.of_all (.head _), fun e he => margin_of ((t e he).of_all (.tail _ (.head _))), t.of_all (.tail _ (.tail _ (.head _)))⟩,
    fun q => ⟨logit_of (E.of_all (List.mem_append_right _ (by rw [if_neg q]; exact .head _))), fun i hi => E.of_all (List.mem_append_right _ (by rw [if_neg q]; exact .tail _ (List.mem_map_of_mem (List.mem_range.2 hi))))⟩⟩
theorem met (ok : X.ok) : X.exact.Met X.late.longData W → X.Met W := fun ⟨L, b, E⟩ => ⟨L, b, says_of ok b E⟩
end Whole
/-- The two worlds of a batch under a layout, and a slot. -/
structure Fed (X : Whole) (P : Starts) (W L : World) (c s : ℕ) : Prop where
  (ok : X.ok) (admits : X.B.admits P) (data : Based (X.late.data ++ X.B.layout P) W) (format : X.Format W.weights) (beside : Beside X.late.longData W L) (card : c < X.B.cards) (slot : s < X.B.slots)
  hot : (X.ends.hotRules X.ends.byCard "token0" "token1" "token2" "token3").Hold W ∧ (X.ends.hotRules X.ends.cut "next0" "next1" "next2" "next3").Hold W
  (body : X.Bodied W L) (spelled : (spelledOut 0 X.endShapes).Hold L) (looked : (exactly X.lookups).Hold L)
structure Seated (X : Whole) (P : Starts) (W L : World) (c s : ℕ) : Prop extends Fed X P W L c s where
  (rules : X.rules.Hold W) (told : X.Says W L)
theorem Seated.of (ok : X.ok) (a : X.B.admits P) (D : Based (X.late.data ++ X.B.layout P) W) (F : X.Format W.weights) (H : X.rules.Hold W) (b : Beside X.late.longData W L) (E : X.Says W L)
    (hc : c < X.B.cards) (hs : s < X.B.slots) : Seated X P W L c s :=
  ⟨⟨ok, a, D, F, b, hc, hs, ⟨H.of_all (.head _), H.of_all (.tail _ (.head _))⟩, E.body, E.spelled, E.looked⟩, H, E⟩
/-- The slot's tokens, and the rows that the ends read: those of each row's text. -/
structure Read (X : Whole) (W L : World) (c s : ℕ) (x y : ℕ → ℕ) (text : ℕ → List ℕ) : Prop extends Spelt X.ends W c s x y where
  next : ∀ {t e}, Here X.ends c s t e → ∀ a, Model.Reads L a → (X.ends.atNext a).val L e = (a (.num (y t))).val L e
  row : ∀ {t e}, Here X.ends c s t e → ∀ i ≤ X.Z.layers, (X.atRow i).val L e = X.seen W.weights (text t) i (e X.Z.d)
  back : ∀ {t e}, Here X.ends c s t e → X.ends.Placed W e ((text t).length - 1) ∧ 0 < (text t).length ∧ ∀ k < (text t).length, text (t - k) = (text t).take ((text t).length - k)
/-- Limb k of the probe's test on levels with these bits. -/
def Whole.tested (X : Whole) (g : Tensors) (n : ℕ) (B : ℕ → ℕ → ℤ) (k : ℕ) : ℤ := let u : ℤ := if k = 12 then 1 else 0
  Model.led (X.ends.hitting 0).2 (∑ j ∈ range (min (X.ends.hitting 0).1 n), · j) (fun j => spell (B j) (32 * k) 32 - (if k = 19 then 2 ^ 31 else 0) + X.ends.bias g 0 * u) (X.ends.number g 0 * u)
namespace Fed
variable (A : Fed X P W L c s)
include A
theorem rows : 0 < X.ends.rows := Nat.mul_pos (by omega) A.ok.2.2.1.2.2.2.1
theorem known : Based X.ends.data W := (Model.based_append (Model.based_append A.data).1).2
theorem bit (T : Words) (e) : T.bit L e = T.bit W e := funext fun _ => congrFun (A.beside.same _ (by simp)) _
theorem picked {j a} (h : Here X.ends c s t e) (g : X.ends.first j + e (X.ends.its j) = s) : (X.picked j a).val L e = a.val L e := congrArg (fun z : ℤ => (z : ℚ) / 2 ^ a.point) (Model.picked_val h A.slot g)
theorem tables (key : String) (i : ℕ) (l) : Model.planes L (cell key i) l = Model.planes W (cell key i) l := funext fun _ => congrFun (A.beside.same _ (by simp)) _
theorem shared (p : X.B.packed) : Model.Shared X.ends P W := ⟨A.ok.1, A.ok.2.2.1, A.admits, rfl, p, A.known, (Model.based_append A.data).2, rfl, A.ok.2.2.2 p⟩
theorem lines {v d} (hv : v < X.ends.lines) (hd : d < X.Z.width) : L ⟨.long, 0, "embedding/lines"⟩ [v, d] / 2 ^ 133 = numbers W.weights 0 "embedding/lines" [v, d] ∧
    L ⟨.long, 0, "head/lines"⟩ [v, d] / 2 ^ 133 = numbers W.weights 0 "head/lines" [v, d] ∧ L ⟨.long, 0, "head/unused/bit"⟩ [v] = numbers W.weights 0 "head/unused" [v] := by
  have o := (ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have p := (A.spelled _ o).exact.limbs; have z := zeros (A.looked _ o) _ (.head _)
  have same (key) : L ⟨.weight, 0, key⟩ = W.weights 0 key := A.beside.same _ (by simp)
  simp [spelledOut, Whole.endShapes, weights, sub_eq_zero, same] at p z
  simp [numbers, p, z]
theorem behind (x : ℕ → ℕ) (h : Here X.ends c s t e) : let text t := fed (fun r => x (X.B.start P c s t + r)) (t - X.B.start P c s t)
    X.ends.Placed W e ((text t).length - 1) ∧ 0 < (text t).length ∧ ∀ k < (text t).length, text (t - k) = (text t).take ((text t).length - k) := by
  dsimp only
  have le : X.B.start P c s t ≤ t := start_le
  rw [show List.length _ = t - X.B.start P c s t + 1 by simp [Model.fed]]
  refine ⟨?_, by omega, fun k m => by rw [Model.fed_take (by omega), start_between (t := t) (by omega) (by omega), Nat.sub_right_comm]⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := h; by_cases p : X.B.packed; exact (A.shared p).placed
  simpa [Batch.start, Batch.first, p] using Model.placed_flat (S := X.ends) (Bool.eq_false_iff.2 p)
theorem read : ∃ x y, Read X W L c s x y fun t => fed (fun r => x (X.B.start P c s t + r)) (t - X.B.start P c s t) := by
  obtain ⟨x, y, R, p⟩ := spelt (S := X.ends) A.ok.1.cuts A.known A.hot.1 A.hot.2 A.card A.slot A.rows
  replace p := @p L fun key => A.beside.same _ (by simp)
  refine ⟨x, y, R, fun h a m => (p h a m).2, fun {t e} h i hi => ?_, A.behind x⟩
  have ht : t < 32 * X.B.spans := row_lt h A.rows; have le : X.B.start P c s t ≤ t := start_le
  have o := (h.ok.update (v := X.B.span) (i := t / 32) (by simp; omega)).update (v := pos) (i := t % 32) (by simp; omega)
  have r : row X.B (update (update e X.B.span (t / 32)) pos (t % 32)) = t := by simp [row, Nat.div_add_mod]
  have spot : e X.B.card = c ∧ e X.B.slot = s := ⟨h.card, h.slot⟩
  have := A.body P (fun j => X.looked W.weights ((fed x t).getD j 0)) _ (t + 1) A.admits o
    (A.data.mono (by simp [Whole.late])) A.format ht (fun j hj d hd => by
      have l : j < X.ends.rows := by change j < 32 * X.B.spans; omega
      obtain ⟨e', g⟩ := Model.here (S := X.ends) A.card A.slot l
      replace g := g.set (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
      have z := zeros (A.looked _ g.ok) _ (.tail _ (.head _))
      rw [Dy.val, Ex.val_sub, (p g _ (by intro K e i j k l; simp)).1] at z
      simp only [Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, Ix.val_num, g.card, g.slot, g.row, update_self, Int.cast_sub, sub_div, sub_eq_zero] at z
      simp [Model.fed_at hj, Whole.looked, (R.lt j l).1, ← (A.lines (R.lt j l).1 hd).1, ← z, spot, -List.getD_eq_getElem?_getD]) (by omega) i hi
  have k (j) : (fed x t).getD (X.B.start P c s t + j) 0 = (fed (fun r => x (X.B.start P c s t + r)) (t - X.B.start P c s t)).getD j 0 := by
    by_cases c : j < t - X.B.start P c s t + 1; exacts [by rw [Model.fed_at c, Model.fed_at (by omega)], by rw [List.getD_eq_default _ _ (by simp [fed]; omega), List.getD_eq_default _ _ (by simp [fed]; omega)]]
  simp only [Whole.atRow, sums_cons, sums_nil, val_sum, val_mul, val_whole, Ex.val_tie, row_eq]
  rw [sum_eq_single_of_mem (t / 32) (by simp; omega) fun a _ m => sum_eq_zero fun b n => by rw [if_neg (by simp [row, h.row] at n ⊢; omega)]; simp,
    sum_eq_single_of_mem (t % 32) (by simp; omega) fun b n m => by rw [if_neg (by simp [row, h.row] at n ⊢; omega)]; simp, this, r]
  simp [h.row, Whole.seen, spot, k, show ∀ x t, (fed x t).length = t + 1 by simp [fed], -List.getD_eq_getElem?_getD]
variable (R : Read X W L c s x y text) (h : Here X.ends c s t e)
include R h
theorem headSum {l : Ex} {v} (hv : v < X.ends.lines) (hl : ∀ d < X.Z.width, l.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [v, d]) :
    (X.headSum l).val L e = line X.Z.width (X.seen W.weights (text t) X.Z.layers) (numbers W.weights 0 "head/lines") [v] := by
  rw [Whole.headSum, val_sum, Frame.d_top, Nat.sub_add_cancel A.ok.2.1.1]
  exact sum_congr rfl fun d m => by have m := mem_range.1 m; rw [val_mul, R.row (h.set (Nat.le_sub_one_of_lt m)) _ le_rfl, update_self, Dy.val, hl d m, (A.lines hv m).2.1]; rfl
/-- The upper words are the logit. -/
theorem logit {key l lost v} (H : X.Logit L key l lost) (hv : v < X.ends.lines) (hl : ∀ d < X.Z.width, l.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [v, d])
    (hu : lost.val L e = L ⟨.long, 0, "head/unused/bit"⟩ [v]) : let b := (X.logitWords ("ends/" ++ key)).bit W e; Bits b 896 ∧ spell b 544 352 - 2 ^ 351 = X.logits W.weights (text t) v := by
  intro b
  have B : Bits ((X.logitWords ("ends/" ++ key)).bit W e) 896 := A.bit .. ▸ Words.bits H.1 h.ok (Nat.succ_pos _) (by simp [Whole.logitWords])
  have p : 0 ≤ spell b 0 544 ∧ spell b 0 544 < 2 ^ 544 := B.spell 0 544
  have w : ((X.logitWords ("ends/" ++ key)).value (-554)).val L e = (spell b 0 544 + 2 ^ 544 * spell b 544 352 - 2 ^ 895 : ℤ) / 2 ^ 554 := by
    rw [Words.value_is h.ok (by simp [Whole.logitWords]) A.beside (Nat.succ_pos _) ⟨(Whole.longs A.ok).1, (Whole.longs A.ok).2.2.1⟩, show spell ((X.logitWords _).bit W e) (32 * 0) (32 * ((X.logitWords _).n - 0)) = _ from spell_add (b := b) (first := 0) 544 352]
    simp [Whole.logitWords, zpow_neg, div_eq_mul_inv]
  simp only [← Int.add_one_le_iff, ← Int.cast_le (R := ℚ)] at p; push_cast at p w
  replace H := H.2; simp only [Whole.logits]
  have z := zeros (H e h.ok) _ (.head _)
  simp only [val_sub, val_add, val_mul, Dy.val_two, val_whole, hu, w, A.headSum R h hv hl, (A.lines hv A.ok.2.1.1).2.2, zpow_neg, zpow_ofNat] at z
  refine ⟨B, (Int.ceil_eq_iff.2 ?_).symm⟩
  push_cast; constructor <;> linarith [p.1, p.2]
theorem ownLine (d) (hd : d < X.Z.width) : X.ownLine.val L (update e X.Z.d d) = L ⟨.long, 0, "head/lines"⟩ [y t, d] := by
  have g := h.set (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have z := zeros (A.looked _ g.ok) _ (.tail _ (.tail _ (.head _)))
  rw [Dy.val, Ex.val_sub, R.next g _ (by intro K e i j k l; simp)] at z
  simpa [sub_eq_zero] using z
end Fed
theorem Fed.testing (A : Fed X P W L c s) (R : Read X W L c s x y text) (h : Here X.ends c s t e) (q : X.question ≠ 0) (M : X.ends.markRules.Hold W) {B : ℕ → ℕ → ℤ}
    (b : ∀ j < (text t).length, ∀ e, Here X.ends c s (t - j) e → (X.sums X.Z.layers).bit W e = B j ∧ Bits (B j) 640) (k) (hk : k ≤ 19) : let z := X.tested W.guard (text t).length B k
    X.testing.val W (update e (word 20) k) = z ∧ |z| ≤ 2 ^ 95 := by
  obtain ⟨-, -, -, ⟨-, ta⟩, -, -, fit⟩ := A.ok.1.2.2.2.2.2.2 q
  replace ta : X.ends.testable := ta
  have g := h.set (v := word 20) hk; have p := R.back g; have w := (ta.2 0 one_pos).1
  have n := abs_le.1 (Model.number_le A.data.1 M (k := 0) (le_trans (by omega) fit)); have := abs_le.1 (Model.bias_le A.data.1 M ta one_pos)
  replace b j m := b j m (update e X.ends.row (t - j)) ⟨h.ok.update ((Nat.sub_le ..).trans (h.row ▸ h.ok X.ends.row)), by simpa using h.card, by simpa using h.slot, update_self ..⟩
  refine ⟨(Model.led_val (F := fun u => spell ((X.sums X.Z.layers).bit W (update e X.ends.row u)) (32 * k) 32 - (if k = 19 then 2 ^ 31 else 0) + X.ends.bias W.guard 0 * if k = 12 then 1 else 0)
    (N := X.ends.number W.guard 0 * if k = 12 then 1 else 0) g.ok (p.1.sum A.known (ta.wide one_pos) g.ok) fun r u o => ?_).trans ?_, ?_⟩
  · have l := Words.limbs_is (T := { X.sums X.Z.layers with ixs := (X.ends.rowCell "" r).ixs }) (W := W) (e := u) (by have := o.1.2; simp [show r ≠ 20 by omega, show r ≠ 21 by omega]) (u (word 20))
    have v : u (word 20) = k := (o.2 _ (by simp)).trans (update_self ..)
    erw [update_eq_self] at l; rw [Model.biasing_val A.known ta o.1.1, Nat.le_zero.1 (o.1.1 X.ends.which), l, v]; simp [Model.numberEx_val, v, Whole.sums]; congr 1; funext; simp [Words.bit, o.2 X.ends.card (by simp), o.2 X.ends.slot (by simp)]
  · rw [g.row, Nat.sub_add_cancel p.2.1]; unfold Whole.tested Model.led; dsimp only; split <;> rw [sum_congr rfl fun j m => by rw [(b j (by simp at m; omega)).1]]
  have := Model.led_le (c := (X.ends.hitting 0).2) (n := min (X.ends.hitting 0).1 (text t).length) (u := 1) (g := id) (A := 2 ^ 84) (B := 2 ^ 83) (T := X.ends.number W.guard 0 * if k = 12 then 1 else 0)
    (f := fun j => spell (B j) (32 * k) 32 - (if k = 19 then 2 ^ 31 else 0) + X.ends.bias W.guard 0 * if k = 12 then 1 else 0) (fun j m => ⟨abs_one.le, by have := (b j (by omega)).2.spell (32 * k) 32; rw [abs_le, id]; split_ifs <;> omega⟩) (by rw [abs_le]; split <;> omega)
  simp only [Pi.one_apply, one_mul, id] at this; exact this.trans (by split <;> omega)
theorem Fed.chosen (A : Fed X P W L c s) (E : X.Says W L) (R : Read X W L c s x y text) (h : Here X.ends c s t e) : let b := (X.logitWords "ends/chosen").bit W e; Bits b 896 ∧ spell b 544 352 - 2 ^ 351 = X.logits W.weights (text t) (y t) :=
  A.logit (key := "chosen") R h E.chosen (R.lt t (row_lt h A.rows)).2 (A.ownLine R h) (R.next h _ (by intro K e i j k l; simp))
end KL.Bf16.Mix
