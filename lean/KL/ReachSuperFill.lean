-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperFill.lean: the joined attention's tables can always be filled. After HybridFillAttend and ReachJoinFill. -/
import KL.ReachSuperAttend
import KL.SuperFillAttend
set_option linter.unusedSectionVars false
namespace KL.Super.Hybrid.Far.AttentionRules
open Finset Function Spec Super.Axis Reach Deal
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries attentionWeights val_times In
open Nemotron.Axis (key keyspan c)
open Super.Attention (steps falling falling_range)
open Super.AttentionRules (gateRule fallen gapFields scores_of steps_ok)
open Ints (Here Zero zero_append zero_cons zero_nil largest first_is pow2 val_pow2 dvd_eq dvd_or)
variable {W : World} {i a s r l x o k g h j : ℕ} {e : Env} {S V : ℕ → ℤ} {t : Cell} {y : Ex} {T : ℤ}
/-- After tops_fill, where only the steps past the list need room. -/
theorem tops_laid {marks rowTop level : Ex} (hl : l ≤ 8191) (fresh : ∀ n j, vals (update e ⟨n, 93⟩ j) t.ixs = vals e t.ixs) (a : largest S l ≤ T) (hb : T ≤ 2 ^ 30) (hS : ∀ r ≤ l, |S r| ≤ 2 ^ 30)
    (laid : Spells (t.bits W e) 0 (fall.topFields 14 T S l)) (hT : rowTop.val W e = T) (lv : level.val W e = fall.level T S l) (mk : marks.val W e = 2 ^ 14 * fall.ties T S l + fall.close T S l) :
    Zero (topsZero dropping (2 ^ 17) 14 t marks rowTop level) W e ∧ (atTop dropping 14 t).val W e = ∑ r ∈ range (l + 1), (if T - S r = 0 then 1 else 0) ∧ (weighed dropping t).val W e = dropping.weight (fall.drop T S l) := by
  obtain ⟨w1, w2, w3, w4, -⟩ := Fall.words_le fall_ok.step.1 a hb hS
  obtain ⟨p, z1, z2, z3, -⟩ := Ints.spells_singles laid fun _ _ => by omega
  have hn : dropping.weights.length = 20 := rfl
  simp only [zero_add, show fall.join = dropping from rfl, show fall.step = 2 ^ 17 from rfl, hn] at p z1 z2 z3 w4
  replace z1 := z1 (by omega) (by omega); replace z2 := z2 (by omega) (by omega); replace z3 := z3 (by omega) (by omega)
  generalize hd : fall.drop T S l = d at *
  have k (g : ℕ → ℤ) : ∑ x ∈ range (20 + 1), g x * t.bits W e x = _ :=
    (sum_congr rfl fun x y => by rw [p x (mem_range.1 y), mul_ite, mul_one, mul_zero]).trans ((sum_ite_eq' (range (20 + 1)) _ g).trans (if_pos (mem_range.2 (by omega))))
  have k1 := k fun _ => 1; have k2 := k fun x => x
  simp only [one_mul] at k1
  refine ⟨?_, by rw [← w1.1, atTop, hn]; exact (Cell.val_number ..).trans z2, ?_⟩
  · values [topsZero, atTop, hn, val_oneOf (fresh _), hT, lv, mk, z1, z2, z3, k1, k2, p 0 (by omega), p 20 (by omega)]
    refine ⟨dvd_eq (by ring), dvd_or (w3.imp_right fun v => by simp [v]), dvd_or (by split_ifs <;> omega), dvd_eq rfl, dvd_eq ?_⟩
    rw [Fall.level, hd, mul_comm]; congr 2; omega
  rw [weighed, hn, Ex.val_upTo, sum_congr rfl (g := fun x => if x = min d 20 then dropping.weight x else 0) fun x y => by
    rw [Ex.val_mul, Ex.val_num, Cell.val_plane, p x (by have := mem_range.1 y; omega), mul_ite, mul_one, mul_zero], sum_ite_eq']
  by_cases v : d < 20
  exacts [by rw [min_eq_left v.le, if_pos (mem_range.2 v)], by rw [min_eq_right (by omega), if_neg notMem_range_self, Ten.Join.weight, List.getD_eq_default _ _ (by omega)]]
/-- An entry that lays its gap. -/
theorem entry_of {A} (F : (∀ n, Bits (t.bits W e) n) ∧ Spells (t.bits W e) 0 (gapFields A)) (hA : 0 ≤ A ∧ A < 1 + 2 ^ 17 * 15 + 2 ^ 31) (hy : y.val W e = A) : (scoring t y).own.At W e := laid_of F.1 nofun ((scores_of F.1 F.2 hA).1 hy)
variable [Shape] [Deal]
section
variable (w : Layer) (X : ℕ → ℕ → Row) (l a s r g h : ℕ)
abbrev scoresOf : ℕ → ℤ := Attention.score w (X (Deal.request a)) (time a s r) g h
abbrev valuesOf (k : ℕ) : ℕ → ℤ := (Attention.value w (X (Deal.request a)) · g k)
abbrev peak : ℤ := Reach.top true (time a s r) (scoresOf w X a s r g h)
abbrev whole : ℤ := (if time a s r < 8192 then 32 else 1) * fall.joined true (time a s r) (scoresOf w X a s r g h) 1
/-- A function of the row's top and a segment's scores and values. -/
def onSegment {α} (o : ℕ) (f : ℤ → (S V : ℕ → ℤ) → α) (k : ℕ := 0) : α := f (peak w X a s r g h) (scoresOf w X a s r g h <| o + ·) (valuesOf w X a g k <| o + ·)
def nearGap [Reach] [Fold] : List ℕ → ℤ
  | [a, s, u, g, p, h, j] => let r := 32 * tileRow u + p; let k := 32 * tileColumn u + j
    (if k ≤ r then onSegment w X a s r g h (time a s 0) fun T S _ => fall.level T S r else 2 ^ 31 + 15 * 2 ^ 17 + 1 - 2 ^ 30) - scoresOf w X a s r g h (time a s k)
  | _ => 0
def distance : List ℕ → ℤ
  | [a, x, u, y, g, p, h, j] => onSegment w X a (asks l a) (32 * u + p) g h (farStart l a x) fun T S _ => fall.level T S 2047 - S (32 * y + j)
  | _ => 0
/-- The stores of a segment, by its slot, first key and last. -/
def lines (pre : String) (s o k : ℕ → ℕ → ℕ → ℕ) : List (String × (List ℕ → ℤ)) := [(pre ++ "top", fun | [a, x, r, h, g] => onSegment w X a (s a x r) r g h (o a x r) fun T S _ => fall.level T S (k a x r) | _ => 0),
  (pre ++ "total", fun | [a, x, r, h, g] => onSegment w X a (s a x r) r g h (o a x r) fun T S _ => fall.part T S 1 (k a x r) | _ => 0), (pre ++ "mix", fun | [a, x, r, h, g, j] => onSegment w X a (s a x r) r g h (o a x r) (fun T S V => fall.part T S V (k a x r)) j | _ => 0)]
def rowTables [Reach] [Fold] : List (String × (List ℕ → List (ℕ × ℤ))) := let Y a s t := X (Deal.request a) (time a s t)
  [("attention/project/queries", fun | [a, s, t, h, g, c] => clamping 9 11 4 (onStream (Y a s t) (w "q") [h, g, c]) [] | _ => []),
   ("attention/project/keys", fun | [a, s, t, g, c] => clamping 18 12 10 (line width (Y a s t).x (w "k") [g, c]) (clamping 18 14 8 (line width (Y a s t).x (w "v") [g, c]) []) | _ => []),
   ("attention/average/table", fun | [a, s, r, h, g, c] => [(82 + 1, (if time a s r < 8192 then 32 else 1) * (2 ^ 68 / whole w X a s r g h) * fall.joined true (time a s r) (scoresOf w X a s r g h) (valuesOf w X a g c) + (2 ^ 82 + 2 ^ 68 / 2))] | _ => []),
   ("attention/attend/words", fun | [a, s, r, h, g] => (31, peak w X a s r g h + (2 ^ 30 - 1)) ::
      (ties, segs true (time a s r) (fun o l => ∑ k ∈ range (l + 1), if peak w X a s r g h - scoresOf w X a s r g h (o + k) = 0 then 1 else 0) - 1) :: divided 25 62 (2 ^ 68) (whole w X a s r g h) | _ => []),
   ("attention/scores/table", fun l => gapFields (nearGap w X l)), ("attention/near/tops", fun | [a, s, r, h, g] => onSegment w X a s r g h (time a s 0) fun T S _ => fall.topFields 14 T S r | _ => [])]
def rowStores [Reach] [Fold] : List (String × (List ℕ → ℤ)) :=
  [("attention/project/q", fun | [a, s, t, h, g, c] => Attention.query w (X (Deal.request a)) (time a s t) g h c | _ => 0), ("attention/project/k", fun | [a, s, t, g, c] => Attention.key w (X (Deal.request a)) (time a s t) g c | _ => 0),
   ("attention/project/v", fun | [a, s, t, g, c] => Attention.value w (X (Deal.request a)) (time a s t) g c | _ => 0), ("attention/row_top", fun | [a, s, r, h, g] => peak w X a s r g h | _ => 0),
   ("attention/attend/mix", fun | [a, s, r, h, g, c] => fall.joined true (time a s r) (scoresOf w X a s r g h) (valuesOf w X a g c) | _ => 0),
   ("attention/average/o", fun | [a, s, r, h, g, c] => Attention.out w (X (Deal.request a)) (time a s r) g h c | _ => 0), ("attention/scores/weights", fun l => falling (nearGap w X l))] ++
  lines w X "attention/near/" (fun _ s _ => s) (fun a s _ => time a s 0) fun _ _ r => r
def farTables : List (String × (List ℕ → List (ℕ × ℤ))) := [("attention/far/scores/table", fun y => gapFields (distance w X l y)),
  ("attention/far/tops", fun | [a, x, r, h, g] => onSegment w X a (asks l a) r g h (farStart l a x) fun T S _ => fall.topFields 14 T S 2047 | _ => [])]
def farStores : List (String × (List ℕ → ℤ)) := [("attention/far/k", fun | [a, x, y, j, g, c] => Attention.key w (X (Deal.request a)) (farStart l a x + (32 * y + j)) g c | _ => 0),
  ("attention/far/v", fun | [a, x, y, j, g, c] => Attention.value w (X (Deal.request a)) (farStart l a x + (32 * y + j)) g c | _ => 0), ("attention/far/scores/weights", fun y => falling (distance w X l y))] ++
  lines w X "attention/far/" (fun a _ _ => asks l a) (fun a x _ => farStart l a x) fun _ _ _ => 2047
end
def rowKeys : List String := ["project/queries", "project/keys", "average/table", "attend/words", "scores/table", "near/tops", "project/q", "project/k", "project/v", "row_top", "attend/mix", "average/o", "scores/weights",
  "near/top", "near/total", "near/mix"].map ("attention/" ++ ·)
def farKeys : List String := ["scores/table", "tops", "k", "v", "scores/weights", "top", "total", "mix"].map ("attention/far/" ++ ·)
def Made (W : World) (i : ℕ) (ts : List (String × (List ℕ → List (ℕ × ℤ)))) (ss : List (String × (List ℕ → ℤ))) : Prop := (∀ q ∈ ts, Nemotron.Filled W ⟨.cell, i, q.1⟩ q.2) ∧ ∀ q ∈ ss, Stored W ⟨.cell, i, q.1⟩ q.2
variable {w : Layer} {X : ℕ → ℕ → Row}
omit [Deal] in
theorem score_le {x t} : |Attention.score w x t g h j| ≤ 2 ^ 30 := abs_le.2 ⟨le_trans (by norm_num) Attention.score_range.1, Attention.score_range.2⟩
omit [Shape] [Deal] in
theorem clamp_le {cut bits A} (h : 0 < bits ∧ bits ≤ 14 := by omega) : |clamp cut bits A| ≤ 2 ^ 126 := by have := clamp_range (cut := cut) h.1 A; have := two_pow_le h.2; rw [abs_le]; omega
omit [Shape] [Deal] in
theorem falling_le {A} : |falling A| ≤ 2 ^ 126 := by have := falling_range (A := A); rw [abs_le]; omega
/-- A segment's level and sums are small. -/
theorem segment_le (R : Reads true (time a s r) o k) : let T := peak w X a s r g h; let S := (scoresOf w X a s r g h <| o + ·)
    (largest S k ≤ T ∧ 2 ^ 18 - 2 ^ 30 ≤ T ∧ T ≤ 2 ^ 30) ∧ (|fall.level T S k| ≤ 2 ^ 30 ∧ ∀ y ≤ k, S y ≤ fall.level T S k) ∧ |fall.part T S 1 k| ≤ 2 ^ 126 ∧ |fall.part T S (valuesOf w X a g j <| o + ·) k| ≤ 2 ^ 126 := by
  intro T S
  have u := R.within; have a1 : largest S k ≤ T := top_ge R; have a2 : -128 * (2048 * 4095) ≤ T ∧ T ≤ 2 ^ 30 := Attention.score_range
  have q := Fall.part_le fall_ok (V := (valuesOf w X a g j <| o + ·)) (peak := 2 ^ 14) a1
  exact ⟨⟨a1, by omega, a2.2⟩, ⟨(Fall.words_le fall_ok.step.1 a1 a2.2 fun _ _ => score_le).2.2.2.2, (Fall.level_is fall_ok.step.1 a1).1⟩, (abs_of_nonneg q.1.1).trans_le (by omega),
    (q.2 fun _ _ => abs_le.2 ⟨(Attention.value_range _).1, (Attention.value_range _).2.le⟩).trans (by omega)⟩
theorem segment_fill {mk top level total mix total' mix' : Ex} {more} (R : Reads true (time a s r) o k) (fr : ∀ n j, vals (update e ⟨n, 93⟩ j) t.ixs = vals e t.ixs)
    (L : (∀ n, Bits (t.bits W e) n) ∧ Spells (t.bits W e) 0 (onSegment w X a s r g h o fun T S _ => fall.topFields 14 T S k)) : let T := peak w X a s r g h; let S := (scoresOf w X a s r g h <| o + ·); let V := (valuesOf w X a g j <| o + ·)
    top.val W e = T → level.val W e = fall.level T S k → total'.val W e = fall.part T S 1 k → mix'.val W e = fall.part T S V k → Counted W e mk total mix S V k (fall.level T S k) →
    (prime ∣ (total' - total).val W e → prime ∣ (mix' - mix).val W e → Zero more W e) → (segment t mk top level more).At W e ∧ (atTop dropping 14 t).val W e = ∑ y ∈ range (k + 1), (if T - S y = 0 then 1 else 0) ∧
      (weighed dropping t * total').val W e = fall.share T S 1 k ∧ (weighed dropping t * mix').val W e = fall.share T S V k := by
  intro T S V a1 a2 a3 a4 C z
  obtain ⟨⟨b1, -, b2⟩, -⟩ := segment_le (j := j) R
  obtain ⟨y1, y2, y3⟩ := tops_laid R.within.2.2 fr b1 b2 (fun _ _ => score_le) L.2 a1 a2 C.marks
  exact ⟨⟨zero_append.2 ⟨y1, z (by rw [Ex.val_sub, a3, C.total]; exact dvd_eq rfl) (by rw [Ex.val_sub, a4, C.mix]; exact dvd_eq rfl)⟩, List.forall_mem_singleton.2 (L.1 _), nofun⟩, y2, congrArg₂ _ y3 a3, congrArg₂ _ y3 a4⟩
variable [Reach] [Fold] [Folds room] (ok : Deal.ok) (hB : Seated room) (hW : Based (tileData room ++ Deal.data) W) (M : Made W i (rowTables w X) (rowStores w X))
include M
theorem held (a s t g h c) : W (cell i "attention/project/q") [a, s, t, h, g, c] = Attention.query w (X (Deal.request a)) (time a s t) g h c ∧
    W (cell i "attention/project/k") [a, s, t, g, c] = Attention.key w (X (Deal.request a)) (time a s t) g c ∧ W (cell i "attention/project/v") [a, s, t, g, c] = Attention.value w (X (Deal.request a)) (time a s t) g c :=
  ⟨M.2 _ (.head _) [_, _, _, _, _, _] clamp_le, M.2 _ (.tail _ (.head _)) [_, _, _, _, _] clamp_le, M.2 _ (.tail _ (.tail _ (.head _))) [_, _, _, _, _] clamp_le⟩
theorem rows (p : a ≤ 7 ∧ s ≤ 1 ∧ r < 8192) (hk : k ≤ 127) : Rows i W a s r g h k (scoresOf w X a s r g h) (valuesOf w X a g k) :=
  rows_of (fun b _ x _ j _ u _ m _ => ⟨fun z => z ▸ (held M ..).1, u ▸ (held M b x j g h m).2⟩) p hk
theorem row_top : W (cell i "attention/row_top") [a, s, r, h, g] = peak w X a s r g h :=
  M.2 _ (.tail _ (.tail _ (.tail _ (.head _)))) [a, s, r, h, g] (score_le.trans (by norm_num))
include hB hW
theorem near_laid (he : Ok e) : (scoring (scores room i) (gap i)).own.At W e ∧ (weight room i).val W e = (fallen (scores room i)).val W e := by
  have hT := hW.mono (List.subset_append_left ..); have t2 := tile_from hB (he (tile room)); have hj : e key < 32 := Nat.lt_succ_of_le (he _); have hp : e pos < 32 := Nat.lt_succ_of_le (he _)
  have sp : room.spans = 256 := rfl
  have H : Here room (e room.card) (e room.slot) (32 * tileRow (e (tile room)) + e pos) (update e room.span (tileRow (e (tile room)))) := ⟨he.update (by simp; omega), by simp, by simp, by simp [row]⟩
  have z := gap_at (i := i) hB hT H (k := tileColumn (e (tile room))) (by simpa using t2.2.1) (by simpa using t2.2.2.1)
  rw [← show (gap i).val W e = (gap i).val W (update e room.span (tileRow (e (tile room)))) by unfold gap top later ahead; dsimp only; split_ifs <;> simp [datum, foreign, triangle, inRow, Batch.reads]] at z
  have tl : vals e (scores room i).ixs = [e room.card, e room.slot, e (tile room), e keyHead, e pos, e query, e key] := vals_each _
  have gx := congrArg (nearGap w X) tl
  conv at gx => rhs; simp only [nearGap, onSegment]
  simp only [update_other (show query.name ≠ room.span.name by simp), update_other (show keyHead.name ≠ room.span.name by simp), update_other (show key.name ≠ room.span.name by simp)] at z
  generalize 32 * tileRow (e (tile room)) + e pos = r, hk : 32 * tileColumn (e (tile room)) + e key = k at *
  have hr := (place H.ok).2.2; rw [H.row] at hr
  obtain ⟨-, ⟨l1, l2⟩, -⟩ := segment_le (w := w) (X := X) (g := e keyHead) (h := e query) (j := 0) (reads_own (a := e room.card) (s := e room.slot) hr)
  have lv : W (cell i "attention/near/top") _ = _ := M.2 ("attention/near/top", _) (List.mem_append_right _ (.head _)) [e room.card, e room.slot, r, e query, e keyHead] (l1.trans (by norm_num))
  rw [lv, sum_congr rfl fun j _ => congrArg₂ (· * ·) (held M ..).1 (held M _ _ _ _ 0 _).2.1] at z
  replace z : (gap i).val W e = nearGap w X (vals e (scores room i).ixs) := z.trans gx.symm
  have sc := Attention.score_range (w := w) (x := X (Deal.request (e room.card))) (t := time (e room.card) (e room.slot) r) (g := e keyHead) (h := e query) (j := time (e room.card) (e room.slot) k)
  replace l2 : k ≤ r → scoresOf w X _ _ _ _ _ (time (e room.card) (e room.slot) k) ≤ _ := l2 k
  have T := M.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (scores room i) e _ rfl rfl
  have b : 0 ≤ nearGap w X (vals e (scores room i).ixs) ∧ nearGap w X (vals e (scores room i).ixs) < 1 + 2 ^ 17 * 15 + 2 ^ 31 := by rw [gx]; simp only [abs_le, scoresOf] at *; omega
  exact ⟨entry_of T b z, (M.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) _ falling_le).trans (scores_of (a := 0) T.1 T.2 b).2.1.symm⟩
theorem near_fill (H : Here room a s r e) : let T := peak w X a s r (e keyHead) (e query); let S := (scoresOf w X a s r (e keyHead) (e query) <| time a s 0 + ·)
    (nearRules i).At W e ∧ (atTop dropping 14 (nearTops i)).val W e = ∑ y ∈ range (r + 1), (if T - S y = 0 then 1 else 0) ∧ (weighed dropping (nearTops i) * stored room i "attention/near/total" laced).val W e = fall.share T S 1 r ∧
      (weighed dropping (nearTops i) * stored room i "attention/near/mix" heads).val W e = fall.share T S (valuesOf w X a (e keyHead) (e c) <| time a s 0 + ·) r := by
  have p := place H.ok; rw [H.card, H.slot, H.row] at p
  obtain ⟨-, ⟨l1, -⟩, l2, l3⟩ := segment_le (w := w) (X := X) (g := e keyHead) (h := e query) (j := e c) (reads_own (a := a) (s := s) p.2.2)
  have N q m := M.2 q (List.mem_append_right _ m)
  simp only [lines, List.forall_mem_cons] at N
  have st (k fs) : (stored room i k fs).val W e = W (cell i k) (a :: s :: r :: fs.map e) := congrArg _ (H.tok fs)
  have lv : (stored room i "attention/near/top" laced).val W e = _ := (st ..).trans (N.1 [_, _, _, _, _] (l1.trans (by norm_num)))
  exact segment_fill (reads_own p.2.2) fresh (M.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (nearTops i) e [_, _, _, _, _] rfl (H.tok _)) ((st ..).trans (row_top M)) lv
    ((st ..).trans (N.2.1 [_, _, _, _, _] l2)) ((st ..).trans (N.2.2.1 [_, _, _, _, _, _] l3))
    (near_counted hB (hW.mono (List.subset_append_left ..)) H (rows M p (H.ok c)) lv (fun e g he a b => have q := near_laid hB hW M he; have z := entry_is q.1 a b; ⟨z.1, q.2.trans z.2.1, z.2.2⟩)
      (fun k _ j _ => by
        rw [(held M ..).1, (held M _ _ _ _ 0 _).2.1]
        exact ⟨abs_le.2 ((clamp_range (by omega) _).imp_right le_of_lt), abs_le.2 ((clamp_range (by omega) _).imp_right le_of_lt)⟩) (l1.trans (by norm_num)))
    fun u v => zero_cons.2 ⟨by rw [Ex.val_sub, (near_laid hB hW M H.ok).2]; exact dvd_eq rfl, zero_cons.2 ⟨u, zero_cons.2 ⟨v, zero_nil⟩⟩⟩
omit hB
section
variable (hl : l < pieces) (P : Made W (farLayer i l) (farTables w X l) (farStores w X l))
include ok hl P
theorem copies (he : Ok e) : ∀ k ∈ ["k", "v"], (copy i l k).val W e = (fetched l (cell i ("attention/project/" ++ k)) [keyHead, c]).val W e := by
  have p := place he
  have z := far_key ok p.1 hl (e room.slot) (32 * e fold + e key); have R := (held M (cardOf (Deal.request (e room.card)) (Deal.keys l (e room.card))) (slotOf (Deal.keys l (e room.card))) (4096 * (l % 2) + 2048 * e room.slot + (32 * e fold + e key)) (e keyHead) 0 (e c)).2
  rw [z.1.2.2, z.2] at R
  simp only [List.forall_mem_cons, val_fetched ok (hW.mono (List.subset_append_right ..)) he hl _ (fs := [keyHead, c]) (by simp), copy, Ex.val_leaf, vals_each]
  exact ⟨(P.2 _ (.head _) [_, _, _, _, _, _] clamp_le).trans R.1.symm, (P.2 _ (.tail _ (.head _)) [_, _, _, _, _, _] clamp_le).trans R.2.symm, nofun⟩
theorem far_laid (he : Ok e) : (scoring (farCell i l) (farGap i l)).own.At W e ∧ (farWeight i l).val W e = (fallen (farCell i l)).val W e := by
  have p := place he; have : e fold ≤ 63 := he _; have : e key ≤ 31 := he _
  have H : Here room _ _ _ e := ⟨he, rfl, rfl, rfl⟩; have hD := hW.mono (List.subset_append_right ..); have ak := (keys_lt (a := e room.card) ok hl).1
  have R := reads_far (a := e room.card) ok p.2.2 hl (show e room.slot < 2 by omega)
  obtain ⟨-, ⟨l1, l2⟩, -⟩ := segment_le (w := w) (X := X) (g := e keyHead) (h := e query) (j := 0) R
  replace l2 := l2 (32 * e fold + e key) (by omega)
  have T := P.1 _ (.head _) (farCell i l) e _ rfl rfl; have gx : distance w X l (vals e square) = _ := congrArg _ (vals_each _)
  conv at gx => rhs; simp only [distance, onSegment, List.map, ← row.eq_1]
  have sc := Attention.score_range (w := w) (x := X (Deal.request (e room.card))) (t := time (e room.card) (asks l (e room.card)) (row room e)) (g := e keyHead) (h := e query) (j := farStart l (e room.card) (e room.slot) + (32 * e fold + e key))
  have b : 0 ≤ distance w X l (vals e square) ∧ distance w X l (vals e square) < 1 + 2 ^ 17 * 15 + 2 ^ 31 := by rw [gx]; simp only [abs_le, scoresOf] at *; omega
  refine ⟨entry_of T b ?_, (P.2 _ (.tail _ (.tail _ (.head _))) _ falling_le).trans (scores_of (a := 0) T.1 T.2 b).2.1.symm⟩
  have lv := P.2 ("attention/far/top", _) (List.mem_append_right _ (.head _)) [e room.card, e room.slot, row room e, e query, e keyHead] (l1.trans (by norm_num))
  rw [farGap, Ex.val_sub]
  refine (congrArg₂ (· - ·) ((val_stored (B := room) (i := farLayer i l) "attention/far/top" laced).trans lv) (H.sum c rfl fun d hd H' => ?_)).trans gx.symm
  rw [Ex.val_mul, val_asked ok hD H'.ok hl, H'.card, stored, Ex.val_leaf, (H'.aside (Nat.lt_succ_of_le ak)).tok, copy, Ex.val_leaf, vals_each]
  refine congrArg₂ _ (by simpa [Hybrid.AttentionRules.heads] using (held M ..).1) (Eq.trans (P.2 _ (.head _) [_, _, _, _, _, _] clamp_le) (by simp))
theorem far_fill (H : Here room a x r e) : let s := asks l a; let T := peak w X a s r (e keyHead) (e query); let S := (scoresOf w X a s r (e keyHead) (e query) <| farStart l a x + ·)
    (farRules i l).At W e ∧ (atTop dropping 14 (farTops i l)).val W e = ∑ y ∈ range (2047 + 1), (if T - S y = 0 then 1 else 0) ∧ (weighed dropping (farTops i l) * stored room (farLayer i l) "attention/far/total" laced).val W e = fall.share T S 1 2047 ∧
      (weighed dropping (farTops i l) * stored room (farLayer i l) "attention/far/mix" heads).val W e = fall.share T S (valuesOf w X a (e keyHead) (e c) <| farStart l a x + ·) 2047 := by
  have p := place H.ok; rw [H.card, H.slot, H.row] at p
  have R := reads_far (a := a) ok p.2.2 hl (show x < 2 by omega); have ak := (keys_lt (a := a) ok hl).1
  obtain ⟨-, ⟨l1, -⟩, l2, l3⟩ := segment_le (w := w) (X := X) (g := e keyHead) (h := e query) (j := e c) R
  have N q m := P.2 q (List.mem_append_right _ m)
  simp only [lines, List.forall_mem_cons] at N
  have st (k fs) : (stored room (farLayer i l) k fs).val W e = W (cell (farLayer i l) k) (a :: x :: r :: fs.map e) := congrArg _ (H.tok fs)
  have lv : (stored room (farLayer i l) "attention/far/top" laced).val W e = _ := (st ..).trans (N.1 [_, _, _, _, _] (l1.trans (by norm_num)))
  have cp e (he : Ok e) := copies ok hW M hl P he
  exact segment_fill R fresh (P.1 _ (.tail _ (.head _)) (farTops i l) e [_, _, _, _, _] rfl (H.tok _))
    (by rw [val_asked ok (hW.mono (List.subset_append_right ..)) H.ok hl, H.card, rowTop, stored, Ex.val_leaf, (H.aside (Nat.lt_succ_of_le ak)).tok]; simpa using row_top M) lv
    ((st ..).trans (N.2.1 [_, _, _, _, _] l2)) ((st ..).trans (N.2.2.1 [_, _, _, _, _, _] l3))
    (far_counted ok (hW.mono (List.subset_append_right ..)) hl H (rows M ⟨p.1, ak, p.2.2⟩ (H.ok c)) lv (fun e g he a b => have q := far_laid ok hW M hl P he; have z := entry_is q.1 a b; ⟨z.1, q.2.trans z.2.1, z.2.2.2⟩) cp (l1.trans (by norm_num)))
    fun u v => zero_append.2 ⟨zero_cons.2 ⟨by rw [Ex.val_sub, (far_laid ok hW M hl P H.ok).2]; exact dvd_eq rfl, zero_cons.2 ⟨u, zero_cons.2 ⟨v, zero_nil⟩⟩⟩,
      List.forall_mem_map.2 fun key m => by rw [Ex.val_sub, cp e H.ok key m]; exact dvd_eq rfl⟩
end
omit hW M
include ok hB in
theorem fill {Y : Source} (F : Kept attentionWeights w) (X : ℕ → ℕ → Row) (short : ∀ ρ t, Short (X ρ t)) : Fills (fun n => KeyedAt i rowKeys n ∨ ∃ l, KeyedAt (farLayer i l) farKeys n) fun W =>
    Based (tileData room ++ Deal.data) W → W.weights i = w → Allover Y W X → (rules i Y).Hold W := by
  refine (((fills_all (i := i) (rowTables w X) (rowStores w X) (show rowKeys.Nodup by decide +kernel)).and (Fills.all (fun l => fills_all (i := farLayer i l) (farTables w X l) (farStores w X l) (show farKeys.Nodup by decide +kernel))
    fun l l' n a b => by have := a.1.symm.trans b.1; unfold farLayer at this; omega) fun n a ⟨_, b⟩ => (by decide +kernel : ∀ k ∈ rowKeys, k ∉ farKeys) _ a.2.2 b.2.2)).imp fun W ⟨M, P⟩ hW hw hx e he => ?_
  have H : Here room _ _ _ e := ⟨he, rfl, rfl, rfl⟩; have p := place he; have hD := hW.mono (List.subset_append_right ..); have C := hx.seat ok e he
  have hn : Nemotron.In room (e room.card) (e room.slot) (32 * room.spans) e := ⟨he, rfl, rfl, p.2.2⟩
  have v1 : (timesCoded i (Y.features room) "q" (each heads) d).val W e = onStream (X (Deal.request (e room.card)) (clock e)) (w "q") [e query, e keyHead, e c] := by rw [C.coded hn "q" (each heads) (by simp [Hybrid.AttentionRules.heads]), hw, vals_each]; rfl
  have v2 (k) : (times i (Y.x room) k (each [keyHead, c]) d).val W e = line width (X (Deal.request (e room.card)) (clock e)).x (w k) [e keyHead, e c] := by rw [C.line hn k (each [keyHead, c]), hw, vals_each]; rfl
  have tl := clock_lt ok he; unfold clock at tl v1 v2
  clear C hn
  generalize e room.card = a, e room.slot = s, row room e = r at H p v1 v2 tl
  have own := near_fill hB hW M H
  have far' (l) (hl : l < pieces) (q : asks l a = s) (x) (hx : x < 2) := by
    have := (far_fill ok hW M hl (P l) (H.aside hx)).2
    simp only [q, update_other (show query.name ≠ room.slot.name by simp), update_other (show keyHead.name ≠ room.slot.name by simp), update_other (show c.name ≠ room.slot.name by simp)] at this; exact this
  have s1 := val_gathered ok hD H (far := true) (up := 1) rfl (F := fun o l => ∑ y ∈ range (l + 1), if peak w X a s r (e keyHead) (e query) - scoresOf w X a s r (e keyHead) (e query) (o + y) = 0 then 1 else 0) own.2.1 fun _ l a b x d => (far' l a b x d).1
  have s2 : (factor * joinedOf i "total" laced).val W e = whole w X a s r (e keyHead) (e query) := congrArg₂ _ (val_factor hD H) (val_gathered ok hD H (far := true) (up := 1) rfl own.2.2.1 fun _ l a b x d => (far' l a b x d).2.1)
  have s3 : (joinedOf i "mix" heads).val W e = fall.joined true _ (scoresOf w X a s r (e keyHead) (e query)) (valuesOf w X a (e keyHead) (e c)) := val_gathered ok hD H (far := true) (up := 1) rfl own.2.2.2 fun _ l a b x d => (far' l a b x d).2.2
  obtain ⟨⟨j1, j2⟩, j3, j4⟩ := joined_range (S := scoresOf w X a s r (e keyHead) (e query)) (V := valuesOf w X a (e keyHead) (e c)) (Attention.value_range (w := w) (X := X (Deal.request a)) (g := e keyHead) (k := e c)) (time a s r)
  replace j2 := j2 (tl.1.trans_le tl.2)
  have li := Attention.lines F (x := X (Deal.request a)) (short _ (time a s r)) (he keyHead) (he query) (he c); simp only [abs_le] at li
  have st (k fs) : (stored room i k fs).val W e = W (cell i k) (a :: s :: r :: fs.map e) := congrArg _ (H.tok fs)
  obtain ⟨b1, t1⟩ := M.1 _ (.head _) (queries room i) e [_, _, _, _, _, _] rfl (H.tok _)
  obtain ⟨b2, t2⟩ := M.1 _ (.tail _ (.head _)) (keys room i) e [_, _, _, _, _] rfl (H.tok _)
  obtain ⟨b5, t5⟩ := M.1 _ (.tail _ (.tail _ (.head _))) (mixed room i) e [_, _, _, _, _, _] rfl (H.tok _)
  obtain ⟨b6, t6, t7, t8⟩ := M.1 _ (.tail _ (.tail _ (.tail _ (.head _)))) (words room i) e [_, _, _, _, _] rfl (H.tok _)
  dsimp only at t1 t2
  have r1 := (clamp_of b1 t1 v1 (by omega)).1
  obtain ⟨r2, t3⟩ := clamp_of b2 t2 (v2 _) (by omega)
  obtain ⟨r3, t4⟩ := clamp_of (f := 41) b2 t3 (v2 _) (by omega)
  have dv := divide_of (f := 31 + ties) (n := .num (2 ^ 68)) t8 rfl s2 (by norm_num) (by simp only [whole]; split_ifs <;> omega) j2 (by simp only [whole]; split_ifs <;> omega)
  have m : (stored room i "attention/attend/mix" heads).val W e = _ := (st ..).trans (M.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) [_, _, _, _, _, _] (j3.trans (by split_ifs at j2 <;> omega)))
  have a5 : (scaled i).val W e = _ := congrArg₂ (· * ·) (congrArg₂ (· * ·) (val_factor hD H) ((Cell.val_number ..).trans dv.2)) m
  have r5 : (roundRule (mixed room i) 0 82 68 (scaled i)).val W e = 0 := by
    have : spell _ 0 (82 + 1) = _ + _ := t5.1 (by simp only [whole] at *; omega) (by simp only [whole] at *; omega)
    simp only [roundRule, Ex.val_sub, Ex.val_add, Ex.val_num, Cell.val_number, a5, this]; omega
  have q := held M a s r (e keyHead) (e query) (e c)
  have pk := (segment_le (w := w) (X := X) (g := e keyHead) (h := e query) (j := 0) (reads_own (a := a) (s := s) p.2.2)).1.2
  have ti := ties_range (far := true) (t := time a s r) (S := scoresOf w X a s r (e keyHead) (e query)); have tz : (8192 * Deal.n : ℕ) ≤ (2 : ℤ) ^ ties := by exact_mod_cast (ties_le ok).2
  refine .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2 ⟨laid_of b6 (fun _ => t8.2.2.2 _) (List.forall_mem_append.2 ⟨?_, dv.1⟩), List.forall_mem_cons.2 ⟨own.1, List.forall_mem_map.2 fun l m => (far_fill ok hW M (List.mem_range.1 m) (P l) H).1⟩⟩),
    List.forall_mem_map.2 (List.forall_mem_append.2 ⟨?_, List.forall_mem_map.2 fun l m => (far_laid ok hW M (List.mem_range.1 m) (P l) he).1⟩)⟩)
  · simp only [List.forall_mem_cons, Ex.val_sub, sub_eq_zero, m, Cell.val_number, (clamp_forces (b1 26) (dvd_of r1) (by rw [v1, abs_le]; omega)).1, (clamp_forces (b2 84) (dvd_of r2) (by rw [v2, abs_le]; omega)).1,
      (clamp_forces (b2 84) (dvd_of r3) (by rw [v2, abs_le]; omega)).1, v1, v2, round_forces (b5 83) (r5 ▸ dvd_zero _) (by rw [a5, abs_le]; simp only [whole] at *; omega), a5, st, s1, s3, rowTop, Ex.val_num, Ex.val_one]
    exact ⟨q.1, q.2.1, q.2.2, (row_top M).trans (eq_sub_of_add_eq (t6 (by dsimp only; omega) (by dsimp only; omega)).symm), by simpa only [sub_eq_zero, zero_add] using t7 (by dsimp only [peak] at ti ⊢; omega) (by dsimp only [peak] at ti ⊢; omega), trivial,
      M.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) [_, _, _, _, _, _] (Attention.out_le.trans (by norm_num)), nofun⟩
  simp only [List.forall_mem_cons]
  exact ⟨laid_of b1 nofun r1, laid_of b2 (fun _ => t4 2) (List.forall_mem_append.2 ⟨r2, r3⟩), laid_of b5 (fun _ => t5.2 1) (List.forall_mem_singleton.2 r5), (near_laid hB hW M he).1, nofun⟩
end KL.Super.Hybrid.Far.AttentionRules
