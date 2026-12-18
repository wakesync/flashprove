-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachJoinFill.lean: the honest values of the joined attention meet its rules (after EveryPairFill and EveryJoinFill). -/
import KL.ReachJoinOk
set_option linter.unusedSectionVars false
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Nemotron Sized Deal
open Llama (pA cA sum_tile Tables Stores)
open Ten (Soft Join)
attribute [local instance] Reach.far
/-- Scores by request, head, row and key; keys, values and scales. -/
structure Given where
  far : Bool
  score : (ρ g h t r : ℕ) → ℤ
  (key value : (ρ h r p d : ℕ) → ℤ)
  scale : ℕ → ℕ → ℤ
variable {c : Cells} {W : World} {e : Env} {i a s r l x t : ℕ} {far : Bool} {S V : ℕ → ℤ} {σ peak : ℤ}
def coarser (far : Bool) (t : ℕ) : ℤ := if several far t then 1 else 32
def whole (c : Cells) (far : Bool) (t : ℕ) (S : ℕ → ℤ) : ℤ := coarser far t * (fall c).merged far t S 1
def averaged (c : Cells) (far : Bool) (σ : ℤ) (t : ℕ) (S V : ℕ → ℤ) : ℤ := (2 * (σ * 2 ^ 27) + 1 * whole c far t S) / (2 * whole c far t S) * (coarser far t * (fall c).merged far t S V)
theorem row_le (f : fair c) (ht : t < 2 ^ 17) (hV : ∀ r, |V r| ≤ peak) : (2 ^ 22 * (near c).least ≤ whole c far t S ∧ whole c far t S ≤ 2 ^ 40 * c.most) ∧ |coarser far t * (fall c).merged far t S V| ≤ whole c far t S * peak ∧ |(fall c).merged far t S V| ≤ whole c far t S * peak := by
  obtain ⟨-, o, -⟩ := fair_ok f; obtain ⟨⟨a, b⟩, d⟩ := Fall.merged_le o (far := far) (t := t) (S := S) (V := V) (peak := peak)
  replace d := d fun _ _ => hV _
  have m := mul_nonneg (two_pow_pos 22).le (o.sizes.1.le.trans (o.zero ▸ (o.range 0 le_rfl).2)); have := o.sizes.1; have := abs_nonneg ((fall c).merged far t S V)
  change 2 ^ 22 * _ ≤ _ at a; change _ ≤ _ * (2 ^ 22 * _) at b
  unfold whole coarser; split_ifs with z
  · have := b.trans (mul_le_mul_of_nonneg_right (show _ ≤ (2 ^ 17 : ℤ) by omega) m)
    simp only [one_mul]; omega
  · have := b.trans (mul_le_mul_of_nonneg_right (show _ ≤ (8192 : ℤ) by unfold since; split_ifs with u; exacts [by have := mt (And.intro · (.inl u)) z; omega, by omega]) m)
    rw [abs_mul, mul_assoc, abs_of_pos (show (0 : ℤ) < 32 by omega)]; omega
/-- **o stays within its reach.** -/
theorem attended_le (f : fair c) (ht : t < 2 ^ 17) (h0 : 0 ≤ σ) (hV : ∀ r, |V r| ≤ peak) : |attended c far σ S V t| ≤ (near c).reach σ c.most peak := by
  obtain ⟨⟨a, b⟩, d, -⟩ := row_le f (far := far) (S := S) ht hV; have l := (fair_ok f).2.1.sizes.1; have pk := (abs_nonneg _).trans (hV 0)
  rw [attended_eq f, show (near c).reach σ c.most peak = 2 ^ 27 * ((σ + 4096 * c.most) * peak) / (2 ^ 27 * 2 ^ 43) + 1 by rw [Int.mul_ediv_mul_of_pos _ _ (two_pow_pos _)]; simp [Soft.reach, near, Llama.soft, Soft.near, Reach.spans, Reach.more, Reach.long], ← pow_add]
  change |round (averaged c far σ t S V) 70| ≤ _; unfold averaged
  generalize whole c far t S = T at *
  have v := Int.ediv_mul_le (2 * (σ * 2 ^ 27) + 1 * T) (show 2 * T ≠ 0 by omega); have m := Int.ediv_nonneg (a := 2 * (σ * 2 ^ 27) + 1 * T) (b := 2 * T) (by omega) (by omega)
  generalize _ / (2 * T) = M at *
  refine Ten.round_le ((abs_mul_le (abs_of_nonneg m).le d).trans ?_)
  rw [← mul_assoc, ← mul_assoc]; rw [mul_left_comm] at v
  exact mul_le_mul_of_nonneg_right (by omega) pk
variable [Z : Shape] [Deal]
local instance : Fold := folded room
local instance : Folds room := ⟨fun _ => ⟨rfl, le_rfl⟩⟩
namespace Given
section
variable (G : Given) (c) (l a s r g h : ℕ)
abbrev scores : ℕ → ℤ := G.score (request a) g h (time a s r)
abbrev values (p d : ℕ) : ℕ → ℤ := (G.value (request a) h · p d)
abbrev peakAt : ℤ := top G.far (time a s r) (G.scores a s r g h)
abbrev out (p d : ℕ) : ℤ := attended c G.far (G.scale g h) (G.scores a s r g h) (G.values a h p d) (time a s r)
/-- A function of the row's top and a segment's scores and values. -/
def onSegment {α} (o : ℕ) (f : ℤ → (S V : ℕ → ℤ) → α) (p d : ℕ := 0) : α := f (G.peakAt a s r g h) (G.scores a s r g h <| o + ·) (G.values a h p d <| o + ·)
/-- The same on segment j of the own chunk, if the row sees it. -/
def onOwn {α} (j : ℕ) (x : α) (f : ℤ → (S V : ℕ → ℤ) → ℕ → α) (p d : ℕ := 0) : α := let t := time a s r; if Seen t j then G.onSegment a s r g h (ownFirst t j) (f · · · (ownLast t j)) p d else x
def nearGap : List ℕ → ℤ
  | [a, s, u, p, g, h, j] => let r := 32 * tileRow u + p; let k := 32 * tileColumn u + j
    (if k ≤ r then G.onOwn a s r g h (segOf (time a s r) k) 0 fun T S _ l => (fall c).level T S l else (near c).ceiling) - G.scores a s r g h (time a s k)
  | _ => 0
def farGap : List ℕ → ℤ
  | [a, x, u, y, p, g, h, j] => G.onSegment a (asks l a) (32 * u + p) g h (farStart l a x) fun T S _ => (fall c).level T S 2047 - S (32 * y + j)
  | _ => 0
def tiles (pre : String) (A : Soft) (gap : List ℕ → ℤ) : Stores := [(pre ++ "coarse", fun l => A.step (gap l)), (pre ++ "fine", fun l => A.factor (gap l)), (pre ++ "P", fun l => A.weight (gap l))]
/-- The stores of a segment, by its slot, first key and last. -/
def lines (pre : String) (s o k : ℕ → ℕ → ℕ → ℕ) : Stores := [(pre ++ "top", fun | [a, x, r, g, h] => G.onSegment a (s a x r) r g h (o a x r) fun T S _ => (fall c).level T S (k a x r) | _ => 0),
  (pre ++ "total", fun | [a, x, r, g, h] => G.onSegment a (s a x r) r g h (o a x r) fun T S _ => (fall c).part T S 1 (k a x r) | _ => 0), (pre ++ "mix", fun | [a, x, r, g, h, p, d] => G.onSegment a (s a x r) r g h (o a x r) (fun T S V => (fall c).part T S V (k a x r)) p d | _ => 0)]
def ownLines : Stores := [("near/top", fun | [a, s, r, j, g, h] => G.onOwn a s r g h j (G.peakAt a s r g h) fun T S _ => (fall c).level T S | _ => 0),
    ("near/total", fun | [a, s, r, j, g, h] => G.onOwn a s r g h j 0 fun T S _ => (fall c).part T S 1 | _ => 0), ("near/mix", fun | [a, s, r, j, g, h, p, d] => G.onOwn a s r g h j 0 (fall c).part p d | _ => 0)]
def rowTables : Tables := [("scores", fun l => (near c).fields (G.nearGap c l)), ("near/tops", fun | [a, s, r, j, g, h] => G.onOwn a s r g h j [] fun T S _ => (fall c).topFields (past c) T S | _ => []),
  ("heads", fun | [a, s, r, g, h] => let S := G.scores a s r g h; let T := G.peakAt a s r g h; let x := whole c G.far (time a s r) S
      (35, T + (near c).bound) :: (ties, cuts G.far (time a s r) (fun o l => ∑ k ∈ range (l + 1), if T - S (o + k) = 0 then 1 else 0) - 1) :: divided 27 64 (2 * (G.scale g h * 2 ^ 27) + 1 * x) (2 * x) | _ => []),
  ("o/rest", fun | [a, s, r, g, h, p, d] => [(70, (averaged c G.far (G.scale g h) (time a s r) (G.scores a s r g h) (G.values a h p d) + 2 ^ 69) % 2 ^ 70)] | _ => []), ("o", fun | [a, s, r, g, h, p, d] => [(16, G.out c a s r g h p d + 2 ^ 15)] | _ => [])]
def rowStores : Stores := [("row_top", fun | [a, s, r, g, h] => G.peakAt a s r g h | _ => 0), ("mix", fun | [a, s, r, g, h, p, d] => (fall c).merged G.far (time a s r) (G.scores a s r g h) (G.values a h p d) | _ => 0),
  ("o/value", fun | [a, s, r, g, h, p, d] => G.out c a s r g h p d - 128 | _ => 0)] ++ (tiles "" (near c) (G.nearGap c) ++ G.ownLines c)
def farTables : Tables := [("far/scores", fun y => (apart c).fields (G.farGap c l y)), ("far/tops", fun | [a, x, r, g, h] => G.onSegment a (asks l a) r g h (farStart l a x) fun T S _ => (fall c).topFields (past c) T S 2047 | _ => [])]
def farStores : Stores := [("far/k", fun | [a, x, y, j, h, p, d] => G.key (request a) h (farStart l a x + (32 * y + j)) p d | _ => 0), ("far/v", fun | [a, x, y, j, h, p, d] => G.value (request a) h (farStart l a x + (32 * y + j)) p d | _ => 0)] ++
  (tiles "far/" (apart c) (G.farGap c l) ++ G.lines c "far/" (fun a _ _ => asks l a) (fun a x _ => farStart l a x) fun _ _ _ => 2047)
structure Good : Prop where
  score : ∀ ρ, ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ t < 2 ^ 17, ∀ r < 2 ^ 17, |G.score ρ g h t r| ≤ (near c).bound
  value : ∀ ρ h r p d, |G.value ρ h r p d| ≤ 2 ^ 14
  scale : ∀ g < Z.g + 1, ∀ h < Z.h + 1, (near c).suits (G.scale g h) c.most (2 ^ 14)
/-- The world holds q, k and v. -/
def Held (i : ℕ) (W : World) : Prop := ∀ a ≤ 7, ∀ s ≤ 1, ∀ r < 8192, ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ d < 64, Rows i W a s r g h p d (2 ^ 17) (G.scores a s r g h) (G.values a h p d) ∧
  W ⟨.cell, i, "k"⟩ [a, s, r, h, p, d] = G.key (request a) h (time a s r) p d ∧ |G.key (request a) h (time a s r) p d| ≤ 2 ^ 126
end
end Given
variable {G : Given} (f : fair c) (ok : Deal.ok) (good : G.Good c)
omit [Deal] in
theorem heads_lt (he : Ok e) : e gA < Z.g + 1 ∧ e hA < Z.h + 1 ∧ e pA < 2 ∧ e cA < 64 := ⟨Nat.lt_succ_of_le (he gA), Nat.lt_succ_of_le (he hA), Nat.lt_succ_of_le (he pA), Nat.lt_succ_of_le (he cA)⟩
theorem Rows.mono {g h p d x y} (R : Rows i W a s r g h p d x S V) (k : y ≤ x) : Rows i W a s r g h p d y S V := fun _ u _ v _ w y z => R _ u _ v _ w y (by omega)
include ok in
theorem time_lt (hr : r < 8192) : time a s r < 2 ^ 17 ∧ time a s r < 8192 * n := by have := chunk_lt (a := a) (s := s) ok; unfold time; omega
include f in
omit Z [Deal] in
theorem beside_fill {A : Soft} (h : A = near c ∨ A = apart c) {t : Cell} {j pre gap ixs} (b : ∀ w, Bits (t.bits W e) w) (z : Zero (A.entry t) W e) (ar : (A.argument t).val W e = gap (vals e ixs)) (M : ∀ q ∈ Given.tiles pre A gap, ∀ l, Keeps W j q.1 l (q.2 l)) :
    Zero (beside A t fun key => held j (pre ++ key) ixs) W e := by
  obtain ⟨-, ⟨vc, ac⟩, ⟨vf, af⟩, -⟩ := Soft.laid (either f h).1 (b _) z ar.symm
  simp only [Given.tiles, List.forall_mem_cons] at M
  values [beside, vc, vf, M.1 _ (ac.trans (by norm_num)), M.2.1 _ (af.trans (by norm_num)), M.2.2.1 _ ((abs_mul_le ac af).trans (by norm_num))]
  exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
include f ok good
/-- A segment's level and sums are small. -/
theorem segment_le {g h o k p d} (hr : r < 8192) (hg : g < Z.g + 1) (hh : h < Z.h + 1) (R : Sees G.far (time a s r) o k) : let T := G.peakAt a s r g h; let S := (G.scores a s r g h <| o + ·); let b := (near c).bound
    (largest S k ≤ T ∧ |T| ≤ b ∧ ∀ y ≤ k, |S y| ≤ b) ∧ (|(fall c).level T S k| ≤ b ∧ ∀ y ≤ k, S y ≤ (fall c).level T S k) ∧ |(fall c).part T S 1 k| ≤ 2 ^ 126 ∧ |(fall c).part T S (G.values a h p d <| o + ·) k| ≤ 2 ^ 126 := by
  intro T S b
  obtain ⟨-, u, m, -⟩ := fair_ok f; have w := R.within; have tl := (time_lt (a := a) (s := s) ok hr).1
  have a1 : largest S k ≤ T := top_over R; have a2 : |T| ≤ b := top_abs fun y v => good.score _ _ hg _ hh _ tl _ (by omega)
  have a3 (y) (v : y ≤ k) : |S y| ≤ b := good.score _ _ hg _ hh _ tl _ (by omega)
  have q := Fall.part_le u (V := (G.values a h p d <| o + ·)) (peak := 2 ^ 14) a1
  have q1 : (fall c).part T S 1 k ≤ 8192 * 8355711 := q.1.2.trans (mul_le_mul (by omega) m (u.sizes.1.le.trans (u.zero ▸ (u.range 0 le_rfl).2)) (by omega))
  exact ⟨⟨a1, a2, a3⟩, ⟨(Fall.words_le u.step.1 a1 (abs_le.1 a2).2 a3).2.2.2.2, (Fall.level_is u.step.1 a1).1⟩, (abs_of_nonneg q.1.1).trans_le (by omega), (q.2 fun _ _ => good.value ..).trans (by omega)⟩
theorem segment_fill {t : Cell} {mk top level total mix total' mix' : Ex} {more g h o k p d} (hr : r < 8192) (hg : g < Z.g + 1) (hh : h < Z.h + 1) (R : Sees G.far (time a s r) o k) (fr : ∀ n j, vals (update e ⟨n, 93⟩ j) t.ixs = vals e t.ixs)
    (L : Laid W t.table (vals e t.ixs) (G.onSegment a s r g h o fun T S _ => (fall c).topFields (past c) T S k)) : let T := G.peakAt a s r g h; let S := (G.scores a s r g h <| o + ·); let V := (G.values a h p d <| o + ·)
    top.val W e = T → level.val W e = (fall c).level T S k → total'.val W e = (fall c).part T S 1 k → mix'.val W e = (fall c).part T S V k → Counted c W e mk total mix S V k ((fall c).level T S k) →
    (prime ∣ (total' - total).val W e → prime ∣ (mix' - mix).val W e → Zero more W e) → (segment c t mk top level more).At W e ∧ (atTop halving (past c) t).val W e = ∑ y ∈ range (k + 1), (if T - S y = 0 then 1 else 0) ∧
      (weighed halving t * total').val W e = (fall c).share T S 1 k ∧ (weighed halving t * mix').val W e = (fall c).share T S V k := by
  intro T S V a1 a2 a3 a4 C z
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := segment_le f ok good (p := p) (d := d) hr hg hh R; have k' := (of_decide_eq_true f).2.2.2
  obtain ⟨y1, y2, y3⟩ := tops_fill (fair_ok f).2.1 R.within.2.2 fr b1 (abs_le.1 b2).2 b3 (past := past c) (Int.ediv_lt_of_lt_mul (two_pow_pos _) (by
    rw [show (fall c).step = 2 ^ (c.cell + 1) from rfl, ← pow_add, show past c + (c.cell + 1) = 35 by unfold past; omega]; show (2 : ℤ) * (2 ^ (35 - 1) - 256) < _; norm_num)) L.2 a1 a2 C.marks
  exact ⟨⟨zero_append.2 ⟨y1, z (by rw [Ex.val_sub, a3, C.total]; exact dvd_eq rfl) (by rw [Ex.val_sub, a4, C.mix]; exact dvd_eq rfl)⟩, List.forall_mem_singleton.2 (L.1 _), nofun⟩, y2, congrArg₂ _ y3 a3, congrArg₂ _ y3 a4⟩
variable (hW : Based (tiles room ++ Deal.data) W) (M : Llama.Made W i (G.rowTables c) (G.rowStores c)) (held' : G.Held i W)
include hW M held'
theorem near_laid (he : Ok e) : (nearTable c i).own.At W e ∧ Zero (beside (near c) (nearCell i) fun key => held i ("" ++ key) (tiled room [gA, hA])) W e := by
  have hB := room_tiled; have hT := hW.mono (List.subset_append_left ..); obtain ⟨hg, hh, -⟩ := heads_lt he; have p := place he
  have t2 := tile_from hB (he (Axis.tile room)); have hj : e Axis.key < 32 := Nat.lt_succ_of_le (he _); have hp : e pos < 32 := Nat.lt_succ_of_le (he _)
  have sp : room.spans = 256 := rfl
  have tl : vals e (tiled room [gA, hA]) = [e room.card, e room.slot, e (Axis.tile room), e pos, e gA, e hA, e Axis.key] := by simp [tiled]
  have T := M.1 _ (.head _) (vals e (tiled room [gA, hA]))
  have H1 : Here room (e room.card) (e room.slot) (32 * tileRow (e (Axis.tile room)) + e pos) (update e room.span (tileRow (e (Axis.tile room)))) := ⟨he.update (by simp; omega), by simp, by simp, by simp [row]⟩
  have u := sum_tile hB hT H1 (k := tileColumn (e (Axis.tile room))) (by simpa [Ints.Near] using And.intro t2.2.2.2.1 t2.2.2.1) hj (x := (held i "q" (tok room [gA, hA, pA, cA]) * held i "k" (earlier room [hA, pA, cA])).sums [pA, cA])
  rw [atKey, update_self, ← t2.2.1, update_eq_self_iff.2 (by simp), update_eq_self_iff.2 (by simp)] at u
  have H' := H1.update (Axis.keyspan room) (i := tileColumn (e (Axis.tile room))) (by simp; omega)
  have un := under_val (i := i) hW H1 (k := tileColumn (e (Axis.tile room))) (by simpa [Ints.Near] using And.intro t2.2.2.2.1 t2.2.2.1) hj
  rw [atKey, update_self, ← t2.2.1, update_eq_self_iff.2 (by simp), update_eq_self_iff.2 (by simp), update_other (by simp), update_other (by simp)] at un
  replace un : ((triangle room * (keyPart * held i "near/top" parted)).sums [room.span, Axis.keyspan room, seg]).val W e = _ := Eq.trans (by simp only [Ex.sums_cons, Ex.val_sum, update_idem]) un
  have lt := val_own hB hT he
  have gx := congrArg (G.nearGap c) tl
  generalize hy : G.nearGap c (vals e (tiled room [gA, hA])) = y at gx
  simp only [Given.nearGap] at gx
  replace gx := hy.trans gx
  generalize hr : 32 * tileRow (e (Axis.tile room)) + e pos = r at *; generalize hk : 32 * tileColumn (e (Axis.tile room)) + e Axis.key = k at *
  have sc : (scoreOf room i).val W e = G.scores (e room.card) (e room.slot) r (e gA) (e hA) (time (e room.card) (e room.slot) k) := by
    rw [← ((held' _ p.1 _ p.2.1 r (by omega) _ hg _ hh 0 (by omega) 0 (by omega)).1 _ p.1 _ p.2.1 k (by omega) rfl (Nat.lt_succ_of_lt (time_lt ok (by omega)).1)).1.1, scoreOf, Ex.val_mul, val_wordOf]
    refine congrArg _ ((Eq.trans (by simp [triangle, mul_sum, mul_assoc]) u).trans (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun c hc H' => ?_))
    values [List.foldr_nil, H'.tok, Nemotron.vals_earlier, H'.card, H'.slot]
    simp [hk]
  have b : _ ≤ G.scores _ _ _ _ _ _ ∧ G.scores _ _ _ _ _ _ ≤ _ := abs_le.1 (good.score (request (e room.card)) _ hg _ hh _ (time_lt (a := e room.card) (s := e room.slot) ok (show r < 8192 by omega)).1 _ (time_lt (a := e room.card) (s := e room.slot) ok (show k < 8192 by omega)).1)
  have bd := abs_le.1 (show |(near c).bound| ≤ _ from (of_decide_eq_true (fair_ok f).1.1).2.2.2.1)
  have lv (v : k ≤ r) : let x := G.onOwn (e room.card) (e room.slot) r (e gA) (e hA) (segOf (time (e room.card) (e room.slot) r) k) 0 fun T S _ l => (fall c).level T S l
      W ⟨.cell, i, "near/top"⟩ [e room.card, e room.slot, r, segOf (time (e room.card) (e room.slot) r) k, e gA, e hA] = x ∧ |x| ≤ (near c).bound ∧ G.scores (e room.card) (e room.slot) r (e gA) (e hA) (time (e room.card) (e room.slot) k) ≤ x := by
    have ti := time_is (a := e room.card) (s := e room.slot) (show r < 8192 by omega)
    have sn : Seen (time (e room.card) (e room.slot) r) (segOf (time (e room.card) (e room.slot) r) k) := by simp only [Seen, ti.2, segOf]; split_ifs <;> omega
    obtain ⟨-, ⟨l1, l2⟩, -⟩ := segment_le f ok good (p := 0) (d := 0) (show r < 8192 by omega) hg hh (sees_own sn)
    have z := M.2 ("near/top", _) (List.mem_append_right _ (List.mem_append_right _ (.head _))) [e room.card, e room.slot, r, segOf (time (e room.card) (e room.slot) r) k, e gA, e hA]
    simp only [Given.onOwn, if_pos sn, Given.onSegment] at z ⊢
    refine ⟨z (l1.trans (by omega)), l1, le_of_eq_of_le (congrArg _ ?_) (l2 (k - 2048 * segOf (time (e room.card) (e room.slot) r) k) ?_)⟩ <;> simp only [ownFirst, ownLast, segOf, ti.1, ti.2] <;> unfold time <;> split_ifs <;> omega
  obtain ⟨z, ar, la⟩ := Soft.entry_fill (fair_ok f).1.1 (fair_ok f).1.2 (c := nearCell i) (p := k ≤ r) T.1 T.2 (by rw [gx]; split_ifs with v; exacts [by have := lv v; have := abs_le.1 this.2.1; omega, by omega])
  refine ⟨tab_of T.1 (zero_append.2 ⟨?_, z⟩), beside_fill f (.inl rfl) T.1 z ar fun q m => M.2 q (List.mem_append_right _ (List.mem_append_left _ m))⟩
  have lt : (later room).val W e = if k ≤ r then 0 else 1 := lt.trans (by split_ifs <;> omega)
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul (later room), Ex.val_mul (.num _), Ex.val_num, Cell.val_plane, lt, sc, ar, la, gx]
  rw [un]
  exact ⟨dvd_eq (by split_ifs with v; exacts [by rw [(lv v).1]; ring, by ring]), dvd_eq rfl, zero_nil⟩
theorem row_top (hr : r < 8192) {g h} (hg : g < Z.g + 1) (hh : h < Z.h + 1) : W ⟨.cell, i, "row_top"⟩ [a, s, r, g, h] = G.peakAt a s r g h :=
  M.2 _ (.head _) [a, s, r, g, h] ((segment_le f ok good (p := 0) (d := 0) hr hg hh (sees_own (j := 0) (Nat.zero_le _))).1.2.1.trans ((le_abs_self _).trans ((show |(near c).bound| ≤ _ from (of_decide_eq_true (fair_ok f).1.1).2.2.2.1).trans (by norm_num))))
theorem near_fill (H : Here room a s r e) : let T := G.peakAt a s r (e gA) (e hA); let t := time a s r; let o := ownFirst t (e seg); let l := ownLast t (e seg); let S := (G.scores a s r (e gA) (e hA) <| o + ·); let seen (x : ℤ) := if Seen t (e seg) then x else 0
    (nearRules c i).At W e ∧ (atTop halving (past c) (nearTops i)).val W e = seen (∑ y ∈ range (l + 1), if T - S y = 0 then 1 else 0) ∧ (weighed halving (nearTops i) * held i ("near/" ++ "total") parted).val W e = seen ((fall c).share T S 1 l) ∧
      (weighed halving (nearTops i) * held i ("near/" ++ "mix") (parted [pA, cA])).val W e = seen ((fall c).share T S (G.values a (e hA) (e pA) (e cA) <| o + ·) l) := by
  intro T t o l S seen
  obtain ⟨hg, hh, hp, hd⟩ := heads_lt H.ok; have p := place H.ok; rw [H.card, H.slot, H.row] at p
  have bd : (near c).bound ≤ 2 ^ 60 := (le_abs_self _).trans (of_decide_eq_true (fair_ok f).1.1).2.2.2.1
  have N q m := M.2 q (List.mem_append_right _ (List.mem_append_right _ m))
  simp only [Given.ownLines, List.forall_mem_cons] at N
  have n1 := N.1 [a, s, r, e seg, e gA, e hA]; have n2 := N.2.1 [a, s, r, e seg, e gA, e hA]; have n3 := N.2.2.1 [a, s, r, e seg, e gA, e hA, e pA, e cA]; have L := M.1 _ (.tail _ (.head _)) [a, s, r, e seg, e gA, e hA]
  have v := val_sees (hW.mono (List.subset_append_right ..)) H; have laid e he := near_laid f ok good hW M held' (e := e) he
  have R := (held' _ p.1 _ p.2.1 _ p.2.2 _ hg _ hh _ hp _ hd).1.mono (time_lt (a := a) (s := s) ok p.2.2).1.le; have tp : (rowTop i).val W e = T := by values [rowTop, H.tok]; exact row_top f ok good hW M held' p.2.2 hg hh
  by_cases u : Seen t (e seg) <;> simp only [Given.onOwn, seen, t, u, if_true, if_false] at n1 n2 n3 L v ⊢
  · obtain ⟨-, ⟨l1, -⟩, l2, l3⟩ := segment_le f ok good (p := e pA) (d := e cA) p.2.2 hg hh (sees_own u)
    have lv : (held i "near/top" parted).val W e = _ := (congrArg _ (H.tok _)).trans (n1 (l1.trans (by omega)))
    have z := segment_fill f ok good (t := nearTops i) p.2.2 hg hh (sees_own u) fresh' (by values [nearTops, H.tok]; exact L) tp lv (total' := held i "near/total" parted) (mix' := held i "near/mix" (parted [pA, cA])) (by values [H.tok]; exact n2 l2) (by values [H.tok]; exact n3 l3)
      (near_counted f hW (fun e he => (laid e he).1) (fun e he => (laid e he).2) H R u lv (l1.trans (by omega))) fun u v => zero_append.2 ⟨(laid e H.ok).2, zero_cons.2 ⟨u, zero_cons.2 ⟨v, zero_nil⟩⟩⟩
    exact ⟨⟨zero_append.2 ((zero_append.1 z.1.zero).imp_left (tops_seen v).2), z.1.bits, nofun⟩, z.2⟩
  have z := near_sums f hW (fun e he => (laid e he).1) (fun e he => (laid e he).2) H R (x := 0) (absurd · u)
  simp only [t, u, if_false] at z
  have b : ∀ w, Bits ((nearTops i).bits W e) w := by values [nearTops, H.tok]; exact L.1
  have y := tops_blank (J := halving) (step := (fall c).step) (past := past c) (c := nearTops i) (level := held i "near/top" parted) v fresh' (by values [nearTops, H.tok]; exact L.2) b z.2.1 (by
    rw [tp]; values [H.tok]; exact n1 ((segment_le f ok good (p := 0) (d := 0) p.2.2 hg hh (sees_own (j := 0) (Nat.zero_le _))).1.2.1.trans (by omega)))
  have w := tops_unseen v (by decide) fresh' (b _) y
  refine ⟨⟨zero_append.2 ⟨y, zero_append.2 ⟨(laid e H.ok).2, zero_cons.2 ⟨?_, zero_cons.2 ⟨?_, zero_nil⟩⟩⟩⟩, List.forall_mem_singleton.2 (b _), nofun⟩, w.1, by rw [Ex.val_mul, w.2, zero_mul], by rw [Ex.val_mul, w.2, zero_mul]⟩
  · rw [Ex.val_sub, z.2.2.1]; values [H.tok, n2 (by simp)]; exact dvd_eq rfl
  · rw [Ex.val_sub, z.2.2.2]; values [H.tok, n3 (by simp)]; exact dvd_eq rfl
section
variable (up : G.far = true) (hl : l < pieces) (P : Llama.Made W (farLayer i l) (G.farTables c l) (G.farStores c l))
include up hl P
theorem copies (he : Ok e) : ∀ key ∈ ["k", "v"], (copy i l key).val W e = (fetched l ⟨.cell, i, key⟩ [hA, pA, cA]).val W e := by
  obtain ⟨hg, hh, hp, hd⟩ := heads_lt he; have p := place he; have : e fold ≤ 63 := he _; have : e Axis.key ≤ 31 := he _
  have z := far_key ok p.1 hl (e room.slot) (32 * e fold + e Axis.key); have R := held' _ z.1.1 _ z.1.2.1 (4096 * (l % 2) + 2048 * e room.slot + (32 * e fold + e Axis.key)) (by omega) _ hg _ hh _ hp _ hd
  have v := (R.1 _ z.1.1 _ z.1.2.1 (4096 * (l % 2) + 2048 * e room.slot + (32 * e fold + e Axis.key)) (by omega) rfl (Nat.lt_succ_of_lt (time_lt ok (by omega)).1)).2
  simp only [Given.values, z.1.2.2, z.2] at R v
  simp only [List.forall_mem_cons, val_fetched ok (hW.mono (List.subset_append_right ..)) he hl _ (fs := [hA, pA, cA]) (by simp)]
  values [copy, String.reduceAppend, R.2.1, v.1]
  exact ⟨P.2 _ (.head _) [_, _, _, _, _, _, _] R.2.2, P.2 _ (.tail _ (.head _)) [_, _, _, _, _, _, _] (v.2.trans (by norm_num)), nofun⟩
theorem far_laid (he : Ok e) : (farTable c i l).own.At W e ∧ Zero (beside (apart c) (farCell i l) fun key => held (farLayer i l) ("far/" ++ key) square) W e := by
  obtain ⟨hg, hh, -⟩ := heads_lt he; have p := place he; have : e fold ≤ 63 := he _; have : e Axis.key ≤ 31 := he _
  have H : Here room _ _ _ e := ⟨he, rfl, rfl, rfl⟩; have hD := hW.mono (List.subset_append_right ..); have ak := (keys_lt (a := e room.card) ok hl).1
  have R := sees_far (a := e room.card) ok p.2.2 hl (show e room.slot < 2 by omega); have w := R.within; have tl := (time_lt (a := e room.card) (s := asks l (e room.card)) ok p.2.2).1
  obtain ⟨⟨-, -, b⟩, ⟨l1, l2⟩, -⟩ := segment_le f ok good (p := 0) (d := 0) p.2.2 hg hh (up ▸ R)
  replace b := abs_le.1 (b (32 * e fold + e Axis.key) (by omega)); replace l2 := l2 (32 * e fold + e Axis.key) (by omega)
  have T := P.1 _ (.head _) (vals e square); have gx : G.farGap c l (vals e square) = G.farGap c l [e room.card, e room.slot, e room.span, e fold, e pos, e gA, e hA, e Axis.key] := by values []
  have z := far_key ok p.1 hl (e room.slot) (32 * e fold + e Axis.key)
  have sc : (farScore i l).val W e = G.scores (e room.card) (asks l (e room.card)) (row room e) (e gA) (e hA) (farStart l (e room.card) (e room.slot) + (32 * e fold + e Axis.key)) := by
    rw [← z.2, ← ((held' _ p.1 _ ak _ p.2.2 _ hg _ hh 0 (by omega) 0 (by omega)).1 _ z.1.1 _ z.1.2.1 _ (by omega) z.1.2.2 (by omega)).1.1, farScore, Ex.val_mul, val_wordOf]
    refine congrArg _ (H.sum pA rfl fun p hp H' => H'.sum cA rfl fun d hd H' => ?_)
    rw [List.foldr_nil, Ex.val_mul, copies f ok good hW M held' up hl P H'.ok _ (.head _), val_fetched ok hD H'.ok hl _ (by simp), val_asked ok hD H'.ok hl, H'.card, H'.slot]
    values [(H'.aside (Nat.lt_succ_of_le ak)).tok]
    simp
  have bd : (near c).bound = 2 ^ 34 - 256 := rfl
  have lv : (held (farLayer i l) "far/top" laced).val W e = _ := (congrArg _ (H.tok _)).trans (P.2 ("far/top", _) (List.mem_append_right _ (List.mem_append_right _ (.head _))) [_, _, _, _, _] (l1.trans (by omega)))
  have o : c.ok 35 := (of_decide_eq_true (either f (.inr rfl)).1).1
  rw [abs_le] at l1
  have g : 0 ≤ G.farGap c l (vals e square) ∧ G.farGap c l (vals e square) < 2 ^ 35 := by rw [gx]; simp only [Given.farGap, Given.onSegment, ← row.eq_1, Given.scores, Given.peakAt] at l1 l2 b ⊢; omega
  have := two_pow_le (of_decide_eq_true o).1.2.1.le; have : 0 ≤ (2 : ℤ) ^ c.cell * c.units.length := by positivity
  obtain ⟨y, ar⟩ := Cells.fill o (t := farCell i l) T.1 T.2 g.1 (by rcases Cells.either o g.1 with y | ⟨_, y⟩ <;> omega)
  refine ⟨tab_of T.1 (zero_cons.2 ⟨?_, y⟩), beside_fill f (.inr rfl) T.1 y ar fun q m => P.2 q (List.mem_append_right _ (List.mem_append_left _ m))⟩
  rw [Ex.val_sub, Ex.val_sub, lv, sc, show ((apart c).argument (farCell i l)).val W e = _ from ar, gx]; exact dvd_eq rfl
theorem far_fill (H : Here room a x r e) : let s := asks l a; let T := G.peakAt a s r (e gA) (e hA); let S := (G.scores a s r (e gA) (e hA) <| farStart l a x + ·)
    (farRules c i l).At W e ∧ (atTop halving (past c) (farTops i l)).val W e = ∑ y ∈ range (2047 + 1), (if T - S y = 0 then 1 else 0) ∧ (weighed halving (farTops i l) * held (farLayer i l) ("far/" ++ "total") laced).val W e = (fall c).share T S 1 2047 ∧
      (weighed halving (farTops i l) * held (farLayer i l) ("far/" ++ "mix") (laced [pA, cA])).val W e = (fall c).share T S (G.values a (e hA) (e pA) (e cA) <| farStart l a x + ·) 2047 := by
  obtain ⟨hg, hh, hp, hd⟩ := heads_lt H.ok; have p := place H.ok; rw [H.card, H.slot, H.row] at p
  have R : Sees G.far _ _ _ := up ▸ sees_far (a := a) ok p.2.2 hl (show x < 2 by omega); have ak := (keys_lt (a := a) ok hl).1
  obtain ⟨-, ⟨l1, -⟩, l2, l3⟩ := segment_le f ok good (p := e pA) (d := e cA) p.2.2 hg hh R
  have bd : (near c).bound ≤ 2 ^ 60 := (le_abs_self _).trans (of_decide_eq_true (fair_ok f).1.1).2.2.2.1
  have N q m := P.2 q (List.mem_append_right _ (List.mem_append_right _ m))
  simp only [Given.lines, List.forall_mem_cons] at N
  have lv : (held (farLayer i l) "far/top" laced).val W e = _ := (congrArg _ (H.tok _)).trans (N.1 [_, _, _, _, _] (l1.trans (by omega)))
  have laid e (he : Ok e) := far_laid f ok good hW M held' up hl P he; have cp e (he : Ok e) := copies f ok good hW M held' up hl P he
  exact And.imp_left (fun y => .all (List.forall_mem_cons.2 ⟨(laid e H.ok).1, List.forall_mem_singleton.2 y⟩)) <| segment_fill f ok good p.2.2 hg hh R (fresh (more := []) nofun) (by values [farTops, H.tok]; exact P.1 _ (.tail _ (.head _)) [_, _, _, _, _])
    (by rw [val_asked ok (hW.mono (List.subset_append_right ..)) H.ok hl, H.card]; values [rowTop, (H.aside (Nat.lt_succ_of_le ak)).tok]; simpa using row_top f ok good hW M held' p.2.2 hg hh) lv
    (by values [H.tok]; exact N.2.1 [_, _, _, _, _] l2) (by values [H.tok]; exact N.2.2.1 [_, _, _, _, _, _, _] l3)
    (far_counted f ok (hW.mono (List.subset_append_right ..)) hl (fun e he => (laid e he).1) (fun e he => (laid e he).2) cp H ((held' _ p.1 _ ak _ p.2.2 _ hg _ hh _ hp _ hd).1.mono (time_lt ok p.2.2).1.le) lv (l1.trans (by omega)))
    fun u v => zero_append.2 ⟨zero_append.2 ⟨(laid e H.ok).2, zero_cons.2 ⟨u, zero_cons.2 ⟨v, zero_nil⟩⟩⟩, List.forall_mem_map.2 fun key m => by rw [Ex.val_sub, cp e H.ok key m]; exact dvd_eq rfl⟩
end
omit hW held' in
theorem out_kept (hr : r < 8192) {g h p d} (hg : g < Z.g + 1) (hh : h < Z.h + 1) : |G.out c a s r g h p d| < 2 ^ 15 ∧ W ⟨.cell, i, "o/value"⟩ [a, s, r, g, h, p, d] = G.out c a s r g h p d - 128 := by
  have su := of_decide_eq_true (good.scale g hg h hh); have o := (attended_le f (far := G.far) (S := G.scores a s r g h) (V := G.values a h p d) (time_lt (a := a) (s := s) ok hr).1 su.1 fun _ => good.value ..).trans_lt su.2.2.2
  exact ⟨o, M.2 _ (.tail _ (.tail _ (.head _))) [a, s, r, g, h, p, d] (by rw [abs_lt] at o; simp only [abs_le, Given.out]; omega)⟩
/-- **From q, k and v to o.** -/
theorem attends_fill (P : G.far → ∀ l < pieces, Llama.Made W (farLayer i l) (G.farTables c l) (G.farStores c l)) (sw : ∀ e, (switch i "far").val W e = if G.far then 1 else 0) (hσ : ∀ g h, W.weights i "words/o" [g, h] = G.scale g h) :
    (attends c i).Hold W ∧ (G.far → (farAll c i).Hold W) := by
  refine ⟨fun e he => ?_, fun up e he => .all (List.forall_mem_map.2 fun l m => (far_fill f ok good hW M held' up (List.mem_range.1 m) (P up l (List.mem_range.1 m)) ⟨he, rfl, rfl, rfl⟩).1)⟩
  have H : Here room _ _ _ e := ⟨he, rfl, rfl, rfl⟩; have p := place he; have hD := hW.mono (List.subset_append_right ..)
  generalize e room.card = a, e room.slot = s, row room e = r at H p
  obtain ⟨hg, hh, hp, hd⟩ := heads_lt he; have tl := time_lt (a := a) (s := s) ok p.2.2
  have own (j) (hj : j < 4) := by
    have := (near_fill f ok good hW M held' (H.update seg (Nat.le_of_lt_succ hj))).2
    simp only [update_self, update_other (show gA.name ≠ seg.name by simp), update_other (show hA.name ≠ seg.name by simp), update_other (show pA.name ≠ seg.name by simp), update_other (show cA.name ≠ seg.name by simp)] at this; exact this
  have far' (u) (l) (hl : l < pieces) (q : asks l a = s) (x) (hx : x < 2) := by
    have := (far_fill f ok good hW M held' u hl (P u l hl) (H.aside hx)).2
    simp only [q, update_other (show gA.name ≠ room.slot.name by simp), update_other (show hA.name ≠ room.slot.name by simp), update_other (show pA.name ≠ room.slot.name by simp), update_other (show cA.name ≠ room.slot.name by simp)] at this; exact this
  have s1 := val_cuts ok hD H (sw e) (F := fun o l => ∑ y ∈ range (l + 1), if G.peakAt a s r (e gA) (e hA) - G.scores a s r (e gA) (e hA) (o + y) = 0 then 1 else 0) (fun j m => (own j m).1) fun u l a b x d => (far' u l a b x d).1
  have s2 : (joinedOf i "total" []).val W e = (fall c).merged G.far _ (G.scores a s r (e gA) (e hA)) 1 := val_cuts ok hD H (sw e) (fun j m => (own j m).2.1) fun u l a b x d => (far' u l a b x d).2.1
  have s3 : (joinedOf i "mix" [pA, cA]).val W e = (fall c).merged G.far _ (G.scores a s r (e gA) (e hA)) (G.values a (e hA) (e pA) (e cA)) := val_cuts ok hD H (sw e) (fun j m => (own j m).2.2) fun u l a b x d => (far' u l a b x d).2.2
  have fc : _ = coarser G.far (time a s r) := val_factor hD H (sw e)
  obtain ⟨⟨r1, r2⟩, -, r3⟩ := row_le f (far := G.far) (S := G.scores a s r (e gA) (e hA)) (V := G.values a (e hA) (e pA) (e cA)) tl.1 fun _ => good.value ..
  obtain ⟨u3, u4⟩ := out_kept f ok good M (a := a) (s := s) (p := e pA) (d := e cA) p.2.2 hg hh
  have su := of_decide_eq_true (good.scale _ hg _ hh); obtain ⟨-, o, most, -⟩ := fair_ok f; have l0 := o.sizes.1
  have u1 := row_top f ok good hW M held' (a := a) (s := s) p.2.2 hg hh; have tp := abs_le.1 (segment_le f ok good (p := 0) (d := 0) p.2.2 hg hh (sees_own (t := time a s r) (j := 0) (Nat.zero_le _))).1.2.1
  have u2 := M.2 _ (.tail _ (.head _)) [a, s, r, e gA, e hA, e pA, e cA] (r3.trans (by omega))
  obtain ⟨b, w1, w2, w3, w4, w5, -⟩ := M.1 _ (.tail _ (.tail _ (.head _))) [a, s, r, e gA, e hA]
  have T2 := M.1 _ (.tail _ (.tail _ (.tail _ (.head _)))) [a, s, r, e gA, e hA, e pA, e cA]; have T3 := M.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) [a, s, r, e gA, e hA, e pA, e cA]
  have p6 := spell_mod T2.2; have r4 : G.out c a s r (e gA) (e hA) (e pA) (e cA) = round (averaged ..) 70 := attended_eq f ..
  have ti := ties_within (far := G.far) (t := time a s r) (S := G.scores a s r (e gA) (e hA)); have f' : ((8192 * n - 1 : ℕ) : ℤ) < 2 ^ ties := by exact_mod_cast Nat.lt_size_self _
  have bd : (near c).bound = 2 ^ 34 - 256 := rfl
  have e0 : coarser G.far (time a s r) * (fall c).merged G.far (time a s r) (G.scores a s r (e gA) (e hA)) 1 = whole c G.far (time a s r) (G.scores a s r (e gA) (e hA)) := rfl
  rw [abs_lt] at u3; have oc := T3.2.1 (by dsimp only; omega) (by dsimp only; omega)
  simp only [zero_add, averaged, Given.peakAt] at w1 w2 w3 w4 w5 p6 r4 ti oc s1 u1 tp
  generalize whole .. = T at *
  have nr : 2 * (G.scale (e gA) (e hA) * 2 ^ 27) + 1 * T < 2 ^ 27 * (2 * T) := by
    have : 2 * G.scale (e gA) (e hA) + 1 * (near c).least < 2 ^ 22 * (2 * (near c).least) := su.2.1
    rw [one_mul]; exact Soft.more (f := 2 ^ 22 * (near c).least) (by omega) r1 (two_pow_pos _)
  have := su.1
  have := Int.emod_nonneg (2 * (G.scale (e gA) (e hA) * 2 ^ 27) + 1 * T) (show 2 * T ≠ 0 by omega); have := Int.emod_lt_of_pos (2 * (G.scale (e gA) (e hA) * 2 ^ 27) + 1 * T) (show 0 < 2 * T by omega)
  replace w1 := w1 (by omega) (by omega); replace w2 := w2 (by omega) (by omega); replace w3 := w3 (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_lt_of_lt_mul (by omega) nr)
  replace w4 := w4 (by omega) (by omega); replace w5 := w5 (by omega) (by omega)
  refine .all (List.forall_mem_cons.2 ⟨(near_laid f ok good hW M held' he).1, List.forall_mem_cons.2 ⟨tab_of (by values [H.tok]; exact T2.1) ?_, List.forall_mem_cons.2 ⟨(near_fill f ok good hW M held' H).1, List.forall_mem_singleton.2
    ⟨show Zero _ W e from ?_, List.forall_mem_cons.2 ⟨by values [words, H.tok]; exact b _, List.forall_mem_singleton.2 (by values [H.tok]; exact T3.1 _)⟩, nofun⟩⟩⟩⟩)
  · values [fc, words, H.tok, u2, u4, w3, p6, sub_add_cancel, r4]
    exact dvd_eq (by rw [mul_comm (coarser ..), mul_assoc]; exact sub_eq_of_eq_add (Int.mul_ediv_add_emod ..).symm)
  · values [rowRules, s1, s2, s3, fc, e0, oc, hσ, rowTop, words, H.tok, u1, u2, u4, w1, w2, w3, w4, w5]
    exact ⟨dvd_eq rfl, dvd_eq (by ring), dvd_eq (by linear_combination 2 * Int.mul_ediv_add_emod (2 * (G.scale (e gA) (e hA) * 2 ^ 27) + 1 * T) (2 * T)), dvd_eq rfl, dvd_eq (by ring), dvd_eq (by ring)⟩
end KL.Reach.Int
