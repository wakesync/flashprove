-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryLimits.lean: the marks of clamps at every length. After KL/TenLimits. -/
import KL.EveryForced
import KL.EveryShort
import KL.TenClamped
namespace KL.Every
open Finset Function Spec Ints Ten
open Nemotron (tok row row_eq update_other)
open Llama (pA cA)
section
variable (S : Settings) (i : ℕ)
def midst (w : Layer) (X : ℕ → Row) : ℕ → ℕ → ℤ := S.longer.elim (Ten.middle S (S.block i) w X) fun G => middle S G (S.block i) (G.join i) w X
def counts (w : Tensors) (u : ℕ → ℕ → ℤ) (k t : ℕ) (l : List ℕ) : ℤ := let L := S.block i; let X := stream S w u (i - 1); let M := midst S i (w i) X t
  if k = 0 then (S.outer i).count (S.code.bits + 3) (if i = 0 then u t else ending L (w i) M) (l.headD 0) else if k = 1 then L.v.count (valueSum S L (w i) X t l) else L.inner.count (L.code.bits + 3) M (l.headD 0)
def limitsBy (ticks : ℕ) (word : ℕ × ℕ → ℕ) : Limits :=
  { Ten.limitsBy S ticks word with held w u k t := (((sites S).filter (word · = k)).map fun q => (Ten.site S q.1 q.2).of (counts S q.1 w u q.2 t)).sum }
def _root_.KL.Spec.Limits.Acts (X : Limits) (w : Tensors) (u : ℕ → ℕ → ℤ) (t : ℕ) : Prop := ∃ k < X.ticks, X.held w u k t ≠ 0
/-- The same with other digits. -/
abbrev tally (o : ℕ × ℕ → List Var) (q : ℕ × ℕ) : Tally := { Ten.site S q.1 q.2 with order := o q }
def markOn (H : Tally) (B : Batch) (k : ℕ) : Ex := let L := S.block i; let t key := cell i key (B.token ++ H.ixs); let N := S.outer i; let n := L.code.bits + 3 - L.inner.less
  H.mark (if k = 0 then N.counting (t "stream/rest") N.shift (N.shift + N.top) else if k = 1 then counted (t "keys") (L.k.shift + L.v.shift + L.v.bits) L.v.top L.v.excess
    else L.inner.counting (t "inner") (L.inner.shift + (n - L.inner.top)) (L.inner.shift + n))
variable (o : ℕ × ℕ → List Var) (ticks : ℕ) (word : ℕ × ℕ → ℕ)
def limitsOn : Limits where
  ticks := ticks
  marks B k := .total (((sites S).filter (word · = k)).map fun q => markOn S q.1 (tally S o q) B q.2)
  held w u k t := (((sites S).filter (word · = k)).map fun q => (tally S o q).of (counts S q.1 w u q.2 t)).sum
def limitedOn : Bool := ticks ≤ 256 ∧ S.layers.all (0 < ·.v.top) ∧ (∀ q ∈ sites S, ∀ v ∈ (tally S o q).digits ++ (tally S o q).others, 4 ≤ v.name) ∧ ∀ k < ticks, (((sites S).filter (word · = k)).map fun q => (tally S o q).most).sum < 2 ^ 107
/-- Keys lie by heads, and their cards are no digits. -/
def byHeads (P : Plan) (q : ℕ × ℕ) : List Var := let B : Batch := ⟨1, 1, 1, false⟩
  if q.2 = 0 then laidOrder channels ((last S P q.1).rest B q.1 (S.code.bits + 3) "").width 320 else if q.2 = 1 then laidOrder (entries.drop (3 - (Dims.heads / 8).log2)) (keyTable S P B q.1).width 320 else laidOrder channels (innerTable (laid S P q.1) B q.1).width 320
/-- The plan's word for a site's mark. -/
def Plan.taker (P : Plan) (q : ℕ × ℕ) : ℕ := P.marks.2.getD (3 * q.1 + q.2 - 2) 0
def Plan.marking (P : Plan) : Bool := limitedOn S (byHeads S P) P.marks.1 P.taker ∧ ∀ q ∈ sites S, P.taker q < P.marks.1 ∧ (tally S (byHeads S P) q).digits.Nodup
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {S : Settings} {P : Plan} {w : Tensors} {u : ℕ → ℕ → ℤ} {ticks : ℕ} {word : ℕ × ℕ → ℕ} {o : ℕ × ℕ → List Var}
theorem sites_le {q} (m : q ∈ sites S) : q.1 ≤ S.layers.size ∧ q.2 < 3 ∧ (q.1 = 0 → q.2 = 0) := by
  obtain ⟨i, k⟩ := q; simp only [sites, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false] at m; obtain m | ⟨_, _, m⟩ := m <;> omega
theorem limits_none (h : S.longer = none) : limitsBy S ticks word = Ten.limitsBy S ticks word := by
  have : counts S = Ten.counts S := by funext i w u k t l; simp only [counts, Ten.counts, stream, midst, h, Option.elim]
  rw [limitsBy, this]; rfl
theorem held_first (even : S.even) (ht : S.early (t + 1)) (k) : (limitsBy S ticks word).held w u k t = (Ten.limitsBy S ticks word).held w u k t := by
  refine congrArg List.sum (List.map_congr_left fun q m => congrArg _ (funext fun l => ?_))
  obtain ⟨hi, -, h0⟩ := sites_le (List.mem_filter.1 m).1
  obtain ⟨_ | i, k⟩ := q; · obtain rfl : k = 0 := h0 rfl; simp only [counts, Ten.counts, if_true]
  have row (r) (m : r ≤ t) : stream S w u i r = Ten.stream S w u i r := firstChunk even (Nat.le_of_succ_le hi) (ht.mono (Nat.succ_le_succ m))
  have mid : midst S (i + 1) (w (i + 1)) (stream S w u i) t = Ten.middle S (S.block (i + 1)) (w (i + 1)) (Ten.stream S w u i) t := by
    unfold midst; cases e : S.longer with
    | none => simp only [stream, e, Option.elim]
    | some G => obtain ⟨warm, all⟩ := of_decide_eq_true even G e; exact middle_first warm (all i hi) (by have := ht G e; omega) row
  simp only [counts, Ten.counts, Nat.add_sub_cancel, mid, valueSum, opened, Ten.sums, row t le_rfl]
theorem told_first (even : S.even) (few : S.early (32 * B.longest)) (h : (Ten.limitsBy S ticks word).Told (Ten.body S) B) : (limitsBy S ticks word).Told (flat S) B := by
  have key {M : Body} {X : Limits} {o p c f} (h : X.Told M B) (same : ∀ w u k t, S.early (t + 1) → f w u k t = X.held w u k t) : Limits.Told { X with held := f } { M with out := o, probed := p, capped := c } B :=
    ⟨h.1, fun L W u e n a b c d f g k => by intro t o v ht j hj; dsimp only; rw [same _ _ _ _ (few.mono (within a (ht.trans_le g)))]; exact h.2 L W u e n a b c d f g k ht j hj⟩
  unfold limitsBy flat; exact key h fun _ _ k _ m => held_first even m k
theorem laid_ending : ending (laid S P i) = ending (S.block i) := rfl
theorem last_counts : (last S P i).counting = (S.outer i).counting ∧ (last S P i).count = (S.outer i).count ∧ (last S P i).base = (S.outer i).base ∧ (last S P i).shift = (S.outer i).shift ∧ (last S P i).top = (S.outer i).top := by
  cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem laid_counts : let N := (laid S P i).inner; let M := (S.block i).inner; N.counting = M.counting ∧ N.count = M.count ∧ N.base = M.base := ⟨rfl, rfl, rfl⟩
attribute [local irreducible] middle chunked ending valueSum Norm.counting Norm.count Norm.base in
theorem marked (k : ok S P B) (hW : Based (data S P B) W) (hF : (Ten.body S).Format W.weights) (lay : ∀ i ≤ S.layers.size, (layer S P B i).Hold W)
    (hu : ∀ r ≤ t, ∀ c ≤ channel.top, W embedded [a, s, r, c] = u r c ∧ |u r c| ≤ (2 ^ (S.embedding - 1) : ℕ)) (H : Here B a s t e) (up : S.layers.all (0 < ·.v.top)) {q} (m : q ∈ sites S)
    (far : ∀ v ∈ (tally S o q).digits ++ (tally S o q).others, 4 ≤ v.name) : let y := (tally S o q).of (counts S q.1 W.weights u q.2 t); (markOn S q.1 (tally S o q) B q.2).val W e = y ∧ 0 ≤ y ∧ y ≤ (tally S o q).most := by
  have all := carried k hW hF lay hu H; have ok := (of_decide_eq_true k).1.1; have eq := stream_eq (of_decide_eq_true k).1.2.1
  obtain ⟨hi, hk, h0⟩ := sites_le m
  obtain ⟨i, j⟩ := q
  have go {x c} (h) := Tally.val_mark (W := W) (H := tally S o (i, j)) (P := Here B a s t) (x := x) (c := c) (fun _ => (·.ok)) (fun e p v m j hj => p.update v hj (far v m)) h H
  have lt {e} (p : Here B a s t e) : (radix (channels ++ [Ten.lane])).val e < Dims.width := channels_lt p.ok
  obtain _ | i := i
  · obtain rfl : j = 0 := h0 rfl
    exact go fun e p => Norm.rest_count (last_ok k hi) H ((lay 0 hi).of_all (.head _)) (fun c hc => (hu _ le_rfl c (Nat.le_sub_one_of_lt hc)).imp_right
      (·.trans (by have := of_decide_eq_true ok; exact_mod_cast Nat.pow_le_pow_right two_pos (show S.embedding - 1 ≤ 57 by omega)))) _ (lt p) _ _ ((bits_cell ..).trans (by rw [vals_append, p.token]; rfl))
  have l {R} (m) := (lay _ hi).of_all (R := R) (.tail _ (.tail _ m))
  rw [if_neg i.succ_ne_zero] at l
  have F := facts ok hF hi; have T := (told (numbers_based hW hi)).2; have oL := ((of_decide_eq_true k).2 i hi).1; have o' := of_decide_eq_true oL; have h := l (.tail _ (.tail _ (.tail _ (.head _))))
  have M := middle_forced k hi hW F (l (.head _)) (l (.tail _ (.head _))) (fun e he => (l (.tail _ (.tail _ (.head _))) e he).zero _ (.head _)) H (all i (Nat.le_of_succ_le hi))
  have md : midst S (i + 1) = middle S (longer S) (S.block (i + 1)) ((longer S).join (i + 1)) := by
    obtain ⟨G, h⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true k).1.2.1; funext w X; simp [midst, longer, h]
  have cs (j l) : counts S (i + 1) W.weights u j t l = let L := S.block (i + 1); let X := chunked S (longer S) W.weights u i; let w := W.weights (i + 1); let M := middle S (longer S) L ((longer S).join (i + 1)) w X t
      if j = 0 then (S.outer (i + 1)).count (S.code.bits + 3) (ending L w M) (l.headD 0) else if j = 1 then L.v.count (valueSum S L w X t l) else L.inner.count (L.code.bits + 3) M (l.headD 0) := by
    simp only [counts, eq, md, Nat.add_sub_cancel, i.succ_ne_zero, if_false]
  dsimp only; rw [funext (cs j)]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by dsimp only at hk; omega
  · have V : ∀ c < Dims.width, let y := ending (S.block (i + 1)) (W.weights (i + 1)) (middle S (longer S) (S.block (i + 1)) ((longer S).join (i + 1)) (W.weights (i + 1)) (chunked S (longer S) W.weights u i) t) c; W ⟨.cell, i + 1, source (i + 1)⟩ [a, s, t, c] = y ∧ |y| ≤ 2 ^ 57 := by
      have := block_forced oL hW T.1 T.2 (laid_facts F) h H M; rwa [laid_ending] at this
    have y := Norm.rest_count (last_ok k hi) H ((lay _ hi).of_all (.head _)) V
    simp only [last_counts] at y
    exact go fun e p => y _ (lt p) _ _ ((bits_cell ..).trans (by rw [vals_append, p.token]; rfl))
  · refine go fun e p => ⟨?_, (abs_differing ..).trans_eq (by simp [Ten.site, onEntries])⟩
    have x : (radix (entries.take 3)).val e ≤ hA.top ∧ e pA ≤ 1 ∧ (radix [⟨1, 129⟩, Ten.lane]).val e ≤ 63 := ⟨Nat.le_sub_one_of_lt (entries_lt p.ok), p.ok pA, Nat.le_of_lt_succ (radix_lt p.ok _)⟩
    have q := (p.update hA x.1).update cA x.2.2
    have X := all i (Nat.le_of_succ_le hi) t le_rfl; have b := before_less k hi
    have v := (val_sums (L := S.block (i + 1)) (X := chunked S (longer S) W.weights u i) k hW q X.2 fun c m => b ▸ (X.1.x c m).1).2.2
    rw [update_other (by simp), update_self, update_other (by simp), update_other (by simp), update_self] at v
    have le := F.value (X := chunked S (longer S) W.weights u i) (S.block_ok ok hi) t (fun c m => b ▸ (X.1.x c m).2) (entries_lt p.ok) (Nat.lt_succ_of_le x.2.1) (Nat.lt_succ_of_le x.2.2)
    have ix : vals e (tally S o (i + 1, 1)).ixs = [(radix (entries.take 3)).val e, e pA, (radix [⟨1, 129⟩, Ten.lane]).val e] := by simp [Ten.site, onEntries, Tally.ixs, Ix.val_on]
    have f := l (.head _)
    have z := ((f _ q.ok).of_all (.tail _ (.tail _ (.head _)))).zero _ (.tail _ (.tail _ (.tail _ (.head _))))
    rw [Ex.val_sub, v] at z; replace v := eq_of_small z (hW.small ..) (le.trans (by norm_num))
    rw [ix]; refine (keys_count o'.1.2.2.2.1 ?_ ((f _ q.ok).of_all (.tail _ (.head _))) (by rw [v]; exact le.trans (by norm_num)) ((bits_cell ..).trans ?_)).trans (congrArg _ v)
    · show 0 < (S.block (i + 1)).v.top; rw [Settings.block, Nat.add_sub_cancel, Array.getD, dif_pos (show i < _ from hi)]; exact of_decide_eq_true (Array.all_eq_true.1 up i hi)
    · rw [vals_append, p.token, ix, q.tok]; simp
  · have y := Norm.inner_count o'.2.1.1 H (h.of_all (.head _)) (h.of_all (.tail _ (.head _))) fun c m => (M c m).imp_right (·.trans o'.2.2.2.1)
    simp only [laid_counts] at y
    exact go fun e p => y _ (lt p) _ _ ((bits_cell ..).trans (by rw [vals_append, p.token]; rfl))
/-- **The marks are forced**. -/
theorem told_on (k : ok S P B) (c : limitedOn S o ticks word) : (limitsOn S o ticks word).Told (body S P) B := by
  obtain ⟨c1, c2, c3, c4⟩ := of_decide_eq_true c; have p : B.packed = false := (of_decide_eq_true k).1.2.2.1.2.2.1
  refine ⟨c1, fun L W u e n hA he based hF h hn hu => ?_⟩
  simp only [row_eq, Batch.start, Batch.first, p, Bool.false_eq_true, if_false, mul_zero, zero_add, Nat.sub_zero]
  intro ht j hj
  have each (q) (m : q ∈ (sites S).filter (word · = j)) := have m := (List.mem_filter.1 m).1; marked k (based.mono (List.subset_append_left ..)) hF
    (fun i hi => h.of_all (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)) (fun r m => hu r (m.trans_lt ht)) ⟨he, rfl, rfl, rfl⟩ c2 m (c3 q m)
  exact ⟨by simp only [limitsOn, Ex.val_total, List.map_map]; exact congrArg _ (List.map_congr_left fun q m => (each q m).1), List.sum_nonneg (List.forall_mem_map.2 fun q m => (each q m).2.1), (List.sum_le_sum fun q m => (each q m).2.2).trans_lt (c4 j hj)⟩
theorem told_limits (k : ok S P B) (c : limited S ticks word) : (limitsBy S ticks word).Told (body S P) B := told_on (o := fun q => (Ten.site S q.1 q.2).order) k c
/-- A word gains something on a row just if some entry's count isn't 0. After KL/TenClamped. -/
theorem clamped_on (all : ∀ q ∈ sites S, word q < ticks ∧ (tally S o q).digits.Nodup) (w u t) :
    (∃ k < ticks, (limitsOn S o ticks word).held w u k t ≠ 0) ↔ ∃ q ∈ sites S, ∃ e, Ok e ∧ counts S q.1 w u q.2 t (vals e (Ten.site S q.1 q.2).ixs) ≠ 0 := by
  have z (q) (m : q ∈ sites S) := Tally.of_zero (c := counts S q.1 w u q.2 t) (all q m).2 fun e _ => by
    unfold counts tally Ten.site; split_ifs; exacts [Norm.abs_count .., Norm.abs_count .., (abs_differing ..).trans_eq (by simp [onEntries]), Norm.abs_count ..]
  have pos (H : Tally) (c) : 0 ≤ H.of c := summed_rel (g := 0) (P := fun _ => True) (R := fun a _ => 0 ≤ a) (fun _ _ _ h => sum_nonneg fun j m => h j (mem_range.1 m)) (fun _ _ _ _ _ _ => trivial) (fun _ _ => sq_nonneg _) trivial
  refine ⟨fun ⟨k, _, h⟩ => by_contra fun n => h (List.sum_eq_zero (List.forall_mem_map.2 fun q m => have m := (List.mem_filter.1 m).1; (z q m).2 fun e p => by_contra fun x => n ⟨q, m, e, p, x⟩)), fun ⟨q, m, e, p, x⟩ => ⟨_, (all q m).1, fun h => x ((z q m).1 ?_ e p)⟩⟩
  exact List.all_zero_of_le_zero_le_of_sum_eq_zero (List.forall_mem_map.2 fun _ _ => pos ..) h (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true rfl⟩))
theorem clamped_iff (all : ∀ q ∈ sites S, word q < ticks ∧ (Ten.site S q.1 q.2).digits.Nodup) (w u t) :
    (∃ k < ticks, (limitsBy S ticks word).held w u k t ≠ 0) ↔ ∃ q ∈ sites S, ∃ e, Ok e ∧ counts S q.1 w u q.2 t (vals e (Ten.site S q.1 q.2).ixs) ≠ 0 := clamped_on (o := fun q => (Ten.site S q.1 q.2).order) all w u t
end KL.Every
