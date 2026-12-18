-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenLimits.lean: the marks of clamps under public settings. -/
import KL.TenForced
import KL.IntsLimits
import KL.SpecHalved
namespace KL.Ten
open Finset Function Spec Ints
open Nemotron (tok row row_eq update_other)
open Llama (pA cA Packed)
/-- What a clamp takes off y, in steps of the held bits. -/
def taken (y : ℤ) (low top : ℕ) : ℤ := y / 2 ^ low - held' y low top
/-- The bits of the excess from top - 1 on that differ from those of no excess, counted with a sign. -/
def Norm.count [Dims] (N : Norm) (b : ℕ) (V : ℕ → ℤ) (c : ℕ) : ℤ := let y := N.target / N.length V * V c / 2 ^ N.shift + 2 ^ (b - N.less - 1) + 2 ^ (2 - N.less); let low := b - N.less - N.top; let down := 1 - bit (held' y low N.top) (N.top - 1)
  if N.unsigned then ∑ j ∈ range (N.excess + 2 - N.top), (bit (taken y low N.top + (2 ^ (N.excess + 1) - 1) * down) (N.top - 1 + j) - down) else differing N.top N.excess (taken y low N.top)
def Norm.counting (N : Norm) (t : Cell) (top first : ℕ) : Ex :=
  if N.unsigned then .upTo (N.excess + 2 - N.top) fun j => t.plane (first + (N.top - 1 + j)) - (1 - t.plane (top + (N.top - 1))) else counted t first N.top N.excess
def Norm.base (N : Norm) : ℕ := (N.excess + (if N.unsigned then 2 else 1) - N.top) + 1
def Value.count (v : Value) (x : ℤ) : ℤ := differing v.top v.excess (taken (round x v.shift + 2 ^ (v.bits - 1)) (v.bits - v.top) v.top)
/-- Three axes for n entries. The last two have two each, where that divides. -/
def thirds (n name : ℕ) : List Var := let a := if n % 4 = 0 then 2 else 1; let b := if n % 2 = 0 then 2 else 1; [⟨n / (a * b) - 1, name⟩, ⟨a - 1, name + 1⟩, ⟨b - 1, name + 2⟩]
def channels [Dims] : List Var := let n := Dims.width / 64; let k := if n % 5 = 0 then 5 else if n % 3 = 0 then 3 else if n % 2 = 0 then 2 else 1; ⟨1, 120⟩ :: thirds (n / k) 121 ++ [⟨k - 1, 124⟩]
def entries [Dims] : List Var := thirds Dims.heads 126 ++ [pA, ⟨1, 129⟩]
def lane : Var := ⟨31, 125⟩
theorem thirds_volume {n k} (h : 0 < n) : volume (tops (thirds n k)) = n := by simp only [thirds, volume, tops, List.map, List.prod_cons, List.prod_nil]; split_ifs <;> omega
theorem channels_volume [Dims] : volume (tops (channels ++ [lane])) = Dims.width := by
  have := Dims.sizes.1; simp only [channels, thirds, lane, volume, tops, List.map, List.cons_append, List.nil_append, List.prod_cons, List.prod_nil]; split_ifs <;> omega
theorem channels_lt [Dims] {e} (h : Ok e) : (radix (channels ++ [lane])).val e < Dims.width := (radix_lt h _).trans_eq channels_volume
theorem entries_lt [Dims] {e} (h : Ok e) : (radix (entries.take 3)).val e < Dims.heads := (radix_lt h (thirds _ 126)).trans_eq (thirds_volume Dims.sizes.2.2.1.1)
/-- Untrusted. -/
def limitAxes [Dims] : List (Var × String) := (channels ++ [lane] ++ entries ++ [lane]).zip ["part", "d0", "d1", "d2", "d3", "d4", "head0", "head1", "head2", "pair", "c0", "c1"]
def onChannels [Dims] (width base : ℕ) : Tally := ⟨[channels ++ [lane]], laidOrder channels width 256, base⟩
/-- Slots of keys lie among the last axes, whose entries divide 32. -/
def onEntries [Dims] (width base : ℕ) : Tally := ⟨[entries.take 3, [pA], [⟨1, 129⟩, lane]], let k := (List.range 3).findIdx fun i => 32 % volume (tops (entries.drop i)) = 0; laidOrder (entries.drop k) width 256 ++ (entries.take k).reverse, base⟩
section
variable (S : Settings) (i : ℕ)
/-- The stream's rest, the keys and the inner table. -/
def site (k : ℕ) : Tally := let L := S.block i; let B : Batch := ⟨1, 1, 1, false⟩
  if k = 0 then onChannels ((S.outer i).rest B i (S.code.bits + 3) "").width (S.outer i).base else if k = 1 then onEntries (keyTable S L B i).width (L.v.excess + 1 - L.v.top + 1) else onChannels (innerTable L B i).width L.inner.base
def mark (B : Batch) (k : ℕ) : Ex := let L := S.block i; let H := site S i k; let t key := cell i key (B.token ++ H.ixs); let N := S.outer i; let n := L.code.bits + 3 - L.inner.less
  H.mark (if k = 0 then N.counting (t "stream/rest") N.shift (N.shift + N.top) else if k = 1 then counted (t "keys") (L.k.shift + L.v.shift + L.v.bits) L.v.top L.v.excess
    else L.inner.counting (t "inner") (L.inner.shift + (n - L.inner.top)) (L.inner.shift + n))
def counts (w : Tensors) (u : ℕ → ℕ → ℤ) (k t : ℕ) (l : List ℕ) : ℤ := let L := S.block i; let X := stream S w u (i - 1); let M := middle S L (w i) X t
  if k = 0 then (S.outer i).count (S.code.bits + 3) (if i = 0 then u t else ending L (w i) M) (l.headD 0) else if k = 1 then L.v.count (valueSum S L (w i) X t l) else L.inner.count (L.code.bits + 3) M (l.headD 0)
def sites : List (ℕ × ℕ) := (0, 0) :: (List.range S.layers.size).flatMap fun i => [(i + 1, 0), (i + 1, 1), (i + 1, 2)]
/-- The word that takes a site's mark: with a tick a layer (functions/ints/small.py), or else with four. -/
def wordOf (small : Bool) (q : ℕ × ℕ) : ℕ := if small then if q.2 = 0 then q.1 - 1 else q.1 + 1 else if q.2 = 2 then 2 * q.1 else 2 * q.1 - 1
variable (ticks : ℕ) (word : ℕ × ℕ → ℕ)
def limitsBy : Limits where
  ticks := ticks
  marks B k := .total (((sites S).filter (word · = k)).map fun q => mark S q.1 B q.2)
  held w u k t := (((sites S).filter (word · = k)).map fun q => (site S q.1 q.2).of (counts S q.1 w u q.2 t)).sum
def limited : Bool := ticks ≤ 256 ∧ S.layers.all (0 < ·.v.top) ∧ (∀ q ∈ sites S, ∀ v ∈ (site S q.1 q.2).digits ++ (site S q.1 q.2).others, 4 ≤ v.name) ∧ ∀ k < ticks, (((sites S).filter (word · = k)).map fun q => (site S q.1 q.2).most).sum < 2 ^ 107
def limits (small : Bool) : Limits := limitsBy S (if small then S.layers.size + 2 else 2 * S.layers.size + 1) (wordOf small)
end
variable {W : World} {e : Env} {B : Batch} {a s t i n : ℕ} {N : Norm} {S : Settings}
theorem taken_eq {y l T E : ℤ} {low top} (hl : 0 ≤ l ∧ l < 2 ^ low) (hT : T = max 0 (min (T + E) (2 ^ top - 1))) (h : y = l + 2 ^ low * (T + E)) : T = held' y low top ∧ E = taken y low top := by
  rw [taken, held', (floor_eq h hl.1 hl.2).1, ← hT]; exact ⟨rfl, by ring⟩
theorem Norm.val_counting [Dims] {x : Cell} {w top first b V c} (h : Bits (x.bits W e) w) (hw : 0 < N.top ∧ top + N.top ≤ w ∧ first + (N.excess + 1) ≤ w) {y low}
    (hy : y = N.target / N.length V * V c / 2 ^ N.shift + 2 ^ (b - N.less - 1) + 2 ^ (2 - N.less)) (hl : low = b - N.less - N.top)
    (T : spell (x.bits W e) top N.top = held' y low N.top ∧ N.extra (x.bits W e) top first = taken y low N.top) : (N.counting x top first).val W e = N.count b V c ∧ |N.count b V c| ≤ N.base - 1 := by
  rw [counting, count, ← hy, ← hl, ← T.1, ← T.2, ← h.bit_spell (k := N.top - 1) (by omega) hw.2.1, base, extra]; push_cast; rw [add_sub_cancel_right]
  split_ifs; swap; · exact ⟨val_counted h hw.2.2 hw.1, abs_differing ..⟩
  simp only [Ex.val_upTo, Ex.val_sub, Cell.val_plane, Ex.val_one, sub_add_cancel]
  have u := h (top + (N.top - 1)) (by omega)
  exact ⟨sum_congr rfl fun j m => by rw [← h.bit_spell (by have := mem_range.1 m; omega) hw.2.2], (abs_sum_le (A := 1) fun j _ => by have := bit_bits (spell (x.bits W e) first (N.excess + 1)) _ _ (Nat.lt_succ_self (N.top - 1 + j)); rw [abs_le]; omega).trans_eq (mul_one _)⟩
theorem shifted {Z low X g : ℤ} {k} (hl : 0 ≤ low ∧ low < 2 ^ N.shift) (h : low + 2 ^ N.shift * (X - 2 ^ k - g) = Z) : Z / 2 ^ N.shift + 2 ^ k + g = X := by rw [(floor_eq h.symm hl.1 hl.2).1]; ring
theorem Norm.rest_count [Dims] (ok : N.ok n) (H : Here B a s t e) {key} (h : (N.outer B i n key).Hold W) {V : ℕ → ℤ} (hV : ∀ c < Dims.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 57) :
    ∀ c < Dims.width, ∀ (x : Cell) e', x.bits W e' = planes W ⟨.cell, i, "stream/rest"⟩ [a, s, t, c] → (N.counting x N.shift (N.shift + N.top)).val W e' = N.count n V c ∧ |N.count n V c| ≤ N.base - 1 := by
  have sz := of_decide_eq_true ok
  have entry (c) (hc : c < Dims.width) : ∃ Z, (prime ∣ spell (planes W ⟨.cell, i, "outer" ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z ∧ |Z| ≤ 2 ^ 78) ∧ (Z = N.target / N.length V * V c → ∀ (x : Cell) e', x.bits W e' = planes W ⟨.cell, i, "stream/rest"⟩ [a, s, t, c] →
      (N.counting x N.shift (N.shift + N.top)).val W e' = N.count n V c ∧ |N.count n V c| ≤ N.base - 1) := by
    have H := H.update channel (i := c) (by simp; omega)
    have h3 := (h _ H.ok).of_all (.tail _ (.tail _ (.head _)))
    have b := h3.bitsOf (.head _)
    have y : Zero _ W _ := h3.zero
    obtain ⟨r, z⟩ := tab_at ((h _ H.ok).of_all (.tail _ (.head _)))
    have T := N.clamps_top r (zero_append.1 z).1
    values [Norm.times, Norm.scale, Norm.stream, H.tok, (hV c hc).1, Norm.val_past] at b y r z T
    have := b.spell (n - N.less - N.top) N.top
    have := r.spell N.shift N.top
    have := two_pow_le (n := N.top) (m := 14) (by omega)
    have top := sub_eq_zero.1 (zero_of_le y.2.2.2.2 (by omega) (by omega))
    have T' := T; rw [top, ← zero_add (n - N.less - N.top)] at T'
    have split := spell_add (b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, c]) (first := 0) (n - N.less - N.top) N.top
    rw [Nat.sub_add_cancel (by omega), zero_add, ← top] at split
    refine ⟨_, ⟨?_, (N.laid (by omega) b (f := 0) (by omega) (half_range N.less) (r.spell 0 N.shift) (N.abs_over r) T' rfl).1⟩, fun k x e' u => val_counting (u ▸ r) (by omega) rfl rfl (u ▸ taken_eq (b.spell 0 (n - N.less - N.top)) T ?_)⟩
    · convert z.2 using 1; rw [split]; ring
    · rw [← k, shifted (r.spell 0 N.shift) rfl, split]; ring
  choose! Z hZ using entry
  exact fun c m => (hZ c m).2 ((N.words_forced ok H ((h _ H.ok).of_all (.head _)) hV fun c m => (hZ c m).1).2 c m)
theorem Norm.inner_count [Dims] (ok : N.ok n) (H : Here B a s t e) {share} (h1 : (N.words B i "inner" "middle" 0).Hold W) (h : (N.inner B i n share).own.Hold W) {V : ℕ → ℤ} (hV : ∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 57) :
    ∀ c < Dims.width, ∀ (x : Cell) e', x.bits W e' = planes W ⟨.cell, i, "inner"⟩ [a, s, t, c] → (N.counting x (N.shift + (n - N.less - N.top)) (N.shift + (n - N.less))).val W e' = N.count n V c ∧ |N.count n V c| ≤ N.base - 1 := by
  have sz := of_decide_eq_true ok
  have entry (c) (hc : c < Dims.width) : ∃ Z, (prime ∣ spell (planes W ⟨.cell, i, "inner" ++ "/scale"⟩ [a, s, t]) 0 N.m * V c - Z ∧ |Z| ≤ 2 ^ 78) ∧ (Z = N.target / N.length V * V c → ∀ (x : Cell) e', x.bits W e' = planes W ⟨.cell, i, "inner"⟩ [a, s, t, c] →
      (N.counting x (N.shift + (n - N.less - N.top)) (N.shift + (n - N.less))).val W e' = N.count n V c ∧ |N.count n V c| ≤ N.base - 1) := by
    have H := H.update channel (i := c) (by simp; omega)
    obtain ⟨r, z⟩ := tab_at (h _ H.ok)
    have T := N.clamps_top r (zero_append.1 z).1
    values [Norm.times, Norm.scale, H.tok, (hV c hc).1, Norm.val_past] at r z T
    have split := spell_add (b := planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) (first := N.shift) (n - N.less - N.top) N.top
    rw [Nat.sub_add_cancel (by omega)] at split
    refine ⟨_, ⟨z.2.1, (N.laid (by omega) r (f := N.shift) (by omega) (half_range N.less) (r.spell 0 N.shift) (N.abs_over r) T rfl).1⟩, fun k x e' u => val_counting (u ▸ r) (by omega) rfl rfl (u ▸ taken_eq (r.spell N.shift (n - N.less - N.top)) T ?_)⟩
    rw [← k, shifted (r.spell 0 N.shift) rfl, split]; ring
  choose! Z hZ using entry
  exact fun c m => (hZ c m).2 ((N.words_forced ok H (h1 _ H.ok) hV fun c m => (hZ c m).1).2 c m)
theorem keys_count {v : Value} (ok : v.ok) (up : 0 < v.top) {K y x} (h : (keys B i K n v y x).own.At W e) (hv : |x.val W e| ≤ 2 ^ 126) {c : Cell} {e'} (u : c.bits W e' = planes W ⟨.cell, i, "keys"⟩ (vals e (tok B K))) :
    (counted c (n + v.shift + v.bits) v.top v.excess).val W e' = v.count (x.val W e) := by
  obtain ⟨r, Z, z, z', k, q⟩ := keys_laid ok h rfl
  rw [abs_le] at hv z'
  rw [sub_eq_zero.1 (zero_of_le z (by omega) (by omega)), val_counted (u ▸ r) (by omega) up, u, Value.count, taken, Ints.round, (floor_eq q (r.spell n v.shift).1 (r.spell n v.shift).2).1, sub_add_cancel]
  rw [Value.code, Ints.round, (floor_eq q (r.spell n v.shift).1 (r.spell n v.shift).2).1, sub_add_cancel, clamp, ← held'] at k
  generalize hy : _ + _ * signed _ _ _ = Y at k ⊢
  refine congrArg _ (mul_left_cancel₀ (two_pow_pos (v.bits - v.top)).ne' ?_)
  have := Int.mul_ediv_add_emod Y (2 ^ (v.bits - v.top)); rw [← signed]; linarith
theorem marked (ok : S.ok) (hB : B.broad) {L o τ} {u : ℕ → ℕ → ℤ} (hW : Based ((body S).data B) W) (hL : Lays B L W) (hF : (body S).Format W.weights) (lay : ∀ i ≤ S.layers.size, (@layer S B i B.reach).Hold W) (hn : n ≤ 32 * B.spans)
    (hu : ∀ t < n, ∀ c ≤ channel.top, W embedded [a, s, t, c] = u t c ∧ |u t c| ≤ (2 ^ (S.embedding - 1) : ℕ)) (H : Here B a s (o + τ) e) (ht : o + τ < n) (st : B.start L a s (o + τ) = o) (up : S.layers.all (0 < ·.v.top)) {q} (m : q ∈ sites S)
    (far : ∀ v ∈ (site S q.1 q.2).digits ++ (site S q.1 q.2).others, 4 ≤ v.name) : let y := (site S q.1 q.2).of (counts S q.1 W.weights (u <| o + ·) q.2 τ); (mark S q.1 B q.2).val W e = y ∧ 0 ≤ y ∧ y ≤ (site S q.1 q.2).most := by
  have all := carried ok hB hW hL hF lay hn hu H ht st
  obtain ⟨i, k⟩ := q
  obtain ⟨hi, hk, h0⟩ : i ≤ S.layers.size ∧ k < 3 ∧ (i = 0 → k = 0) := by simp only [sites, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false] at m; obtain m | ⟨_, _, m⟩ := m <;> omega
  have go {x c} (h) := Tally.val_mark (W := W) (H := site S i k) (P := Here B a s (o + τ)) (x := x) (c := c) (fun _ => (·.ok)) (fun e p v m j hj => p.update v hj (far v m)) h H
  have lt {e} (p : Here B a s (o + τ) e) : (radix (channels ++ [lane])).val e < Dims.width := channels_lt p.ok
  have own := all i hi τ le_rfl
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact go fun e p => Norm.rest_count (S.outer_ok ok hi) H ((lay i hi).of_all (.head _)) own.2.1 _ (lt p) _ _ ((bits_cell ..).trans (by rw [vals_append, p.token]; rfl))
  all_goals
    obtain _ | i := i; · omega
    have k := S.block_ok ok hi; have k' := of_decide_eq_true k
    have l {R} (m) := (lay _ hi).of_all (R := R) (.tail _ (.tail _ m))
    rw [if_neg i.succ_ne_zero] at l
  · refine go fun e p => ⟨?_, (abs_differing ..).trans_eq (by simp [site, onEntries])⟩
    have x : (radix (entries.take 3)).val e ≤ hA.top ∧ e pA ≤ 1 ∧ (radix [⟨1, 129⟩, lane]).val e ≤ 63 := ⟨Nat.le_sub_one_of_lt (entries_lt p.ok), p.ok pA, Nat.le_of_lt_succ (radix_lt p.ok _)⟩
    have q := (p.update hA x.1).update cA x.2.2
    letI := B.reach; have P : Packed B L W a s (o + τ) τ := ⟨hB.tiled, hL, by rw [st, Nat.add_sub_cancel_left]⟩
    have X := (all i (by omega) τ le_rfl).1; have b := ((of_decide_eq_true ok).2.2.2.2.2.2 i hi).2
    have v := val_value (L := S.block (i + 1)) (i := i + 1) (X := stream S W.weights (u <| o + ·) i) P q (by
      values [openedOf, (P.vals q).1, (P.vals q).2.1, show (sumsOf S B (i + 1) "v" [hA, pA, cA]).val W _ = _ from val_line q (by simp) X.2, opened]; split_ifs <;> simp [sums]) fun c m => b ▸ (X.1.x c m).1
    rw [update_other (by simp), update_self, update_other (by simp), update_other (by simp), update_self] at v
    have le := (facts ok hF hi).value (X := stream S W.weights (u <| o + ·) i) k τ (fun c m => b ▸ (X.1.x c m).2) (entries_lt p.ok) (Nat.lt_succ_of_le x.2.1) (Nat.lt_succ_of_le x.2.2)
    have ix : vals e (site S (i + 1) 1).ixs = [(radix (entries.take 3)).val e, e pA, (radix [⟨1, 129⟩, lane]).val e] := by simp [site, onEntries, Tally.ixs, Ix.val_on]
    rw [ix]; refine (keys_count k'.1.2.2.2.1 ?_ ((l (.head _) _ q.ok).of_all (.tail _ (.head _))) (by rw [v]; exact le.trans (by norm_num)) ((bits_cell ..).trans ?_)).trans (congrArg _ v)
    · rw [Settings.block, Nat.add_sub_cancel, Array.getD, dif_pos (show i < _ from hi)]; exact of_decide_eq_true (Array.all_eq_true.1 up i hi)
    · rw [vals_append, p.token, ix, q.tok]; simp
  · have h := l (.tail _ (.tail _ (.tail _ (.head _))))
    exact go fun e p => Norm.inner_count k'.2.1.1 H (h.of_all (.head _)) (h.of_all (.tail _ (.head _))) (fun c m => (own.2.2 i.succ_ne_zero c m).imp_right (·.trans k'.2.2.2.1)) _ (lt p) _ _ ((bits_cell ..).trans (by rw [vals_append, p.token]; rfl))
/-- **The marks are forced**, however the words share them. -/
theorem told_limits (ok : S.ok) (hB : B.broad) {ticks word} (c : limited S ticks word) : (limitsBy S ticks word).Told (body S) B := by
  obtain ⟨c1, c2, c3, c4⟩ := of_decide_eq_true c
  refine ⟨c1, fun L W u e n hA he based hF h hn hu => ?_⟩
  rw [row_eq]
  intro t o v ht k hk
  obtain ⟨τ, hτ⟩ : ∃ τ, t = o + τ := Nat.exists_eq_add_of_le start_le
  have H : Here B (e B.card) (e B.slot) t e := ⟨he, rfl, rfl, rfl⟩
  have each (q) (m : q ∈ (sites S).filter (word · = k)) := have m := (List.mem_filter.1 m).1; marked ok hB (based.mono (List.subset_append_left ..)) ⟨based.mono (List.subset_append_right ..), hA⟩ hF
    (fun i hi => h.of_all (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)) hn hu (hτ ▸ H) (hτ ▸ ht) (hτ ▸ rfl) c2 m (c3 q m)
  rw [show t - o = τ by omega]
  exact ⟨by simp only [limitsBy, Ex.val_total, List.map_map]; exact congrArg _ (List.map_congr_left fun q m => (each q m).1), List.sum_nonneg (List.forall_mem_map.2 fun q m => (each q m).2.1), (List.sum_le_sum fun q m => (each q m).2.2).trans_lt (c4 k hk)⟩
end KL.Ten
