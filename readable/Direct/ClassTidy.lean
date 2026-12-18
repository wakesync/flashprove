-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layout's lines, in the text's words. -/
import Direct.ClassSeen
import Direct.NeatWords
import Lots.SurveyLines
noncomputable section
namespace Readable.Menu
open Direct List
open Finset (sum_congr prod_congr)
open KL.Lots (Live Yard Rule box)
variable [Setting] {w : Wording} {u : Direct.Values} {T : Tree} {x : Area} {sets : String → Option Values}
local notation "p" => Setting.parameters
/-- Words that aren't bits keep their ranges. -/
def WordsRanged : Prop := ∀ q ∈ tested p, rangeOf q.1 ≠ (0, 1) → ∀ i < q.2.2, Once.Among (rangeOf q.1).1 (rangeOf q.1).2 (wordOf q.1 i)
/-- A label's bits past the tensor's don't count. -/
theorem holds_own (pad : x.Padded) (pos : 0 < x.tile) (one : (x.tensors.map (·.2)).Nodup) {bits n t} (m : (bits, n) ∈ x.tensors) (lt : t < x.tiles) (y) :
    x.holds x.bits n y t = x.holds bits n (y % 2 ^ (bits - x.tile)) t := by
  obtain ⟨i, hi, e⟩ := getElem_of_mem m
  have idx : (x.tensors.map (·.2)).idxOf n = i := by have := one.idxOf_getElem i (by simpa); rwa [getElem_map, e] at this
  have := pad pos ((bits, n), i) (mem_zipIdx_iff_getElem?.2 (by simp [hi, e])) t lt
  have le : bits - x.tile ≤ x.bits - x.tile := Nat.sub_le_sub_right (Wording.bits_le m) _
  simp only [Area.holds, idx] at this ⊢; generalize x.bits - x.tile = k at *
  induction k, le using Nat.le_induction with
  | base => exact congrArg _ (prod_congr rfl fun b h => by
      rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 h), Bool.true_and])
  | succ k le ih => rw [Finset.prod_range_succ, mul_comm _ (x.digit ..), ← mul_assoc, this k k.lt_succ_self le _ (Nat.mod_lt _ two_pos), ih fun b h => this b (by omega)]
theorem counted_iff (pad : x.Padded) (pos : 0 < x.tile) (one : (x.tensors.map (·.2)).Nodup) (on : x.tensors = (T.on x).map (.map (·.bits) id)) :
    x.Counted T ↔ ∀ q ∈ T.on x, ∀ y < 2 ^ (q.1.bits - x.tile), ∑ t ∈ .range x.tiles, x.holds q.1.bits q.2 y t = liveTiles.V q.1 [y] := by
  refine forall₂_congr fun q m => ?_
  have k : (q.1.bits, q.2) ∈ x.tensors := on ▸ mem_map_of_mem (f := Prod.map _ id) m
  simp only [of_decide_eq_true (mem_filter.1 m).2, fun y => sum_congr rfl fun t h => holds_own pad pos one k (Finset.mem_range.1 h) y]
  exact ⟨fun h y l => Nat.mod_eq_of_lt l ▸ h y (l.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (Wording.bits_le k) _))),
    fun h y _ => h _ (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
namespace Wording
section
omit [Setting]
theorem box_eq : ∀ ns (f : Direct.Values), box ns f = overAll ns f
  | [], _ => rfl | _ :: ns, _ => sum_congr rfl fun _ _ => box_eq ns _
theorem getD_le {is ns} (h : InBox is ns) (j) : is.getD j 0 ≤ ns.getD j 0 - 1 := by
  induction h generalizing j with
  | nil => rfl
  | cons a _ ih => cases j; exacts [Nat.le_pred_of_lt a, ih _]
theorem numbered {α} {l : List α} {P : α → Prop} : (∀ a ∈ l, P a) ↔ ∀ q ∈ l.zipIdx, P q.1 := by rw [← forall_mem_map (f := Prod.fst), zipIdx_map_fst]
theorem idem {a : Direct.F} : IsIdempotentElem a ↔ Bit a := IsIdempotentElem.iff_eq_zero_or_one
theorem sum_mapIdx {α} [Inhabited α] (f : ℕ → α → Direct.F) (l : List α) : (l.mapIdx f).sum = ∑ i ∈ .range l.length, f i l[i]! := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [mapIdx_cons, sum_cons, ih, length_cons, Finset.sum_range_succ', add_comm]; rfl
end
theorem digits_weights {is ns} (h : InBox is ns) (f : ℕ → ℕ) (le : ∀ n, n ≤ f n) :
    (zipWith (·.1 * ·) (((ns.map f).tails.tail.map prod).zip ns) is).sum = digits.V (is.zip (ns.map f)) := by
  induction h with
  | nil => rfl
  | @cons _ _ _ l _ h ih =>
    rw [map_cons, digitsV_cons _ _ (forall₂_map_right_iff.2 (h.imp fun _ _ a => a.trans_le (le _))), ← ih]; cases l <;> rfl
theorem live_eq (y : Tiled) (n) : liveTiles.V y [n] = overAll ((spans y).map fun q => ceilDiv q.1.size q.2.2) fun is =>
    (if n = ((spans y).zipWith (fun q i => 2 ^ (q.2.1 - y.tile) * i) is).sum then 1 else 0) *
      (((spans y).zip is).flatMap fun q => q.1.1.masks.map (maskValue ·.words (q.1.2.2 * q.2))).prod := by
  simp only [spans, map_map, zipWith_map_left, zip_map_left, flatMap_map]; rfl
variable (s : w.Seated u)
include s
theorem Seated.live {y : Tiled} (h : ∀ q ∈ spans y, ∀ m ∈ q.1.masks, stays w.share m.words (q.2.2 * (ceilDiv q.1.size q.2.2 - 1))) (n) :
    (live y).sum w.row u (if n = · then 1 else 0) = liveTiles.V y [n] := by
  rw [live_eq, Live.sum, box_eq, Wording.live, map_map]; generalize spans y = l at h
  refine overAll_congr fun is b => ?_
  have z : l.zip is = l.zipIdx.map fun q => (q.1, is.getD q.2 0) := ext_getElem (by simpa using b.length_eq.ge) fun j a _ => by
    simp at a; simp [a]
  rw [mul_comm, zipWith_map_left, zero_add, z, flatMap_map, map_flatMap]
  refine congrArg (_ * prod ·) (flatMap_congr fun q k => map_map.trans (map_congr_left fun m a => ?_))
  have := getD_le b q.2; rw [getD_eq_getElem?_getD (l := map ..), getElem?_map, mem_zipIdx_iff_getElem?.1 k] at this
  rw [s.mask (h _ (fst_mem_of_mem_zipIdx k) m a) (Nat.mul_le_mul_left _ this), ← mul_assoc]; rfl
theorem Seated.book {y : Paged} (f : w.formFits p y) (room : w.room y.name (y.pages * y.bits * 2)) : (w.book y).Holds w.row u ↔
    (∀ i < y.pages * y.bits, wordOf y.name (2 * i) + wordOf y.name (2 * i + 1) - 1 = 0) ∧ y.Counted := by
  have all g : ((w.book y).members.map (·.sum w.row u g)).sum = Paged.live.V y g := congrArg _ <| map_map.trans <| map_congr_left fun z m => by
    have e : (((z.2.bounds.map (2 ^ log2 ·)).tails.tail.map prod).zip z.2.bounds).map (·.2) = z.2.bounds := map_snd_zip (by simp)
    refine (box_eq ..).trans (e ▸ overAll_congr fun is b => congrArg₂ _ (congrArg _ (map_map.trans (map_congr_left fun k a => ?_)))
      (congrArg (g <| _ + ·) (digits_weights b _ (Nat.le_pow_clog one_lt_two))))
    exact (s.mask ((of_decide_eq_true f).2 z m k a) (getD_le b _)).symm
  refine Iff.trans ⟨fun h => And.intro h.1 h.2, fun h => ⟨h.1, h.2⟩⟩ (and_congr (forall₂_congr fun i (l : i < y.pages * y.bits) => ?_) (forall₂_congr fun a _ => ?_))
  · rw [s.word room (by omega), s.word room (by omega), sub_eq_zero]; rfl
  rw [all, all]; dsimp only [Wording.book]; rw [sum_congr rfl (g := (y.labelIs · a)) fun t h => prod_congr rfl fun b k => (s.word room (by
    have := two (Finset.mem_range.1 h) (Finset.mem_range.1 k); rw [mul_comm y.pages]; omega)).symm]
  simp only [eq_comm (a := a)]
/-- The sets on one area. -/
def Ranged (T : Tree) (sets : String → Option Values) (u : Direct.Values) (x : Area) : Prop := ∀ q ∈ (T.on x).zipIdx, ∀ own ∈ setOf sets q.1.1,
  ∀ t < x.tiles, x.mark q.2 t = 1 → ∀ card < (p).cards, ∀ e < 512 * 2 ^ x.tile, Once.Among own.least own.most (x.inTile T u card t e)
theorem Seated.yard (f : w.areaFits T x) (pos : 0 < x.tile) : (w.yard sets T x).Holds w.row u ↔ x.Labelled ∧ x.Counted T ∧ Ranged T sets u x := by
  have ⟨_, _, on, ⟨one, few, _⟩, a⟩ := of_decide_eq_true f; rw [if_neg pos.ne'] at a
  have len : (w.yard sets T x).shapes.length = x.tensors.length := by rw [on]; exact (length_map _).trans (length_map _).symm
  have tl : (w.yard sets T x).tiles = x.tiles := (tiles_eq f).2
  have L {t} (lt : t < x.tiles) : (∀ n < x.tensors.length, (w.yard sets T x).hotAt w.row u n t = x.hot n t) ∧
    ∀ b < x.bits - x.tile, ∀ e < 2, (w.yard sets T x).digit w.row u b e t = x.digit b e t := s.labels f pos.ne' lt
  have each {P : ℕ → _ → Prop} : (∀ n z, (w.yard sets T x).shapes[n]? = some z → P n z) ↔ ∀ q ∈ (T.on x).zipIdx,
      P q.2 (q.1.1.bits - x.tile, Wording.live q.1.1, (setOf sets q.1.1).map fun r => (r.least, r.most)) := by
    simp only [Wording.yard, getElem?_map, Option.map_eq_some_iff, mem_zipIdx_iff_getElem?]
    exact ⟨fun h q m => h _ _ ⟨_, m, rfl⟩, fun h n _ ⟨q, m, e⟩ => e ▸ h (q, n) m⟩
  have idx q (m : q ∈ (T.on x).zipIdx) : q.2 < x.tensors.length ∧ (x.tensors.map (·.2)).idxOf q.1.2 = q.2 := by
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 m)
    have := one.idxOf_getElem q.2 (by simpa [on]); exact ⟨by simpa [on], by simpa [on, e] using this⟩
  refine Iff.trans ⟨fun h => And.intro (And.intro h.1 (And.intro h.2 (And.intro h.3 h.4))) (And.intro h.5 h.6),
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1, h.2.2⟩⟩ (Iff.trans (and_congr_left' ?_) (and_congr_right fun l => and_congr ?_ ?_))
  · simp only [← forall_and, tl, len, idem]
    refine forall₂_congr fun t lt => and_congr (forall₂_congr fun n h => by rw [(L lt).1 n h]) (and_congr
      (by rw [sum_congr rfl fun n h => (L lt).1 n (Finset.mem_range.1 h)]) (forall₂_congr fun b (h : b < x.bits - x.tile) => and_congr
        (forall₂_congr fun e k => by rw [(L lt).2 b h e k]) ?_))
    rw [(L lt).2 b h 0 two_pos, (L lt).2 b h 1 one_lt_two, Finset.sum_filter, ← sum_mapIdx (fun n (z : ℕ × ℕ) => if b < z.1 - x.tile then x.hot n t else 0)]
    congr! 3; exact ext_getElem (by simpa using len) fun n h k => by simp at k; simp [(L lt).1 n k]; simp [Wording.yard, on]
  · rw [each, counted_iff (l.padded (few.trans (by decide))) pos one on, numbered (l := T.on x)]
    refine forall₄_congr fun q m y _ => ?_
    have k : (q.1.1.bits, q.1.2) ∈ x.tensors := on ▸ mem_map_of_mem (f := Prod.map _ id) (fst_mem_of_mem_zipIdx m)
    rw [s.live (a.2 _ (fst_mem_of_mem_zipIdx m)).2, tl, ← (idx q m).2]
    exact Eq.congr_left (sum_congr rfl fun t h => s.holds f pos.ne' (Finset.mem_range.1 h) (mem_map_of_mem k) (bits_le k))
  rw [each, tl]; refine forall₂_congr fun q m => ?_
  cases setOf sets q.1.1; · simp
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', s.cards]
  refine forall₂_congr fun t lt => imp_congr (by rw [(L lt).1 _ (idx q m).1, Area.mark, if_pos pos]) (forall₂_congr fun card _ => ?_)
  simp only [Area.inTile, Tiles.cell, s.cards, Yard.cell, show (w.yard sets T x).high = _ from (tiles_eq f).1]
  exact ⟨fun h e k => h _ (Nat.div_lt_of_lt_mul k) _ (Nat.mod_lt _ (by decide)), fun h low a e b => by
    have := h _ (two a b); rwa [Nat.mul_add_mod, Nat.mul_add_div (by decide), Nat.mod_eq_of_lt b, Nat.div_eq_of_lt b] at this⟩
theorem Seated.places (f : w.areaFits T x) (z : x.tile = 0) : (∀ r ∈ placeRules sets T x, r.Holds w.row u) ↔ Ranged T sets u x := by
  have ⟨pl, _, on, _, a⟩ := of_decide_eq_true f; rw [if_pos z] at a
  rw [placeRules, if_neg (· z), forall_mem_flatMap, numbered]
  refine forall₂_congr fun q m => forall_mem_map.trans (forall_congr' fun r => imp_congr Option.mem_toList ?_)
  have e : x.tensors[q.2]! = (q.1.1.bits, q.1.2) := by simp [on, mem_zipIdx_iff_getElem?.1 m, Prod.map]
  have := a.2 _ (fst_mem_of_mem_zipIdx m)
  simp only [Rule.Holds, Area.mark, Area.inTile, Tiles.cell, Area.tiles, z, e, s.cards, a.1, pl, gt_iff_lt, lt_irrefl, if_false, pow_zero, Nat.div_one, one_mul, mul_one]
  generalize Option.get! (α := ℕ) _ = c at *
  refine ⟨fun h t lt k card b e d => ?_, fun h card b i k e d => ?_⟩
  · obtain ⟨i, l, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero (k ▸ one_ne_zero); obtain rfl := (ite_ne_right_iff.1 k).1
    rw [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt d, Nat.div_eq_of_lt d]; exact h _ b _ (Finset.mem_range.1 l) _ d
  have lt : c + i < 2 ^ 16 := by omega
  have := h _ lt (by simp [k]) _ b _ d
  rwa [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt d, Nat.div_eq_of_lt d] at this
omit s [Setting] in
theorem rules_at {c n row : ℕ} {ρ : ℤ × ℤ} {P : Prop} [Decidable P] {x : ℕ → Direct.F} (e : ∀ i < n, x i = u [c + i, row]) :
    (∀ z ∈ (if ρ = (0, 1) then Rule.bits c n else .range c n ρ.1 ρ.2) :: if P then [.first c n, .after c (n - 1)] else [], z.Holds row u) ↔
    ((ρ = (0, 1) → ∀ i < n, Bit (x i)) ∧ (ρ ≠ (0, 1) → ∀ i < n, Once.Among ρ.1 ρ.2 (x i))) ∧
    (P → (∀ i < n, x i * x 0 - x i = 0) ∧ ∀ i < n - 1, x (1 + i) * x i - x (1 + i) = 0) := by
  refine forall_mem_cons.trans (and_congr ?_ ?_) <;> split_ifs with h
  · simp only [h, ne_eq, not_true, false_imp_iff, true_imp_iff, and_true]; exact forall₂_congr fun i l => by rw [e i l, idem]
  · simp only [h, ne_eq, not_false_eq_true, false_imp_iff, true_imp_iff, true_and]; exact forall₂_congr fun i l => by rw [e i l]; rfl
  · rw [imp_iff_right h, forall_mem_cons, forall_mem_singleton]
    exact and_congr (forall₂_congr fun i l => by rw [e i l, e 0 (by omega), sub_eq_zero]; rfl)
      (forall₂_congr fun i l => by rw [e (1 + i) (by omega), e i (by omega), sub_eq_zero, add_assoc])
  · exact iff_of_true nofun (absurd · h)
theorem Seated.rules {q : String × ℕ × ℕ} (r : w.room q.1 q.2.2) : let x := wordOf q.1; (∀ z ∈ w.wordRules q, z.Holds w.row u) ↔
    ((rangeOf q.1 = (0, 1) → ∀ i < q.2.2, Bit (x i)) ∧ (rangeOf q.1 ≠ (0, 1) → ∀ i < q.2.2, Once.Among (rangeOf q.1).1 (rangeOf q.1).2 (x i))) ∧
    (q.1.startsWith "mask/" ∧ q.2.2 > 1 → (∀ i < q.2.2, x i * x 0 - x i = 0) ∧ ∀ i < q.2.2 - 1, x (1 + i) * x i - x (1 + i) = 0) :=
  rules_at fun _ => s.word r
variable {trees within} (f : w.Fits p trees within)
omit s [Setting] in
theorem masked {P} : (w.survey sets P trees within).Masked := forall_mem_map.2 fun q m => by
  obtain ⟨m, k⟩ := mem_filter.1 m; have r : rangeOf q.1 = _ := if_pos (.inl k)
  have h z (a : z ∈ w.wordRules q) : z ∈ (w.survey sets P trees within).rules := mem_append_left _ <| mem_append_left _ <|
    mem_flatMap.2 ⟨q, mem_sortBy.2 (mem_filter.2 ⟨m, decide_eq_true (.inl r)⟩), a⟩
  exact ⟨h _ (by simp [wordRules, r]), fun l => h _ (by simp [wordRules, k, show 1 < q.2.2 from l])⟩
include f
theorem Seated.inFile {q} (m : q ∈ (p).words) : InFile q.1 q.2.2 := by
  obtain ⟨a, b, -⟩ := f.words q m; obtain ⟨b, c⟩ := of_decide_eq_true b
  rw [s.first, ← s.share] at b c; refine ⟨by simp [firstOf, a], ?_⟩
  have := Nat.div_add_mod (firstOf q.1) (p).share; rw [s.cards]; nlinarith
theorem Seated.runs (h : Sane) : (w.survey sets p trees within).Runs u := forall_mem_map.2 fun q m => by
  obtain ⟨m, k⟩ := mem_filter.1 m; obtain ⟨name, e⟩ : ∃ name, q.1 = "mask/" ++ name := by
    obtain ⟨t, e⟩ : "mask/".toList <+: q.1.toList := by simpa using k
    exact ⟨.ofList t, String.toList_inj.1 (by simp [← e])⟩
  exact (h.masks name _ (e ▸ s.inFile f m)).imp fun _ a i l => (s.word (f.words q m).2.1 l).symm.trans (by rw [e, a i l]; simp [ind])
/-- **The survey says what the commit proof tests.** -/
theorem Seated.holds_iff : (w.survey sets p trees within).Holds u ↔ Neat trees within sets u ∧ WordsRanged := by
  have own q (m : q ∈ tested p) : q ∈ (p).words := (mem_filter.1 (mem_sortBy.1 m)).1
  have form y (m : y ∈ (p).forms) := (of_decide_eq_true (f.forms y m)).1
  have book y m := s.book (f.forms y m) (f.words _ (form y m).2).2.1
  have inner q (m : q ∈ within) : (Rule.within (w.at ("mask/" ++ q.1)) (w.at ("mask/" ++ q.2))).Holds w.row u ↔
      wordOf s!"mask/{q.1}" 0 * (1 - wordOf s!"mask/{q.2}" 0) = 0 := by
    simp only [toString]; rw [s.word (f.within q m).1 one_pos, s.word (f.within q m).2 one_pos, mul_one_sub, sub_eq_zero, Nat.add_zero, Nat.add_zero]; exact eq_comm
  simp only [KL.Lots.Survey.Holds, survey, forall_mem_append, forall_mem_flatMap, forall_mem_map, mem_filter, decide_eq_true_eq, and_imp]
  refine ⟨fun ⟨a, b, ⟨c, d⟩, e⟩ => ?_, fun ⟨h, r⟩ => ⟨fun T m x k pos => (s.yard (f.areas T m x k) pos).2
    ⟨h.bits.labels x (mem_flatMap.2 ⟨T, m, mem_filter.2 ⟨k, decide_eq_true pos⟩⟩), h.tiles T m x k pos, h.rows T m x k⟩,
    fun y m => (book y m).2 ⟨fun i l => ?_, (h.pages y m).2⟩, ⟨fun q m => have := nil_bitTests.1 (h.bits.words q m)
      (s.rules (f.words q (own q m)).2.1).2 ⟨⟨this.1, r q m⟩, this.2.1⟩, fun q m => (inner q m).2 (h.bits.within q m)⟩, fun T m x k => ?_⟩⟩
  · replace a T m x k pos := (s.yard (f.areas T m x k) pos).1 (a T m x k pos)
    replace c q m := (s.rules (f.words q (own q m)).2.1).1 (c q m)
    have bits : WordBits (trees.flatMap (·.areas.filter (·.tile > 0))) within := ⟨forall_mem_flatMap.2 fun T m x k =>
      (a T m x (mem_filter.1 k).1 (of_decide_eq_true (mem_filter.1 k).2)).1, fun q m => nil_bitTests.2 ⟨(c q m).1.1, (c q m).2, fun n i l => by
        obtain ⟨u, -, v⟩ := f.words q (own q m); obtain ⟨y, k, e⟩ := mem_map.1 (v n)
        have := (f.words _ (form y k).2).1; rw [e, u, Option.some.injEq] at this; rw [this] at l
        exact e ▸ ((book y k).1 (b y k)).1 i (by dsimp only at l; omega)⟩, fun q m => (inner q m).1 (d q m)⟩
    refine ⟨⟨bits, fun T m x k pos => (a T m x k pos).2.1, fun y m => ⟨bits.hot (form y m).1 (form y m).2, ((book y m).1 (b y m)).2⟩, fun T m x k => ?_⟩, fun q m => (c q m).1.2⟩
    exact x.tile.eq_zero_or_pos.elim (fun z => (s.places (f.areas T m x k) z).1 (e T m x k)) fun pos => (a T m x k pos).2.2
  · exact (nil_bitTests.1 (h.bits.nil (form y m).2 (if_pos (.inr (form y m).1)))).2.2 (form y m).1 i (by dsimp only; omega)
  by_cases z : x.tile = 0; exacts [(s.places (f.areas T m x k) z).2 (h.rows T m x k), by rw [placeRules, if_pos z]; nofun]
end Wording
end Readable.Menu
