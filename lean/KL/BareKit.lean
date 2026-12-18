-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BareKit.lean: shifts of the seeds that move k rows at one point and nothing else that shows. -/
import KL.HidesCover
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

theorem few_shifts {A K : Type} [AddCommGroup A] [Fintype A] [Fintype K] [Nonempty K] (φ : K → A) (E : Set A)
    (once : ∀ s d d', s + φ d ∈ E → s + φ d' ∈ E → d = d') : eventProbability (PMF.uniformOfFintype A) E ≤ 1 / Fintype.card K := by
  have le := Fintype.card_le_of_injective (fun x : E × K => x.1.1 - φ x.2) fun x y e => by
    dsimp only at e
    have := once (x.1.1 - φ x.2) x.2 y.2 (by simp) (by simp [e])
    exact Prod.ext (Subtype.ext (by simpa [this] using e)) this
  rw [eventProbability, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  rw [Fintype.card_prod] at le
  exact_mod_cast le

variable {p : ℕ} [Big p] {size : ℕ} {items : List Item} {good : Item → Prop} {f : ℕ} {P : Finset (ZMod p)} {x : ZMod p}
def rowAt {n} (s : Tape p n size) (j T cnt r : ℕ) (y : ZMod p) : ZMod p := evalF (fun c => tapeLeaf s j [T - 1, cnt - 1] [c, r]) T y
variable (good f P x) in
/-- The good rows of f move by D at x and stay on P; all else stays. -/
def Shifts (D : ℕ → ZMod p) (φ : Tape p items.length size) : Prop := ∀ s (j : ℕ),
  (∀ item, (∀ lo cnt T, item ≠ .rows f lo cnt T) → items[j]? = some item → tapeLeaf (s + φ) j = tapeLeaf s j) ∧ ∀ g lo cnt T, items[j]? = some (.rows g lo cnt T) → ∀ r < cnt, ∀ y, (g = f → y ∈ insert x P) →
    rowAt (s + φ) j T cnt r y = rowAt s j T cnt r y + if g = f ∧ good (.rows g lo cnt T) ∧ y = x then D (lo + r) else 0
variable (f) in
/-- The rows of f stay from column k on, if k isn't 0. -/
def PadStays (k : ℕ) (φ : Tape p items.length size) : Prop := k ≠ 0 → ∀ s (j : ℕ) lo cnt T, items[j]? = some (.rows f lo cnt T) →
  beyond k (tapeLeaf (s + φ) j [T - 1, cnt - 1]) = beyond k (tapeLeaf s j [T - 1, cnt - 1])
theorem shifts {k} (room : ∀ lo cnt T, good (.rows f lo cnt T) → (#P + 1 ≤ (if k = 0 then T else k) ∧ k ≤ T) ∧ T * cnt ≤ size) (D : ℕ → ZMod p) :
    ∃ φ : Tape p items.length size, Shifts good f P x D φ ∧ PadStays f k φ := by
  have (T : ℕ) : ∃ L : ℕ → ZMod p, (k ≠ 0 → ∀ c, k ≤ c → L c = 0) ∧ (#P + 1 ≤ (if k = 0 then T else k) ∧ k ≤ T → ∀ y ∈ insert x P, evalF L T y = if y = x then 1 else 0) := by
    by_cases h : #P + 1 ≤ (if k = 0 then T else k) ∧ k ≤ T; swap; · exact ⟨0, fun _ _ _ => rfl, (absurd · h)⟩
    obtain ⟨L, hL⟩ := tail_reaches _ _ ((card_insert_le x P).trans h.1) fun y => if y = x then 1 else 0
    by_cases z : k = 0
    · exact ⟨L, (absurd z ·), fun _ => by simpa only [if_pos z] using hL⟩
    refine ⟨fun c => if c < k then L c else 0, fun _ c hc => if_neg hc.not_gt, fun _ y hy => ?_⟩
    rw [evalF_split h.2, ← hL y hy, if_neg z, pastF, sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_mul], add_zero]
    exact sum_congr rfl fun c hc => by simp only [if_pos (mem_range.1 hc)]
  choose L low hL using this
  let v (item : Item) (n : ℕ) : ZMod p := match item with
    | .rows g lo cnt T => if g = f ∧ good item then (box [T - 1, cnt - 1])[n]?.elim 0 fun l => L T (l.headD 0) * D (lo + l.getD 1 0) else 0
    | _ => 0
  have key (s : Tape p items.length size) {j item shape l} (e : items[j]? = some item) (hl : In l shape) :
      tapeLeaf (s + fun j n => (v items[j.1] n.1, 0)) j shape l = tapeLeaf s j shape l + if flat shape l < size then v item (flat shape l) else 0 := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    simp only [tapeLeaf, clip_in _ hl, lt, true_and]
    split <;> simp
  refine ⟨fun j n => (v items[j.1] n.1, 0), fun s j => ⟨fun item no e => funext fun shape => ?_, fun g lo cnt T e r hr y hy => ?_⟩, fun z s j lo cnt T e => funext fun l => ?_⟩
  rotate_right
  · unfold beyond
    split; swap; · rfl
    by_cases hl : In l [T - 1, cnt - 1]; swap; · exact (if_neg hl).trans (if_neg hl).symm
    rw [key s e hl]
    simp only [v, box_flat hl, Option.elim, low T z _ ‹_›, zero_mul, ite_self, add_zero]
  · exact (clip_clip _ _).symm.trans ((clip_congr fun l hl => (key s e hl).trans (by
      have : v item (flat shape l) = 0 := by cases item <;> first | rfl | exact if_neg fun a => no _ _ _ (by rw [a.1])
      rw [this, ite_self, add_zero]; rfl)).trans (clip_clip _ _))
  have inside {c} (hc : c ∈ range T) : In [c, r] [T - 1, cnt - 1] := In.pair (by have := mem_range.1 hc; omega) (by omega)
  unfold rowAt
  rw [evalF, sum_congr rfl fun c hc => by rw [key s e (inside hc), add_mul], sum_add_distrib]
  congr 1
  by_cases h : g = f ∧ good (.rows g lo cnt T)
  · obtain ⟨rfl, h⟩ := h
    have fit := room _ _ _ h
    rw [sum_congr rfl fun c hc => show _ = L T c * y ^ c * D (lo + r) by
      rw [if_pos ((flat_lt (inside hc)).trans_le (by simpa [volume, Nat.sub_add_cancel (show 1 ≤ T by have := mem_range.1 hc; omega), Nat.sub_add_cancel (show 1 ≤ cnt by omega)] using fit.2))]
      simp only [v, h, box_flat (inside hc)]; simp; ring, ← sum_mul, ← evalF, hL T fit.1 y (hy rfl)]
    simp [h]
  · rw [if_neg fun a => h ⟨a.1, a.2.1⟩]
    simp [v, h]
theorem Shifts.fits {D φ k} (h : Shifts (items := items) (size := size) good f P x D φ) (stays : PadStays f k φ) (wide : width f = 16) (hx : x ∉ P) {all : List (Showing p)}
    (sub : ∀ q ∈ all, q.f = f → q.skip = 0 ∧ (∀ a < q.count - 1 + 1, q.x [a] ∈ P) ∨ q.skip = k ∧ k ≠ 0) {j : ℕ} {item : Item}
    (e : items[j]? = some item) (z σ s) : item.Fits z all σ (tapeLeaf (s + φ) j) ↔ item.Fits z all σ (tapeLeaf s j) := by
  by_cases no : ∀ lo cnt T, item ≠ .rows f lo cnt T
  · rw [(h s j).1 _ no e]
  obtain ⟨lo, cnt, T, rfl⟩ : ∃ lo cnt T, item = .rows f lo cnt T := by simpa using no
  simp only [Item.Fits, wide, ne_eq, not_true, if_false]
  refine forall₃_congr fun q hq hf => forall₃_congr fun l r hr => ?_
  obtain ⟨whole, mem⟩ | ⟨skip, ne⟩ := sub q hq hf; swap; · rw [skip, stays ne s j _ _ _ e]
  rw [whole, beyond_zero, beyond_zero, ← encoded_shift (lo := 0) hr (zero_add _).le (fun a ha => ?_) l, zero_add]
  have := (h s j).2 _ _ _ _ e r hr (q.x [a]) fun _ => mem_insert_of_mem (mem a ha)
  rw [if_neg (by rintro ⟨-, -, rfl⟩; exact hx (mem a ha)), add_zero] at this
  rw [zero_add]; exact this.symm
variable (items good f) in
/-- Row R of f is row r of a good item. -/
def Hid (R : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop := ∃ lo, items[q.1]? = some (.rows f lo q.2.2.1 q.2.1) ∧ good (.rows f lo q.2.2.1 q.2.1) ∧ q.2.2.2 < q.2.2.1 ∧ lo + q.2.2.2 = R
/-- k good rows at x are not guessed from what the shifts keep. -/
theorem guess_past {n} (room : ∀ lo cnt T, good (.rows f lo cnt T) → (#P + 1 ≤ (if n = 0 then T else n) ∧ n ≤ T) ∧ T * cnt ≤ size) {k base : ℕ} {q : Fin k → ℕ × ℕ × ℕ × ℕ} (hid : ∀ u : Fin k, Hid items good f (base + u) (q u))
    (g : Tape p items.length size → Fin k → ZMod p) (stay : ∀ D φ, (∀ R, R < base ∨ base + k ≤ R → D R = 0) → Shifts good f P x D φ → PadStays f n φ → ∀ s, g (s + φ) = g s) :
    eventProbability (PMF.uniformOfFintype _) {s | ∀ u, rowAt s (q u).1 (q u).2.1 (q u).2.2.1 (q u).2.2.2 x = g s u} ≤ 1 / p ^ k := by
  choose φ hφ low using shifts (items := items) (x := x) room
  let D (d : Fin k → ZMod p) (R : ℕ) : ZMod p := if h : base ≤ R ∧ R - base < k then d ⟨_, h.2⟩ else 0
  refine (few_shifts (fun d => φ (D d)) _ fun s d d' a b => funext fun u => ?_).trans (by simp)
  obtain ⟨lo, e, ok, lt, at'⟩ := hid u
  have key (d) (a : s + φ (D d) ∈ {s | ∀ u, rowAt s (q u).1 (q u).2.1 (q u).2.2.1 (q u).2.2.2 x = g s u}) : rowAt s (q u).1 (q u).2.1 (q u).2.2.1 (q u).2.2.2 x + d u = g s u := by
    rw [← stay _ _ (fun R h => dif_neg (by omega)) (hφ (D d)) (low _) s, ← a u, (hφ _ s _).2 _ _ _ _ e _ lt x fun _ => mem_insert_self _ _, if_pos ⟨rfl, ok, rfl⟩, at']
    simp [D]
  exact add_left_cancel ((key d a).trans (key d' b).symm)
theorem guess_rows (room : ∀ lo cnt T, good (.rows f lo cnt T) → #P + 1 ≤ T ∧ T * cnt ≤ size) {k base : ℕ} {q : Fin k → ℕ × ℕ × ℕ × ℕ} (hid : ∀ u : Fin k, Hid items good f (base + u) (q u))
    (g : Tape p items.length size → Fin k → ZMod p) (stay : ∀ D φ, (∀ R, R < base ∨ base + k ≤ R → D R = 0) → Shifts good f P x D φ → ∀ s, g (s + φ) = g s) :
    eventProbability (PMF.uniformOfFintype _) {s | ∀ u, rowAt s (q u).1 (q u).2.1 (q u).2.2.1 (q u).2.2.2 x = g s u} ≤ 1 / p ^ k :=
  guess_past (n := 0) (fun lo cnt T ok => (room lo cnt T ok).imp_left (⟨·, Nat.zero_le _⟩)) hid g fun D φ a b _ => stay D φ a b

/-! ## Binary roots and folded trees -/
section
variable {n lo j T cnt place m : ℕ} {Q : Finset E} {φ : Tape p n size}
def wordRow (lo : ℕ) (s : Tape p n size) (j T cnt : ℕ) : ℕ → E → E := thinRow lo cnt T (tapeLeaf s j)
/-- The leaf that the seed gives. -/
def wordsAt (f lo : ℕ) (s : Tape p n size) (j T cnt place : ℕ) : Bytes := writeAt (p := p) (width f) [cnt - 1] fun l => ((wordRow lo s j T cnt (l.headD 0) (spotOf lo place (l.headD 0))).c0.toNat : ℕ)
variable (lo j T cnt Q φ m) in
/-- The rows of seed j stay on Q, a folded tree's words past the first 16 m and a root's past the first m stay, and the other seeds stay. -/
def Keeps : Prop := ∀ s, (∀ i ≠ j, tapeLeaf (s + φ) i = tapeLeaf s i) ∧ (∀ r ≤ cnt - 1, ∀ v ∈ Q, wordRow lo (s + φ) j T cnt r v = wordRow lo s j T cnt r v) ∧
  (lo = 1 → ∀ v, foldFrom (16 * m) (wordsOf (tapeLeaf (s + φ) j) [8 * T - 1, 1]) (16 * T) v = foldFrom (16 * m) (wordsOf (tapeLeaf s j) [8 * T - 1, 1]) (16 * T) v) ∧
  (lo ≠ 1 → ∀ r ≤ cnt - 1, ∀ v, rowE (beyond m (wordsOf (tapeLeaf (s + φ) j) [T + 1, cnt - 1])) (T + 2) r v = rowE (beyond m (wordsOf (tapeLeaf s j) [T + 1, cnt - 1])) (T + 2) r v)
variable (lo T cnt Q place m) in
/-- The tail moves the leaf freely while Q stays. -/
def Free : Prop := if lo = 1 then cnt = 16 ∧ place < 2 ^ 31 ∧ ∑ v ∈ Q, Fold.cost v + 16 ≤ 16 * min m T ∧ ∀ r < 16, .ofB (Fold.pt place r) ∉ Q
  else Bin.point place ∉ Q ∧ ∑ v ∈ Q, Fold.cost v < min m (T + 2)
theorem Free.shifts (free : Free lo T cnt place m Q) (hj : j < n) (room : (T + 2) * cnt ≤ size ∧ T + 2 ≤ 2 ^ 32) (top : size ≤ 2 ^ 64) (pos : 0 < cnt) (d : ℕ → HashCore.Bf) :
    ∃ φ : Tape p n size, Keeps lo j T cnt m Q φ ∧ ∀ s, ∀ r ≤ cnt - 1, wordRow lo (s + φ) j T cnt r (spotOf lo place r) = wordRow lo s j T cnt r (spotOf lo place r) + .ofB (d r) := by
  have other (x) (s : Tape p n size) (i) (ne : i ≠ j) : tapeLeaf (s + Pi.single ⟨j, hj⟩ x) i = tapeLeaf s i := by
    have (h : i < n) : (s + Pi.single ⟨j, hj⟩ x : Tape p n size) ⟨i, h⟩ = s ⟨i, h⟩ := by simp [ne]
    unfold tapeLeaf; simp only [this]
  unfold Free at free
  split at free <;> rename_i kind
  · obtain ⟨rfl, low, few, out⟩ := free
    obtain ⟨u, one, zero, late⟩ := Fold.leaf_coins (T := 16 * T) few (by omega) low out d
    let φ : Tape p n size := Pi.single ⟨j, hj⟩ fun a => (0, (box [8 * T - 1, 1])[a.1]?.elim 0 fun l => u (2 * l.headD 0 + l.getD 1 0))
    have past (s k v) : foldFrom k (wordsOf (tapeLeaf (s + φ) j) [8 * T - 1, 1]) (16 * T) v = foldFrom k (wordsOf (tapeLeaf s j) [8 * T - 1, 1]) (16 * T) v + Fold.evK (16 * T) (Fold.past k u) v := by
      simp only [foldFrom, Fold.evK, ← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      unfold Fold.past; split; swap; · simp [Ef.ofB_zero]
      beta_reduce
      have inside : In [c / 2, c % 2] [8 * T - 1, 1] := In.pair (by have := mem_range.1 hc; omega) (by omega)
      have fit : volume [8 * T - 1, 1] ≤ size := by simp [volume]; omega
      rw [words_at _ hj fit top inside, words_at _ hj fit top inside, show ∀ x, Ef.ofB (.ofNat x) = Bin.word x from fun _ => rfl, show ∀ x, Ef.ofB (.ofNat x) = Bin.word x from fun _ => rfl, word_back, word_back]
      simp [φ, box_flat inside, Ef.ofB_add, Nat.div_add_mod]; ring
    have row (s r v) : wordRow lo (s + φ) j T 16 r v = wordRow lo s j T 16 r v + Fold.evK (16 * T) u v := by
      simpa only [wordRow, thinRow, if_pos kind, foldFrom_zero, Fold.past_none] using past s 0 v
    refine ⟨φ, fun s => ⟨other _ s, fun r _ v hv => by rw [row, zero v hv, add_zero], fun _ v => ?_, (absurd kind ·)⟩, fun s r hr => by rw [row, spotOf, if_pos kind, one r (by omega)]⟩
    rw [past, add_eq_left]
    exact sum_eq_zero fun c _ => by rw [Fold.past, ite_eq_right_iff.2 fun g => late c (by omega), Ef.ofB_zero, zero_mul]
  obtain ⟨out, few⟩ := free
  obtain ⟨b, hb⟩ := Bin.point_word place
  obtain ⟨u₀, one, zero⟩ := Bin.words_single (S := Q) few ((min_le_right ..).trans room.2) (hb ▸ out)
  let u (c : ℕ) : HashCore.Bf := if c < min m (T + 2) then u₀ c else 0
  have wider (v) : Bin.enc (fun c => .ofB (u₀ c)) (min m (T + 2)) v = Bin.enc (fun c => .ofB (u c)) (T + 2) v := by
    rw [Bin.enc, Bin.enc, show range (min m (T + 2)) = (range (T + 2)).filter (· < min m (T + 2)) by ext; simp, sum_filter]
    exact sum_congr rfl fun c _ => by simp only [u]; split <;> simp [Ef.ofB_zero]
  simp only [wider] at one zero
  obtain ⟨cnt, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
  let φ : Tape p n size := Pi.single ⟨j, hj⟩ fun a => (0, (box [T + 1, cnt])[a.1]?.elim 0 fun l => u (l.headD 0) * d (l.getD 1 0))
  have row (s) {r} (hr : r ≤ cnt) (v) : wordRow lo (s + φ) j T (cnt + 1) r v = wordRow lo s j T (cnt + 1) r v + Bin.enc (fun c => .ofB (u c)) (T + 2) v * .ofB (d r) := by
    simp only [wordRow, thinRow, if_neg kind, rowE, Bin.enc, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have inside : In [c, r] [T + 1, cnt] := In.pair (Nat.le_of_lt_succ (mem_range.1 hc)) hr
    have fit : volume [T + 1, cnt] ≤ size := by simpa [volume] using room.1
    rw [Nat.add_sub_cancel, words_at _ hj fit top inside, words_at _ hj fit top inside, word_back, word_back]
    simp [φ, box_flat inside, Ef.ofB_add, Ef.ofB_mul]; ring
  exact ⟨φ, fun s => ⟨other _ s, fun r hr v hv => by rw [row s hr, zero v hv, zero_mul, add_zero], (absurd · kind), fun _ r hr v => by
    unfold rowE Bin.enc; refine sum_congr rfl fun c hc => ?_
    have inside : In [c, r] [T + 1, cnt] := In.pair (Nat.le_of_lt_succ (mem_range.1 hc)) hr
    have fit : volume [T + 1, cnt] ≤ size := by simpa [volume] using room.1
    simp only [beyond, List.headD_cons]; split; swap; · rfl
    rw [Nat.add_sub_cancel, words_at _ hj fit top inside, words_at _ hj fit top inside]
    simp [φ, box_flat inside, show u c = 0 from if_neg (by omega)]⟩, fun s r hr => by rw [row s hr, spotOf, if_neg kind, hb, one, one_mul]⟩
theorem guess_words {k} (free : Free lo T cnt place m Q) (hj : j < n) (room : (T + 2) * cnt ≤ size ∧ T + 2 ≤ 2 ^ 32)
    (top : size ≤ 2 ^ 64) (many : 2 * k < cnt) (g : Tape p n size → Bytes) (stay : ∀ φ, Keeps lo j T cnt m Q φ → ∀ s, g (s + φ) = g s) :
    eventProbability (PMF.uniformOfFintype _) {s | wordsAt f lo s j T cnt place = g s} ≤ 1 / p ^ k := by
  choose φ keeps row using free.shifts (p := p) hj room top (by omega)
  obtain ⟨cnt, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
  refine (few_shifts (fun d : Fin (cnt + 1) → HashCore.Bf => φ fun r => d (.ofNat _ r)) _ fun s d d' a a' => funext fun r => ?_).trans ?_
  · have e := congrArg (readAt (p := p) (width f) [cnt] · [r]) (a.trans ((stay _ (keeps _) s).trans ((stay _ (keeps _) s).symm.trans a'.symm)))
    simp only [wordsAt, Nat.add_sub_cancel] at e
    rw [readAt_writeAt (.inr fun _ => (val_word _).trans_lt (HashCore.Bf.v_lt _)), readAt_writeAt (.inr fun _ => (val_word _).trans_lt (HashCore.Bf.v_lt _)),
      clip_in _ (In.single r.is_le), clip_in _ (In.single r.is_le), List.headD_cons, row _ s _ r.is_le, row _ s _ r.is_le] at e
    simpa [Ef.c0_add, Ef.ofB] using word_inj e
  · rw [Fintype.card_fun, HashCore.Bf.card_eq, Fintype.card_fin, ← pow_mul, ← Nat.cast_pow]
    refine ENNReal.div_le_div_left (Nat.cast_le.2 ((Nat.pow_le_pow_left (Big.high (p := p)).le k).trans ?_)) _
    rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
end
/-- The points at which a root or folded tree shows. -/
def pointsAt (lo : ℕ) (all : List (Showing p)) (f : ℕ) : List E := if lo = 1 then pointsF all f else pointsE all f
theorem Keeps.fits {j lo T cnt m} {all part : List (Showing p)} {φ : Tape p items.length size} (h : Keeps lo j T cnt m (pointsAt lo part f).toFinset φ) (thin : width f ≠ 16)
    (sub : ∀ q ∈ all, q.f = f → q ∈ part ∧ (q.ans → q.skip = 0) ∨ q.ans ∧ q.skip = m)
    (hj : items[j]? = some (.rows f lo cnt T)) {i : ℕ} {item : Item} (e : items[i]? = some item) (z σ s) : item.Fits z all σ (tapeLeaf (s + φ) i) ↔ item.Fits z all σ (tapeLeaf s i) := by
  by_cases ne : i ≠ j
  · rw [(h s).1 i ne]
  obtain rfl := not_not.1 ne
  cases hj.symm.trans e
  simp only [Item.Fits, if_pos thin]
  refine forall₃_congr fun q hq hf => Eq.congr_right ?_
  have row {a} (ha : a ≤ q.many * cnt - 1) : a % cnt ≤ cnt - 1 := by cases cnt; exacts [by simpa using ha, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))]
  obtain ⟨hq, whole⟩ | ⟨ans, skip⟩ := sub q hq hf; swap
  · unfold Showing.thin; split <;> rename_i kind
    · exact folds_congr hq fun v _ => by rw [if_pos ans, skip]; exact (h s).2.2.1 kind v
    rw [Showing.words, Showing.words, if_pos ans, if_pos ans, skip]
    refine clip_congr fun l hl => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := hl.two
    exact congrArg (fun v : E => (((v.co b).toNat : ℕ) : ZMod p)) ((h s).2.2.2 kind _ (row ha) _)
  have h := (h s).2.1
  unfold Showing.thin
  split <;> rename_i kind <;> simp only [wordRow, thinRow, pointsAt, kind, if_true, if_false] at h
  · exact folds_congr hq fun v m => by
      rw [ite_eq_right_iff.2 fun a => by rw [whole a], foldFrom_zero, foldFrom_zero]; exact h 0 (Nat.zero_le _) v (List.mem_toFinset.2 (hf ▸ m))
  have key {r a} (hr : r ≤ cnt - 1) (ha : a ≤ q.count - 1) := h r hr (q.y a)
    (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨q, hq, by rw [if_pos hf]; exact List.mem_map_of_mem (List.mem_range.2 (by omega))⟩))
  unfold Showing.words; split <;> rename_i ans <;> (try rw [whole ans, beyond_zero, beyond_zero]) <;> refine clip_congr fun l hl => ?_ <;> obtain ⟨a, ha, b, hb, rfl⟩ := hl.two
  exacts [congrArg (fun v : E => (((v.co b).toNat : ℕ) : ZMod p)) (key (row ha) (min_le_right ..)), congrArg (fun v : E => ((v.c0.toNat : ℕ) : ZMod p)) (key hb ha)]

def elemAt (p : ℕ) (b : Bytes) (u : ℕ) : ZMod p := (number ((b.drop (16 * u)).take 16) : ℕ)
theorem elemAt_part {rows base m u : ℕ} (h : u < m) (h' : base + u ≤ rows - 1) (w : List ℕ → ZMod p) (a : ℕ) :
    elemAt p (((column rows w a).drop (16 * base)).take (16 * m)) u = w [a, base + u] := by
  have := congrFun (readLeaf_writeLeaf [rows - 1] fun l => w (a :: l)) [base + u]
  rw [readLeaf, clip_in _ (In.single h'), clip_in _ (In.single h')] at this
  rw [← this, elemAt, List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega), column]
  simp [flat, volume, mul_add]
def oracleOf : Iop.Move ℕ → Option (ℕ × Iop.Size) | .oracle id size => some (id, size) | _ => none
theorem play_sent {α : Type} (tosses given) (P : Iop.Prover ℕ α) : ∀ moves sent, sent.map (fun w => (w.1, w.2.1)) = moves.filterMap oracleOf →
    (P.play tosses given moves sent).sent.map (fun w => (w.1, w.2.1)) = (P.play tosses given moves sent).moves.filterMap oracleOf := by
  induction P with
  | done => exact fun _ _ => id
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ ih => exact fun _ _ h => ih _ _ (by simp [h, oracleOf])
  | toss _ _ ih => exact fun _ _ h => ih _ _ _ (by simp [h, oracleOf])
end KL
