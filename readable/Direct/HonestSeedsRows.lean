-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The seed of a row: its random coefficients, shifted by what the rest gives at the points shown. After KL/HidesCover. -/
import KL.HidesCover
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function Finset
variable {p : ℕ} [Big p] {G : Ground p} {z : State} {all : List (Showing p)} {extra : ℕ → Finset ℕ} {f T : ℕ}
  (few : (pointsOf all f).length + #(extra f) ≤ T) (pad : Padded all f T #(extra f))
include few pad

theorem shift_wide (plain : width f = 16) : ∃ shift : ℕ → (ℕ → ZMod p) → ℕ → ZMod p,
    (∀ len a a', (∀ c, T ≤ c → c < len → a c = a' c) → ∀ c, shift len a c = shift len a' c → a c = a' c) ∧
    ∀ (σ : Leaves (ZMod p)) (w : List ℕ → ZMod p) n len R lo cnt seed, T ≤ len → lo + cnt ≤ R →
      (∀ u ∈ all, u.f = f → σ u.id = encoded u.count len R u.x (beyond u.skip w)) →
      σ f = encoded n len R (domLeaf G) w → (∀ a b, (f, [a, b]) ∈ z.fixed → a < n) →
      seed [T - 1, cnt - 1] = clip [T - 1, cnt - 1] (fun l => shift len (fun c => w [c, lo + l.getD 1 0]) (l.headD 0)) →
      (Item.rows f lo cnt T).Fits z all σ seed ∧ (Item.rows f lo cnt T).Spare G z extra σ seed := by
  replace plain : ¬width f ≠ 16 := not_not.2 plain
  obtain ⟨k, skips, room⟩ := pad
  have part (g : Showing p → Bool) : (pointsOf (all.filter g) f).toFinset ⊆ (pointsOf all f).toFinset := fun x m =>
    let ⟨v, hv, m⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 m); List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, List.mem_of_mem_filter hv, m⟩)
  have le : k ≤ T := by omega
  choose poly hpoly hpast using pad_reaches T k ((pointsOf (all.filter (!·.ans)) f).toFinset ∪ (extra f).image fun place => domLeaf G [place]) (pointsOf (all.filter (·.ans)) f).toFinset
    (room.imp (fun zero => ⟨zero, (card_le_card (union_subset (union_subset_union (part _) subset_rfl) ((part _).trans subset_union_left))).trans
      ((card_union_le _ _).trans ((add_le_add (List.toFinset_card_le _) card_image_le).trans few))⟩) fun room =>
      ⟨(card_union_le _ _).trans ((add_le_add (List.toFinset_card_le _) card_image_le).trans room.1), (Nat.add_le_add_right (List.toFinset_card_le _) _).trans room.2⟩)
  let rest (len : ℕ) (a : ℕ → ZMod p) (c : ℕ) := if T + c < len then a (T + c) else 0
  refine ⟨fun len a c => a c + poly (len - T) (rest len a) c, fun len a a' e c g => ?_, fun σ w n len R lo cnt seed long hR showing word hn hs => ?_⟩
  · dsimp only at g; rwa [show rest len a = rest len a' from funext fun c => ite_congr rfl (e _ (Nat.le_add_right ..)) fun _ => rfl, add_left_inj] at g
  have key {r} (hr : r < cnt) {x j} (hj : j ≤ T) (reach : pastF (poly (len - T) (rest len fun c => w [c, lo + r])) j T x =
      ∑ c ∈ range (len - T), rest len (fun c => w [c, lo + r]) c * x ^ (T + c)) :
      pastF (fun c => w [c, lo + r]) j len x = pastF (fun c => seed [T - 1, cnt - 1] [c, r]) j T x := by
    rw [pastF, show range (len - j) = range (T - j + (len - T)) by congr 1; omega, sum_range_add, sum_congr (s₁ := range (len - T)) rfl
      (g := fun c => rest len (fun c => w [c, lo + r]) c * x ^ (T + c)) fun c hc => by
        have := mem_range.1 hc; simp only [rest]; rw [if_pos (by omega), show j + (T - j + c) = T + c by omega], ← reach, hs, pastF, pastF, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    rw [clip_in _ (In.pair (by omega) (by omega)), add_mul]; rfl
  refine ⟨fun v hv hf => (if_neg plain).mpr fun l r hr => ?_, fun place hp i j hf le r hr => (if_neg plain).mpr ?_⟩
  · rw [showing v hv hf]
    refine encoded_shift hr hR (fun i hi => (CodesKit.pastF_cut ..).symm.trans (Eq.trans ?_ (CodesKit.pastF_cut ..))) l
    have mem (g : Showing p → Bool) (yes : g v) : v.x [i] ∈ (pointsOf (all.filter g) f).toFinset := List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, List.mem_filter.2 ⟨hv, yes⟩, by
      rw [if_pos hf]; exact List.mem_map_of_mem (List.mem_range.2 hi)⟩)
    rw [skips v hv hf]
    split
    · exact key hr le (hpast _ _ _ (mem _ ‹_›))
    · exact key hr (Nat.zero_le _) ((CodesKit.pastF_zero ..).trans (hpoly _ _ _ (mem_union_left _ (mem _ (by simpa using ‹¬v.ans = true›)))))
  · have := hn _ _ hf
    rw [word, encoded_at (by omega) (by omega), ← CodesKit.pastF_zero, ← CodesKit.pastF_zero]
    exact key hr (Nat.zero_le _) ((CodesKit.pastF_zero ..).trans (hpoly _ _ _ (mem_union_right _ (mem_image_of_mem _ hp))))

theorem shift_tree (wide : width f ≠ 16) : ∃ shift : ℕ → (ℕ → HashCore.Bf) → ℕ → HashCore.Bf,
    (∀ len a a', (∀ c, 16 * T ≤ c → c < len → a c = a' c) → ∀ c, shift len a c = shift len a' c → a c = a' c) ∧
    ∀ (σ : Leaves (ZMod p)) (w : List ℕ → ZMod p) n len seed, 16 * T ≤ len → (∀ u ∈ all, u.f = f → σ u.id = u.folds len w) →
      σ f = lowOf [n - 1, 15] (fun l => foldE w len (.ofB (Fold.pt (l.headD 0) (l.getD 1 0)))) → (∀ a b, (f, [a, b]) ∈ z.fixed → a < n) →
      (∀ c < 16 * T, wordsOf seed [8 * T - 1, 1] [c / 2, c % 2] = (shift len (fun c => .ofNat (w [c / 2, c % 2]).val) c).toNat) →
      (Item.rows f 1 16 T).Fits z all σ seed ∧ (Item.rows f 1 16 T).Spare G z extra σ seed := by
  obtain ⟨k, skips, room⟩ := pad
  have more := (Fold.cost_words (extra f ×ˢ range 16) fun q => Fold.pt q.1 q.2).trans_eq ((card_product ..).trans (by rw [card_range]))
  have part (g : Showing p → Bool) : (pointsF (all.filter g) f).toFinset ⊆ (pointsF all f).toFinset := fun x m => List.mem_toFinset.2 (pointsF_part (List.mem_toFinset.1 m))
  have le : 16 * k ≤ 16 * T := by omega
  choose poly hpoly hpast using fun d => Fold.pad_reach (S := (pointsF (all.filter (!·.ans)) f).toFinset ∪ (extra f ×ˢ range 16).image fun q => .ofB (Fold.pt q.1 q.2))
    (Z := (pointsF (all.filter (·.ans)) f).toFinset) (T := 16 * T) (k := 16 * k) (len := 16 * T + d) (room.imp (fun zero => ⟨by omega,
      (sum_le_sum_of_subset (union_subset (union_subset_union (part _) subset_rfl) ((part _).trans subset_union_left))).trans
      ((Fold.cost_union _ _).trans ((add_le_add (pointsF_cost all f) more).trans (by omega)))⟩) fun room =>
      ⟨(Fold.cost_union _ _).trans ((add_le_add (pointsF_cost _ f) more).trans (by omega)), (Nat.add_le_add_right (pointsF_cost _ f) _).trans (by omega)⟩) (by omega)
  let rest (len : ℕ) (a : ℕ → HashCore.Bf) (c : ℕ) := if 16 * T ≤ c ∧ c < len then a c else 0
  refine ⟨fun len a c => a c + poly (len - 16 * T) (rest len a) c, fun len a a' e c g => ?_, fun σ w n len seed long shows word hn hs => ?_⟩
  · dsimp only at g; rwa [show rest len a = rest len a' from funext fun c => ite_congr rfl (fun h => e _ h.1 h.2) fun _ => rfl, add_left_inj] at g
  generalize e : (fun c => HashCore.Bf.ofNat (w [c / 2, c % 2]).val) = a at hs
  replace hpoly := hpoly (len - 16 * T) (rest len a); replace hpast := hpast (len - 16 * T) (rest len a)
  rw [Nat.add_sub_cancel' long] at hpoly hpast
  have key {x j} (hj : j ≤ 16 * T) (this : Fold.evK (16 * T) (Fold.past j (poly (len - 16 * T) (rest len a))) x = Fold.evK len (Fold.past (16 * T) (rest len a)) x) :
      foldFrom j w len x = foldFrom j (wordsOf seed [8 * T - 1, 1]) (16 * T) x := by
    unfold foldFrom; rw [e]; unfold Fold.evK at this ⊢
    rw [sum_congr (s₁ := range (16 * T)) rfl (g := fun c => .ofB (Fold.past j a c) * x ^ c + .ofB (Fold.past j (poly (len - 16 * T) (rest len a)) c) * x ^ c) fun c hc => by
      unfold Fold.past; split; swap; · simp [Ef.ofB_zero]
      beta_reduce
      rw [hs c (mem_range.1 hc), show Ef.ofB (.ofNat _) = Bin.word _ from rfl, word_back, Ef.ofB_add, add_mul], sum_add_distrib, this,
      show range (16 * T) = (range len).filter (· < 16 * T) by ext; simp; omega, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    by_cases g : c < 16 * T
    · simp [Fold.past, g, g.not_ge, Ef.ofB_zero]
    · simp [Fold.past, g, not_lt.1 g, hj.trans (not_lt.1 g), rest, this]
  refine ⟨fun v hv hf => (if_pos wide).mpr ?_, fun place hp i j hf le r hr => (if_pos wide).mpr ?_⟩
  · rw [shows v hv hf, Showing.thin, if_pos rfl]
    by_cases ans : v.ans
    · exact folds_congr (List.mem_filter.2 ⟨hv, ans⟩ : v ∈ all.filter (·.ans)) fun x m => by
        rw [if_pos ans, skips v hv hf, if_pos ans]; exact key le (hpast _ (List.mem_toFinset.2 (hf ▸ m)))
    · exact folds_congr (List.mem_filter.2 ⟨hv, by simpa using ans⟩ : v ∈ all.filter (!·.ans)) fun x m => by
        rw [if_neg ans]; exact key (Nat.zero_le _) (by rw [Fold.past_none]; exact hpoly _ (mem_union_left _ (List.mem_toFinset.2 (hf ▸ m))))
  · have := key (Nat.zero_le _) (by rw [Fold.past_none]; exact hpoly _ (mem_union_right _ (mem_image.2 ⟨(place, r), mem_product.2 ⟨hp, mem_range.2 hr⟩, rfl⟩)))
    rw [foldFrom_zero, foldFrom_zero] at this
    have lt := hn _ _ hf
    rw [word, lowOf, clip_in _ (In.pair (by omega) (by omega)), thinRow, spotOf, if_pos rfl, if_pos rfl, ← this]; rfl

omit pad in
theorem shift_root (wide : width f ≠ 16) (cost : ∑ v ∈ (pointsE all f).toFinset, Fold.cost v ≤ (pointsOf all f).length + 1)
    (none : ∀ u ∈ all, u.f = f → u.skip = 0) (small : T + 2 ≤ 2 ^ 32) :
    ∃ shift : ℕ → (ℕ → ZMod p) → ℕ → HashCore.Bf,
    (∀ len a a', (∀ c, T + 2 ≤ c → c < len → a c = a' c) → ∀ c, shift len a c = shift len a' c →
      HashCore.Bf.ofNat (a c).val = .ofNat (a' c).val) ∧
    ∀ (σ : Leaves (ZMod p)) (w : List ℕ → ZMod p) n len cnt seed, T + 2 ≤ len → 0 < cnt →
      (∀ u ∈ all, u.f = f → σ u.id = u.words len cnt w) →
      σ f = lowOf [n - 1, cnt - 1] (fun l => rowE w len (l.getD 1 0) (Bin.point (l.headD 0))) → (∀ a b, (f, [a, b]) ∈ z.fixed → a < n) →
      wordsOf seed [T + 1, cnt - 1] = clip [T + 1, cnt - 1] (fun l => ((shift len (fun c => w [c, l.getD 1 0]) (l.headD 0)).toNat : ZMod p)) →
      (Item.rows f 0 cnt T).Fits z all σ seed ∧ (Item.rows f 0 cnt T).Spare G z extra σ seed := by
  have more := Bin.cost_points (extra f) id
  choose poly hpoly hpast using fun len => Bin.pad_reach (S := (pointsE all f).toFinset ∪ (extra f).image Bin.point) (Z := ∅) (T := T + 2) (k := 0) (n := 0) (a := 0) (len := len)
    (.inl ⟨rfl, by rw [union_empty]; exact (Fold.cost_union _ _).trans ((add_le_add cost more).trans (by omega))⟩) small
  let rest (len : ℕ) (a : ℕ → ZMod p) (c : ℕ) : HashCore.Bf := if T + 2 ≤ c ∧ c < len then .ofNat (a c).val else 0
  refine ⟨fun len a c => .ofNat (a c).val + poly len (rest len a) c, fun len a a' e c g => ?_, fun σ w n len cnt seed long pos shows word hn hs => ?_⟩
  · dsimp only at g; rwa [show rest len a = rest len a' from funext fun c => ite_congr rfl (fun h => by rw [e _ h.1 h.2]) fun _ => rfl, add_left_inj] at g
  have key {r} (hr : r < cnt) {x} (m : x ∈ (pointsE all f).toFinset ∪ (extra f).image Bin.point) : rowE w len r x = rowE (wordsOf seed [T + 1, cnt - 1]) (T + 2) r x := by
    have this := hpoly len (rest len fun c => w [c, r]) x m
    unfold rowE; unfold Bin.enc at this ⊢; beta_reduce at this ⊢
    rw [hs, sum_congr (s₁ := range (T + 2)) rfl (g := fun c => Bin.word (w [c, r]).val * Bin.basis c x +
        Bin.late 0 (poly len (rest len fun c => w [c, r])) c * Bin.basis c x) fun c hc => by
      rw [clip_in _ (In.pair (Nat.le_of_lt_succ (mem_range.1 hc)) (by omega)), word_back, Ef.ofB_add, add_mul, Bin.late_zero]; rfl, sum_add_distrib, this,
      show range (T + 2) = (range len).filter (· < T + 2) by ext; simp; omega, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    by_cases g : c < T + 2
    · simp [g, g.not_ge, Bin.late]
    · simp [g, not_lt.1 g, Bin.word, Bin.late, rest, this]
  refine ⟨fun v hv hf => (if_pos wide).mpr ?_, fun place hp i j hf le r hr => (if_pos wide).mpr ?_⟩
  · have mem {k} (x : k ≤ v.count - 1) : v.y k ∈ (pointsE all f).toFinset ∪ (extra f).image Bin.point := mem_union_left _ <|
      List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, hv, by rw [if_pos hf]; exact List.mem_map_of_mem (List.mem_range.2 (by omega))⟩)
    rw [shows v hv hf, Showing.thin, if_neg (by decide)]
    unfold Showing.words; split <;> rename_i ans <;> refine clip_congr fun l hl => ?_ <;> obtain ⟨x, hx, y, hy, rfl⟩ := hl.two
    · rw [none v hv hf, beyond_zero, beyond_zero]
      exact congrArg (fun v : E => (((v.co y).toNat : ℕ) : ZMod p)) (key (Nat.mod_lt _ pos) (mem (min_le_right ..)))
    · exact congrArg (fun v : E => ((v.c0.toNat : ℕ) : ZMod p)) (key (r := y) (by omega) (mem hx))
  · have := hn _ _ hf
    rw [word, lowOf, clip_in _ (In.pair (by omega) (by omega)), thinRow, spotOf, if_neg (by decide), if_neg (by decide), ← key hr (mem_union_right _ (mem_image_of_mem _ hp))]
    rfl
end Readable.Direct
