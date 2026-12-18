-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Draws.lean. -/
import KL.Law
import HashCoreProof.Block.SyndromeCore
import HashCoreProof.Block.RangeCore
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem group_room {n m : ℕ} (h0 : 0 < m) (h : m ≤ n) (s : ℕ) : s * n / m < (s + 1) * n / m := by
  rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ h0, add_one_mul]; exact Nat.div_le_div_right (by omega)
theorem group_lt {n m s : ℕ} (h0 : 0 < m) (h : m ≤ n) (hs : s < m) (x) : groupPlace n m x s < n := by
  have h1 := group_room h0 h s
  have h2 := Nat.mod_lt (x s) (Nat.sub_pos_of_lt h1)
  have h3 : (s + 1) * n / m ≤ n := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hs)
  unfold groupPlace; omega
theorem hot_val {t n s i : ℕ} (hs : s < t) (hi : i < n) (f : List ℕ → ZMod p) (i' : ℕ) (hf : f [s, i'] = if i' = i then 1 else 0) :
    clip [t - 1, n - 1] f [s, i'] = if i' = i then 1 else 0 := by
  unfold clip
  split
  · exact hf
  · next h => exact (if_neg fun e => h (.cons (by omega) (.cons (by omega) .nil))).symm
theorem groups_val {n m s : ℕ} (h0 : 0 < m) (h : m ≤ n) (hs : s < m) (x) (i) : (Made.groups n m).val gen x [s, i] = if i = groupPlace n m x s then 1 else 0 :=
  hot_val hs (group_lt h0 h hs x) _ i rfl
theorem spots_val {n t s : ℕ} (h0 : 0 < n) (hs : s < t) (x) (i) : (Made.spots n t).val gen x [s, i] = if i = x s % n then 1 else 0 :=
  hot_val hs (Nat.mod_lt _ h0) _ i rfl
theorem groups_oneHot {n m count : ℕ} (h : (Made.groups n m).fits count) (x) : oneHotF ((Made.groups n m).val gen x) m n := by
  obtain ⟨h0, h, -⟩ := of_decide_eq_true h
  exact fun s hs => ⟨_, group_lt h0 h hs x, groups_val gen h0 h hs x⟩
theorem spots_oneHot {n t count : ℕ} (h : (Made.spots n t).fits count) (x) : oneHotF ((Made.spots n t).val gen x) t n := by
  obtain ⟨-, h, -⟩ := of_decide_eq_true h
  exact fun s hs => ⟨_, Nat.mod_lt _ h, spots_val gen h hs x⟩
theorem bits_val {shape l : List ℕ} (h : In l shape) (x) :
    (Made.bits shape).val gen x l = if (x (flat shape l / 256)).testBit (flat shape l % 256) then 1 else 0 := if_pos h
theorem bits_within (shape x) : withinF ((Made.bits shape).val gen x) shape 0 1 := fun l hl => by
  rw [bits_val gen hl]
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
theorem lanes_val {n k j : ℕ} (h : In [k, j] [127, n - 1]) (x) :
    (Made.lanes n).val gen x [k, j] = if (x (lane k j / 256)).testBit (lane k j % 256) then 1 else 0 := if_pos h
theorem late_within (n x) : withinF ((Made.late n).val gen x) [n - 1] 2 (2 ^ 125 + 1) := fun l hl =>
  ⟨lateCoin (x (l.headD 0)), by unfold lateCoin; omega, by unfold lateCoin; omega, (if_pos hl).trans (Int.cast_natCast _).symm⟩
theorem lanes_within (n x) : withinF ((Made.lanes n).val gen x) [127, n - 1] 0 1 := fun l hl => by
  obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := hl
  rw [lanes_val gen (.cons a (.cons b .nil))]
  split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
theorem agree_at {M a b : List ℕ → ZMod p} {t off n s i : ℕ} {rows} (h : agreeF M a b t off n rows) (hs : s < t) (hi : i < n)
    (hM : ∀ i', M [s, i'] = if i' = i then 1 else 0) (l) (hl : In l rows) : a ((off + i) :: l) = b ((off + i) :: l) := by
  simpa [hM, hi] using h s hs l hl
open Classical in
theorem far_places {a b : List ℕ → ZMod p} {n e : ℕ} {rows} (h : ¬ closeF a b n rows e) :
    e < #{i ∈ range n | ∃ l, In l rows ∧ a (i :: l) ≠ b (i :: l)} :=
  not_le.1 fun g => h ⟨_, g, fun _ hi hi' l hl => not_not.1 fun ne => hi' (mem_filter.2 ⟨mem_range.2 hi, l, hl, ne⟩)⟩
theorem Pr_unless {P : Prop} {E : Raw → Prop} {q : ℝ≥0∞} (h : ¬ P → Pr counts E ≤ q) : Pr counts (fun raw => E raw ∧ ¬ P) ≤ q := by
  by_cases hP : P
  · simp [hP, Pr_false]
  · exact (Pr_mono fun _ => And.left).trans (h hP)
theorem between (f : ℕ → ℕ) {i : ℕ} (h0 : f 0 ≤ i) : ∀ k, i < f k → ∃ s < k, f s ≤ i ∧ i < f (s + 1)
  | 0, h => absurd h (not_lt.2 h0)
  | k + 1, h => if g : i < f k then (between f h0 k g).imp fun _ hs => ⟨hs.1.trans k.lt_succ_self, hs.2⟩ else ⟨k, k.lt_succ_self, not_lt.1 g, h⟩
theorem group_often (N : ℕ) {n m g i : ℕ} (h0 : 0 < m) (hg : n ≤ g * m) (hi : i < n) :
    ∃ s < m, N / g ≤ #{w : Fin N | groupPlace n m (fun _ => w) s = i} := by
  obtain ⟨s, hs, h1, h2⟩ := between (· * n / m) (i := i) (by simp) m (by rwa [Nat.mul_div_cancel_left _ h0])
  have h3 : (s + 1) * n / m ≤ s * n / m + g := by
    rw [← Nat.add_mul_div_right _ _ h0, add_one_mul]; exact Nat.div_le_div_right (by omega)
  refine ⟨s, hs, (Nat.div_le_div_left (c := (s + 1) * n / m - s * n / m) (by omega) (by omega)).trans
    ((fiber_ge N (r := i - s * n / m) (by omega)).trans ?_)⟩
  rw [← card_image_of_injective (f := Fin.val) (s := {w : Fin N | groupPlace n m (fun _ => w) s = i}) Fin.val_injective]
  refine card_le_card fun x hx => mem_image.2 ⟨⟨x, mem_range.1 (mem_filter.1 hx).1⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  simp only [groupPlace, (mem_filter.1 hx).2]; omega
abbrev Groups (parts : List (ℕ × ℕ × ℕ)) := (j : Fin parts.length) × Fin parts[j].2.2
open Classical in
theorem groups_count (N : ℕ) (parts : List (ℕ × ℕ × ℕ)) {g e : ℕ} (fit : ∀ q ∈ parts, 0 < q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ g * q.2.2) (bad : ℕ → Prop)
    (many : e < #{i ∈ range (parts.map (·.2.1)).sum | bad i}) :
    #{ω : Groups parts → Fin N | ∀ q : Groups parts, ¬ bad (((parts.take q.1).map (·.2.1)).sum + groupPlace parts[q.1].2.1 parts[q.1].2.2 (fun _ => ω q) q.2)} * N ^ (e + 1)
      ≤ (N - N / g) ^ (e + 1) * N ^ Fintype.card (Groups parts) := by
  have fit' (j : Fin parts.length) := fit parts[j] (List.getElem_mem _)
  choose γ hγ often using fun z : (j : Fin parts.length) × Fin parts[j].2.1 => group_often N (fit' z.1).1 (fit' z.1).2.2 z.2.2
  have hZ : e < #{z : (j : Fin parts.length) × Fin parts[j].2.1 | bad (((parts.take z.1).map (·.2.1)).sum + z.2)} := by
    refine many.trans_le (le_trans (card_le_card fun i hi => ?_) (card_image_le (f := fun z => ((parts.take z.1).map (·.2.1)).sum + z.2)))
    obtain ⟨j, hj, h1, h2⟩ := between (fun j => ((parts.take j).map (·.2.1)).sum) (i := i) (by simp) parts.length (by simpa using (mem_filter.1 hi).1)
    simp only [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h2
    have e : ((parts.take j).map (·.2.1)).sum + (i - ((parts.take j).map (·.2.1)).sum) = i := by omega
    exact mem_image.2 ⟨⟨⟨j, hj⟩, i - ((parts.take j).map (·.2.1)).sum, show _ < parts[j].2.1 by omega⟩,
      mem_filter.2 ⟨mem_univ _, by simpa only [e] using (mem_filter.1 hi).2⟩, e⟩
  have := Blocks.groups_miss_of_lt (Γ := Groups parts) (W := Fin N) (fun z => ⟨z.1, γ z, hγ z⟩)
    (fun q w => ⟨q.1, _, group_lt (fit' q.1).1 (fit' q.1).2.1 q.2.2 fun _ => w⟩) (N / g)
    (fun z => (often z).trans (card_le_card fun w hw => by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact congrArg (Sigma.mk z.1) (Fin.ext hw))) hZ
  simp only [mem_filter, mem_univ, true_and, Fintype.card_fin, Fintype.card_fun] at this
  convert this
/-- Parts (label, n, m) lie one after the other; each draws one place from each of m groups of at most g places. -/
theorem groups_catch (parts : List (ℕ × ℕ × ℕ)) (labels : (parts.map (·.1)).Nodup) (g e : ℕ) (few : e < 2 ^ 60)
    (fit : ∀ q ∈ parts, (Made.groups q.2.1 q.2.2).fits (counts.getD q.1 0) ∧ q.2.1 ≤ g * q.2.2) (a b : List ℕ → ZMod p) (rows : List ℕ) :
    Pr counts (fun raw => (∀ j, ∀ q ∈ parts[j]?, agreeF ((Made.groups q.2.1 q.2.2).val gen (raw q.1)) a b q.2.2 ((parts.take j).map (·.2.1)).sum q.2.1 rows) ∧
      ¬ closeF a b (parts.map (·.2.1)).sum rows e) ≤ up (errGroups g e) := by
  classical
  refine Pr_unless fun far => ?_
  have far := far_places far
  have fit' (j : Fin parts.length) := of_decide_eq_true (fit parts[j] (List.getElem_mem _)).1
  have g0 : 0 < g := Nat.pos_of_ne_zero fun g0 => by
    rw [List.sum_eq_zero fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      simpa [g0] using (fit q hq).2] at far
    simp at far
  have inj : Injective fun q : Groups parts => (parts[q.1].1, q.2.1) := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ e
    obtain rfl : j = j' := Fin.ext ((List.Nodup.getElem_inj_iff labels (hi := by simp) (hj := by simp)).1 (by simpa using congrArg Prod.fst e))
    exact congrArg _ (Fin.ext (congrArg Prod.snd e))
  let E (x : Groups parts → ℕ) := ∀ q : Groups parts, ¬ (fun i => ∃ l, In l rows ∧ a (i :: l) ≠ b (i :: l))
    (((parts.take q.1).map (·.2.1)).sum + groupPlace parts[q.1].2.1 parts[q.1].2.2 (fun _ => x q) q.2)
  refine (Pr_mono (E' := fun raw => E fun q => raw parts[q.1].1 q.2) fun raw h q => ?_).trans ?_
  · exact fun ⟨r, hr, ne⟩ => ne (agree_at (h q.1 _ (List.getElem?_eq_getElem q.1.2)) q.2.2 (group_lt (fit' _).1 (fit' _).2.1 q.2.2 _)
      (groups_val gen (fit' _).1 (fit' _).2.1 q.2.2 _) r hr)
  refine (law_fin _ inj (fun q => q.2.2.trans_le (fit' _).2.2.1) E).trans_le ?_
  refine (ratio_le (c := g - 1) (M := 2 ^ 256 - 2 ^ 256 / g) (q := g) (k := e + 1) g0 ?_ few 1 ?_).trans_eq (congrArg up (by rw [Nat.cast_one, mul_one, errGroups]))
  · obtain ⟨g, rfl⟩ : ∃ s, g = s + 1 := ⟨g - 1, by omega⟩
    have h1 := Nat.div_add_mod' (2 ^ 256) (g + 1)
    have h2 := Nat.mod_lt (2 ^ 256) g0
    rw [Nat.sub_mul]
    omega
  · rw [one_mul]
    convert groups_count (2 ^ 256) parts (fun q hq => ?_) _ far
    have := of_decide_eq_true (fit q hq).1
    exact ⟨this.1, this.2.1, (fit q hq).2⟩
open Classical in
theorem law_all {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (few : counts.sum ≤ 2 ^ 60) {n : ℕ} (h0 : 0 < n) (hn : n ≤ 2 ^ 60) (G : Finset ℕ) {c : ℕ} (hc : #G ≤ c) :
    Pr counts (fun raw => ∀ i, raw (place i).1 (place i).2 % n ∈ G) ≤ up (slack * (c / n) ^ Fintype.card ι) := by
  refine (law_raw _ inj inside fun x => ∀ s, x s % n ∈ G).trans_le ?_
  refine (ratio_le (c := c) (M := (2 ^ 256 / n + 1) * c) (q := n) h0 ?_ ((Law.few_places _ inj inside).trans few) 1
    (Nat.mul_le_mul_right _ ?_)).trans_eq (congrArg up (by rw [Nat.cast_one, mul_one]))
  · have h1 := Nat.div_mul_le_self (2 ^ 256) n
    generalize 2 ^ 256 / n = k at *
    have h2 : 2 ^ 125 * ((k + 1) * n) ≤ (2 ^ 125 + 1) * 2 ^ 256 := by rw [add_one_mul]; omega
    calc _ = 2 ^ 125 * ((k + 1) * n) * c := by ring
      _ ≤ (2 ^ 125 + 1) * 2 ^ 256 * c := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  · refine (card_le_card (t := Fintype.piFinset fun _ => {x ∈ range (2 ^ 256) | x % n ∈ G}) fun x h => ?_).trans ?_
    · simp only [mem_filter, Fintype.mem_piFinset] at h ⊢
      exact fun i => ⟨h.1 i, h.2 i⟩
    · rw [Fintype.card_piFinset, ← card_univ, one_mul]
      refine prod_le_pow_card _ _ _ fun i _ => (card_le_mul_card_image_of_maps_to (f := (· % n)) (fun x h => (mem_filter.1 h).2) _ fun y _ => ?_).trans
        (Nat.mul_le_mul_left _ hc)
      exact (card_le_card fun x h => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩).trans (fiber_le _ n y)
theorem spots_catch (l n t e : ℕ) (fit : (Made.spots n t).fits (counts.getD l 0)) (few : counts.sum ≤ 2 ^ 60) (a b : List ℕ → ZMod p) (rows : List ℕ) :
    Pr counts (fun raw => agreeF ((Made.spots n t).val gen (raw l)) a b t 0 n rows ∧ ¬ closeF a b n rows e) ≤ up (errSpots n e t) := by
  classical
  obtain ⟨-, h0, ht, hn⟩ := of_decide_eq_true fit
  refine Pr_unless fun far => ?_
  have far := far_places far
  refine (Pr_mono fun raw h s => ?_).trans ((law_all (fun s : Fin t => (l, s.1)) (fun s s' e => Fin.ext (congrArg Prod.snd e)) (fun s => s.2.trans_le ht) few h0 hn
    (range n \ {i ∈ range n | ∃ l, In l rows ∧ a (i :: l) ≠ b (i :: l)}) (c := n - e - 1) ?_).trans_eq (by rw [Fintype.card_fin, errSpots]))
  · refine mem_sdiff.2 ⟨mem_range.2 (Nat.mod_lt _ h0), fun hD => ?_⟩
    obtain ⟨-, r, hr, ne⟩ := mem_filter.1 hD
    exact ne (by simpa using agree_at h s.2 (Nat.mod_lt _ h0) (spots_val gen h0 s.2 _) r hr)
  · rw [card_sdiff_of_subset (filter_subset _ _), card_range]; omega
theorem volume_cons (n : ℕ) (ns : List ℕ) : volume (n :: ns) = (n + 1) * volume ns := by simp [volume]
theorem flat_lt {l shape : List ℕ} (h : In l shape) : flat shape l < volume shape := by
  induction h with
  | nil => simp [flat, volume]
  | @cons i n l ns hi _ ih =>
    have := Nat.mul_le_mul_right (volume ns) hi
    rw [flat, volume_cons, add_one_mul]; omega
theorem flat_inj {l l' shape : List ℕ} (h : In l shape) (h' : In l' shape) (e : flat shape l = flat shape l') : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | @cons i n l ns hi hl ih =>
    obtain _ | @⟨i', _, l', _, hi', hl'⟩ := h'
    have h1 := flat_lt hl
    have h2 := flat_lt hl'
    simp only [flat] at e
    have e' := congrArg (· / volume ns) e
    simp only [mul_comm _ (volume ns), Nat.mul_add_div (Nat.zero_lt_of_lt h1), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero] at e'
    subst e'
    rw [ih hl' (Nat.add_left_cancel e)]
section
variable {F : Type} [Field F] {I J U U' β : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype U'] [Fintype β]
def smallF (R : ℤ) (v : F) : Prop := ∃ n : ℤ, -R ≤ n ∧ n ≤ R ∧ v = n
theorem smallF_sub (R : ℤ) (x y : F) : smallF R x → smallF R y → smallF (2 * R) (x - y)
  | ⟨a, h1, h2, ha⟩, ⟨b, h3, h4, hb⟩ => ⟨a - b, by omega, by omega, by rw [ha, hb, Int.cast_sub]⟩
def passes (Y : I → J → F) (R : ℤ) (A : U → I → Bool) (B : U' → J → Bool) : Prop :=
  ∀ s s', smallF R (∑ i, ∑ j, Y i j * ((if A s i then 1 else 0) * if B s' j then 1 else 0))
open Classical in
theorem block_count {Y : I → J → F} {R : ℤ} {i₀ j₀} (big : ¬ smallF (4 * R) (Y i₀ j₀)) :
    (#{x : (U → I → Bool) × (U' → J → Bool) | passes Y R x.1 x.2} : ℚ≥0) ≤
      (1 / 2 ^ Fintype.card U' + (1 - 1 / 2 ^ Fintype.card U') / 2 ^ Fintype.card U) * Fintype.card ((U → I → Bool) × (U' → J → Bool)) := by
  let z (a : I → Bool) (j : J) : F := ∑ i, if a i then Y i j else 0
  have h1 : (#{A : U → I → Bool | ∀ s, smallF (2 * R) (z (A s) j₀)} : ℚ≥0) ≤ Fintype.card (U → I → Bool) / 2 ^ Fintype.card U := by
    have := Blocks.level_count (Row := U) (smallF_sub (2 * R)) univ id (injective_id.injOn) (Y · j₀) 0 (mem_univ i₀) (by rwa [← mul_assoc, show (2 * 2 : ℤ) = 4 from rfl])
    rw [le_div_iff₀ (by positivity)]
    simp only [Pi.zero_apply, add_zero, id] at this
    exact_mod_cast this
  have h2 (A : U → I → Bool) : (#{B : U' → J → Bool | passes Y R A B} : ℚ≥0) ≤
      (if ∀ s, smallF (2 * R) (z (A s) j₀) then 1 else 0) * ((1 - 1 / 2 ^ Fintype.card U') * Fintype.card (U' → J → Bool)) + Fintype.card (U' → J → Bool) / 2 ^ Fintype.card U' := by
    split
    · rw [one_mul, div_eq_mul_one_div (Nat.cast _), mul_comm, ← mul_add, tsub_add_cancel_of_le (div_le_one_of_le₀ (one_le_pow₀ one_le_two) zero_le), mul_one]
      exact_mod_cast card_le_univ _
    · next h =>
      obtain ⟨s, hs⟩ := not_forall.1 h
      have := Blocks.level_count (Row := U') (smallF_sub R) univ id (injective_id.injOn) (z (A s)) 0 (mem_univ j₀) hs
      rw [zero_mul, zero_add, le_div_iff₀ (by positivity)]
      norm_cast
      refine (Nat.mul_le_mul_right _ (card_le_card fun B hB => ?_)).trans this
      simp only [mem_filter, mem_univ, true_and, Pi.zero_apply, add_zero, id] at hB ⊢
      intro s'
      convert hB s s' using 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases hb : B s' j = true <;> simp [z, hb]
  calc _ = ∑ A : U → I → Bool, (#{B : U' → J → Bool | passes Y R A B} : ℚ≥0) := by
        simp only [card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    _ ≤ _ := sum_le_sum fun A _ => h2 A
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
        refine (add_le_add_left (mul_le_mul_left h1 _) _).trans_eq (by ring)
open Classical in
theorem blocks_count {Y : I → J → F} {R : ℤ} {i₀ j₀} (big : ¬ smallF (4 * R) (Y i₀ j₀)) :
    (#{x : β × (U × I ⊕ U' × J) → Bool | ∀ b, passes Y R (fun s i => x (b, .inl (s, i))) fun s j => x (b, .inr (s, j))} : ℚ≥0) / 2 ^ Fintype.card (β × (U × I ⊕ U' × J)) ≤
      (1 / 2 ^ Fintype.card U' + (1 - 1 / 2 ^ Fintype.card U') / 2 ^ Fintype.card U) ^ Fintype.card β := by
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (#(Fintype.piFinset fun _ : β => ({x | passes Y R x.1 x.2} : Finset ((U → I → Bool) × (U' → J → Bool)))) : ℚ≥0) := by
        refine Nat.cast_le.2 (card_le_card_of_injOn (fun x b => (fun s i => x (b, .inl (s, i)), fun s j => x (b, .inr (s, j)))) (fun x hx => ?_) fun x _ y _ e => ?_)
        · exact mem_coe.2 (Fintype.mem_piFinset.2 fun b => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2 b⟩)
        · funext ⟨b, c⟩
          obtain ⟨s, i⟩ | ⟨s, j⟩ := c
          · exact congrArg (fun f => (f b).1 s i) e
          · exact congrArg (fun f => (f b).2 s j) e
    _ ≤ _ := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Nat.cast_pow]
        refine (pow_le_pow_left₀ zero_le (block_count big) _).trans_eq ?_
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool]
        rw [mul_pow]; push_cast; ring
end
theorem subsets_catch (l l' row col blocks u u' R : ℕ) (apart : l ≠ l') (fit : (Made.bits [blocks, u, row]).fits (counts.getD l 0))
    (fit' : (Made.bits [blocks, u', col]).fits (counts.getD l' 0)) (y : List ℕ → ZMod p) :
    Pr counts (fun raw => ¬ subsetsF y ((Made.bits [blocks, u, row]).val gen (raw l)) ((Made.bits [blocks, u', col]).val gen (raw l')) row col blocks u u' R)
      ≤ up (errSubsets blocks u u') := by
  classical
  simp only [subsetsF, Classical.not_imp]
  refine Pr_unless fun no => ?_
  obtain ⟨i₀, j₀, big⟩ : ∃ (i : Fin (row + 1)) (j : Fin (col + 1)), ¬ smallF (4 * R) (y [i, j]) := by
    by_contra! h
    refine no fun k hk => ?_
    obtain _ | ⟨hi, _ | ⟨hj, ⟨⟩⟩⟩ := hk
    exact h ⟨_, Nat.lt_succ_of_le hi⟩ ⟨_, Nat.lt_succ_of_le hj⟩
  have ins {a b c : ℕ} (x : Fin (a + 1)) (y : Fin (b + 1)) (z : Fin (c + 1)) : In [x.1, y.1, z.1] [a, b, c] := .cons x.is_le (.cons y.is_le (.cons z.is_le .nil))
  have inj {a b c : ℕ} {x x' : Fin (a + 1)} {y y' : Fin (b + 1)} {z z' : Fin (c + 1)} (e : flat [a, b, c] [x, y, z] = flat [a, b, c] [x', y', z']) :
      x = x' ∧ y = y' ∧ z = z' := by simpa [Fin.ext_iff] using flat_inj (ins x y z) (ins x' y' z') e
  let place : Fin (blocks + 1) × (Fin (u + 1) × Fin (row + 1) ⊕ Fin (u' + 1) × Fin (col + 1)) → ℕ × ℕ
    | (b, .inl (s, i)) => (l, flat [blocks, u, row] [b, s, i])
    | (b, .inr (s, j)) => (l', flat [blocks, u', col] [b, s, j])
  refine (Pr_mono fun raw h b s s' => ?_).trans ((law_bits place ?_ ?_ fun x => ∀ b, passes (fun i j => y [i.1, j.1]) R
    (fun s i => x (b, .inl (s, i))) fun s j => x (b, .inr (s, j))).trans_le (up_mono ?_))
  · have := h _ (ins b s s')
    simp only [sum_range, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, bits_val gen (ins _ _ _)] at this
    exact this
  · rintro ⟨b, ⟨s, i⟩ | ⟨s, i⟩⟩ ⟨b', ⟨s', i'⟩ | ⟨s', i'⟩⟩ e
    · obtain ⟨rfl, rfl, rfl⟩ := inj (congrArg Prod.snd e); rfl
    · exact absurd (congrArg Prod.fst e) apart
    · exact absurd (congrArg Prod.fst e) apart.symm
    · obtain ⟨rfl, rfl, rfl⟩ := inj (congrArg Prod.snd e); rfl
  · rintro ⟨b, ⟨s, i⟩ | ⟨s, i⟩⟩
    · exact (flat_lt (ins b s i)).trans_le (of_decide_eq_true fit)
    · exact (flat_lt (ins b s i)).trans_le (of_decide_eq_true fit')
  · convert blocks_count (β := Fin (blocks + 1)) (U := Fin (u + 1)) (U' := Fin (u' + 1)) (Y := fun (i : Fin (row + 1)) (j : Fin (col + 1)) => y [i.1, j.1]) big
    simp only [errSubsets, Fintype.card_fin]
end KL
