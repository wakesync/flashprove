-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights on a root's message and on its folded row. -/
import Direct.BinaryLayout
import Direct.Twins.BinaryRoot
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL KL.RulesKit Finset
section
variable {α β : Type}
/-- The result of a twin that only computes. -/
def V.value [Nonempty β] (m : V β) : β := Classical.epsilon (m = pure ·)
@[simp] theorem V.value_pure [Nonempty β] (b : β) : (pure b : V β).value = b := by
  have := congrFun (Classical.epsilon_spec (p := ((pure b : V β) = pure ·)) ⟨b, rfl⟩) fun x _ => if x = b then .fail else .toss .fail
  have := congrFun this (Classical.choice (by constructor; constructor <;> exact default))
  simp [pure] at this; exact this
theorem mapM_values {l : List α} {f : α → V β} (g : α → β) (h : ∀ a ∈ l, f a = pure (g a)) : l.mapM f = pure (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih fun b m => h b (by simp [m])]
theorem flatMapM_values {l : List α} {f : α → V (List β)} (g : α → List β) (h : ∀ a ∈ l, f a = pure (g a)) : l.flatMapM f = pure (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih fun b m => h b (by simp [m])]
theorem sum_cycle (s t u : Finset ℕ) (f : ℕ → ℕ → ℕ → E) : ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem clipE_in {shape l : List ℕ} (f : ValuesE) (h : List.Forall₂ (· < ·) l shape) : clip (tops shape) f l = f l :=
  if_pos (List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt))

/-! ## Sums that read a message on (card, address) -/
def unitAt (card a : ℕ) : ℕ → ℕ → E := fun c x => if c = card ∧ x = a then 1 else 0
def ReadsWords (c n : ℕ) (φ : (ℕ → ℕ → E) → E) : Prop := ∀ M, φ M = ∑ card ∈ range c, ∑ a ∈ range n, φ (unitAt card a) * M card a
namespace ReadsWords
variable {c n : ℕ} {φ ψ : (ℕ → ℕ → E) → E}
theorem entry {card a} (h : card < c) (h' : a < n) : ReadsWords c n (· card a) := fun M => by simp [unitAt, ite_and, h, h']
theorem zero : ReadsWords c n fun _ => 0 := fun M => by simp
theorem add (h : ReadsWords c n φ) (g : ReadsWords c n ψ) : ReadsWords c n fun M => φ M + ψ M := fun M => by
  simp only [add_mul, sum_add_distrib, ← h M, ← g M]
theorem mul (x : E) (h : ReadsWords c n φ) : ReadsWords c n fun M => x * φ M := fun M => by simp only [mul_assoc, ← mul_sum, ← h M]
theorem ite {p} [Decidable p] (h : p → ReadsWords c n φ) : ReadsWords c n fun M => if p then φ M else 0 := by split; exacts [h ‹_›, zero]
theorem list {l : List α} {f : α → _} (h : ∀ a ∈ l, ReadsWords c n (f a)) : ReadsWords c n fun M => (l.map (f · M)).sum := by
  induction l with
  | nil => exact zero
  | cons a l ih => exact (h a (by simp)).add (ih fun b m => h b (by simp [m]))
theorem upTo {m} {f : ℕ → _} (h : ∀ a < m, ReadsWords c n (f a)) : ReadsWords c n fun M => ∑ a ∈ range m, f a M := by
  induction m with
  | zero => exact zero
  | succ m ih => simp only [sum_range_succ]; exact (ih fun a l => h a (by omega)).add (h m (by omega))
end ReadsWords
def cornerE : ℕ → ℕ → List E | 0, _ => [] | n + 1, i => (if i % 2 = 1 then 1 else 0) :: cornerE n (i / 2)
theorem cornerE_length : ∀ n i, (cornerE n i).length = n | 0, _ => rfl | n + 1, _ => congrArg (· + 1) (cornerE_length n _)
theorem weight_cornerE : ∀ {n i j}, i < 2 ^ n → j < 2 ^ n → weight (cornerE n i) j = if j = i then 1 else 0
  | 0, _, _, a, b => (if_pos (by omega)).symm
  | n + 1, _, _, a, b => by
    rw [cornerE, weight, weight_cornerE (by omega) (by omega)]; split_ifs <;> first | omega | simp
end
variable [Setting]
local notation "c" => Setting.parameters.cards
def oneCard (card : ℕ) : ValuesE := fun l => if l = [card] then 1 else 0

/-! ## Terms on tables, and weights on rows -/
def _root_.Readable.RootTerm.V.weight (x : RootTerm.V) (card : ℕ) : ℕ → ℕ → ℕ → E := (x.onPlace (oneCard card)).value
def WeighsPlaces (x : RootTerm.V) (t : Hashed) (w : ℕ → ℕ → ℕ → ℕ → E) : Prop := ∀ onCard, ∃ p, (x.onPlace onCard = pure p ∧ x.byBlock = none) ∧
  ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, p j1 a j2 = ∑ card ∈ range c, onCard [card] * w card j1 a j2
abbrev BlockValueV := WordBlock → (ℕ → ℕ → ℕ → ℕ → E) → List E → V E
/-- v has the weights w(card, j1, a, word). -/
def WeighsBlocks (v : BlockValueV) (t : Hashed) (w : ℕ → ℕ → ℕ → ℕ → E) : Prop := ∀ b : WordBlock, 2 ^ b.size ∣ b.a → b.a + 2 ^ b.size * b.many ≤ t.A →
  128 * b.slices = t.J2 * t.rows → ∀ f r, b.size + 6 ≤ r.length → v b f r = pure (∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ m ∈ range b.slices,
    ∑ run ∈ range b.many, ∑ i ∈ range (2 ^ b.size), ∑ k ∈ range 64, f card j1 m run * (weight (r.take 6) k * weight ((r.drop 6).take b.size) i) *
      w card j1 (b.a + 2 ^ b.size * run + i) (64 * m + k))
def blockWeight (v : BlockValueV) (t : Hashed) (card j1 a k : ℕ) : E := (v ⟨t, 0, t.J2 * t.rows / 128, 6, a, 1, 0, 0⟩
  (fun x y m _ => if x = card ∧ y = j1 ∧ m = k / 64 then 1 else 0) (cornerE 6 (k % 64))).value
theorem WeighsBlocks.weight {v t w} (h : WeighsBlocks v t w) (whole : 128 ∣ t.J2 * t.rows) :
    ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ k < t.J2 * t.rows / 2, blockWeight v t card j1 a k = w card j1 a k := fun card hc j1 h1 a h2 k h3 => by
  rw [blockWeight, h _ (one_dvd _) (by simpa) (Nat.mul_div_cancel' whole) _ _ (cornerE_length ..).ge, V.value_pure, List.take_of_length_le (cornerE_length ..).le]
  simp +contextual [ite_and, hc, h1, show k / 64 < t.J2 * t.rows / 128 by omega, RulesKit.weight]
  rw [sum_congr rfl fun j m => by rw [weight_cornerE (n := 6) (i := k % 64) (by omega) (mem_range.1 m)]]; simp [Nat.mod_lt, Nat.div_add_mod]
def _root_.Readable.RootTerm.V.Linear (x : RootTerm.V) (t : Hashed) : Prop := WeighsPlaces x t x.weight ∨
  (128 ∣ t.J2 * t.rows ∧ 2 ∣ t.rows) ∧ ∃ v ∈ x.byBlock, ∃ w, WeighsBlocks v t w
def _root_.Readable.RootTerm.V.onWord (x : RootTerm.V) (t : Hashed) (card j1 a j2 pair : ℕ) : E :=
  x.byBlock.elim (x.weight card j1 a j2 * x.onPair pair) (blockWeight · t card j1 a (t.rows / 2 * j2 + pair))
theorem WeighsPlaces.weight {x t w} (h : WeighsPlaces x t w) : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, x.weight card j1 a j2 = w card j1 a j2 :=
  fun card hc j1 h1 a h2 j2 h3 => by
    obtain ⟨p, ⟨e, -⟩, v⟩ := h (oneCard card)
    simp [RootTerm.V.weight, e, v j1 h1 a h2 j2 h3, oneCard, hc]
theorem WeighsPlaces.linear {x t w} (h : WeighsPlaces x t w) : x.Linear t := .inl fun onCard => (h onCard).imp fun _ g => ⟨g.1, fun j1 h1 a h2 j2 h3 =>
  (g.2 j1 h1 a h2 j2 h3).trans (sum_congr rfl fun _ m => by rw [h.weight _ (mem_range.1 m) j1 h1 a h2 j2 h3])⟩
/-- The term on words Ω(card, j1, a, word). -/
def termValue (t : Hashed) (x : RootTerm.V) (Ω : ℕ → ℕ → ℕ → ℕ → E) : E := ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A,
  ∑ j2 ∈ range t.J2, ∑ pair ∈ range (t.rows / 2), x.onWord t card j1 a j2 pair * Ω card j1 a (t.rows / 2 * j2 + pair)
theorem WeighsBlocks.value {x : RootTerm.V} {v t w} (h : WeighsBlocks v t w) (e : v ∈ x.byBlock) (whole : 128 ∣ t.J2 * t.rows ∧ 2 ∣ t.rows) (Ω) :
    termValue t x Ω = ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, ∑ k ∈ range (t.J2 * t.rows / 2), w card j1 a k * Ω card j1 a k :=
  sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => by
    rw [← sum_congr rfl fun k m => congrArg (· * _) (h.weight whole.1 _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d) k (mem_range.1 m)),
      Nat.mul_div_assoc _ whole.2, sum_range_mul]
    simp only [RootTerm.V.onWord, show x.byBlock = _ from e, Option.elim_some]
abbrev RowWeightsV := ValuesE → List E → V ValuesE
def rowWeight (n : ℕ) (ψ : RowWeightsV) (card i : ℕ) : E := (ψ (oneCard card) (cornerE (log2 n) i)).value []
def WeighsRow (n : ℕ) (ψ : RowWeightsV) (w : ℕ → ℕ → E) : Prop := ∀ onCard point, point.length = log2 n → ∃ v, ψ onCard point = pure v ∧
  v [] = ∑ card ∈ range c, ∑ i ∈ range n, onCard [card] * weight point i * w card i
def RowLinear (n : ℕ) (ψ : RowWeightsV) : Prop := WeighsRow n ψ (rowWeight n ψ)
theorem WeighsRow.weight {n ψ w} (h : WeighsRow n ψ w) : ∀ card < c, ∀ i < n, rowWeight n ψ card i = w card i := fun card hc i hi => by
  obtain ⟨p, e, v⟩ := h (oneCard card) _ (cornerE_length _ i)
  have := le_two_pow n
  rw [rowWeight, e, V.value_pure, v, sum_congr rfl fun _ _ => sum_congr rfl fun j m => by rw [weight_cornerE (by omega) ((mem_range.1 m).trans_le this)]]
  simp [oneCard, hc, hi]
theorem WeighsRow.linear {n ψ w} (h : WeighsRow n ψ w) : RowLinear n ψ := fun onCard point len => (h onCard point len).imp fun _ g => ⟨g.1,
  g.2.trans (sum_congr rfl fun _ m => sum_congr rfl fun _ m' => by rw [h.weight _ (mem_range.1 m) _ (mem_range.1 m')])⟩
/-- Weights times a row g(card, i). -/
def rowValue (x : ℕ × RowWeightsV) (g : ℕ → ℕ → E) : E := ∑ card ∈ range c, ∑ i ∈ range x.1, rowWeight x.1 x.2 card i * g card i

/-! ## All terms on a root -/
variable (root : BinaryRoot.V) (terms : Hashed → List RootTerm.V)
def onTables (M : ℕ → ℕ → E) : E :=
  (root.tables.map fun t => ((terms t).map (termValue t · fun card => root.toRootLayout.word (M card) t)).sum).sum
def onIslands (M : ℕ → ℕ → E) : E :=
  ((root.toRootLayout.islands.zip root.folded).map fun q => rowValue q.2 fun card => islandAt (M card) q.1).sum
/-- The weight on (card, column, row). -/
def _root_.Readable.BinaryRoot.V.weight (card i r : ℕ) : E := onTables root terms (unitAt card (64 * i + r)) + onIslands root (unitAt card (64 * i + r))
/-- What the weights rest on. -/
structure Weighed : Prop where
  (fits : ∃ tails, root.toRootLayout.Fits tails root.tables (root.folded.map (·.1))) (nodup : root.tables.Nodup)
  (terms : ∀ t ∈ root.tables, ∀ x ∈ terms t, x.Linear t) (rows : ∀ x ∈ root.folded, RowLinear x.1 x.2)
variable {root terms} (ok : Weighed root terms)
theorem island_mem {q} (m : q ∈ root.toRootLayout.islands.zip root.folded) : (q.1, q.2.1) ∈ root.toRootLayout.islands.zip (root.folded.map (·.1)) := by
  rw [List.zip_map_right]; exact List.mem_map_of_mem m
theorem eqE_pure (r : List E) : ∃ v, eqE.V r = pure v ∧ ∀ i < 2 ^ r.length, v [i] = weight r i := ⟨_, rfl, fun _ h => clipE_in _ (by simpa)⟩
include ok
theorem Weighed.total (M) : onTables root terms M + onIslands root M =
    ∑ card ∈ range c, ∑ i ∈ range root.toRootLayout.length, ∑ r ∈ range 64, root.weight terms card i r * M card (64 * i + r) := by
  obtain ⟨_, fits⟩ := ok.fits
  have : ReadsWords c (root.toRootLayout.length * 64) fun M => onTables root terms M + onIslands root M := by
    refine .add (.list fun t _ => .list fun x _ => .upTo fun card hc => .upTo fun _ _ => .upTo fun _ _ => .upTo fun _ _ => .upTo fun _ _ => .mul _ <|
      .list fun b _ => .ite fun _ => .upTo fun _ _ => .upTo fun _ _ => .upTo fun _ _ => .upTo fun _ _ => .ite fun _ => .list fun q m => .ite fun h => .entry hc ?_)
      (.list fun q m => .upTo fun card hc => .upTo fun i hi => .mul _ (.add (.entry hc ?_) (.mul _ (.entry hc ?_))))
    · have := fits.part_in m; omega
    all_goals have := fits.island_in (island_mem m); have := (fits.islands _ (island_mem m)).2.2.1; dsimp only at *; omega
  refine (this M).trans (sum_congr rfl fun _ _ => ?_)
  rw [sum_range_mul]; rfl
theorem Weighed.stream (factor onCard) {r : List E} (len : r.length = 6 + log2 root.toRootLayout.length) :
    ∃ v, streamValue.V root terms factor onCard r = pure v ∧ v [] = factor * onTables root terms fun card a => onCard [card] * weight r a := by
  obtain ⟨_, fits⟩ := ok.fits
  choose eq pure_eq eq_val using eqE_pure
  let L := root.toRootLayout
  simp only [streamValue.V, pure_eq, pure_bind]
  rw [flatMapM_values fun b => (terms b.table).map fun x => factor * termValue b.table x fun card j1 a w => onCard [card] * b.word (L.streamed (weight r)) j1 a w]
  · refine ⟨_, rfl, (clipE_in _ .nil).trans ?_⟩
    have scale (x : E) (t j1 a w) : L.word (x * weight r ·) t j1 a w = (L.blocks.map fun b => if b.table = t then x * b.word (L.streamed (weight r)) j1 a w else 0).sum := by
      simp only [RootLayout.word, WordBlock.word, RootLayout.streamed, mul_sum, mul_ite, mul_zero, ← List.sum_map_mul_left]
    simp only [onNone, onTables, show ∀ x t, root.toRootLayout.word (x * weight r ·) t = _ from fun x t => funext₃ (scale x t)]
    have inside := fun b m => (fits.blocks b m).1
    change ∀ b ∈ L.blocks, _ at inside; change (L.blocks.flatMap _).sum = _
    generalize L.blocks = l at inside ⊢
    induction l with
    | nil => simp [termValue]
    | cons b l ih =>
      rw [List.flatMap_cons, List.sum_append, ih fun b m => inside b (.tail _ m)]
      simp only [List.map_cons, List.sum_cons, termValue, mul_add,
        sum_add_distrib, List.sum_map_add, List.sum_map_mul_left]
      congr 2
      rw [← List.sum_toFinset _ ok.nodup, sum_eq_single_of_mem b.table (List.mem_toFinset.2 (inside b (.head _))) fun t _ ne => by simp [ne.symm]]
      simp
  refine fun b m => mapM_values _ fun x hx => ?_
  obtain ⟨mem, wide, -, -, le, -, top⟩ := fits.blocks b m
  obtain u | ⟨whole, v, e, w, u⟩ := ok.terms _ mem x hx; swap
  · obtain ⟨aligned, cut⟩ := fits.whole b m; obtain ⟨first, six, slices⟩ := cut whole.1
    rw [u.value e whole, show x.byBlock = _ from e, Option.elim_some, u b aligned wide slices _ _ (by omega), mul_sum]
    refine congrArg _ (sum_congr rfl fun card _ => ?_)
    rw [mul_sum]; refine sum_congr rfl fun j1 h1 => ?_
    simp only [WordBlock.word, mul_sum, first, zero_add]
    rw [sum_comm, sum_cycle (range b.table.A)]; refine sum_congr rfl fun run h3 => ?_
    rw [sum_comm, sum_cycle (range b.table.A)]; refine sum_congr rfl fun i h4 => ?_
    rw [sum_cycle (range b.table.A)]; refine sum_congr rfl fun s h5 => ?_
    rw [sum_cycle (range b.table.A)]; refine sum_congr (by rw [six]; rfl) fun k h6 => ?_
    rw [mem_range] at h1 h3 h4 h5 h6
    rw [sum_eq_single_of_mem (b.a + 2 ^ b.size * run + i) (mem_range.2 (by nlinarith)) fun a _ ne => by simp [ne],
      sum_eq_single_of_mem (2 ^ b.width * s + k) (mem_range.2 (by rw [six] at h6 ⊢; omega)) fun a _ ne => by simp [ne.symm], if_pos ⟨rfl, rfl⟩,
      clipE_in _ (by simp [*]), show (r.drop 6).take b.size = (r.take (b.size + 6)).drop 6 by simp [List.drop_take], show 64 * s = 2 ^ 6 * s from rfl, ← six]
    simp only [onFirst, onNone, show digits.V [(j1, b.table.J1), (s, b.slices), (run, b.many)] = b.number j1 s run by simp [digits.V, WordBlock.number]]
    have key (x A u y : E) : x * A * factor * u * y = factor * (y * (x * (A * u))) := by ring
    exact (key ..).trans (congrArg (fun z => factor * (_ * (_ * z))) (fits.on_block len m h1 h5 h3 h4 h6 (eq_val _) (eq_val _) fun u hu => by
      exact clipE_in _ (.cons hu .nil)).symm)
  obtain ⟨p, ⟨e, plain⟩, val⟩ := u onCard
  rw [plain, Option.elim_none, e, pure_bind]; refine congrArg _ (.symm ?_)
  simp only [termValue, RootTerm.V.onWord, plain, Option.elim_none]; rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j1 h1 => ?_
  rw [sum_cycle, mul_sum]
  refine sum_congr rfl fun j2 h2 => ?_
  rw [← sum_cycle, sum_congr rfl fun a h3 => sum_congr rfl fun pair _ => show _ = p j1 a j2 * x.onPair pair * b.word (L.streamed (weight r)) j1 a (b.table.rows / 2 * j2 + pair) by
    rw [val j1 (mem_range.1 h1) a (mem_range.1 h3) j2 (mem_range.1 h2), sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring]
  simp only [WordBlock.word, mul_sum]
  rw [sum_cycle]; refine sum_congr rfl fun run h3 => ?_
  rw [sum_cycle]; refine sum_congr rfl fun i h4 => ?_
  rw [mem_range] at h1 h2 h3 h4
  rw [clipE_in _ (by simp [*]), sum_cycle]
  simp only [onFirst, onNone, mul_sum, sum_mul]
  refine sum_congr rfl fun s h5 => ?_
  rw [mem_range] at h5
  rw [clipE_in _ (by simp [*]), clipE_in _ (by simp [*]), sum_cycle]
  simp only [onFirst, onNone]
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun k h6 => ?_
  rw [mem_range] at h6
  rw [sum_comm, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun pair _ => ?_
  rw [sum_eq_single_of_mem (b.a + 2 ^ b.size * run + i) (mem_range.2 (by nlinarith)) fun a _ ne => by simp [ne],
    eq_val _ i (by rwa [List.length_drop, List.length_take_of_le (by omega), Nat.add_sub_cancel]), eq_val _ k (by rwa [List.length_take_of_le (by omega)])]
  simp only [show digits.V [(j1, b.table.J1), (s, b.slices), (run, b.many)] = b.number j1 s run by simp [digits.V, WordBlock.number], true_and]
  have key (p x A u v : E) : factor * (p * x * (A * (u * v))) = p * (A * (1 * u * x * factor)) * v := by ring
  split_ifs; swap; · ring
  exact (congrArg (fun z => factor * (_ * z)) (fits.on_block len m h1 h5 h3 h4 h6 (eq_val _) (eq_val _) fun u hu => by exact clipE_in _ (.cons hu .nil))).trans (key ..)
/-- **The weights on the folded row.** -/
theorem Weighed.folded {fold : OutcomeE.V} (six : fold.point.length = 6) (onColumn) : WeighsRow root.toRootLayout.length (foldedWeights.V root terms fold c onColumn)
    fun card i => fold.factor * Lines.fold fold.point (root.weight terms card i) 0 - onColumn (c * i + card) := fun onCard point len => by
  obtain ⟨_, fits⟩ := ok.fits
  obtain ⟨v, e, val⟩ := ok.stream fold.factor onCard (r := fold.point ++ point) (by simp [six, len])
  choose eq pure_eq eq_val using eqE_pure
  simp only [foldedWeights.V, pure_eq, pure_bind, e, map_pure, val]
  rw [mapM_values fun q => fold.factor * rowValue q.2 fun card => islandAt (onCard [card] * weight (fold.point ++ point) ·) q.1]
  · have all := ok.total fun card a => onCard [card] * weight (fold.point ++ point) a
    rw [ite_eq_right_iff.2 fun h => by rw [onTables, List.isEmpty_iff.1 h]; simp]
    refine ⟨_, rfl, (clipE_in _ .nil).trans ?_⟩
    rw [clipE_in _ .nil, List.sum_map_mul_left]
    refine (add_assoc ..).trans ((congrArg _ ((mul_add ..).symm.trans (congrArg _ all))).trans ?_)
    simp only [onNone, mul_sum, ← sum_add_distrib, mul_sub, fold_sum, six]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun i _ => (neg_add_eq_sub ..).trans (congrArg (· - _) (sum_congr rfl fun r hr => ?_))
    rw [show weight _ (64 * i + r) = _ from weight_split (n := 6) _ _ (mem_range.1 hr), ← six]; simp; ring
  intro q m
  obtain ⟨len', val'⟩ := fits.on_island six len (island_mem m) (eq_val _)
  obtain ⟨u, e', val''⟩ := ok.rows _ (List.of_mem_zip m).2 onCard _ len'
  rw [e', pure_bind, val'', clipE_in _ .nil]
  simp only [onNone, rowValue, mul_sum]
  refine congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun i hi => ?_)
  have := val' i (mem_range.1 hi)
  simp only [islandAt, sum_range_succ, sum_range_zero] at this ⊢
  linear_combination -fold.factor * rowWeight q.2.1 q.2.2 _ i * onCard [_] * this
end Readable.Direct
