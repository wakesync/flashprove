-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 4 of the fingerprint, and what agreement with the words says of the bits. -/
import Direct.FingerprintFacts
import Direct.QueryCopies
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
theorem copy_sum {J1 A R r count first : ℕ} (le : r ≤ R) (fit : first + count ≤ J1 * A) (g : ℕ → ℕ → ℕ → E) (T : ℕ → ℕ → E) :
    (∑ j1 ∈ range J1, ∑ a ∈ range A, ∑ k ∈ range R, g j1 a k * ∑ d ∈ range count, if A * j1 + a = first + d then if k < r then T d k else 0 else 0) =
      ∑ d ∈ range count, ∑ k ∈ range r, g ((first + d) / A) ((first + d) % A) k * T d k := by
  rw [sum_divMod J1 A fun x j1 a => ∑ k ∈ range R, g j1 a k * ∑ d ∈ range count, if x = first + d then if k < r then T d k else 0 else 0]
  simp only [mul_sum, sum_comm (t := range count)]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_eq_single_of_mem (first + d) (mem_range.2 (by have := mem_range.1 hd; omega)) fun x _ ne => by simp [ne],
    ← sum_subset (range_mono le) fun k _ no => by rw [if_pos rfl, if_neg (mt mem_range.2 no), mul_zero]]
  exact sum_congr rfl fun k hk => by rw [if_pos rfl, if_pos (mem_range.1 hk)]
theorem Slab.print_list {α : Type} (t : Slab) (n k) (g : α → ℕ → ℕ → ℕ → ℕ → ℕ → E) (l : List α) :
    t.print n k (fun card j1 a j2 q => (l.map (g · card j1 a j2 q)).sum) = (l.map fun x => t.print n k (g x)).sum := by
  induction l with
  | nil => simp [print]
  | cons x l ih => rw [List.map_cons, List.sum_cons, ← ih]; simp only [List.map_cons, List.sum_cons, print, mul_add, sum_add_distrib]
variable [Setting] {Ω : Hashes} {θ : Tabs F} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State}
  {f : Fingerprint.V} {t : Printed.V} {hashed : List Hashed} {plainly : Prop}
local notation "c" => Setting.parameters.cards

theorem hashed_rows {u : Table.V} (plain : u.coded = []) : (Table.asHashed.V u).rows = Table.rows.V u := by
  delta Table.asHashed.V Table.words.V; simp [plain]
theorem WeighsPlaces.value {x u w} (h : WeighsPlaces x u w) (Ω) : termValue u x Ω = ∑ card ∈ range c, ∑ j1 ∈ range u.J1, ∑ a ∈ range u.A,
    ∑ j2 ∈ range u.J2, ∑ k ∈ range (u.rows / 2), w card j1 a j2 * x.onPair k * Ω card j1 a (u.rows / 2 * j2 + k) :=
  sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => sum_congr rfl fun _ e => by
    simp only [RootTerm.V.onWord, (h 0).choose_spec.1.2, Option.elim_none]
    rw [h.weight _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d) _ (mem_range.1 e)]
theorem onWords_eq (formed : f.Formed hashed plainly) (m : t ∈ f.tables) (K : Factors ValuesE) (S : E) : ∃ l, Printed.onWords.V t K S = pure l ∧
    (∀ x ∈ l, x.1 ∈ hashed ∧ x.2.Linear x.1) ∧ ∀ Ω, termsWorth Ω l = S * t.slab.print c (K.map fun v n => v [n]) (t.target Ω) := by
  have held := (formed.held t m).2
  delta Printed.onWords.V; simp only [pure_bind]
  generalize e : clip _ (Factors.onPlaceE.V K t.toTable.A).entry = onA
  have place (a) (h : a < t.toTable.A) : onA [a] = K.b1 [a % 4096] * K.b2 [a / 4096] :=
    e ▸ (clip_at h _).trans (onPlace_eq h (K.b1 [·]) (K.b2 [·]))
  unfold Printed.V.target
  split_ifs at held ⊢
  · generalize e : RootTerm.V.mk _ _ _ = x
    have w : WeighsPlaces x (Table.asHashed.V t.toTable) fun card j1 a j2 => S * Factors.onChunkE.V K t card j1 j2 * onA [a] := fun onCard => by
      subst e
      refine ⟨_, ⟨rfl, rfl⟩, fun j1 (h1 : j1 < t.toTable.J1) a _ j2 (h2 : j2 < t.toTable.J2) => ?_⟩
      rw [clip_at₂ h1 h2]; simp only [onFirst, onNone, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    refine ⟨_, rfl, List.forall_mem_singleton.2 ⟨held.1, w.linear⟩, fun Ω => ?_⟩
    simp only [termsWorth, List.map_singleton, List.sum_singleton, w.value, Slab.print, mul_sum, Hashes.pair]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun a ha => sum_congr rfl fun _ _ => ?_
    rw [← sum_subset (range_mono (Nat.div_le_div_right held.2.2)) fun k _ no => by rw [if_neg (mt mem_range.2 no), mul_zero, mul_zero]]
    refine sum_congr rfl fun k hk => ?_
    rw [if_pos (mem_range.1 hk), place a (mem_range.1 ha), ← e]
    delta Factors.onChunkE.V; simp only [Factors.map, Printed.V.slab, Table.V.slab]; ring
  generalize e : (fun x : Queried.V × LeafV => (Table.asHashed.V x.1.table.toTable, RootTerm.V.mk _ _ _)) = term
  have one : t.toTable.J2 = 1 := held.1
  have fit x (hx : x ∈ t.queried) : x.1.first + x.1.count ≤ t.toTable.J1 * t.toTable.A := by
    have : _ ≤ t.toTable.J1 * t.toTable.A * t.toTable.J2 := (held.2 x hx).2.2.2.1
    rwa [one, mul_one] at this
  have w x (hx : x ∈ t.queried) : let u := x.1.table.toTable; let sides := x.2.shape[0]! / x.1.count
      WeighsPlaces (term x).2 (Table.asHashed.V u) fun card j1 a j2 => ∑ d ∈ range x.1.count,
        S * Factors.onChunkE.V K t card ((x.1.first + d) / t.toTable.A) 0 * onA [(x.1.first + d) % t.toTable.A] *
        parities x.2.entry [x.1.count * (card / (c / sides)) + d, digits.V [(card / (c / sides), sides), (j1, u.J1), (a, u.A), (j2, u.J2)]] := fun onCard => by
    subst e
    refine ⟨_, ⟨rfl, rfl⟩, fun j1 _ a _ j2 _ => ?_⟩
    have whole := Nat.mul_div_cancel' (held.2 x hx).2.2.2.2
    generalize x.2.shape[0]! / x.1.count = sides at *
    generalize c / sides = n at *
    rw [← whole, ← sum_divMod sides n fun card side _ => onCard [card] * ∑ d ∈ range x.1.count,
      S * Factors.onChunkE.V K t card ((x.1.first + d) / t.toTable.A) 0 * onA [(x.1.first + d) % t.toTable.A] * parities x.2.entry
        [x.1.count * side + d, digits.V [(side, sides), (j1, x.1.table.toTable.J1), (a, x.1.table.toTable.A), (j2, x.1.table.toTable.J2)]]]
    refine sum_congr rfl fun side hs => ?_
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [mem_range] at hs hd
    have lt : x.1.first + d < t.toTable.J1 * t.toTable.A := by have := fit x hx; omega
    rw [clip_at₂ hs ((Nat.add_lt_add_left hd _).trans_le (held.2 x hx).2.2.2.1)]
    simp only [onFirst, onNone, mul_assoc (ite _ _ _)]
    rw [pick_digits, if_pos lt, clip, if_pos (.cons (Nat.le_sub_one_of_lt hs)
      (.cons (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (mul_comm t.toTable.J1 _ ▸ lt))) (.cons le_rfl .nil)))]
    simp only [onFirst, onNone, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have key x : (term x).1 = Table.asHashed.V x.1.table.toTable ∧ (term x).2.onPair = (K.d [·]) := e ▸ ⟨rfl, rfl⟩
  refine ⟨_, rfl, List.forall_mem_map.2 fun x hx => (key x).1 ▸ ⟨(held.2 x hx).1, (w x hx).linear⟩, fun Ω => ?_⟩
  rw [Slab.print_list, termsWorth, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  rw [Function.comp_apply, (key x).1, (w x hx).value, (key x).2, Slab.print, mul_sum]
  refine sum_congr rfl fun card _ => ?_
  simp only [held.1, range_one, sum_singleton, Hashes.pair, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  refine Eq.trans ?_ (congrArg _ (copy_sum (Nat.div_le_div_right (held.2 x hx).2.2.1) (fit x hx) _ _).symm)
  simp only [sum_mul, mul_sum, sum_comm (t := range x.1.count)]
  refine sum_congr rfl fun d hd => ?_
  simp only [sum_comm (t := range ((Table.asHashed.V x.1.table.toTable).rows / 2))]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [place _ (Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by have := fit x hx; have := mem_range.1 hd; rw [z] at *; omega))]
  delta Factors.onChunkE.V; simp only [Factors.map, Printed.V.slab, Table.V.slab, one]; ring

theorem wp_weighWords [Judge] (formed : f.Formed b.hashed plainly) : wp (Fingerprint.weighWords.V f) (b, q, i, o, s) fun _ p =>
    ∃ b', p = (b', q, i, o, s) ∧ f.Weighed b b' := by
  delta Fingerprint.weighWords.V Factors.mapV; simp only [pure_bind]
  generalize hk : Factors.mk (α := ValuesE) _ _ _ _ _ = K
  have one (x : ℕ × LeafV) {j} (h : j < x.1) : clip (tops [roundUp x.1 32]) (onFirst fun j => onNone (columnsOf x.2.entry [j])) [j] = spell 128 (x.2 [·, j]) :=
    clip_at (by unfold roundUp ceilDiv; omega) _
  wp_step
  refine wp_mono (wp_flatMapM (fun done l s' => s' = s ∧ (∀ x ∈ l, x.1 ∈ b.hashed ∧ x.2.Linear x.1) ∧
    ∀ Ω, termsWorth Ω l = -Bin.ext f.scale.entry [] * printOf done (·.slab) c (·.target Ω) f.coinsE) ⟨rfl, nofun, fun _ => (mul_zero _).symm⟩ ?_) ?_
  · rintro done t rest l _ e ⟨rfl, ok, worth⟩
    have m : t ∈ f.tables := by simp [e]
    obtain ⟨l', is, ok', worth'⟩ := onWords_eq formed m K (-Bin.ext f.scale.entry [])
    refine is ▸ wp_pure ⟨rfl, List.forall_mem_append.2 ⟨ok, ok'⟩, fun Ω => ?_⟩
    have a := formed.sized.each _ (List.mem_map_of_mem m)
    have := print_factors (ts := [t.slab]) (k := K.map fun v n => v [n]) (k' := f.coinsE) (pair := fun _ => t.target Ω)
      (by subst hk; simp only [Factors.map, Fingerprint.V.coinsE, Fingerprint.V.coins]; exact fun i hi => one _ (hi.trans_le formed.sized.b1))
      (by subst hk; simp only [Factors.map, Fingerprint.V.coinsE, Fingerprint.V.coins]; exact fun i hi => one _ (hi.trans_le formed.sized.c1))
      (by subst hk; simp only [Factors.map, Fingerprint.V.coinsE, Fingerprint.V.coins]; exact List.forall_mem_singleton.2
            ⟨fun _ h => one _ (a.1 _ h), fun _ h => one _ (h.trans_le a.2.1), fun _ h => one _ (h.trans_le a.2.2)⟩)
    simp only [print, List.map_singleton, List.sum_singleton] at this
    simp only [termsWorth, printOf, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at worth worth' ⊢
    rw [worth, worth', this, mul_add]
  rintro l _ ⟨rfl, ok, worth⟩
  refine wp_modifyGet ⟨_, rfl, rfl, fun x m => (List.mem_append.1 m).symm.imp_right (ok x), fun Ω => ?_⟩
  simp only [termsWorth, List.map_append, List.sum_append] at worth ⊢
  rw [worth, Fingerprint.V.aim]; ring

/-! ## Bits -/
/-- A column of a hashed table's bits, and then zeros. -/
def Hashes.column (Ω : Hashes) (u : Hashed) (card j1 a j2 lane row : ℕ) : F := if row < u.rows then Ω.bits u [card, j1, a, u.rows * j2 + row, lane] else 0
theorem column_pair {u : Hashed} (even : 2 ∣ u.rows) {card j1 a j2 lane} (h0 : card < c) (h1 : j1 < u.J1) (h2 : a < u.A) (h3 : j2 < u.J2) (h5 : lane < 32)
    (row) : Ω.column u card j1 a j2 lane row = bitsOfE (Ω.pair u card j1 a j2 (row / 2)) (32 * (row % 2) + lane) := by
  obtain ⟨n, e⟩ := even
  simp only [Hashes.column, Hashes.bits, Hashes.pair, e, Nat.mul_div_cancel_left n two_pos]
  split
  · have : 2 * n * j2 + row < u.J2 * (2 * n) := by nlinarith
    rw [if_pos (by omega), clip, if_pos (.cons (Nat.le_sub_one_of_lt h0) (.cons (Nat.le_sub_one_of_lt h1) (.cons (Nat.le_sub_one_of_lt h2)
      (.cons (Nat.le_sub_one_of_lt this) (.cons (by omega) .nil)))))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, mul_assoc, Nat.mul_add_div two_pos, Nat.mul_add_mod]
  · rw [if_neg (by omega), bitsOfE, Ef.co_zero, if_neg (by simp [show (0 : HashCore.Bf).toNat = 0 from rfl])]
theorem column_plain {u : Table.V} (plain : u.coded = []) (card j1 a j2 lane row) : Ω.column (Table.asHashed.V u) card j1 a j2 lane row =
    if row < Table.rows.V u then u.slab.entry (fun _ => Ω.bits (Table.asHashed.V u)) card j1 a j2 row lane else 0 := by
  rw [Hashes.column, hashed_rows plain]; rfl
section
variable {R : ℕ} {X : ℕ → ℕ → F} {e : ℕ → E}
theorem column_bits (even : 2 ∣ R) (bits : ∀ row < R, ∀ lane < 32, IsBit (X row lane)) (h : ∀ k < R / 2, spell 64 (fun j => X (2 * k + j / 32) (j % 32)) = e k) :
    ∀ row < R, ∀ lane < 32, X row lane = bitsOfE (e (row / 2)) (32 * (row % 2) + lane) := fun row a lane b => by
  rw [bits_of_spell (fun j _ => bits _ (by omega) _ (by omega)) (h _ (by omega)) _ (by omega), if_pos (by omega)]
  congr 1 <;> omega
theorem column_spell (low : ∀ k, e k = spell 64 (bitsOfE (p := prime) (e k)))
    (h : ∀ row < R, ∀ lane < 32, X row lane = bitsOfE (e (row / 2)) (32 * (row % 2) + lane)) :
    ∀ k < R / 2, spell 64 (fun j => X (2 * k + j / 32) (j % 32)) = e k := fun k a => Eq.trans (spell_congr fun j b => by
  rw [h _ (by omega) _ (by omega)]; congr 1; exacts [congrArg _ (by omega), by omega]) (low k).symm
end
/-- The words have no high bits. -/
def Hashes.Low (Ω : Hashes) (u : Hashed) : Prop := ∀ card < c, ∀ j1 < u.J1, ∀ a < u.A, ∀ w < u.J2 * (u.rows / 2),
  Ω u card j1 a w = spell 64 (bitsOfE (p := prime) (Ω u card j1 a w))
theorem Hashes.Low.pair {u} (h : Ω.Low u) {card j1 a j2} (h0 : card < c) (h1 : j1 < u.J1) (h2 : a < u.A) (h3 : j2 < u.J2) (k) :
    Ω.pair u card j1 a j2 k = spell 64 (bitsOfE (p := prime) (Ω.pair u card j1 a j2 k)) := by
  unfold Hashes.pair; split
  · exact h _ h0 _ h1 _ h2 _ (by nlinarith)
  · simp [spell, bitsOfE, Ef.co_zero, show (0 : HashCore.Bf).toNat = 0 from rfl]
section
variable (formed : f.Formed hashed plainly) (m : t ∈ f.tables) (own : t.queried = [])
include formed m own
theorem own_even : 2 ∣ (Table.asHashed.V t.toTable).rows := ((if_pos (by rw [own]; rfl)).mp (formed.held t m).2).2.1
theorem agrees_ownCoded (bits : t.slab.Bits c θ) (h : t.Agrees Ω θ) :
    ∀ card < c, ∀ j1 < t.slab.J1, ∀ a < t.slab.A, ∀ j2 < t.slab.J2, ∀ row < t.slab.rows, ∀ lane < 32,
      t.slab.entry θ card j1 a j2 row lane = Ω.column (Table.asHashed.V t.toTable) card j1 a j2 lane row :=
  fun _ h0 _ h1 _ h2 _ h3 row h4 _ h5 => (column_bits (formed.held t m).1 (bits _ h0 _ h1 _ h2 _ h3)
    (fun k a => (h _ h0 _ h1 _ h2 _ h3 k a).trans (if_pos (by rw [own]; rfl))) _ h4 _ h5).trans (column_pair (own_even formed m own) h0 h1 h2 h3 h5 row).symm
theorem agrees_of_ownCoded (low : Ω.Low (Table.asHashed.V t.toTable))
    (h : ∀ card < c, ∀ j1 < t.slab.J1, ∀ a < t.slab.A, ∀ j2 < t.slab.J2, ∀ row < t.slab.rows, ∀ lane < 32,
      t.slab.entry θ card j1 a j2 row lane = Ω.column (Table.asHashed.V t.toTable) card j1 a j2 lane row) : t.Agrees Ω θ :=
  fun _ h0 _ h1 _ h2 _ h3 k a => (column_spell (low.pair h0 h1 h2 h3) (fun row h4 _ h5 => (h _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans
    (column_pair (own_even formed m own) h0 h1 h2 h3 h5 row)) k a).trans (if_pos (by rw [own]; rfl)).symm
end
section
variable (formed : f.Formed hashed) (m : t ∈ f.tables) (own : t.queried = [])
include formed m own
theorem agrees_own (bits : t.slab.Bits c θ) (h : t.Agrees Ω θ) :
    ∀ card < c, ∀ j1 < t.slab.J1, ∀ a < t.slab.A, ∀ j2 < t.slab.J2, ∀ row < t.slab.rows, ∀ lane < 32,
      t.slab.entry θ card j1 a j2 row lane = t.slab.entry (fun _ => Ω.bits (Table.asHashed.V t.toTable)) card j1 a j2 row lane :=
  fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => (agrees_ownCoded formed m own bits h _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans
    ((column_plain (formed.plain trivial t m).1 ..).trans (if_pos h4))
theorem agrees_of_own (low : Ω.Low (Table.asHashed.V t.toTable))
    (h : ∀ card < c, ∀ j1 < t.slab.J1, ∀ a < t.slab.A, ∀ j2 < t.slab.J2, ∀ row < t.slab.rows, ∀ lane < 32,
      t.slab.entry θ card j1 a j2 row lane = t.slab.entry (fun _ => Ω.bits (Table.asHashed.V t.toTable)) card j1 a j2 row lane) : t.Agrees Ω θ :=
  agrees_of_ownCoded formed m own low fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => (h _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans
    ((column_plain (formed.plain trivial t m).1 ..).trans (if_pos h4)).symm
end

/-- The stage's Copy.V.Prints. -/
def Printing (y : Copy.V) (z : Queries.V) (θ : Tabs F) (Ω : Hashes) : Prop := ∀ d ∈ y.queried, d.All z.g fun j1 j2 n => ∀ card < c, ∀ lane < 32,
  let x := d.place z.g j1 j2 n; let u := d.table.toTable
  ∀ row < Table.rows.V y.whole, y.whole.slab.entry θ card (x / y.whole.A) (x % y.whole.A) 0 row lane = if row < Table.rows.V u then
    u.slab.entry (fun _ => Ω.bits (Table.asHashed.V u)) card j1 (z.picked d.table (card / (c / z.sides)) j1 j2 n) j2 row lane else 0
def PrintingCoded (y : Copy.V) (z : Queries.V) (θ : Tabs F) (Ω : Hashes) : Prop := ∀ d ∈ y.queried, d.All z.g fun j1 j2 n => ∀ card < c, ∀ lane < 32,
  let x := d.place z.g j1 j2 n
  ∀ row < Table.rows.V y.whole, y.whole.slab.entry θ card (x / y.whole.A) (x % y.whole.A) 0 row lane =
    Ω.column (Table.asHashed.V d.table.toTable) card j1 (z.picked d.table (card / (c / z.sides)) j1 j2 n) j2 lane row
theorem printing_plain {y : Copy.V} {z} (plain : ∀ d ∈ y.queried, d.table.toTable.coded = []) : PrintingCoded y z θ Ω ↔ Printing y z θ Ω :=
  forall₂_congr fun d m => by simp only [column_plain (plain d m)]
theorem one_from {g stage ts d n} (G : Queried.V → ℕ → E) (lt : n < d.count) {a} (m : d ∈ queriedFrom g stage ts a) :
    ((queriedFrom g stage ts a).map fun e => ∑ k ∈ range e.count, if d.first + n = e.first + k then G e k else 0).sum = G d n := by
  induction ts generalizing a with
  | nil => cases m
  | cons u ts ih =>
    rw [queriedFrom, List.map_cons, List.sum_cons]
    obtain rfl | m := List.mem_cons.1 m
    · rw [List.sum_eq_zero (List.forall_mem_map.2 fun e he => sum_eq_zero fun k _ => if_neg (by have := (mem_from he).2.2.1; dsimp only at *; omega))]
      simpa using fun no => absurd lt no.not_gt
    · rw [ih m, sum_eq_zero fun k hk => if_neg (by have := (mem_from m).2.2.1; have := mem_range.1 hk; dsimp only at *; omega), zero_add]
variable {y : Copy.V} {z : Queries.V} {stage : ℕ}
section
variable (formed : f.Formed hashed plainly) (m : t ∈ f.tables)
  (is : t.toTable = y.whole ∧ t.queried = y.queried.map fun d => (d, q.picksOf d)) (ok : z.Ok) (of : y.Of z.toFolded.tables z.g stage)
  (at' : q.queries[stage]! = z)
include formed m is ok of at'
theorem target_copy {d} (hd : d ∈ y.queried) : d.All z.g fun j1 j2 n => ∀ card < c, let u := d.table.toTable
    let a := z.picked d.table (card / (c / z.sides)) j1 j2 n; let x := d.place z.g j1 j2 n
    (2 ∣ (Table.asHashed.V u).rows ∧ a < u.A) ∧ ∀ k, t.target Ω card (x / y.whole.A) (x % y.whole.A) 0 k = Ω.pair (Table.asHashed.V u) card j1 a j2 k := by
  intro j1 h1 j2 h2 n hn card h0 u a x
  have mem : (d, q.picksOf d) ∈ t.queried := is.2 ▸ List.mem_map_of_mem (f := fun d => (d, q.picksOf d)) hd
  have some : ¬t.queried.isEmpty := by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem mem
  have lt : a < u.A := (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hn _).1
  refine ⟨⟨(((if_neg some).mp (formed.held t m).2).2 _ mem).2.1, lt⟩, fun k => ?_⟩
  obtain ⟨inside, st, count, -⟩ := Of.mem of hd
  obtain ⟨M, found, shape, hot⟩ := ok.picks _ inside
  obtain ⟨ts, -, -, e⟩ := of.queried
  have three := three_lt h1 h2 hn
  rw [e, queriedOf_eq] at hd
  rw [Printed.V.target, if_neg some, is.2, is.1, Nat.div_add_mod, List.map_map, e, queriedOf_eq]
  refine (one_from _ (count ▸ three) hd).trans ?_
  have side : card / (c / z.sides) < z.sides := Nat.div_lt_of_lt_mul (by
    rw [ok.lies.half, mul_comm, show z.sides * z.layout.half = c from ok.lies.cards]; exact h0)
  have pick : q.picksOf d = M := by rw [QueryState.V.picksOf, st, at', found]; rfl
  delta digits.V
  simp only [pick, shape, count, List.getElem!_cons_zero, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt three), parities, hot _ side _ h1 _ h2 _ hn,
    List.foldl_cons, List.foldl_nil, mul_zero, zero_add]
  have apart {N v w v' w' : ℕ} (p : w < N) (p' : w' < N) (e : N * v + w = N * v' + w') : v = v' ∧ w = w' := by
    obtain rfl : w = w' := by simpa [Nat.mod_eq_of_lt p, Nat.mod_eq_of_lt p'] using congrArg (· % N) e
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt p) (Nat.add_right_cancel e), rfl⟩
  rw [sum_eq_single_of_mem j1 (mem_range.2 h1) fun _ _ ne => sum_eq_zero fun _ p => sum_eq_zero fun _ p' => by
      rw [if_neg fun e => ne (Nat.add_left_cancel (apart (mem_range.1 p) lt (apart (mem_range.1 p') h2 e).1).1)]; simp,
    sum_eq_single_of_mem a (mem_range.2 lt) fun _ p ne => sum_eq_zero fun _ p' => by
      rw [if_neg fun e => ne (apart (mem_range.1 p) lt (apart (mem_range.1 p') h2 e).1).2]; simp,
    sum_eq_single_of_mem j2 (mem_range.2 h2) fun _ p ne => by rw [if_neg fun e => ne (apart (mem_range.1 p) h2 e).2]; simp,
    if_pos rfl, least_one, Int.cast_one, one_mul]
theorem agrees_copyCoded (bits : t.slab.Bits c θ) (h : t.Agrees Ω θ) : PrintingCoded y z θ Ω := by
  intro d hd j1 h1 j2 h2 n hn card h0 lane h5 x row h4
  obtain ⟨⟨even, lt⟩, target⟩ := target_copy (Ω := Ω) formed m is ok of at' hd j1 h1 j2 h2 n hn card h0
  have inside := (Of.mem of hd).2.2.2 j1 h1 j2 h2 n hn
  have a := Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ inside); have b := Nat.mod_lt x of.pos.2.1
  have one : 0 < y.whole.J2 := of.whole.1 ▸ one_pos
  have two := (formed.held t m).1
  unfold Printed.V.Agrees Printed.V.slab at *; rw [is.1] at h bits two
  exact (column_bits two (bits _ h0 _ a _ b _ one) (fun k p => (h _ h0 _ a _ b _ one k p).trans (target k)) _ h4 _ h5).trans
    (column_pair even h0 h1 lt h2 h5 row).symm
theorem agrees_of_copyCoded (low : ∀ d ∈ y.queried, Ω.Low (Table.asHashed.V d.table.toTable)) (h : PrintingCoded y z θ Ω) : t.Agrees Ω θ := by
  unfold Printed.V.Agrees Printed.V.slab; rw [is.1]
  intro card h0 v (hv : v < y.whole.J1) a (ha : a < y.whole.A) w (hw : w < y.whole.J2) k hk
  obtain rfl : w = 0 := by have := of.whole.1; omega
  obtain ⟨d, hd, no⟩ := Of.onto of (x := y.whole.A * v + a) (by nlinarith)
  simp only [Queried.V.All, not_forall, not_not] at no
  obtain ⟨j1, h1, j2, h2, n, hn, e⟩ := no
  obtain ⟨⟨even, lt⟩, target⟩ := target_copy (Ω := Ω) formed m is ok of at' hd j1 h1 j2 h2 n hn card h0
  replace h := h d hd j1 h1 j2 h2 n hn card h0
  simp only [e, Nat.mul_add_div of.pos.2.1, Nat.div_eq_of_lt ha, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, add_zero] at target h
  exact (column_spell ((low d hd).pair h0 h1 lt h2) (fun row h4 _ h5 => (h _ h5 _ h4).trans (column_pair even h0 h1 lt h2 h5 row)) k hk).trans (target k).symm
end
variable (formed : f.Formed hashed) (m : t ∈ f.tables)
  (is : t.toTable = y.whole ∧ t.queried = y.queried.map fun d => (d, q.picksOf d)) (ok : z.Ok) (of : y.Of z.toFolded.tables z.g stage)
  (at' : q.queries[stage]! = z)
include formed m is
theorem copy_plain : ∀ d ∈ y.queried, d.table.toTable.coded = [] := List.forall_mem_map.1 (is.2 ▸ (formed.plain trivial t m).2)
include ok of at'
theorem agrees_copy (bits : t.slab.Bits c θ) (h : t.Agrees Ω θ) : Printing y z θ Ω :=
  (printing_plain (copy_plain formed m is)).1 (agrees_copyCoded formed m is ok of at' bits h)
theorem agrees_of_copy (low : ∀ d ∈ y.queried, Ω.Low (Table.asHashed.V d.table.toTable)) (h : Printing y z θ Ω) : t.Agrees Ω θ :=
  agrees_of_copyCoded formed m is ok of at' low ((printing_plain (copy_plain formed m is)).2 h)
end Readable.Direct
