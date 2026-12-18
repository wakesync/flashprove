-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The list of a binary root, its value, and what the tosses make true of them. -/
import KL.BinWatch
import Protocol.ForProofs.BinaryCode
noncomputable section
namespace Readable.Direct
open KL KL.Bin KL.RulesKit KL.CodesKit Finset Function
open scoped Classical NNRat
/-- Words f (position, row), m points z, answers by 64 point + row, and the lines of the two folding tosses. -/
structure RootWord extends FoldPlan where
  (m : ℕ) (f : ℕ → ℕ → E) (z answers : ℕ → E)
namespace RootWord
variable (R : RootWord)
abbrev coins : Finset E := univ.image (coinE coinBits)
def spots (j : Fin R.m) : E := R.z j
def Has (ans : Fin R.m → ℕ → E) : (ℕ → ℕ → E) → Prop := Lines.member basis point R.code R.spots R.code.e 64 R.f ans
def said (j : Fin R.m) (r : ℕ) : E := R.answers (64 * j + r)
/-- The value on (column, row): a member of the list that fits the answers. -/
def value : ℕ → ℕ → E := if h : ∃ w, R.Has R.said w then h.choose else 0
def pair (j : Fin R.m × Bool) (r : ℕ) : E := bif j.2 then 0 else R.said j.1 r
def middle : ℕ := leftBy R.code.e R.first.1
def last : ℕ := leftBy R.middle R.second.1
/-- The points tell members apart, and few coins fail to unfold. It doesn't read the answers. -/
def Ready : Prop := (∀ ans w w', R.Has ans w → R.Has ans w' → ∀ c < R.code.len, R.code.skip ≤ c → ∀ r < 64, w c r = w' c r) ∧
  Lines.ready basis point R.code R.spots coins R.code.e R.f [R.first, R.second]
def Step (e : ℕ) (t : List Halving × ℕ) (rest : Halvings) (ks js : List E) : Prop :=
  Lines.ready basis point R.code R.spots coins e (fold ks <| R.f ·) (t :: rest) →
    Lines.unfolds basis point R.code R.spots e (leftBy e t.1) (2 ^ rest.bits) (fold ks <| R.f ·) (fold ks <| R.pair ·) js ∧
    Lines.ready basis point R.code R.spots coins (leftBy e t.1) (fold js <| fold ks <| R.f ·) rest
/-- After the coins ks, the coins js of a toss unfold. -/
def Unfolds (ks js : List E) : Prop := if ks = [] then R.Step R.code.e R.first [R.second] ks js else R.Step R.middle R.second [] ks js
structure Fits : Prop where
  (johnson : R.code.johnson) (top : R.code.n ≤ 2 ^ 32) (skip : R.code.skip = 0) (fit : Halvings.fit R.code R.code.e [R.first, R.second])
  (three : R.first.1.length = 3) (three' : R.second.1.length = 3)
variable {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)

theorem ready_luck (ok : R.Fits) : Pr [R.m] (fun raw => ¬ Ready { R with z := fun j => ext ((Made.ext R.m).val gen (raw 0)) [j] }) ≤
    up (R.pointsRisk R.m) := by
  have spans : Lines.Spans basis R.code.len := enc_poly (Bin.fits ok.top (johnson_iff.1 ok.johnson).1)
  have a := Lines.apart_count spans (points_inj point_inj ok.top) ok.johnson R.m 64 R.f
  have b := Lines.ready_count (m := R.m) spans (points_inj point_inj ok.top) coins _ ok.fit R.f
  have e (raw : Raw) : spots { R with z := fun j => ext ((Made.ext R.m).val gen (raw 0)) [j] } = _ := funext fun j => ext_val gen j.2 (raw 0)
  simp only [Ready, Has, e]
  have small : coinBits < 256 := by decide
  refine (law_coins (by decide) (fun q : Fin R.m × Fin coinBits => (0, 256 * q.1 + q.2)) (fun a b e => ?_) (fun a => ?_)
    fun z => let has := Lines.member basis point R.code z R.code.e 64 R.f
      ¬ ((∀ ans w w', has ans w → has ans w' → ∀ c < R.code.len, R.code.skip ≤ c → ∀ r < 64, w c r = w' c r) ∧
      Lines.ready basis point R.code z coins R.code.e R.f [R.first, R.second])).trans_le (up_mono ?_)
  · have := congrArg Prod.snd e; have := a.2.2; have := b.2.2
    exact Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
  · have := a.2.2; have := a.1.2; simp only [List.getD_cons_zero]; omega
  rw [Fintype.card_fin, FoldPlan.pointsRisk, add_mul]
  gcongr
  refine le_trans ?_ (add_le_add ((Nat.cast_le.2 a).trans_eq (by push_cast; rfl)) b)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card fun z hz => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union, mem_univ, true_and] at hz ⊢
  exact not_and_or.1 hz.2

/-- The three coins of a round. -/
def _root_.Readable.Direct.threeCoins (raw : Raw) : List E := [0, 1, 2].map fun l => ext ((Made.ext 1).val gen (raw l)) [0]
theorem _root_.Readable.Direct.three_law (P : List E → Prop) :
    Pr [1, 1, 1] (fun raw => P (threeCoins gen raw)) ≤ up (#{ks ∈ Lines.tuples coins 3 | P ks} / (2 ^ coinBits) ^ 3) := by
  have := coins_law (counts := [1, 1, 1]) gen (made := [(0, 0, .ext 1), (1, 1, .ext 1), (2, 2, .ext 1)]) (σ := fun raw i => (Made.ext 1).val gen (raw i))
    (fun raw i q h => by rcases i with _ | _ | _ | i <;> cases h <;> rfl) (fun i q h => by rcases i with _ | _ | _ | i <;> cases h <;> rfl)
    (js := [2, 10, 18]) rfl (by decide) (by decide) P
  exact this
theorem step_luck {e t rest} (three : t.1.length = 3) (ks) :
    Pr [1, 1, 1] (fun raw => ¬ R.Step e t rest ks (threeCoins gen raw)) ≤ up (linesMiss R.code t.1 / 2 ^ coinBits + 1 / 2 ^ t.2) := by
  refine (three_law gen fun js => ¬ R.Step e t rest ks js).trans (up_mono ?_)
  by_cases yes : Lines.ready basis point R.code R.spots coins e (fold ks <| R.f ·) (t :: rest)
  swap; · simp [Step, yes]
  simp only [Step, yes, true_imp_iff, not_and_or]
  obtain ⟨a, b⟩ := yes
  have a := a (fold ks <| R.pair ·)
  rw [card_coins, three] at a b
  rw [filter_congr_decidable, filter_or, div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ((Nat.cast_add ..).trans_le (add_le_add ?_ ?_)) <;> rw [le_div_iff₀ (by positivity)]
  · exact_mod_cast a
  · rw [one_mul, mul_comm]; exact_mod_cast b
theorem unfolds_luck (ok : R.Fits) {ks a} (h : ks.length = 3 * a) : Pr [1, 1, 1] (fun raw => ¬ R.Unfolds ks (threeCoins gen raw)) ≤ up (R.foldRisk a) := by
  simp only [Unfolds, FoldPlan.foldRisk, show a = 0 ↔ ks = [] by rw [← List.length_eq_zero_iff]; omega]; split
  exacts [step_luck _ gen ok.three _, step_luck _ gen ok.three' _]

/-- Equal at the opened positions, u and v differ in at most e places. -/
def _root_.Readable.Direct.Caught (n t cell e : ℕ) (u v : ℕ → E) (x : ℕ → ℕ) : Prop :=
  (∀ q < t, u (cellPlace n cell x q) = v (cellPlace n cell x q)) → #{i ∈ range n | u i ≠ v i} ≤ e
theorem _root_.Readable.Direct.cells_luck {n t cell count} (fit : (Made.cells n t cell).fits count) (few : count ≤ 2 ^ 60) (e) (u v : ℕ → E) :
    Pr [count] (fun raw => ¬ Caught n t cell e u v (raw 0)) ≤ up (errSpots n e t) := by
  refine (Pr_mono fun raw h => ?_).trans (Pr_unless (P := #{i ∈ range n | u i ≠ v i} ≤ e) fun no =>
    cells_catch (counts := [count]) 0 e fit (by simpa) _ (filter_subset _ _) (not_le.1 no))
  rw [Caught, Classical.not_imp] at h
  exact ⟨fun q hq x => (mem_filter.1 x).2 (h.1 q hq), h.2⟩

/-- **A row that fits the folded word and answers is the fold of the value.** -/
theorem folded (ok : R.Fits) (ready : R.Ready) {ks : List E} (six : ks.length = 6) (a : R.Unfolds [] (ks.take 3)) (b : R.Unfolds (ks.take 3) (ks.drop 3))
    {g : ℕ → E} (near : #{i ∈ range R.code.n | fold ks (R.f i) 0 ≠ enc g R.code.len (point i)} ≤ R.last)
    (out : ∀ s < R.m, fold ks (R.answers <| 64 * s + ·) 0 = enc g R.code.len (R.z s)) : ∀ c < R.code.len, g c = fold ks (R.value c) 0 := by
  rw [Unfolds, if_pos rfl] at a
  rw [Unfolds, if_neg fun e => by simpa [six] using congrArg List.length e] at b
  obtain ⟨a, a'⟩ := a ready.2
  have u := Lines.unfolds.append (rows := 1) (js := ks.drop 3) (by simpa [Halvings.bits, six, ok.three'] using! a) (b a').1
  rw [ks.take_append_drop] at u
  obtain ⟨w, hw, same⟩ := u (fun c _ => g c) ⟨fun ⟨x, side⟩ r hr => by
    obtain rfl : r = 0 := by omega
    cases side
    · rw [ok.skip, sided_zero]; exact out x x.2
    · exact (fold_zero ks).trans (by simp [sided, ok.skip]), _, near, fun i hi y r hr => by
      obtain rfl : r = 0 := by omega
      exact by_contra fun v => y (mem_filter.2 ⟨mem_range.2 hi, v⟩)⟩
  rw [six] at hw
  have has : R.Has R.said w := ⟨fun x => hw.1 (x, false), hw.2⟩
  intro c hc
  rw [same c hc 0 one_pos, value, dif_pos ⟨w, has⟩]
  exact Lines.fold_congr ks (rows := 1) (fun r hr => ready.1 _ _ _ has (Exists.choose_spec ⟨w, has⟩) c hc (by simp [ok.skip]) r (by simpa [six] using hr)) 0 one_pos
end RootWord
/-- Folding commutes with encoding. -/
theorem fold_enc (ks : List E) (w : ℕ → ℕ → E) (len : ℕ) (v : E) : fold ks (fun r => enc (w · r) len v) 0 = enc (fun c => fold ks (w c) 0) len v := by
  simp only [fold_sum, enc, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Readable.Direct
