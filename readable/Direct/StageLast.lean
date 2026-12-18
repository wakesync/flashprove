-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The last copy (Protocol/Stage). -/
import Direct.StageReduce
import Direct.StageWords
import Direct.QueryFold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {γ : Ghost} {w : All} {r : F} {y : Copy.V} {L : Layout}
local notation "c" => cardCount
/-- Words on (card, place, 32 x row + lane) as the table t. -/
def tableOf (t : Table.V) (x : Values) : Tabs F := fun _ l => x [l[0]!, t.A * l[1]! + l[2]!, 32 * l[3]! + l[4]!]
theorem onWords_at {a b : ArrV} {row lane} (hr : row < Arr.size.V a) (hl : lane < 32) : onWords.V a b [32 * row + lane] = a [row] * b [lane] := by
  have same {u v} (m : v ∈ range 32) : 32 * row + lane = 32 * u + v ↔ row = u ∧ lane = v := digit_eq hl (mem_range.1 m)
  simp +contextual only [onWords.V, onFirst, onNone, same]
  simp [ite_and, hr, hl]
/-- The claim on the words is the copy's fold under the weights on places. -/
theorem words_fold {f : Folded.V} (one : f.sides = 1) {a : ArrV} (size : Arr.size.V a = Table.rows.V y.whole)
    (rows : ∀ row < Table.rows.V y.whole, a [row] = y.onRow f.lambda row) (k : ℕ → F) (x : Values) (n) :
    ∑ card ∈ range c, ∑ p ∈ range n, ∑ j ∈ range (Table.rows.V y.whole * 32), k p * f.onCard [card] * onWords.V a f.onLane [j] * x [card, p, j] =
      ∑ p ∈ range n, k p * y.fold f (tableOf y.whole x) 0 p := by
  rw [sum_comm]
  simp only [Copy.V.fold, one, Nat.div_one, mul_sum, sum_pieces (Table.rows.V y.whole)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun row hr => sum_congr rfl fun lane hl => ?_
  rw [onWords_at (size ▸ mem_range.1 hr) (mem_range.1 hl), rows _ (mem_range.1 hr)]
  simp only [Slab.entry, tableOf, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.div_add_mod, mul_zero, zero_add]; ring
theorem wp_rowsShape [Judge] {l s Q} (h : wp (onCopyRows.V y l) s Q) : wp (onCopyRows.V y l) s fun z s' => z.shape = [Table.rows.V y.whole] ∧ Q z s' :=
  fun goal k a => (congrArg (Judge.holds goal) (if_pos rfl)).mp (h goal (fun z s' => if z.shape = [Table.rows.V y.whole] then k z s' else .fail)
    fun z s' q => holds_ite fun e => a z s' ⟨e, q⟩)
/-- **u is the fold of the references at the places that the last copy has.** -/
theorem wp_lastCopy (h : γ.Fine w) (pos : 0 < w.2.d.queries.size) (last : w.last.toFolded = w.1.before)
    (of : y.Of w.1.before.tables w.last.g (w.2.d.queries.size - 1)) (none : y.source = none)
    (refs : ∀ d ∈ y.queried, d.table.toTable.Refers γ.Ω γ.ref ∧ Table.asHashed.V d.table.toTable ∈ w.2.b.hashed)
    (lies : w.1.before.Lies L) (one : L.sides = 1) (onCard : w.1.before.onCard.shape = [L.half]) (bare : y.source = .none → y.forms = []) :
    wp (lastCopy.V y w.1.before) w fun _ w' => ∃ γ', γ.Step w r γ' w' r
      (∃ v, y.Picks w.last (w.last.u γ.μ) v ∧ y.Picks w.last (w.1.before.of L (L.laid γ.ref)) v) ∧ w'.1 = w.1 := by
  rw [← last] at of lies onCard ⊢
  have sides : w.last.sides = 1 := lies.sides.symm.trans one
  have places : Table.places.V y.whole = y.whole.J1 * y.whole.A := by rw [Table.places.V, of.whole.1, mul_one]
  have lt : w.2.d.queries.size - 1 < w.2.d.queries.size := by omega
  refine wp_bind (wp_fromP (wp_ghost (wp_then (h.spec spec_commitWords r) ?_)))
  rintro all _ ⟨μ, o, s, rfl, ⟨-, -, sizes, each⟩, s₁⟩
  refine wp_listCases (fun _ => wp_fromP wp_fail) fun x _ e => wp_listCases (fun e' => ?_) fun _ _ _ => wp_fromP wp_fail
  subst e' e
  obtain ⟨many, wide⟩ : x.places = _ ∧ x.width = _ := by simpa using sizes
  obtain ⟨-, fixed, room⟩ := each x (.head _)
  let θ := tableOf y.whole (μ x.key); let n := y.whole.J1 * y.whole.A
  have u : w.last.u μ = w.last.u γ.μ := by simp only [Queries.V.u, s₁.later.low.keeps.at (h.low.d.2 w.last (get_mem lt)).2]
  obtain ⟨v, picks⟩ := exists_picks of (w.last.u μ)
  let E p := y.fold w.last.toFolded θ 0 p - v 0 p
  let t := s.worth μ + (o.worth μ + Ghost.rider { γ with μ } (w.withO o s) r)
  rw [places]
  refine wp_bind (wp_fromP (wp_eqCoins (fun _ : Unit => 0) (fun _ => E) fun a _ b₀ b₁ _ l₁ => ?_))
  have coin : wp (V.coins w.last.sides (degreeRisk 1)) (s.at b₀ b₁) fun k s' => (k.size = 1 ∧ (t + k.val 0 * ∑ p ∈ range n, a [p] * E p = 0 →
      t = 0 ∧ ∑ p ∈ range n, a [p] * E p = 0)) ∧ ∃ u b, s' = (s.at b₀ b₁).at u b := by
    rw [sides]; exact wp_batch_one (fun _ : Unit => t) _ fun k _ _ size _ l => ⟨⟨size, fun z => l (fun _ => z) ()⟩, _, _, rfl⟩
  refine wp_bind (wp_fromD (wp_mono (wp_minusU_of (x := w.2.d) (q := w.last) (s := s.at b₀ b₁) s₁.fine.low.d lt rfl of coin) ?_))
  rintro k _ ⟨d, b, b', rfl, ⟨size, l₂⟩, fine, alike, owed⟩
  have g := (Gains.refl s₁.fine.low.o.state.1).to_at b b'
  have s₂ := s₁.fine.stepP (r := r) (a := 0) (b := k.val 0 * ∑ p ∈ range n, a [p] * E p) (P := ∀ p < n, E p = 0) g (g.toKeeps _) (fun _ _ => rfl)
    fun z => (l₂ (by rw [← z]; simp only [t, add_assoc]; rfl)).imp (fun z => (congrArg _ (add_zero _)).trans z) fun z p m =>
      (zero_add _).symm.trans (l₁ (fun _ => (zero_add _).trans z) () p m)
  have s₃ := s₂.fine.stepD (r := r) (b := ∑ p ∈ range n, k.val 0 * a [p] * y.fold w.last.toFolded θ 0 p) (a := k.val 0 * ∑ p ∈ range n, a [p] * E p)
    fine alike (by
      rw [owed μ v picks, sides]
      simp only [range_one, sum_singleton, CoinV.entry, size, if_true, E, mul_sub, sum_sub_distrib, mul_sum, mul_assoc]; exact sub_add_eq_add_sub .. |>.trans (add_sub_assoc ..))
  refine wp_bind (wp_fromP (wp_mono (wp_rowsShape (wp_onCopyRows _)) ?_))
  rintro z _ ⟨shape, rfl, rows⟩
  refine wp_then (s₃.fine.spec (spec_claimWords (by simp) (by rintro _ ⟨⟩; rw [onCard, ← lies.half, ← lies.sides, one, Nat.div_one]) rfl) r) ?_
  rintro _ _ ⟨_, o₄, _, rfl, ⟨rfl, -⟩, s₄⟩
  have step := s₁.trans (s₂.trans (s₃.trans (s₄.cast (congrArg _ ?_) (add_zero r).symm id))); swap
  · rw [wide]; exact (words_fold sides (by simp [Arr.size.V, shape]) rows (k.val 0 * a [·]) _ n).symm
  obtain ⟨l, e⟩ := step.later.last; have size := step.later.riders.2.2.2
  have fixed := ((s₂.later.trans (s₃.later.trans s₄.later)).low.keeps _ fixed).1
  refine wp_then (wp_lastPrint (r := r) (θ := θ) (ref := γ.ref) step.fine (size ▸ pos) (by rw [e, size]; exact of) none (refs · · |>.1) fixed wide
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [θ, Slab.entry, tableOf]) (bare none)) ?_
  rintro _ _ ⟨μ', b, o, s, rfl, s₅⟩
  obtain ⟨fixed, same⟩ := s₅.later.low.keeps _ fixed
  refine wp_mono (s₅.fine.spec (spec_closeAsBits fixed) r) ?_
  rintro _ _ ⟨_, _, _, rfl, -, s₆⟩
  refine ⟨_, (step.trans (s₅.trans (s₆.cast (add_zero r).symm (add_zero r).symm id))).cast (add_zero r).symm rfl ?_, rfl⟩
  rintro ⟨⟨-, zero, -⟩, is, bits⟩
  rw [e] at is
  refine ⟨_, fun d m side hs j1 h1 j2 h2 i hi => ?_, fold_is of lies (h.last pos).g (is fun card hc j1 h1 a ha j2 h2 row hr lane hl => ?_) (by simp [Padding, none])⟩
  · obtain rfl : side = 0 := by omega
    rw [← u, ← picks d m 0 hs j1 h1 j2 h2 i hi]; exact sub_eq_zero.1 (zero _ ((Of.mem of m).2.2.2 j1 h1 j2 h2 i hi))
  · obtain rfl : j2 = 0 := Nat.lt_one_iff.1 (of.whole.1 ▸ h2)
    have := bits card hc (y.whole.A * j1 + a) ((digits_lt h1 ha).trans_le (places ▸ many ▸ room)) (32 * row + lane) (wide ▸ digits_lt hr hl)
    rw [same] at this; simpa [θ, Slab.entry, tableOf] using! this
end Readable.Direct
