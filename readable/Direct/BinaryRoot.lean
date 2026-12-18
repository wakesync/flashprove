-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Committing and opening a binary root is sound. -/
import Direct.BinaryRootWeights
import Direct.BinaryRootCode
import Direct.BinaryLuck
import Direct.Logic
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open KL KL.RulesKit KL.Bin Finset Direct
variable [Setting]
local notation "c" => Setting.parameters.cards
namespace BinaryRoot.V
variable (root : BinaryRoot.V)
abbrev length : ℕ := root.toRootLayout.length
def word : RootWord := { root.plan with m := root.points.shape[0]!, f i r := wordsOf root.oracle.word [i, r]
                                        z j := ext root.points.entry [j], answers j := root.answers [j] }
/-- The committed elements on (card, column, row). -/
def value (card i : ℕ) : ℕ → E := root.word.value (c * i + card)
/-- In elements W(card, column, row): a table's words on (card, j1, a, word), and the folded row on an island. -/
def wordsIn (W : ℕ → ℕ → ℕ → E) (t : Hashed) (card : ℕ) : ℕ → ℕ → ℕ → E := root.toRootLayout.word (fun a => W card (a / 64) (a % 64)) t
def _root_.Readable.Direct.rowIn (W : ℕ → ℕ → ℕ → E) (island : ℕ × ℕ) (card : ℕ) : ℕ → E := islandAt (fun a => W card (a / 64) (a % 64)) island
structure Good (lengths : List ℕ) : Prop where
  (layout : ∃ tails, root.toRootLayout.Fits tails root.tables lengths) (fits : root.word.Fits) (ready : root.word.Ready)
  (n : root.oracle.n = root.plan.code.n) (rows : root.oracle.rows = 64) (len : root.plan.code.len = c * root.length)
end BinaryRoot.V
namespace Direct
variable {root : BinaryRoot.V} {terms} {s : State}
/-- The terms on a root as the sum-check's summands. -/
theorem Weighed.summands (ok : Weighed root terms) (W) : (root.tables.map fun t => ((terms t).map (termValue t · (root.wordsIn W t))).sum).sum +
    ((root.toRootLayout.islands.zip root.folded).map fun q => rowValue q.2 (rowIn W q.1)).sum =
    ∑ card ∈ range c, ∑ i ∈ range root.length, ∑ r ∈ range 64, root.weight terms card i r * W card i r :=
  (ok.total fun card a => W card (a / 64) (a % 64)).trans <| sum_congr rfl fun _ _ => sum_congr rfl fun i _ => sum_congr rfl fun r m => by
    have := mem_range.1 m
    rw [show (64 * i + r) / 64 = i by omega, show (64 * i + r) % 64 = r by omega]
/-- A row on (card, i) as coefficients. -/
def interleaved (g : ℕ → ℕ → E) (j : ℕ) : E := g (j % c) (j / c)
theorem interleaved_at (g : ℕ → ℕ → E) {card} (h : card < c) (i) : interleaved g (c * i + card) = g card i := by
  rw [interleaved, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
/-- **The equation of an opening.** -/
theorem Weighed.opening (ok : Weighed root terms) {fold : OutcomeE.V} (six : fold.point.length = 6) {n t cell count m : ℕ}
    (fit : (Made.cells n t cell).fits count) (x) (eta eta' z : ℕ → E) (columns answers g : ℕ → ℕ → E) :
    ∑ q ∈ range t, ∑ r ∈ range 64, eta q * columns q r * weight fold.point r + ∑ j ∈ range m, ∑ r ∈ range 64, eta' j * answers j r * weight fold.point r +
      rowValue (root.length, foldedWeights.V root terms fold c fun j => ∑ k ∈ range m, eta' k * basis j (z k) + ∑ q ∈ range t, ∑ i ∈ range n,
        eta q * parities ((Made.cells n t cell).val Setting.ground.gen x) [q, i] * basis j (Bin.point i)) g =
    fold.factor * ∑ card ∈ range c, ∑ i ∈ range root.length, Lines.fold fold.point (root.weight terms card i) 0 * g card i +
      ∑ q ∈ range t, eta q * (Lines.fold fold.point (columns q) 0 - enc (interleaved g) (c * root.length) (Bin.point (cellPlace n cell x q))) +
      ∑ j ∈ range m, eta' j * (Lines.fold fold.point (answers j) 0 - enc (interleaved g) (c * root.length) (z j)) := by
  have code (v) : enc (interleaved g) (c * root.length) v = ∑ card ∈ range c, ∑ i ∈ range root.length, basis (c * i + card) v * g card i := by
    rw [enc, mul_comm, sum_range_mul, sum_comm]
    exact sum_congr rfl fun _ h => sum_congr rfl fun _ _ => by rw [interleaved_at g (mem_range.1 h), mul_comm]
  have pick (j) : ∑ q ∈ range t, ∑ i ∈ range n, eta q * parities ((Made.cells n t cell).val Setting.ground.gen x) [q, i] * basis j (Bin.point i) =
      ∑ q ∈ range t, eta q * basis j (Bin.point (cellPlace n cell x q)) := sum_congr rfl fun q h => by
    simp [parities, cells_val _ fit (mem_range.1 h), apply_ite ZMod.valMinAbs, least_one, cellPlace_lt fit x (mem_range.1 h)]
  rw [rowValue, sum_congr rfl fun _ h => sum_congr rfl fun _ h' => congrArg (· * _) ((ok.folded six _).weight _ (mem_range.1 h) _ (mem_range.1 h'))]
  simp only [pick]
  simp only [code, fold_sum _ (columns _), fold_sum _ (answers _), six, Nat.reducePow, mul_sub, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul,
    mul_assoc, sum_cycle (range c) (range root.length)]
  ring
theorem placeOf_cells {n t cell count q x} (fit : (Made.cells n t cell).fits count) (hq : q < t) :
    placeOf ((Made.cells n t cell).val Setting.ground.gen x) n q = cellPlace n cell x q := by
  have place := (placeOf_hot (cells_oneHot Setting.ground.gen fit x) hq).2 (cellPlace n cell x q)
  rw [cells_val _ fit hq, if_pos rfl, eq_comm, ite_eq_left_iff] at place
  exact (by_contra fun ne => zero_ne_one (place ne) : _ = _).symm
theorem wp_coinsE {name n Q} (a : E) (b : ℕ → E) (h : ∀ k : ℕ → E, (a + ∑ i ∈ range n, k i * b i = 0 → a = 0 ∧ ∀ i < n, b i = 0) → Q k s) :
    wp (coinsE.V name n) s Q :=
  wp_bind (wp_strings (fun x => a + ∑ i ∈ range n, element Setting.ground.gen n x i * b i = 0 → a = 0 ∧ ∀ i < n, b i = 0)
    (fun _ => by simpa [riskE] using affine_elements Setting.ground.gen (J := Unit) (le_refl n) (fun _ => a) fun _ => b) fun x g => wp_bind (wp_made fun _ _ e _ _ => wp_pure (h _ (e ▸ g))))
theorem wp_commitRoot (tables lengths) : wp (commitRoot.V tables lengths) s fun root s' =>
    s' = s.at none false ∧ root.tables = tables ∧ root.folded = [] ∧ root.Good lengths := by
  refine wp_bind (wp_choice fun l => ?_)
  rcases l with _ | ⟨n, _ | ⟨t, _ | ⟨m, _ | _⟩⟩⟩ <;> try exact wp_fail
  refine wp_bind (wp_pure (wp_bind (wp_pure (wp_bind (wp_require fun h => wp_bind (wp_ghost (wp_bind (wp_commit fun y hn rows _ _ _ => wp_bind (wp_toss ?_)))))))))
  obtain ⟨plan, layout, -, -, -, four, -⟩ := of_decide_eq_true h
  obtain ⟨a, b, d⟩ := of_decide_eq_true plan
  replace layout := RootLayout.Fits.of layout
  generalize layOut .. = L at *
  let R : RootWord := { foldPlan n (c * L.length) t with m, f i r := wordsOf y.word [i, r], z := 0, answers := 0 }
  have fits : R.Fits := ⟨a, b, rfl, d, rfl, rfl⟩
  refine wp_bind (wp_bind (wp_strings (fun x => RootWord.Ready { R with z j := ext ((Made.ext m).val Setting.ground.gen x) [j] })
    (fun _ => R.ready_luck _ fits) fun x ready => wp_made fun z shape hz _ _ => (wp_bind (wp_bind (wp_send fun _ _ _ => wp_pure (wp_pure
      ⟨rfl, rfl, rfl, ⟨_, layout⟩, { fits with }, ?_, hn, rows, rfl⟩))))))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega)
  simpa only [BinaryRoot.V.word, shape, hz] using! ready
/-- g is the committed row, and R rides along. -/
theorem wp_openRoot {lengths} (good : root.Good lengths) (ok : Weighed root terms) {fold : OutcomeE.V} (six : fold.point.length = 6)
    (first : root.word.Unfolds [] (fold.point.take 3)) (second : root.word.Unfolds (fold.point.take 3) (fold.point.drop 3)) (g : ℕ → ℕ → E) (R : E) :
    wp (openRoot.V root terms fold) s fun y s' => s' = s.at none false ∧ RowLinear root.length y.2 ∧ (R + y.1 + rowValue (root.length, y.2) g = 0 →
      R + fold.factor * ∑ card ∈ range c, ∑ i ∈ range root.length,
        Lines.fold fold.point (root.weight terms card i) 0 * Lines.fold fold.point (root.value card i) 0 = 0) := by
  simp only [openRoot.V, workForPositions.V, pure_bind, good.n]
  generalize 2 ^ (root.plan.code.n / root.opened).log2 = cell
  refine wp_bind (wp_bind (wp_require fun _ => wp_work fun _ _ => ?_))
  by_cases fit : (Made.cells root.plan.code.n root.opened cell).fits (c * root.opened)
  swap; · exact wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made fun _ _ _ _ h => absurd h fit))
  have pos := (of_decide_eq_true fit).1
  refine wp_bind (wp_strings (Caught _ _ _ _ _ _) (cells_luck fit · root.word.last (fun i => Lines.fold fold.point (root.word.f i) 0)
    (enc (interleaved g) (c * root.length) <| Bin.point ·)) fun x near => wp_bind (wp_made fun M shape hM _ _ => ?_))
  refine wp_bind (wp_query (t := root.opened) (by simp [shape, placing, Made.shape]; omega) fun y _ _ hy => wp_bind (wp_toss ?_))
  rw [show M.entry = (Made.cells _ _ cell).val _ x from hM] at hy ⊢
  let a := R + fold.factor * ∑ card ∈ range c, ∑ i ∈ range root.length, Lines.fold fold.point (root.weight terms card i) 0 * g card i
  let b q := Lines.fold fold.point (wordsOf y.entry [q, ·]) 0 -
    enc (interleaved g) (c * root.length) (Bin.point (cellPlace root.plan.code.n cell x q))
  refine wp_bind (wp_coinsE a b fun eta one => wp_bind (wp_coinsE (a + ∑ q ∈ range root.opened, eta q * b q)
    (fun j => Lines.fold fold.point (fun r => root.answers [64 * j + r]) 0 - enc (interleaved g) (c * root.length) (root.word.z j))
    fun eta' two => wp_pure ⟨rfl, by dsimp only; exact (ok.folded six _).linear, fun zero => ?_⟩))
  · have e := ok.opening (m := root.points.shape[0]!) six fit x eta eta' (ext root.points.entry [·]) (wordsOf y.entry [·, ·]) (fun j r => root.answers [64 * j + r]) g
    replace zero := (congrArg (R + ·) e).symm.trans ((add_assoc ..).symm.trans zero)
    rw [← add_assoc, ← add_assoc] at zero
    obtain ⟨zero, out⟩ := two zero
    obtain ⟨zero, inside⟩ := one zero
    have := root.word.folded good.fits good.ready six first second (g := interleaved g) (good.len ▸ near fun q hq => Eq.trans ?_ (sub_eq_zero.1 (inside q hq)))
      fun j hj => good.len ▸ sub_eq_zero.1 (out j hj)
    · refine Eq.trans (congrArg (R + _ * ·) (sum_congr rfl fun card h => sum_congr rfl fun i h' => ?_)) zero
      rw [mem_range] at h h'
      rw [BinaryRoot.V.value, ← this _ (by change _ < root.plan.code.len; rw [good.len]; nlinarith), interleaved_at g h]
    refine Lines.fold_congr _ (rows := 1) (fun r hr => ?_) 0 one_pos
    rw [six] at hr
    simp only [BinaryRoot.V.word, hy, wordsOf, V.columns, good.n, good.rows]
    rw [clip, if_pos (by simp; omega), List.headD_cons, placeOf_cells fit hq]; rfl
end Direct
end Readable
