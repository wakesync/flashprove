-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first step of an opening, for a sheet. -/
import Direct.FirstStep
import Direct.HonestLogic
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL hiding State
open Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet} {x : Opening.V} {y : SheetState.V} {w : ArrV} {ws : List ArrV}
  {R n p most : ℕ} {q : Reduced.V} {left : List Reduced.V} {k : List CoinV} {v : Values} {H : ℕ → Values}
local notation "c" => cardCount

def cells (R n : ℕ) (f : ℕ → ℕ → ℕ → F) : F := ∑ card ∈ range c, ∑ row ∈ range R, ∑ i ∈ range n, f card row i
theorem cells_add (f g) : cells R n f + cells R n g = cells R n fun a b d => f a b d + g a b d := by simp only [cells, sum_add_distrib]
theorem cells_congr {f g} (h : ∀ a < c, ∀ b < R, ∀ d < n, f a b d = g a b d) : cells R n f = cells R n g :=
  sum_congr rfl fun a u => sum_congr rfl fun b v => sum_congr rfl fun d z => h a (mem_range.1 u) b (mem_range.1 v) d (mem_range.1 z)
section
variable (shape : w.shape = [c, R, n])
include shape
theorem value_row (Y) : (rowSummand.V most w p).value Y = cells R n fun a b d => (if p ≤ most then Y 1 else w) [a, b, d] * Y 0 [a, b, d] ^ p := by
  unfold rowSummand.V; split <;> simp [Summand.V.value, Summand.dense.V, shape, stacked, cells, prod_range_succ, List.range_succ, mul_comm]
theorem owed_row (Y) : q.owed (rowSummand.V most w p) Y = cells R n fun a b d => (Reduced.coef.V q 0 * Y 0 [a, b, d] +
    if p ≤ most then Reduced.coef.V q 1 * Y 1 [a, b, d] else 0) * (Reduced.eq.V q 0 a * (Reduced.eq.V q 1 b * Reduced.eq.V q 2 d)) := by
  unfold rowSummand.V; split <;> simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, Summand.dense.V, shape, stacked, cells, sum_range_succ,
    List.range_succ, mul_sum, add_mul, sum_add_distrib, mul_assoc]
theorem left_row (h : IsLeft (Summand.placed.V (rowSummand.V most w p) k.length) k q) : Arr.size.V q.weights[1]! = R ∧ Arr.size.V q.weights[2]! = n ∧
    (∀ a < c, Reduced.eq.V q 0 a = eqOn (pointOf k) (k.length - log2 c) (log2 c) a) ∧ ∀ d < n, Reduced.eq.V q 2 d = eqOn (pointOf k) 0 (log2 n) d := by
  have dims : (rowSummand.V most w p).dims = stacked [c, R, n] := by unfold rowSummand.V; split <;> exact congrArg (stacked · 0) shape
  have at' a (lt : a < 3) := h.byCard (a := a) (by unfold rowSummand.V; split <;> rfl) (by unfold rowSummand.V; split <;> rfl) (dims ▸ lt)
  rw [dims] at at'
  exact ⟨(congrArg List.prod (at' 1 (by decide)).1).trans (mul_one _), (congrArg List.prod (at' 2 (by decide)).1).trans (mul_one _), (at' 0 (by decide)).2, (at' 2 (by decide)).2⟩
end
variable (y ws) in
/-- The weights on entries, and maybe on squares. -/
def Rowed : Prop := ∃ a : ArrV, a.shape = [c, y.oracle.rows, y.columns] ∧ (ws = [a] ∨ ∃ b : ArrV, ∃ R, b.shape = [c, R, y.columns] ∧ ws = [a, b])
abbrev rowSummands (y : SheetState.V) (ws : List ArrV) := (ws.zipIdx 1).map (rowSummand.V y.maskedWeights).uncurry
/-- The first so many terms on powers of v, under the weights u. -/
def powers (y : SheetState.V) (ws : List ArrV) (v : Values) (most : ℕ) (u : ℕ → ℕ → ℕ → ℕ → F) : F := ∑ p ∈ range (min most ws.length),
  cells ws[p]!.shape[1]! y.columns fun a b d => u p a b d * v [a, y.columns * b + d] ^ (p + 1)
abbrev hiddenPowers (y : SheetState.V) (ws : List ArrV) (v : Values) (H : ℕ → Values) : F := powers y ws v y.maskedWeights (H · [·, y.columns * · + ·])
theorem value_rows (h : Rowed y ws) : valueAll (rowSummands y ws) (sheetOperand y ws v H) - hiddenPowers y ws v H = powers y ws v 2 (ws[·]! [·, ·, ·]) := by
  rw [sub_eq_iff_eq_add]
  obtain ⟨a, ha, rfl | ⟨b, R, hb, rfl⟩⟩ := h <;> rcases e : y.maskedWeights with _ | _ | _ <;>
    simp [valueAll, powers, sum_range_succ, value_row ha, sheetOperand, add_mul, ← cells_add, *]
  all_goals simp [value_row hb, sheetOperand, add_mul, ← cells_add]; try ring
/-- What follows the move: the known part of masked weights, and the opening. -/
def knownPart (n : ℕ) (z : ArrV × Reduced.V) : F := cells z.1.shape[1]! n fun a b d =>
  Reduced.coef.V z.2 1 * Reduced.eq.V z.2 0 a * Reduced.eq.V z.2 1 b * Reduced.eq.V z.2 2 d * z.1 [a, b, d]
abbrev onRowsOf (left : List Reduced.V) : List (ℕ × (ℕ → F)) := left.map fun q => (Arr.size.V q.weights[1]!, (Reduced.coef.V q 0 * Reduced.eq.V q 1 ·))
abbrev onColumnsOf (n : ℕ) (left : List Reduced.V) (e : ℕ → F) : F := ∑ i ∈ range n, Reduced.eq.V left[0]! 2 i * e i
theorem owed_rows [Decoding] (h : Rowed y ws) (moved : Moved (rowSummands y ws) k left) (rows : ∀ q ∈ onRowsOf left, q.1 ≤ x.oracle.rows)
    (is : ∀ a < c, ∀ b < x.oracle.rows, ∀ d < y.columns, v [a, y.columns * b + d] = x.oracle.share a b d) :
    owedAll (rowSummands y ws) (sheetOperand y ws v H) left = hiddenNet H v y.maskedWeights left + hiddenPowers y ws v H +
      Opening.V.worth { x with onCard := Reduced.eq.V left[0]! 0, b := onColumnsOf y.columns left, onRows := onRowsOf left } +
      (((ws.zip left).take y.maskedWeights).map (knownPart y.columns)).sum := by
  have one p (w : ArrV) R q (shape : w.shape = [c, R, y.columns]) (e : ws[p]! = w) (m : q ∈ left)
      (h : IsLeft (Summand.placed.V (rowSummand.V y.maskedWeights w (p + 1)) k.length) k q) (first : (∀ a < c, Reduced.eq.V left[0]! 0 a =
        eqOn (pointOf k) (k.length - log2 c) (log2 c) a) ∧ ∀ d < y.columns, Reduced.eq.V left[0]! 2 d = eqOn (pointOf k) 0 (log2 y.columns) d) :
      q.owed (rowSummand.V y.maskedWeights w (p + 1)) (sheetOperand y ws v H p) = ∑ b ∈ range (Arr.size.V q.weights[1]!), Reduced.coef.V q 0 * Reduced.eq.V q 1 b *
        ∑ a ∈ range c, Reduced.eq.V left[0]! 0 a * onColumnsOf y.columns left (x.oracle.share a b) + if p < y.maskedWeights then
        (let n := Arr.size.V q.weights[2]!; cells (Arr.size.V q.weights[1]!) n fun a b d => (Reduced.coef.V q 1 * Reduced.eq.V q 0 a * Reduced.eq.V q 1 b *
          Reduced.eq.V q 2 d - v [a, n * b + d] ^ (p + 1)) * H p [a, n * b + d]) + knownPart y.columns (w, q) +
        cells R y.columns fun a b d => H p [a, y.columns * b + d] * v [a, y.columns * b + d] ^ (p + 1) else 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := left_row shape h
    have le : R ≤ x.oracle.rows := h1 ▸ rows _ (List.mem_map_of_mem m)
    simp only [owed_row shape, h1, h2, knownPart, shape, mul_sum, List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.succ_le_iff]
    rw [sum_comm, ← cells]
    split <;> simp only [cells_add, add_zero] <;> refine cells_congr fun a u b t d z => ?_ <;>
      simp only [sheetOperand, e, first.1 a u, first.2 d z, h3 a u, h4 d z, ← is a u b (t.trans_le le) d z] <;> simp <;> ring
  obtain ⟨a, ha, rfl | ⟨b, R, hb, rfl⟩⟩ := h
  · obtain _ | ⟨u, ⟨⟩⟩ := moved.left
    refine (sum_range_one _).trans ((one 0 a _ _ ha rfl (by simp) u.1 (left_row ha u.1).2.2).trans ?_)
    rcases e : y.maskedWeights with _ | _ <;> simp [powers, hiddenNet, cells, Opening.V.worth, Opening.V.rowValue, e, ha]; ring
  · obtain _ | ⟨u, _ | ⟨u', ⟨⟩⟩⟩ := moved.left
    refine (sum_range_succ _ 1).trans ((congrArg₂ _ ((sum_range_one _).trans (one 0 a _ _ ha rfl (by simp) u.1 (left_row ha u.1).2.2))
      (one 1 b _ _ hb rfl (by simp) u'.1 (left_row ha u.1).2.2)).trans ?_)
    rcases e : y.maskedWeights with _ | _ | _ <;>
      simp [powers, hiddenNet, cells, Opening.V.worth, Opening.V.rowValue, sum_range_succ, e, ha, hb] <;> ring
/-- Entries of a committed sheet. -/
theorem sheet_entries [Decoding] (h : y.Fine μ s) (fixed : s.Fixed y.all.key) (last : !y.last) : y.oracle.code.length = c * y.columns ∧
    y.size = y.oracle.rows * y.columns ∧ (∀ l, μ y.all.key l ≠ 0 → InBox l [c, y.size]) ∧
    ∀ a < c, ∀ b < y.oracle.rows, ∀ d < y.columns, μ y.all.key [a, y.columns * b + d] = y.oracle.share a b d := by
  obtain ⟨-, -, e, g⟩ := h.committed fixed
  rw [Bool.not_eq_true'] at last; rw [last, if_neg nofun] at g
  refine ⟨g.1, g.2, fun l n => by_contra fun u => n (by rw [e, SheetState.V.value]; exact if_neg u), fun a u b t d z => ?_⟩
  have : y.columns * b + d < y.size := by rw [g.2]; nlinarith
  simp [e, SheetState.V.value, last, u, this, Nat.mul_add_div (Nat.zero_lt_of_lt z), Nat.div_eq_of_lt z, Nat.mod_eq_of_lt z]
def afterRows (y : SheetState.V) (ws : List ArrV) (x : Opening.V) (left : List Reduced.V) : StateT Oracles.V V Unit := do
  forIn ((ws.zip left).take y.maskedWeights) PUnit.unit fun z _ => do StateT.lift (V.addKnown (knownPart y.columns z)); pure (.yield ⟨⟩)
  Opening.valued.V x (Reduced.eq.V left[0]! 0) (onColumnsOf y.columns left) (onRowsOf left)
section
variable [Judge] {g : Judge.Goal}
theorem wpg_afterRows {Q} (fine : s.Fine) (h : ∀ s', Gains s s' (fun _ => (((ws.zip left).take y.maskedWeights).map (knownPart y.columns)).sum) →
    wpg (Opening.valued.V x (Reduced.eq.V left[0]! 0) (onColumnsOf y.columns left) (onRowsOf left)) (o, s') g Q) : wpg (afterRows y ws x left) (o, s) g Q :=
  hp_bind (hp_of (wp_for (fun done (p : Oracles.V × State) => p.1 = o ∧ Gains s p.2 fun _ => (done.map (knownPart y.columns)).sum) ⟨rfl, .refl fine⟩
    fun _ _ _ ⟨_, _⟩ _ ⟨e, u⟩ => wp_bind (wp_lift (wp_mono (wp_addKnown u.fine) fun _ _ t => wp_pure ⟨rfl, e, (u.trans t).congr (by simp)⟩)))
    fun _ ⟨_, _⟩ ⟨e, u⟩ => by cases e; exact h _ u)
theorem wpg_reduceSheet {masked Q} (m : o.sheets[sheet.number]? = some y) (h : wpg (Sheet.weights.V sheet) (o, s) g fun W p g' => p.2.Fine ∧
    ∀ ws s' δ, Gains p.2 s' δ → Rowed y ws → (y.maskedWeights = 0 ∨ ∃ u ∈ masked, u.key = y.all.key ∧ u.shape.tail.prod ≤ y.size) →
      (∀ μ : Meanings, y.size = y.oracle.rows * y.columns → (∀ l, μ y.all.key l ≠ 0 → InBox l [c, y.size]) → powers y ws (μ y.all.key) 2 (ws[·]! [·, ·, ·]) + δ μ =
        ∑ card ∈ range c, ∑ i ∈ range y.size, W [card, i] * μ y.all.key [card, i]) →
      wpg (V.ghost (Mind.sheetOperands y ws)) s' g' fun _ s'' => Q (rowSummands y ws, afterRows y ws x) (p.1, s'')) :
    wpg (reduceSheet.V sheet x masked) (o, s) g Q := by
  have state {Q} (h : Q y (o, s) g) : wpg (Sheet.state.V sheet) (o, s) g Q := hp_wp (wp_state_of fun _ e _ => Option.some.inj (m.symm.trans e) ▸ h)
  refine hp_bind (state (hp_bind (hp_lift (hp_pure (hp_bind (hp_lift (hp_wp (wp_require fun ok => hp_bind (hp_bind (state (hp_bind (hp_lift (hp_pure
    (hp_then h fun W ⟨o₁, s₁⟩ g₁ ⟨fine, go⟩ => hp_bind (hp_lift (hp_wp (wp_reach fine fun far reach => ?_)))))))))))))))))
  have go ws s' δ a b d := hp_bind (hp_lift (x := o₁) (hp_mono (go ws s' δ a b (by simpa [Option.any_eq_true] using ok) d) fun _ _ _ => hp_pure))
  have linear (v : Values) (size : y.size = y.oracle.rows * y.columns) : cells y.oracle.rows y.columns (fun a b d => W [a, y.columns * b + d] * v [a, y.columns * b + d]) =
      ∑ card ∈ range c, ∑ i ∈ range y.size, W [card, i] * v [card, i] := by simp only [size, sum_range_mul, cells]
  refine hp_ite (fun _ => hp_pure (go _ _ _ (.refl fine) ⟨_, rfl, .inl rfl⟩ fun μ size _ => by simp [powers, linear _ size])) fun _ => ?_
  have enough : 0 < y.columns → far ≤ max (ceilDiv far y.columns) (if y.maskedWeights = 2 then 2 ^ log2 y.oracle.rows / 2 + 1 else 0) * y.columns := fun pos => by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_left ..))
    have := Nat.div_add_mod' (far + y.columns - 1) y.columns; have := Nat.mod_lt (far + y.columns - 1) pos; unfold ceilDiv; omega
  generalize max (ceilDiv _ _) _ = R at *
  refine hp_bind (hp_lift (hp_of (wp_weightsOn fine) fun U s₂ ⟨shape, gain, _, dot⟩ => hp_bind (hp_lift (hp_wp (wp_define fun u _ hu =>
    hp_pure (go _ _ _ gain ⟨_, rfl, .inr ⟨_, _, rfl, rfl⟩⟩ fun μ size box => ?_))))))
  rw [reach _ (fun l => if InBox l [c, R * y.columns] then μ y.all.key l ^ 2 else 0) fun l lt => ?_, dot]
  · have : cells R y.columns (fun a b d => u [a, y.columns * b + d] * μ y.all.key [a, y.columns * b + d] ^ 2) = _ :=
      cells_congr fun a t b z d e => by rw [hu _ (by rw [shape]; simp [t]; nlinarith)]
    simp [powers, sum_range_succ, linear _ size, this]
    simp [sum_range_mul, cells]
  by_cases z : μ y.all.key l = 0; · simp [z]
  obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := box l z
  exact (if_pos (.cons a (.cons (lt.trans_le (enough (Nat.pos_of_mul_pos_left (size ▸ Nat.zero_lt_of_lt b)))) .nil))).symm
end
theorem Rowed.handed {masked} (h : Rowed y ws) (size : y.size = y.oracle.rows * y.columns)
    (ok : y.maskedWeights = 0 ∨ ∃ u ∈ masked, u.key = y.all.key ∧ u.shape.tail.prod ≤ y.size) (moved : Moved (rowSummands y ws) k left)
    (pos : 0 < y.maskedWeights) : HandedFor y masked left := by
  refine ⟨size ▸ ok.resolve_left pos.ne', ws, k, ?_⟩
  obtain ⟨a, ha, rfl | ⟨b, R, hb, rfl⟩⟩ := h <;> exact ⟨nofun, ha, by simp [*], moved⟩
theorem grown_weights {pool spare} : Grown s o { o with sheets := o.sheets.modify sheet.number ({ · with dealt := [] }), pool, spare } :=
  ⟨rfl, fun i z m _ => by rw [Array.getElem?_modify, m]; split; exacts [⟨_, rfl⟩, ⟨z.dealt, rfl⟩]⟩
theorem weighs_columns (pos : 0 < c) : Weighs (c * n / c) (onColumnsOf n left) := ⟨_, fun _ => by rw [Nat.mul_div_cancel_left _ pos]⟩
theorem Started.later [Decoding] {s' : State} (h : Started x s) (le : s.count ≤ s'.count) : Started x s' := { h with fresh := h.fresh.imp_right (by omega) }

theorem hands_reduceSheet {masked} (H : ℕ → Values) (m : o.sheets[sheet.number]? = some y) (fixed : s.Fixed y.all.key) (last : !y.last)
    (oracle : x.oracle = y.oracle) (started : Started x s) : Hands (reduceSheet.V sheet x masked) μ o s 0
      (hiddenNet H (μ y.all.key) y.maskedWeights) fun left => 0 < y.maskedWeights → HandedFor y masked left := by
  refine fun r fine => wp_wpg fun g => wpg_reduceSheet m (hp_wp (spec_weights.use r fine ?_))
  obtain ⟨length, size, box, is⟩ := sheet_entries (fine.sheets.1 y (Array.mem_of_getElem? m)) fixed last
  rintro W μ₁ o₁ s₁ later fine₁ ⟨same, -, -, e⟩ back; subst μ₁
  refine ⟨fine₁.state.1, fun ws s₂ δ gain rowed ok worth => hp_wp (wp_ghost ⟨rfl, sheetOperand y ws (μ y.all.key) H,
    fun left => hiddenNet H (μ y.all.key) y.maskedWeights left + hiddenPowers y ws (μ y.all.key) H, hiddenPowers y ws (μ y.all.key) H,
    later_trans later (fine_gains fine₁ gain).2, (fine_gains fine₁ gain).1, e ▸ grown_weights, ⟨nofun, fun μ' o' s' l k left moved _ r f => ?_⟩,
    fun h => (back ?_).1, fun k left moved => ⟨add_sub_cancel_right .., rowed.handed size ok moved⟩⟩)⟩
  · refine wp_wpg fun g => wpg_afterRows f.state.1 fun s₃ u => hp_wp ?_
    have ⟨f₃, l₃⟩ := fine_gains f u
    have := later_trans (later_trans later (fine_gains fine₁ gain).2) (later_trans l l₃)
    refine (spec_valued (started.later (count_le fine fun k a => (this.keeps k a).1)) (oracle ▸ length ▸ weighs_columns f.state.2.1) fun rows =>
      sub_eq_of_eq_add' (sub_eq_of_eq_add (owed_rows (H := H) rowed moved rows (oracle ▸ is)))).use
        (r + (hiddenNet H (μ y.all.key) y.maskedWeights left + hiddenPowers y ws (μ y.all.key) H)) f₃ ?_
    rintro _ _ _ _ l₄ f₄ ⟨rfl, quiet⟩ b
    exact ⟨rfl, _, later_trans l₃ l₄, f₄, ⟨rfl, quiet⟩, fun h => ⟨by convert (holds_gains f u).1 (b (by simpa using h)).1 using 1; ring, trivial⟩⟩
  · have := (holds_gains fine₁ gain).1 h
    rw [value_rows rowed, add_assoc, worth μ size box] at this
    simpa only [key, getElem!_def, m] using this
end Readable.Direct.Sumcheck
