-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first step of an opening: what its parts share. -/
import Direct.Move
import Direct.SheetFrame
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet} {x : Opening.V}
local notation "c" => cardCount

/-- An opening with room for its values. -/
structure Started [Decoding] (x : Opening.V) (s : State) : Prop where
  oracle : x.oracle.Fine ∧ c ∣ x.oracle.code.length ∧ (2 < x.oracle.code.points ↔ Setting.parameters.folds = 1)
  values : x.values.Picks ∧ Even x.values.key ∧ (∀ a ∈ x.rest, a.Linear ∧ a.key = x.values.key) ∧ (x.rest.isNone ↔ Setting.parameters.folds = 2)
  fresh : x.columns.isNone ∧ x.values.key < 2 * s.count
/-- Only pools and sheets differ, and committed ones at most in what was dealt. -/
def Grown (s : State) (o o' : Oracles.V) : Prop := o' = { o with sheets := o'.sheets, pool := o'.pool, spare := o'.spare } ∧
  ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, s.Fixed y.all.key → ∃ dealt, o'.sheets[i]? = some { y with dealt }
theorem Grown.trans {o' o''} (h : Grown s o o') (g : Grown s o' o'') : Grown s o o'' :=
  ⟨by rw [g.1, h.1], fun i y m f => let ⟨dealt, a⟩ := h.2 i y m f; g.2 i { y with dealt } a f⟩
theorem spec_startOpening {oracle : Oracle.V} (h : oracle.Fine ∧ c ∣ oracle.code.length ∧ (2 < oracle.code.points ↔ Setting.parameters.folds = 1)) :
    Spec (startOpening.V oracle sheet) μ o s 0 0 fun x μ' o' s' => μ' = μ ∧ s' = s ∧ x.oracle = oracle ∧ Started x s ∧ Grown s o o' := by
  have grown {o : Oracles.V} {y : SheetState.V} {n} (m : y ∈ o.sheets[sheet.number]?) (no : ¬ s.Fixed y.all.key) :
      Grown s o { o with sheets := o.sheets.modify sheet.number ({ · with size := n }) } := ⟨rfl, fun i z k f => ⟨z.dealt, by
    rw [Array.getElem?_modify, if_neg (by rintro rfl; cases Option.mem_unique m k; exact no f)]; exact k⟩⟩
  refine fun r fine => wp_bind (wp_lift (wp_pure (wp_bind ((exact_add.spec _).use r fine ?_))))
  rintro v _ _ _ l f ⟨rfl, rfl, picks, even, named, no, -, y, m, first, -, -, rfl, rfl⟩ back
  refine wp_ite (fun two => wp_pure ⟨_, l, f, ⟨rfl, rfl, rfl, ⟨h, ⟨picks, even, nofun, by simp [two]⟩, rfl, named⟩, grown m no⟩, back⟩) fun two =>
    wp_bind ((exact_add.spec _).use r f ?_)
  rintro a _ _ _ l' f' ⟨rfl, rfl, ⟨ι, picks'⟩, -, -, no', -, y', m', first', -, -, e, rfl⟩ back'
  have key : a.key = y.all.key := by
    rw [Option.mem_def, Array.getElem?_modify, if_pos rfl, m] at m'; cases m'; rw [e]; rfl
  refine wp_pure ⟨_, later_trans l l', f', ⟨rfl, rfl, rfl, ⟨h, ⟨picks, even, ?_, by simp [two]⟩, rfl, named⟩, (grown m no).trans (grown m' (e ▸ no' :))⟩,
    fun g => back (back' g).1⟩
  rintro _ ⟨⟩
  exact ⟨⟨fun _ _ => funext fun _ => by simp only [Secret.view.V, picks', Pi.add_apply, mul_add, sum_add_distrib],
    fun _ _ => funext fun _ => by simp only [Secret.view.V, picks', Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]⟩, key⟩
/-- A weighted sum of the first n entries. -/
def Weighs (n : ℕ) (b : (ℕ → F) → F) : Prop := ∃ g : ℕ → F, ∀ e, b e = ∑ i ∈ range n, g i * e i
theorem spec_valued {onCard b onRows taken} (h : Started x s) (weighs : Weighs (x.oracle.code.length / c) b)
    (worth : (∀ q ∈ onRows, q.1 ≤ x.oracle.rows) → taken = Opening.V.worth { x with onCard, b, onRows }) :
    Spec (Opening.valued.V x onCard b onRows) μ o s taken 0 fun _ μ' o' _ => μ' = μ ∧ Quiet o o' := fun r f => by
  refine wp_bind (wp_lift (wp_require fun rows => wp_bind (wp_lift (wp_ghost (wp_modifyGet ?_)))))
  replace rows : ∀ q ∈ onRows, q.1 ≤ x.oracle.rows := by simpa using rows
  obtain ⟨a, b, d⟩ := f.openings; have l : o.Later μ s μ o s := later_refl
  simp only [List.forall_mem_append] at a b
  refine ⟨μ, { l with }, { f with openings := ⟨?_, ?_, d⟩, named := ⟨?_, f.named.2⟩ }, ⟨rfl, by simp [Quiet]⟩, fun u => ⟨⟨?_, { u.2 with }⟩, trivial⟩⟩
  on_goal 4 => rw [← u.1, worth rows]; simp only [Oracles.V.worth, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Pi.zero_apply]; ring
  all_goals simp only [List.forall_mem_append, List.forall_mem_singleton]
  exacts [⟨⟨⟨a.1.1, h.oracle, h.values, weighs, rows⟩, a.1.2⟩, a.2⟩, ⟨⟨b.1, h.fresh.1⟩, b.2⟩, ⟨f.named.1, h.fresh.2⟩]
/-- The weights that a move leaves on the axes of a summand by card. -/
theorem IsLeft.byCard {z : Summand.V} {r y} (h : IsLeft (Summand.placed.V z (List.length r)) r y) (card : z.byCard) (lanes : z.lanes = none)
    {a} (lt : a < z.dims.length) : y.weights[a]!.shape = [z.dims[a]!.size] ∧ ∀ i < z.dims[a]!.size, Reduced.eq.V y a i =
      eqOn (pointOf r) (if a = 0 then r.length - log2 z.dims[a]!.size else z.dims[a]!.first) (log2 z.dims[a]!.size) i := by
  have := h.weights a (by simpa [Summand.placed.V, card] using lt)
  simp only [placed_size lt, Summand.V.weight, placed_same, lanes, Summand.V.eq, reduceCtorEq, if_false] at this
  refine this.imp_right fun e i m => (e i m).trans ?_
  simp only [Summand.placed.V, card, if_true]
  generalize z.dims = l at lt; cases l; cases lt; cases a <;> rfl
/-- As Makes, where the step hands net back to the caller, who learns handed. -/
def Hands (m : StateT Oracles.V V (List Summand.V × (List Reduced.V → StateT Oracles.V V Unit))) (μ : Meanings) (o : Oracles.V) (s : State)
    (taken : F) (net : List Reduced.V → F) (handed : List Reduced.V → Prop) : Prop := ∀ r, o.Fine μ s → wpS m o s fun step o' s' => ∃ Y back extra,
  o.Later μ s μ o' s' ∧ o'.Fine μ s' ∧ Grown s o o' ∧ Steps step Y false μ o' s' back ∧
  (o'.Holds μ s' (r + (valueAll step.1 Y - extra)) → o.Holds μ s (r + taken)) ∧ ∀ k left, Moved step.1 k left → back left - extra = net left ∧ handed left
/-- Masked weights H p on (card, i), for the power p + 1 of the entries v: their value at the point less their term. -/
def hiddenNet (H : ℕ → Values) (v : Values) (maskedWeights : ℕ) (left : List Reduced.V) : F :=
  ∑ p ∈ range (min maskedWeights left.length), let q := left[p]!; let n := Arr.size.V q.weights[2]!
    ∑ card ∈ range c, ∑ row ∈ range (Arr.size.V q.weights[1]!), ∑ i ∈ range n,
      (Reduced.coef.V q 1 * Reduced.eq.V q 0 card * Reduced.eq.V q 1 row * Reduced.eq.V q 2 i - v [card, n * row + i] ^ (p + 1)) * H p [card, n * row + i]
/-- What is known of a list that is handed back for the sheet y. -/
def HandedFor (y : SheetState.V) (masked : Option SecretV) (left : List Reduced.V) : Prop :=
  (∃ u ∈ masked, u.key = y.all.key ∧ u.shape.tail.prod ≤ y.oracle.rows * y.columns) ∧ ∃ ws k, ws ≠ [] ∧ ws[0]!.shape = [c, y.oracle.rows, y.columns] ∧
    (∀ w ∈ ws, ∃ rows, w.shape = [c, rows, y.columns]) ∧ Moved ((ws.zipIdx 1).map (rowSummand.V y.maskedWeights).uncurry) k left
end Readable.Direct.Sumcheck
