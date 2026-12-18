-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The outputs and the delegation point, for both directions. -/
import Direct.CircuitSteps
import Direct.Rerun
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct
variable [Setting] {o : Oracles.V} {s : Direct.State} {μ : Meanings} {x y : SecretV} {m n : ℕ}
local notation "c" => Setting.parameters.cards
theorem beside_congr {V W : Values} {μ'} (h : ∀ card < c, ∀ i < m + n, V [card, i] = W [card, i]) (a : μ' x.key = μ x.key) (b : μ' y.key = μ y.key) :
    beside V [x, y] [m, n] μ' = beside W [x, y] [m, n] μ := by
  simp only [beside, starts_cons, List.zip_cons_cons, List.zip_nil_left, List.map, SecretV.boxed, SecretV.at, a, b]
  congr 2 <;> [skip; congr 1] <;>
  exact sum_congr rfl fun _ u => sum_congr rfl fun _ v => by have := mem_range.1 v; rw [h _ (mem_range.1 u) _ (by omega)]
/-- What the outputs hold. -/
theorem outputs_eq {u v : ArrV} {out : Values} {known : F} (pos : 0 < c) (hx : x.entry = id ∧ x.shape = [c, m]) (hy : y.entry = id ∧ y.shape = [c, n])
    (h : ∀ card < c, ∀ i ≤ m + n, out [card, i] = ∑ j ∈ range m, (if i = j then 1 else 0) * u [card, j] +
      ∑ j ∈ range n, (if i = m + j then 1 else 0) * v [card, j] - ((if card = 0 then 1 else 0) * if i = m + n then 1 else 0) * known) :
    out [0, m + n] = -known ∧ ∀ μ, beside out [x, y] [m, n] μ = ∑ card ∈ range c, ∑ i ∈ range m, u [card, i] * μ x.key [card, i] +
      ∑ card ∈ range c, ∑ i ∈ range n, v [card, i] * μ y.key [card, i] := by
  refine ⟨by simp [h 0 pos _ le_rfl], fun μ => ?_⟩
  simp only [beside, starts_cons, List.zip_cons_cons, List.zip_nil_left, List.map, List.sum_cons, List.sum_nil, add_zero, zero_add]
  congr 1 <;> refine sum_congr rfl fun _ a => sum_congr rfl fun i b => ?_ <;> rw [mem_range] at a b
  · simp [h _ a i (by omega), boxed_at hx.2 a b, SecretV.at, hx.1, b, show ∀ j, i ≠ m + j by omega]
  · simp [h _ a (m + i) (by omega), boxed_at hy.2 a b, SecretV.at, hy.1, b, b.ne]
theorem wp_handOver [Judge] {X : Circuit} {out : LeafV} {more} (fine : s.Fine) : wp (V.handOver X out more) s fun z s' =>
    Gains s s' (fun _ => -s.known) ∧ (Setting.parameters.direct ∨ X.Law (wiring X) (inputOf ((z :: more).map (·.entry))) out) := fun _ _ a => Judge.given fun z h =>
  a _ _ ⟨⟨fine, fun _ => id, rfl, fun _ => by simp [State.worth]⟩, h⟩
variable {X : Circuit} {input : ℕ → F} {out W : Values}
theorem defect_zero (cards : X.cards = c) : X.Right (wiring X) input Setting.parameters.direct out W ↔
    ∀ card < c, ∀ j < X.wires, defect X input out W card j = 0 := by simp only [defect, sub_eq_zero, Circuit.Right, cards]
/-- Right wires owe what the outputs owe. -/
theorem right_owes (h : X.Right (wiring X) input Setting.parameters.direct out W) (law : Setting.parameters.direct ∨ X.Law (wiring X) input out)
    (cards : X.cards = c ∧ 0 < c) (le : X.wires ≤ X.cells) (handed : X.handed = m + n + 1) (fit : m + n < X.sixteens) {μ'}
    (a : μ' x.key = μ x.key) (b : μ' y.key = μ y.key) :
    beside W [x, y] [m, n] μ' - W [0, m + n] = beside out [x, y] [m, n] μ - out [0, m + n] :=
  have is card (u : card < c) i (v : i ≤ m + n) := h.computes le law (by omega) (card := card) (i := i) (by omega) (by omega)
  congrArg₂ _ (beside_congr (fun _ u _ v => is _ u _ v.le) a b) (is _ cards.2 _ le_rfl)

/-! ## A class's words -/
theorem lift_lift {α σ τ} (a : α) : (StateT.lift (StateT.lift (pure a)) : StateT σ (StateT τ V) α) = pure a := rfl
theorem beside_old {l} (hx : x.shape = [c, m]) (hy : y.shape = [c, n]) (pos : 0 < c) (e : l = [c, m + n + 1]) :
    oldClaim [x, y] [m, n] μ (clip (tops l) out) = beside out [x, y] [m, n] μ - out [0, m + n] := by
  have is card (u : card < c) i (v : i ≤ m + n) : clip (tops l) out [card, i] = out [card, i] := e ▸ clip_lt _ (.cons u (.cons (by omega) .nil))
  rw [← beside_congr (fun _ u _ v => is _ u _ v.le) rfl rfl, ← is 0 pos _ le_rfl]
  simp only [oldClaim, beside, starts_cons, List.zip_cons_cons, List.zip_nil_left, List.map, sum_boxed hx (·) fun _ => id, sum_boxed hy (·) fun _ => id]; rfl
theorem defect_add {a more} (card j) : defect X (inputOf (a :: more)) out W card j = defect X (a [·]) out W card j - X.rule (wiring X) (inputOf more) 0 card j := by
  simp only [defect, Circuit.want, Circuit.rule, Circuit.gate, Circuit.read, inputOf, List.map_cons, List.sum_cons]; split_ifs <;> (try simp) <;> ring
def wordInputs (fed : ℕ) (words : Option (LeafV × Kept.V)) : List LeafV :=
  words.toList.map fun q => { shape := [c * fed], entry := clip (tops [c * fed]) (asInputs.V c fed q.1) }
theorem wp_batchInWords [Judge] [Decoding] {file unit n16 n2 n1 nx last words} {tau : List CoinV} {gamma : CoinV} : let X := circuitOf file unit n16 n2 n1 nx last
    o.Fine μ s → (∀ q ∈ words, q.2.tiling.isNone) → tau.length = log2 X.wires + log2 c → wp (forIn words.toList PUnit.unit fun q _ =>
      batchInWords.V unit (n16 + n2 + n1 + nx) nx q.1 q.2 tau gamma >>= fun _ => pure (.yield .unit)) (o, s) fun _ => WordsClaimed o s words (gamma.val 0 * ∑ card ∈ range c,
        ∑ j ∈ range X.wires, eqAtV tau (X.cells * card + j) * X.rule (wiring X) (inputOf ((wordInputs (2 ^ unit * nx) words).map (·.entry))) 0 card j) := by
  intro X fine plain len
  simp only [Circuit.sum_rule, Circuit.gate, Circuit.read, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
  obtain _ | ⟨w, k⟩ := words
  · exact wp_pure ⟨⟨_, _, rfl⟩, fun _ f => ⟨later_refl, f, fun _ _ => by simp [wordInputs, inputOf]⟩⟩
  simp only [Option.toList_some, List.forIn_cons, List.forIn_nil, batchInWords.V, eqFrom.V, eqArray_eq, lift_pure, pure_bind, bind_assoc]
  wp_steps; rename_i e
  generalize w.shape[0]! / 2 ^ unit = n at e ⊢
  replace e := of_decide_eq_true e; obtain ⟨e, le⟩ := e; obtain ⟨nx, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine wp_mono (wp_claimWords e rfl fine (plain _ rfl)) fun _ _ q => wp_pure (by
    convert q using 1
    rw [mul_sum]; refine sum_congr rfl fun card a => ?_
    have is r (lt : r < 2 ^ unit * (nx + n)) : inputOf ((wordInputs (2 ^ unit * (nx + n)) (w, k)).map (·.entry)) (c * r + card) =
        ∑ j ∈ range (2 ^ unit * n), (if r = 2 ^ unit * nx + j then 1 else 0) * w [j, card] := by
      simp only [inputOf, wordInputs, Option.toList_some, List.map, List.sum_singleton]
      rw [clip_lt _ (.cons ((Run.below lt (mem_range.1 a)).trans_eq (mul_comm ..)) .nil)]
      simp only [asInputs.V, e, onFirst_cons, onNone_nil, List.getElem!_cons_zero]
      refine sum_congr rfl fun j _ => (sum_congr rfl fun i b => ?_).trans (sum_tied (mem_range.1 a) fun i => (if r = 2 ^ unit * nx + j then 1 else 0) * w [j, i])
      rw [show c * (2 ^ unit * (nx + n)) - [2 ^ unit * n, c].prod = c * (2 ^ unit * nx) from Nat.sub_eq_of_eq_add (by simp; ring), ← mul_add,
        if_congr (digit_eq (mem_range.1 a) (mem_range.1 b)) rfl rfl]
      simp [ite_and, eq_comm]
    erw [sum_congr rfl fun r b => by erw [is r (mem_range.1 b), mul_sum], sum_comm, mul_comm _ n, sum_range_mul, mul_sum]
    refine sum_congr rfl fun u b => (mul_sum ..).trans (sum_congr rfl fun l d => ?_)
    rw [mem_range] at a b d
    have lt := Run.below (show n16 + n2 + n1 + (nx + u) < n16 + n2 + n1 + (nx + n) by omega) d
    rw [sum_eq_single (2 ^ unit * nx + (2 ^ unit * u + l)) (fun _ _ ne => by simp [ne]) (fun no => absurd (mem_range.2 (by have := Run.below b d; show _ < _ * _; nlinarith)) no), if_pos rfl,
      show _ + _ + _ + (_ + _) = 2 ^ unit * (n16 + n2 + n1 + (nx + u)) + l by simp only [X, circuitOf]; ring]
    rw [wires_eq] at len
    simp only [onFirst_cons, onNone_nil]
    rw [show _ - n + u = n16 + n2 + n1 + (nx + u) by omega, eqArr_at _ a, eqArr_at _ (by omega), eqArr_at _ d, eqAtV_eq, show X.cells = 2 ^ _ from rfl,
      eqBy_split _ _ _ ((lt.trans_eq (mul_comm ..)).trans_le (le_log2 _)), eqBy_split _ _ _ d, List.take_of_length_le (l := .drop (log2 _) _) (by simp [len]),
      log2_mul unit (by omega)]
    simp [List.take_take, List.drop_take, mul_comm, mul_left_comm, mul_assoc])
end Readable.IndexEnd
