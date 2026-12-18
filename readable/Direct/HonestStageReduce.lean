-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the point at which u's masked weights are read. -/
import Direct.StageReduce
import Direct.HonestStageKit
import Direct.HonestReduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F}
local notation "c" => cardCount
theorem Spot'.Steady.signed (st : a.Steady g) (some : a.w.2.i.signs.isSome) {h D μ} (m : a.L.Allows h D μ) (M : Matrix) :
    M.signed Setting.string c (a.w.2.i.σ μ) = M.signed Setting.string c (Mind.signs h) := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 some
  have run : block = block / c * c := (Nat.div_mul_cancel (st.i.2 h D μ m).1).symm
  funext s x o
  simp only [Matrix.signed, signAt, IndexState.V.σ, e, Option.elim]
  rw [(st.signs q e).1 h D μ m _ ((st.i.1.signs q e).2.2.1 ▸ .cons (Nat.div_lt_of_lt_mul (run ▸ Nat.mod_lt _ (by decide)))
    (.cons (Nat.mod_lt _ (by decide)) .nil))]
theorem hp_reduceBeside {sheet beside} (st : a.Stands g fun h => r h + valueAll beside (a.L.mind.beside · · h))
    (known : ∀ n < beside.length, ∀ i, a.L.Settled (a.L.mind.beside n i)) : Treads A (reduceAll.V sheet beside) a g
    (fun x h => r h + owedAll beside (a.L.mind.beside · · h) x) fun x a' _ => ((∃ k, Moved beside k x) ∧ a'.θ = a.θ) ∧ a.Same a' ∧ a'.w.1.rowValues = a.w.1.rowValues ∧ a'.w.2.b = a.w.2.b := by
  let _ := A.judge
  obtain ⟨D₀, μ₀, fine⟩ := st.1.sure.shape
  obtain ⟨p, power⟩ := exists_power fine a.w.1.before.u
  let xs := a.w.1.onU.elim [] (·.pages)
  have t₀ := st.think (f := Mind.veiled a.w.2.d.queries xs) (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (.inl (by simp [Mind.veiled]))
  have weights n : (a.L.think (Mind.veiled a.w.2.d.queries xs)).mind.maskedWeights n = fun h => let q := a.w.last
    if 1 < n then 0 else q.layout.onSheet (if n = 0 then (a.L.mind.get "stage" 5 h [·, ·]) + q.layout.onSpots q.g q.digit q.weights + (xs.map (·.linear q.layout q.toFolded)).sum
      else (xs.map (·.squares)).sum) := by
    simp only [Mind.maskedWeights, Ledger.think, Mind.veiled, Function.update_self]; rfl
  have kept xs : (a.L.think (Mind.veiled a.w.2.d.queries xs)).mind.beside = a.L.mind.beside := by
    funext; simp [Mind.beside, Ledger.think, Mind.veiled]
  refine hp_bind (hp_lift (hp_lift (hp_get (hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_ghost (hp_bind (hp_get (hp_bind
    (hp_lift (hp_lift (hp_lift (hp_lift ((serves_reduce p power (fun n m i => kept xs ▸ (known n m i).mono (Ledger.le_think _)) fun _ n => weights n ▸
      (st.1.weights.map fun v => if 1 < n then 0 else Layout.onSheet _ (if n = 0 then (v [·, ·]) + _ + _ else _)).mono (Ledger.le_think _)).use
      t₀.2.1.sure ?_))))))))))))))))))))
  simp only [List.splitAt_eq, kept, Option.elim_some]
  rintro all o s L' went ⟨-, -, -, moved, handed⟩
  replace moved := And.intro moved (show L'.tables = a.θ by
    unfold Spot'.θ Ledger.tables; rw [went.after.registers _ (by decide)]; simp [Ledger.think, Mind.veiled])
  let O h := owedAll beside (a.L.mind.beside · · h) (all.drop (all.length - beside.length)).flatten
  revert went handed; rcases all.take _ with _ | ⟨left, rest⟩ <;> intro went handed
  · have t := t₀.trans (t₀.2.went (r' := fun h => r h + O h) went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => by simp [O, add_right_comm])
    exact hp_bind (hp_pure (hp_pure ⟨_, _, t.1, t.2, moved, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩))
  have veils := st.1.onU
  rw [List.forIn_cons]
  refine hp_bind (hp_bind (hp_bind (hp_modifyGet (hp_elim (fun _ => by hp_step) fun x (e : a.w.1.onU = some x) => ?_))))
  rw [e] at veils
  obtain ⟨L, H, u⟩ := veils
  obtain ⟨y, m, -, pos, handed⟩ := handed left (.head _)
  obtain rfl := let ⟨⟨_, e, key, _⟩, _⟩ := handed; power y m _ e key
  hp_sure wp_pointOfLeft u.lies' u.lies u.u.2.2 handed pos
  rename_i lt
  rintro pt _ ⟨rfl, w₀, high, low, To, each, net⟩
  replace lt : x.stage < a.w.2.d.queries.size := of_decide_eq_true lt
  have hq : a.w.2.d.queries[x.stage]! = a.w.last := by rw [All.last, show a.w.2.d.queries.size - 1 = x.stage by have := u.stage.2.1; omega]
  have ok := hq ▸ st.1.d.1.1 _ (get_mem lt)
  have of : a.w.last.toFolded = a.w.1.before := u.stage.2.2 _ (by simp [← hq, lt])
  obtain ⟨_, _, f⟩ := went.sure.shape
  hp_sure u.chain _ pt _ f.state.1 w₀ low
  rintro _ s₁ gain
  obtain ⟨sure, after, frame, -⟩ := sure_gains went.sure gain
  have later := after_trans went.after after
  hp_sure wp_deferAt u.lies' (IndexState.V.stable (μ := 0) st.1.i.1 fun k _ m => ⟨later.fixed k m, rfl⟩).1 u.matrix.1 u.matrix.2.2.1 u.matrix.2.2.2 high
  rintro _ _ ⟨i, rfl, index, owedI⟩
  hp_sure wp_deferOnU (QueryState.V.stable (μ := 0) st.1.d fun k _ m => ⟨later.fixed k m, rfl⟩).1 lt hq pt
  rintro _ _ ⟨d, rfl, queries, alike, -, owed⟩
  refine hp_bind (hp_of (wp_mapM_each (· = _) To rfl fun y m _ e => e ▸ wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_mono (each y _ (u.pages y m))
    fun _ _ k => ⟨k.2, k.1 ▸ rfl⟩)))))) ?_)
  rintro l _ ⟨pages, rfl⟩
  obtain ⟨fits, net⟩ := net _ _ pages; let z := a.w.1.owed + (l.map (·.worth)).sum
  have sheet : a.w.last.layout.onSheet (F := F) = L.onSheet := by
    unfold Layout.onSheet; simp only [ok.lies.cards, u.lies'.cards, ok.lies.numbers, u.lies'.numbers, ok.lies.sides, u.lies'.sides, of]
  refine hp_bind (hp_modifyGet (hp_pure ?_))
  cases rest; swap
  · simp only [List.forIn_cons, Option.elim]; hp_step
  let X h := L.dot (x.syndromes.onU h) pt.row - 2⁻¹ * x.syndromes.weight [] * ∑ side ∈ range L.sides, ∑ n ∈ range x.syndromes.A.places, x.syndromes.onU h side n
  have t₁ := t₀.2.below (r' := fun h => r h + O h + X h + z - g.onU h) sure later (frame_trans went.after after went.frame frame) (fun _ _ _ => rfl) queries
    alike.1 alike.2.1 (alike.2.2 ▸ List.Subset.refl _) fun h D μ m m' v z' k => (holds_gains (went.sure.fine _ _ _ m.1).1 gain).2 (by
      have owed : _ = _ + a.w.last.onU pt.row := owed μ
      convert went.holds h D μ m.1 v (z' + r h + a.w.2.d.owed μ) (by convert k using 1; ring) using 1
      rw [List.map_singleton, List.sum_singleton, eq_sub_of_add_eq (net (H + x.syndromes.onU h + let q := a.w.last; q.layout.onSpots q.g q.digit q.weights) _ μ ?_
        ((congrFun (weights 1) h).trans (by simp [sheet, xs, e])) fun n _ k => (congrFun (weights n) h).trans (if_pos k)),
        u.worth h D μ (t₀.1.means m').1]
      · simp only [Layout.dot_add, dot_spots u.lies' ok of, ← row_queried u.lies' ok of, X, O, z]; linear_combination owed
      · refine (congrFun (weights 0) h).trans ?_
        simp only [Nat.not_lt_zero, if_false, u.weights, sheet, xs, e, if_true, OnPages.V.linear, ← ok.lies.half, ← u.lies'.half, of, Option.elim])
  have t₂ := t₁.2.above (r' := fun h => r h + O h) (S := { a.w.1 with onU := none, addressed := a.w.1.addressed ++ l }) (onU := fun _ => z) (t₁.2.1.plain.imp_left fun p =>
    { p with
      addressed := List.forall_mem_append.2 ⟨p.addressed, fits⟩
      only := List.forall_mem_append.2 ⟨p.only, fun _ m => let ⟨y, k, _⟩ := mate_of pages m; (u.pages y k).region.classed⟩ }) t₁.2.1.rows ⟨index, rfl, rfl⟩ (by simp [z, Stages.V.owed]) fun h D μ m _ => by
      rw [owedI μ, t₁.2.1.signed u.matrix.1 m.1]; change _ + X h + z + _ = _; ring
  have t := t₀.trans (t₁.trans t₂)
  exact hp_pure (hp_pure ⟨_, _, t.1, t.2, moved, ⟨rfl, rfl, rfl, rfl, alike.1, rfl⟩, rfl, rfl⟩)
theorem hp_beginBeside {beside} (st : a.Stands g fun h => r h + valueAll beside (a.L.mind.beside · · h))
    (known : ∀ n < beside.length, ∀ i, a.L.Settled (a.L.mind.beside n i)) : Treads A (beginRootC.V beside) a g
    (fun x h => r h + owedAll beside (a.L.mind.beside · · h) x.2) fun x a' _ => (∃ k, Moved beside k x.2) ∧ a.Same a' ∧ 
      a'.w.1.rowValues = a.w.1.rowValues ∧ a'.θ = a.θ := by
  let _ := A.judge
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (serves_newSheet.use st.1.sure ?_)))))
  rintro x o s L went ⟨rfl, -⟩
  have t := st.went (r' := fun h => r h + valueAll beside (a.L.mind.beside · · h)) went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  have step : hp A _ _ _ _ := hp_reduceBeside (sheet := x) (r := r) (beside := beside) t.2 known
  refine hp_then step ?_
  rintro _ _ _ ⟨_, _, u, v, k, same, rows, -⟩; exact hp_pure ⟨_, _, t.1.trans u, v, k.1, same, rows, k.2⟩
variable (st : a.Stands g r)
include st
theorem hp_reduceAll {sheet} : Treads A (reduceAll.V sheet []) a g (fun _ => r) fun _ a' _ =>
    a.Same a' ∧ a'.w.1.rowValues = a.w.1.rowValues ∧ a'.w.2.b = a.w.2.b := by
  let _ := A.judge
  have step : hp A _ _ _ _ := hp_reduceBeside (sheet := sheet) (r := r) (beside := []) (by simpa [valueAll] using st) (by simp)
  refine hp_mono step ?_
  rintro _ _ _ ⟨ν, g, u, v, k⟩; exact ⟨ν, g, u, by simpa [owedAll] using v, k.2⟩
theorem hp_beginRootC : Treads A (beginRootC.V []) a g (fun _ => r) fun _ a' _ => a.Same a' ∧ a'.w.1.rowValues = a.w.1.rowValues := by
  let _ := A.judge
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (serves_newSheet.use st.1.sure fun _ o s L went _ => ?_)))))
  have t := st.went (r' := r) went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  exact hp_then (hp_reduceAll t.2) fun _ _ _ ⟨_, _, u, v, same, rows, _⟩ => hp_pure ⟨_, _, t.1.trans u, v, same, rows⟩
end Readable.Direct
