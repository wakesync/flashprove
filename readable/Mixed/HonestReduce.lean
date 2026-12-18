-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The masked weights with tenants, and the terms on s, for the honest prover. -/
import Mixed.HonestLater
import Mixed.Reduce
import Direct.HonestStageReduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Stand Sumcheck
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount
theorem Spot'.Keyed.some (k : a.Keyed σ l) (sure : a.o.Sure a.s a.L) : ∃ h μ, l.Keys (σ h) μ a.w.1.before.u a.s :=
  let ⟨h, p⟩ := sure.some; ⟨h, _, k.keys h (a.L.decoding h) (fun n => if Odd n then a.ν h n else a.L.mind.meanings h n) ⟨{ a.L.allows p with
    secret n i w := by rw [if_neg (Nat.not_odd_iff_even.2 (sure.written n i w).1)]; exact (a.L.allows p).secret n i w }, fun _ o _ => if_pos o⟩⟩
theorem hp_housedBeginRootC {beside} (st : a.Stands g fun h => r h + valueAll beside (a.L.mind.beside · · h)) (keyed : a.Keyed σ l) (bits : l.bits.isSome)
    (known : ∀ n < beside.length, ∀ i, a.L.Settled (a.L.mind.beside n i)) :
    TreadsIn A (Housed.beginRootC.V beside) l d a g (fun y h => r h + Sumcheck.owedAll beside (a.L.mind.beside · · h) y.2) fun y l' b _ =>
      l' = { l with owed := [], onU := [], veiled := none } ∧ a.Same b ∧ b.w.1.rowValues = a.w.1.rowValues ∧ (∃ k, Sumcheck.Moved beside k y.2) ∧
      b.Keyed σ l' ∧ b.θ = a.θ := by
  let _ := A.judge
  unfold TreadsIn Housed.beginRootC.V
  hp_step; refine serves_newSheet.use st.1.sure ?_
  rintro sheet o₀ s₀ _ went ⟨rfl, -⟩
  have t := st.went (r' := fun h => r h + valueAll beside (a.L.mind.beside · · h)) went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  obtain ⟨_, _, f⟩ := went.sure.shape
  hp_sure wp_unveil f.state.1
  rintro ws s₁ ⟨δ, gain, took⟩
  generalize (ws.map (·.entry [])).sum = W at took ⊢
  let E h := l.veiled.elim 0 (a.ν h ·.key [])
  replace t := t.trans (t.2.gains (r' := fun h => r h + W * E h + valueAll beside (a.L.mind.beside · · h)) gain (fun _ _ _ => rfl) fun h D μ _ m _ => by
    have k := (keyed.on t.1 rfl).keys h D μ m; rw [took _ _ _ _ k, k.veil_eq m.2]; ring)
  suffices ∀ b : Spot', b.Keyed σ l → b.L = a.L → b.ν = a.ν → (b.Stands g fun h => r h + W * E h + valueAll beside (a.L.mind.beside · · h)) →
      hp A _ (_, d, b.w) b.L fun (y : Sheet × List Reduced.V) p L => ∃ g', let b' : Spot' := ⟨p.2.2, L, a.ν⟩
        p.1 = { l with owed := [], onU := [], veiled := none } ∧ p.2.1 = d ∧ b.Till g b' g' (fun h => r h + owedAll beside (a.L.mind.beside · · h) y.2) ∧
        b.Same b' ∧ b'.w.1.rowValues = b.w.1.rowValues ∧ (∃ k, Moved beside k y.2) ∧ b'.θ = b.θ by
    refine hp_mono (this _ (keyed.on t.1 rfl) rfl rfl t.2) ?_
    rintro _ ⟨_, _, _⟩ _ ⟨_, rfl, rfl, u, same, rows, moved, θ⟩
    have k := keyed.on (t.trans u).1 same.2.1
    exact ⟨_, _, rfl, (t.trans u).1, u.2, rfl, same, rows, moved, ⟨k.read, k.spelled, k.low, fun h D μ m => (k.keys h D μ m).cleared _, nofun⟩, θ⟩
  clear t took gain went f st keyed
  rintro b keyed eL eν st
  have veil h D μ (m : b.Means h D μ) : l.veil (σ h) b.w.1.before.u μ = E h := ((keyed.keys h D μ m).veil_eq m.2).trans (by rw [eν])
  clear_value E; rw [← eL] at known st ⊢; rw [← eν]; clear eL eν; rename' a => a₀, b => a
  obtain ⟨D₀, μ₀, fine⟩ := st.1.sure.shape
  obtain ⟨p, power⟩ := exists_power fine a.w.1.before.u
  have t₀ := st.think (f := Mind.veiledWith a.w.2.d.queries l W) (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (.inl (by simp [Mind.veiledWith]))
  let P h (n : ℕ) : Values := let q := a.w.last
    if n = 0 then q.layout.onSheet ((a.L.mind.get "stage" 5 h [·, ·]) + q.layout.onSpots q.g q.digit q.weights) else 0
  have sides h : a.L.mind.sides l.bits h = σ h := (keyed.read bits h).symm
  have settled : a.L.Settled σ := fun h h' e => by rw [keyed.read bits, keyed.read bits]; exact congrArg _ (st.1.tables h h' e)
  have weights n : (a.L.think (Mind.veiledWith a.w.2.d.queries l W)).mind.maskedWeights n = fun h i =>
      P h n i + veilOn a.w.last.toFolded.u l.onU (fun v => (σ h).val v.bit v.side * W) n i := by
    simp only [Mind.maskedWeights, Ledger.think, Mind.veiledWith, Mind.veiled, Function.update_self, sides, P, ite_apply, List.map_nil, List.sum_nil, add_zero]; rfl
  have kept : (a.L.think (Mind.veiledWith a.w.2.d.queries l W)).mind.beside = a.L.mind.beside := by
    funext; simp [Mind.beside, Ledger.think, Mind.veiledWith]
  hp_step
  rename_i two
  refine (serves_reduce p power (fun n m i => kept ▸ (known n m i).mono (Ledger.le_think _)) fun _ n => weights n ▸ Ledger.Settled.mono
    (fun h h' e => by simp only [P, st.1.weights h h' e, settled h h' e]) (Ledger.le_think _)).use t₀.2.1.sure ?_
  simp only [List.splitAt_eq, kept, weights, Option.elim]
  rintro all o s L' went ⟨-, -, -, moved, handed⟩
  have θ : L'.tables = a.θ := by unfold Spot'.θ Ledger.tables; rw [went.after.registers _ (by decide)]; simp [Ledger.think, Mind.veiledWith]
  let O h := owedAll beside (a.L.mind.beside · · h) (all.drop (all.length - beside.length)).flatten
  revert went handed; rcases all.take _ with _ | ⟨left, rest⟩ <;> intro went handed
  · hp_step; rename_i z
    have t := t₀.trans (t₀.2.went (r' := fun h => r h + O h) went (fun _ _ _ => rfl) fun h D μ _ m _ => by
      have m := t₀.1.means m; simp [O, ← veil h D μ m, (keyed.keys h D μ m).bare (by simpa using z), add_right_comm])
    exact hp_pure (hp_pure ⟨_, rfl, rfl, t, .refl, rfl, moved, θ⟩)
  have veils := st.1.onU
  rw [List.forIn_cons]
  hp_step
  refine hp_elim (fun _ => by hp_step) fun x (e : a.w.1.onU = some x) => ?_
  rw [e] at veils
  obtain ⟨L, H, u⟩ := veils
  obtain ⟨y, m, -, pos, handed⟩ := handed left (.head _)
  obtain rfl := let ⟨⟨_, e, key, _⟩, _⟩ := handed; power y m _ e key
  hp_sure wp_pointBare u.lies' u.lies u.u.2.2 handed pos
  rename_i lt
  rintro pt _ ⟨rfl, w₀, high, low, net⟩
  obtain ⟨lt, reach⟩ := of_decide_eq_true lt
  replace lt : x.stage < a.w.2.d.queries.size := lt
  have hq : a.w.2.d.queries[x.stage]! = a.w.last := by rw [All.last, show a.w.2.d.queries.size - 1 = x.stage by have := u.stage.2.1; omega]
  have ok := hq ▸ st.1.d.1.1 _ (get_mem lt)
  have of : a.w.last.toFolded = a.w.1.before := u.stage.2.2 _ (by simp [← hq, lt])
  have far z (n : z ∈ l.onU) : y.maskedWeights = 2 ∧ 1 < left.length ∧ z.upTo ≤ spans left[1]! := ⟨by
    obtain z | z := of_decide_eq_true two; · cases List.isEmpty_iff.1 z ▸ n
    obtain ⟨⟨_, ⟨⟩, key, -⟩, -⟩ := handed; exact of_decide_eq_true (Array.all_eq_true'.1 z y m) key.symm, of_decide_eq_true (List.all_eq_true.1 reach z n)⟩
  obtain ⟨_, _, f⟩ := went.sure.shape
  hp_sure u.chain _ pt _ f.state.1 w₀ low
  rintro _ s₁ gain
  obtain ⟨sure, after, frame, -⟩ := sure_gains went.sure gain
  have later := after_trans went.after after
  hp_sure wp_deferAt u.lies' (IndexState.V.stable (μ := 0) st.1.i.1 fun k _ m => ⟨later.fixed k m, rfl⟩).1 u.matrix.1 u.matrix.2.2.1 u.matrix.2.2.2 high
  rintro _ _ ⟨i, rfl, index, owedI⟩
  hp_sure wp_deferOnU (QueryState.V.stable (μ := 0) st.1.d fun k _ m => ⟨later.fixed k m, rfl⟩).1 lt hq pt
  rintro _ _ ⟨d', rfl, queries, alike, -, owed⟩
  let C h := (l.onU.map fun v => (σ h).val v.bit v.side * W * v.form (pointOn.V a.w.1.before.u left[1]!) (pointOn.V a.w.1.before.u left[0]!)).sum
  let X h := L.dot (x.syndromes.onU h) pt.row - 2⁻¹ * x.syndromes.weight [] * ∑ side ∈ range L.sides, ∑ n ∈ range x.syndromes.A.places, x.syndromes.onU h side n
  obtain ⟨_, _, k⟩ := keyed.some st.1.sure; obtain ⟨_, _, f⟩ := sure.shape; obtain ⟨n, -, b, -⟩ := k.b bits
  have ops h : ((L'.think (Mind.owedBits l)).mind.operand · · h) = onSides (σ h) l.owed.min?.get! := by
    have : L'.mind.sides l.bits h = σ h := (congrArg (fun t : Hid → Tabs F => Sides.read l.bits (t h)) θ).trans (sides h)
    funext _ _; simp only [Ledger.think, Mind.owedBits, Mind.operands, Mind.operand, Nat.unpaired, this, Function.update_self]
  have room := HandedFor.room handed pos
  cases rest; swap
  · refine hp_bind (hp_of (wp_onSides f.state.1 (k.linear W _)) ?_)
    rintro _ _ ⟨s₂, rfl, gain⟩
    refine hp_ite (fun _ => by simp only [List.forIn_cons, All.withO]; hp_step) fun ne => ?_
    replace ne : l.owed ≠ [] := by simpa using ne
    hp_step
    refine hp_mono (hp_settleBits (τ := σ) ne (k.sides ne).1.2.2.2 ⟨b.2.2.1, _, b.2.2.2⟩ (sure_think (sure_gains sure gain).1 fun n m =>
      Function.update_of_ne (by rintro rfl; simp at m) ..).1 ops (settled.mono (t₀.1.grown.le.trans (later.le.trans (Ledger.le_think _))))) fun _ _ _ _ => ?_
    simp only [List.forIn_cons, All.withO]; hp_step
  have t₁ := t₀.2.below (r' := fun h => r h + O h + C h + X h - g.onU h) sure later (frame_trans went.after after went.frame frame) (fun _ _ _ => rfl) queries
    alike.1 alike.2.1 (alike.2.2 ▸ List.Subset.refl _) fun h D μ m m' v z k => (holds_gains (went.sure.fine _ _ _ m.1).1 gain).2 (by
      have owed : _ = _ + a.w.last.onU pt.row := owed μ
      have m' := t₀.1.means m'
      convert went.holds h D μ m.1 v (z + (r h + W * E h) + a.w.2.d.owed μ) (by convert k using 1; ring) using 1
      rw [List.map_singleton, List.sum_singleton, of, (keyed.keys h D μ m').net W (P h) room far, veil h D μ m',
        net (H + x.syndromes.onU h + let q := a.w.last; q.layout.onSpots q.g q.digit q.weights) _ μ ?_ (fun _ e => if_neg e), u.worth h D μ m'.1,
        pages_bare u.pages, owed_bare st.1.plain.1, List.map_nil, List.sum_nil]
      · simp only [Layout.dot_add, dot_spots u.lies' ok of, ← row_queried u.lies' ok of, X, O, C]; linear_combination owed
      · simp only [if_true]; rw [u.weights]; unfold Layout.onSheet
        simp only [ok.lies.cards, u.lies'.cards, ok.lies.numbers, u.lies'.numbers, ok.lies.sides, u.lies'.sides, of])
  have t₂ := t₁.2.above (r' := fun h => r h + O h + C h) (S := { a.w.1 with onU := none }) (onU := 0) t₁.2.1.plain
    t₁.2.1.rows ⟨index, rfl, rfl⟩ (funext fun _ => (owed_bare st.1.plain.1).symm) fun h D μ m _ => by
      rw [owedI μ, t₁.2.1.signed u.matrix.1 m.1]; change _ + X h + 0 + _ = _; ring
  replace t₂ := t₀.trans (t₁.trans t₂)
  have k₂ := keyed.on t₂.1 rfl
  refine hp_bind (hp_of (wp_onSides f.state.1 (k.linear W _)) ?_)
  rintro _ _ ⟨s₂, rfl, gain⟩
  have t₃ := t₂.trans (t₂.2.gains (r' := fun h => r h + O h) gain (fun _ _ _ => rfl) fun h D μ _ m _ => congrArg _ ((k₂.keys h D μ m).onSides ..).symm)
  refine hp_ite (fun _ => hp_pure (hp_pure (hp_pure ⟨_, rfl, rfl, t₃, ⟨rfl, rfl, rfl, rfl, alike.1, rfl⟩, rfl, moved, θ⟩))) fun ne => ?_
  replace ne : l.owed ≠ [] := by simpa using ne
  have t₄ := t₃.trans (t₃.2.think (f := Mind.owedBits l) (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..) (.inl (by simp [Mind.owedBits, Mind.operands])))
  have k₄ := keyed.on t₄.1 rfl
  hp_step
  refine hp_mono (hp_settleBits (τ := σ) ne (k.sides ne).1.2.2.2 ⟨b.2.2.1, _, b.2.2.2⟩ t₄.2.1.sure ops (settled.mono t₄.1.grown.le)) ?_
  rintro _ ⟨o₅, s₅⟩ L₅ ⟨sure, after, frame, holds⟩
  have t₅ := t₄.trans (t₄.2.below (r' := fun h => r h + O h) sure after frame (fun _ _ _ => rfl) ⟨t₄.2.1.d.1, fun q m => (t₄.2.1.d.2 q m).imp_right (after.fixed _)⟩ rfl
    (fun _ => ⟨_, rfl⟩) (fun _ => id) fun h D μ m m' v z => have k := k₄.keys h D μ m'
      holds h D μ m.1 v ⟨(k.sides ne).2, let ⟨_, _, _, e⟩ := k.b bits; e⟩ _)
  refine hp_pure (hp_pure (hp_pure ⟨_, rfl, rfl, t₅, ⟨rfl, rfl, rfl, rfl, alike.1, rfl⟩, rfl, moved, .trans ?_ θ⟩))
  unfold Spot'.θ Ledger.tables; rw [after.registers _ (by decide)]; simp [Ledger.think, Mind.owedBits, Mind.operands]
end Readable.Direct
