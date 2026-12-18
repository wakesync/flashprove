-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Links and twins, for the honest prover. -/
import Direct.HonestStart
import Direct.HonestLast
import Direct.Twins.Link
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {i : ℕ} {z : Stack.V}
local notation "c" => cardCount
variable {x y : Oracle.V} {blocks : List Block.V} {w : SecretV}
theorem hp_openAndTest {k a b} (sure : o.Sure s L) (keeps : L.Keeps x) (held : ∀ b ∈ blocks, b.first + b.count ≤ x.rows)
    (ha : FoldRuns L x blocks k x.code.randomness (x.code.length / c) a) (hb : FoldRuns L x blocks k 0 (x.code.randomness / c) b) :
    hp A (Oracle.openAndTest.V x blocks (foldedRows.V x.code a b false)) s L fun _ s' L' => Took o o s s' L L' fun _ _ => 0 := by
  let _ := A.judge
  obtain ⟨D, μ, fine⟩ := sure.shape; obtain ⟨_, p⟩ := sure.some
  refine hp_bind (hp_of (wp_fixed fine.state.1) fun _ s₁ ⟨g, _⟩ => ?_)
  have u := Took.gains sure g
  exact hp_then (hp_tested u.sure keeps.known (keeps.fine _ _ _ (L.allows p)).1 (foldedRows_linear ha.picks hb.picks) held
    (fun h D μ v => ⟨(keeps.fine h D μ v).2, ha.folds hb keeps.cards v⟩) fun _ _ v _ => (u.trans v).congr (by simp))
    fun _ _ _ q => hp_then q fun _ _ _ q => hp_then q fun _ _ _ q => hp_bind q
theorem Took.openAll {δ : [Decoding] → _} (a : Took o o' s s' L L' @δ) (holds : ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h → o.Holds μ s (δ h μ)) :
    hp A openAll.V (o', s') L' fun _ _ L'' => L ≤ L'' ∧ L''.Closed := letI := A.judge; hp_mono (hp_openAll a.sure fun h g => ⟨0, fun D μ u _ => a.holds h D μ u g.2 0
      (by simpa using holds h D μ (a.after.allows h D μ u).1 (a.after.le.good h g).2)⟩) fun _ _ _ q => ⟨a.after.le.trans q.1, q.2.1⟩
variable (sure : o.Sure s L) (holds : ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h → o.Holds μ s 0) (keeps : L.Keeps x) {oracles : List Kept.V}
include sure holds keeps
theorem hp_link (copy : L.Copies x) (none : o.stack = #[]) : hp A (link.V x oracles) (o, s) L fun _ _ L' => L'.Closed := by
  let _ := A.judge
  refine hp_then ((serves_tie copy (by simp [none])).took sure) fun t ⟨o₁, s₁⟩ L₁ ⟨w₁, _, _, ties⟩ => hp_bind (hp_lift (hp_pure
    (hp_then (serves_newSheet.took w₁.sure) fun sheet ⟨o₂, s₂⟩ L₂ ⟨w₂, _⟩ => ?_)))
  obtain ⟨D, μ, fine⟩ := w₂.sure.shape
  refine hp_bind (hp_lift (hp_of (wp_blocks fine.state.1) fun blocks s₃ ⟨g, _⟩ => hp_bind (hp_lift (hp_wp (wp_require fun ok => ?_)))))
  have held : ∀ b ∈ blocks, b.first + b.count ≤ x.rows := by simpa using (of_decide_eq_true ok).2
  have w₃ := w₂.trans (.gains w₂.sure g); replace keeps := keeps.took w₁
  refine hp_bind (hp_layFolds w₃.sure (keeps.took w₃).known fun a _ L₄ w₄ k ha => ?_)
  refine hp_bind (hp_layFolds w₄.sure (keeps.took (w₃.trans w₄)).known fun b _ L₅ w₅ _ hb => ?_)
  refine hp_then (serves_commit.took w₅.sure) fun _ ⟨o₆, s₆⟩ L₆ ⟨w₆, _⟩ => ?_
  replace ha := k ▸ (ha.after w₅.after).after w₆.after; replace hb := hb.after w₆.after; replace w₆ := ((w₃.trans w₄).trans w₅).trans w₆
  refine hp_bind (hp_lift (hp_mono (hp_openAndTest w₆.sure (keeps.took w₆) held ha hb) fun _ s₇ L₇ w₇ =>
    hp_then (hp_batchIn w₇.sure (foldedRows_linear ha.picks hb.picks) held) ?_))
  rintro _ ⟨o₈, s₈⟩ _ ⟨rfl, -, -, δ, w₈, zero⟩
  replace w₈ := w₈.congr (δ' := 0) fun h D μ u _ => (zero μ (ha.folds hb keeps.cards (w₇.after.allows h D μ u).1) (ties h D μ ((w₆.trans w₇).after.allows h D μ u).1)).symm
  exact hp_then ((((w₁.trans w₆).trans w₇).trans w₈).openAll (by simpa using holds)) fun _ _ _ q => hp_pure q.2
theorem hp_twin (keeps' : L.Keeps y) (sizes : y.code.length = x.code.length ∧ y.rows = x.rows) (same : ∀ h (D : Decoding) μ, L.Allows h D μ →
    ∀ i < x.code.length, ∀ row < x.rows, x.value [x.code.randomness + i, row] = y.value [y.code.randomness + i, row]) :
    hp A (Readable.twin.V x y oracles) (o, s) L fun _ _ L' => L'.Closed := by
  let _ := A.judge
  obtain ⟨D, μ, fine⟩ := sure.shape
  unfold Readable.twin.V; hp_step
  refine hp_wp (wp_coins_all fun _ a b _ _ => ?_)
  have w₁ := Took.gains sure ((Gains.refl fine.state.1).to_at a b)
  hp_use serves_newSheet.took w₁.sure
  rintro sheet ⟨o₂, s₂⟩ L₂ ⟨w₂, -⟩
  obtain ⟨D, μ, fine⟩ := w₂.sure.shape
  refine hp_bind (hp_lift (hp_of (wp_blocks fine.state.1) fun blocks s₃ ⟨g, _⟩ => hp_bind (hp_lift (hp_wp (wp_require fun ok => ?_)))))
  have held : ∀ b ∈ blocks, b.first + b.count ≤ x.rows := by simpa using (of_decide_eq_true ok).2
  have w₃ := (w₁.trans w₂).trans (.gains w₂.sure g)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil]
  refine hp_bind (hp_layFolds w₃.sure (keeps.took w₃).known fun a _ L₄ w₄ k ha => ?_)
  refine hp_bind (hp_layFolds w₄.sure (keeps.took (w₃.trans w₄)).known fun b _ L₅ w₅ k' hb => ?_)
  refine hp_bind (hp_layFolds w₅.sure (keeps'.took ((w₃.trans w₄).trans w₅)).known fun d _ L₆ w₆ _ hd => ?_)
  refine hp_then (serves_commit.took w₆.sure) fun _ ⟨o₇, s₇⟩ L₇ ⟨w₇, _⟩ => ?_
  replace hd := k' ▸ hd.after w₇.after; replace w₇ := w₆.trans w₇; replace hb := hb.after w₇.after; replace w₇ := w₅.trans w₇
  replace ha := k ▸ ha.after w₇.after; replace w₇ := (w₃.trans w₄).trans w₇
  refine hp_bind (hp_lift (hp_mono (hp_openAndTest w₇.sure (keeps.took w₇) held ha hb) fun _ s₈ L₈ w₈ =>
    hp_bind (hp_lift (hp_mono (hp_openAndTest w₈.sure (keeps'.took (w₇.trans w₈)) (sizes.2 ▸ held) (FoldRuns.after ?_ w₈.after) (hd.after w₈.after))
      fun _ _ _ w₉ => hp_mono (((w₇.trans w₈).trans w₉).openAll (by simpa using holds)) fun _ _ _ q => q.2))))
  rw [sizes.1]
  refine { ha with has := fun h D μ u card p f q i r => (ha.has h D μ u card p f q i r).trans (foldOf_congr fun b m j t => ?_) }
  rw [add_assoc, add_assoc]
  exact same h D μ (w₇.after.allows h D μ u).1 _ (by have := Nat.mul_div_le x.code.length c; nlinarith) _ (by have := held b m; omega)
end Readable.Direct
