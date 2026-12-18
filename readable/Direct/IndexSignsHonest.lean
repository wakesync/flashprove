-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover commits signs. -/
import Direct.IndexSigns
import Direct.HonestCommit
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger}
omit [Setting] in
theorem signs_settled : L.Settled Mind.signs := .leaves fun x l => (-1 : F) ^ (x (2 ^ 24 + 15) l).val
theorem signs_square {x : SecretV} (shape : x.shape = [cardCount, period]) (has : L.Has x Mind.signs) {h D μ} (a :
    L.Allows h D μ) :
    SquareToOne cardCount (x.at μ) := fun _ u _ v => by
  rw [has h D μ a _ (shape ▸ .cons u (.cons v .nil)), Mind.signs, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
theorem serves_newSigns : Serves A newSigns.V o s L 0 0 fun x o' s' L' => x.1.number = o.sheets.size ∧ Quiet o o' ∧ o.Light s L o' s' L' ∧ x.2.Picks ∧
    Even x.2.key ∧
    s'.Fixed x.2.key ∧ x.2.shape = [cardCount, period] ∧ x.2.Stops [period] ∧ L'.Has x.2 Mind.signs ∧
    ∃ y ∈ o'.sheets[x.1.number]?, o'.bounds x.1.number < y.held := fun sure => by
  let _ := A.judge
  refine hp_then (serves_newSheet sure) ?_
  rintro sheet ⟨_, s₁⟩ _ ⟨u1, a1, f1, ⟨rfl, g1, new, y, rfl, -⟩, h1⟩
  refine hp_add_fill (f := fun x m => m.fill x Mind.signs) u1 (fun _ => rfl) (fun l _ => (signs_settled.map (· l)).but) ?_
  rintro x o₂ ⟨u2, a2, f2, h2⟩ g2 q2 picks even - key ⟨shape, stops⟩ has
  refine hp_then (serves_commit u2) ?_
  rintro _ ⟨o₃, s₃⟩ L₃ ⟨u3, a3, f3, c3, h3⟩
  refine hp_then (hp_hold u3) ?_
  rintro _ ⟨_, _⟩ _ ⟨rfl, rfl, u4, a4, rfl⟩
  have m : y ∈ (o.sheets.push y)[sheet.number]? := by simp [new]
  obtain ⟨y₂, m₂, e, -⟩ := a2.sheets _ y m
  obtain ⟨y₃, m₃, -⟩ := a3.sheets _ y₂ m₂
  have key₂ : x.key = Direct.key o₂ sheet := by
    rw [key, Direct.key, Direct.key, getElem!_def, getElem!_def, m₂, m]; exact congrArg _ e.symm
  have a := after_trans a1 (after_trans a2 a3)
  refine hp_pure ⟨u4, after_trans a a4, fun i z n z' n' => frame_trans a1 (after_trans a2 a3) f1 (frame_trans a2 a3 f2 f3) i z n
    z' ?_,
    ⟨new, by have := c3.quiet; rw [q2] at this; exact this, light_trans g1.light (light_trans g2.light c3.light), picks, even,
      key₂ ▸ c3.fixed, shape, stops,
      has.after a3, { y₃ with held := y₃.held + 1 }, by simp [Array.getElem?_modify, show _ = _ from m₃],
      Nat.lt_succ_of_le (u3.sheets _ _ m₃).1⟩, fun h D μ p v r b => ?_⟩
  · have := (Array.getElem?_eq_some_iff.1 n).1; simpa [Array.getElem?_modify, show sheet.number ≠ i by omega] using n'
  · have p₂ := (a3.allows h D μ p).1; have v₂ := (a3.le.good h ⟨p.path, v⟩).2
    have := h3 h D μ p v r (h2 h D μ p₂ v₂ r (h1 h D μ (a2.allows h D μ p₂).1 (a2.le.good h ⟨p₂.path, v₂⟩).2 r b))
    exact ⟨this.1, { this.2 with }⟩
/-- The prover's signs are in their sheet, which is held. -/
def _root_.Readable.IndexState.V.Signed (x : IndexState.V) (o : Oracles.V) (L : Ledger) : Prop :=
  ∀ q ∈ x.signs, L.Has q.2 Mind.signs ∧ ∃ y ∈ o.sheets[q.1.number]?, o.bounds q.1.number < y.held
variable {x : IndexState.V}
theorem _root_.Readable.IndexState.V.Signed.after {o' s' L'} (h : x.Signed o L) (a : o.After s L o' s' L') (f :
    o.Frame L o' s' L') :
    x.Signed o' L' := fun q m => let ⟨u, y, v, w⟩ := h q m; let ⟨y', v', _⟩ := a.sheets _ y v
  ⟨u.after a, y', v', by have := (f _ y v y' v').2.1; omega⟩
theorem _root_.Readable.IndexState.V.Signed.debts (h : x.Signed o L) (fine : x.Fine s) {g D μ} (a : L.Allows g D μ) :
    x.Debts μ := fun u => by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 u
  rw [IndexState.V.σ, e]; exact signs_square (fine.signs q e).2.2.1 (h q e).1 a
theorem hp_commitSigns (sure : o.Sure s L) (h : x.Fine s) (g : x.Signed o L) : hp A commitSigns.V (x, o, s) L fun _ p L' =>
    p.2.1.Sure p.2.2 L' ∧ o.After s L p.2.1 p.2.2 L' ∧ o.Frame L p.2.1 p.2.2 L' ∧ o.Light s L p.2.1 p.2.2 L' ∧ Quiet o p.2.1 ∧
    p.1.Fine p.2.2 ∧ p.1.Signed p.2.1 L' ∧ p.1 = { x with signs := p.1.signs } ∧ p.1.signs.isSome ∧ ∀ h (D : Decoding) μ,
      L'.Allows h D μ →
      L'.valid h → ∀ r, o.Holds μ s (r + x.owed μ) → p.2.1.Holds μ p.2.2 (r + p.1.owed μ) := by
  let _ := A.judge
  unfold commitSigns.V
  refine hp_bind (hp_get (hp_ite (fun no => hp_bind (hp_lift (hp_mono (serves_newSigns sure) ?_))) fun yes =>
    hp_pure ⟨sure, after_refl.1,
    after_refl.2.1, after_refl.2.2, .refl, h, g, rfl, by simpa [Option.isSome_iff_ne_none] using yes, fun _ _ _ _ _ _ => id⟩))
  rintro q ⟨o', s'⟩ L' ⟨sure', after, frame, ⟨-, quiet, light, a, b, d, e, stops, has⟩, holds⟩
  obtain ⟨u, v⟩ := signed h no ⟨b, d, e, a⟩ stops
  exact hp_modifyGet ⟨sure', after, frame, light, quiet, u, by rintro _ ⟨⟩; exact has, rfl, rfl, fun h D μ p w r y => by
    simpa [(v μ μ).1] using holds h D μ p w (r + x.owed μ) (by simpa using y)⟩
end Readable.Direct
