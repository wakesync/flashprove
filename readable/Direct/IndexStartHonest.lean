-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The index's stack at the start, for the honest prover. -/
import Direct.IndexStart
import Direct.HonestStart
noncomputable section
namespace Readable.Direct
open KL
variable [Setting] {A : Aim} {s : State} {L : Ledger}
theorem hp_startIndex {file} {points : LeafV} (fits : ∀ A ∈ matrices, A.Fits cardCount) (at' : points.entry =
    Setting.start indexZ)
    (right : Setting.start indexErrors = 0) : hp A (startIndex.V file points) s L fun x s' L' => s' = s ∧
      (∃ v, L' = L.think (·.index v)) ∧
      x.2.signs = none ∧ x.2.deferred = #[] ∧ x.1.Begins x.2.kept ∧ L'.Keeps x.1.oracle ∧
      ∀ (o : Oracles.V) h (D : Decoding) μ, x.1 ∈ o.stack[2]? → L'.Allows h D μ → x.2.Laid o := by
  let _ := A.judge
  refine hp_bind (hp_of (wp_indexStack fits at') fun ⟨z, _⟩ _ ⟨a, b, d, e⟩ =>
    hp_bind (hp_ghost (hp_pure ⟨a, ⟨_, rfl⟩, b, d, e, ?_⟩)))
  have id : z.oracle.word.id = indexWord := congrArg (·.id) e.word.1
  generalize hL : L.think _ = L'
  have rows : L'.mind.rows indexWord = fun _ => decoded.value z.oracle :=
    hL ▸ (congrFun Mind.get_set _).trans (Function.update_self ..)
  obtain ⟨near, ok⟩ := e.right right
  have value {h D μ} (u : L'.Allows h D μ) : D.value z.oracle = decoded.value z.oracle := by rw [u.rows _ (.inr id), id, rows]
  have fine [Decoding] := (e.fine (s := s) (fun _ => near) 0 none).oracle e.code.2.2
  refine ⟨⟨⟨e.code.2.2, (if_pos id).mpr fun _ _ => ?_, by rw [id, rows]; exact .const _⟩,
    ⟨((dvd_mul_right ..).mul_right _).trans fine.2.2.1, fine.2.2.2.1⟩, fun h D μ u => ⟨fine.1, fun j m r n => ?_⟩⟩,
    fun o h D μ m u => e.laid fits m (e.indexes near (value u) fun r n _ => (ok r n).1)⟩
  · rw [rows]; exact ⟨fun _ _ => rfl, fun i m r n => (ok r n).2.1 i m⟩
  · rw [Oracle.V.value, value u]; exact (ok r n).2.2 j (m.trans_eq fine.2.1)
/-- What sure_start asks beside. -/
theorem _root_.Readable.Stack.V.Begins.idle {z : Stack.V} {kept} (h : z.Begins kept) : (Stack.idle.V z ∧ z.blocks = [] ∧
    z.onFold = none) ∧
    z.oracle.code.points = 2 ∧ cardCount * z.limbs * z.width ∣ z.oracle.code.length ∧ z.width = 2 ^ log2 z.width :=
  let _ : Decoding := ⟨0, ⊤, False⟩
  have := (h.fine (s := { known := 0, terms := 0, count := 0, unread := none, opened := false, pending := [] }) False.elim 0
    none).oracle h.code.2.2
  ⟨by rw [h.new]; simp [Stack.idle.V], this.2.1, this.2.2.1, this.2.2.2.2⟩
end Readable.Direct
