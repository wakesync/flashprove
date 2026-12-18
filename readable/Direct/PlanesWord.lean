-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The index's word: the code word of its rows, plus errors that the key's points part from 0. -/
import KL.Start
namespace Readable
open KL Finset
variable {p : ℕ} [Big p] {pt : ℕ → ZMod p} {C : KL.Code} {f a v E z : List ℕ → ZMod p} {rows : ℕ} (skip : C.skip = 0)
  (word : ∀ i < C.n, ∀ r < rows, f [i, r] = evalF (v [·, r]) C.len (pt i) + E [i, r])
include skip word
theorem row_less {u r} (hr : r < rows) {ans ans' : List ℕ → ZMod p} (h : rowF pt u f ans z r C)
    (e : ∀ j < 2, ans' [j, r] = ans [j, r] - evalF (v [·, r]) C.len (z [j])) : rowF pt (fun c => u c - v [c, r]) E ans' z r C :=
      by
  have sub x : evalF (fun c => u c - v [c, r]) C.len x = evalF u C.len x - evalF (v [·, r]) C.len x := by simp [evalF, sub_mul]
  simp only [CodesKit.row_iff, skip, CodesKit.pastF_zero, sub] at h ⊢
  exact ⟨fun j m => by rw [e j m, h.1 j m], h.2.imp fun B b =>
    ⟨b.1, fun i m n => by rw [← b.2 i m n, word i m r hr, add_sub_cancel_left]⟩⟩
theorem outside_word (near : Public.Near pt E z rows C) : outsideF pt f z rows C := fun r hr ans _ _ x y c m n =>
    sub_left_inj.1 <|
  near.1 r hr (fun l => ans l - evalF (v [·, r]) C.len (z [l.headD 0])) _ _ (row_less skip word hr x fun _ _ => rfl)
    (row_less skip word hr y fun _ _ => rfl) c m n
/-- **A row that is near the code is the index's.** -/
theorem value_word (exact : C.exact) (near : Public.Near pt E z rows C) (answers : ∀ j < 2, ∀ r < rows, a [j, r] =
    evalF (v [·, r]) C.len (z [j]))
    {r} (hr : r < rows) (good : ∃ u, rowF pt u f a z r C) {c} (hc : c < C.len) : valueF pt f a z rows C [c, r] = v [c, r] := by
  have x := row_less (ans' := 0) skip word hr (value_row exact hr good.choose_spec) fun j m => by
    rw [answers j m r hr, sub_self]; rfl
  have := near.1 r hr _ _ _ x (value_row exact hr x) c hc (skip.trans_le c.zero_le)
  rw [near.2] at this; exact sub_eq_zero.1 this
end Readable
