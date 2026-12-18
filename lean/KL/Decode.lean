-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Decode.lean. -/
import KL.Iop
import KL.Bytes
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] (S : System p)
theorem System.payload_rows (ht : S.tail < S.code.len) (τ w : List ℕ → ZMod p) : S.payload (S.rowsOf τ w) = clip S.shape w := by
  refine clip_congr fun l hl => ?_
  obtain ⟨c, hc, r, hr, rfl⟩ := hl.two
  simp only [List.headD_cons, List.tail_cons, System.rowsOf, joined]
  rw [clip_in _ (In.pair (by omega) hr)]
  simp
theorem System.payload_congr (ht : S.tail < S.code.len) (h0 : 0 < S.rows) {g g' : List ℕ → ZMod p} (h : ∀ c < S.code.len, S.tail ≤ c → ∀ r < S.rows, g [c, r] = g' [c, r]) :
    S.payload g = S.payload g' := by
  refine clip_congr fun l hl => ?_
  obtain ⟨c, hc, r, hr, rfl⟩ := hl.two
  exact h _ (by simp only [List.headD_cons]; omega) (Nat.le_add_right ..) r (by omega)
theorem encoded_at {count len rows i r : ℕ} (hi : i < count) (hr : r < rows) (x w : List ℕ → ZMod p) :
    encoded count len rows x w [i, r] = evalF (fun c => w [c, r]) len (x [i]) := clip_in _ (In.pair (by omega) (by omega))
theorem clip_encoded (count len rows : ℕ) (x w : List ℕ → ZMod p) : clip [count - 1, rows - 1] (encoded count len rows x w) = encoded count len rows x w := clip_clip _ _
theorem answersF_at {C : Code} {rows j r : ℕ} (hj : j < 2) (hr : r < rows) (z w : List ℕ → ZMod p) :
    answersF C rows z w [j, r] = pastF (fun c => w [c, r]) C.skip C.len (z [j]) := clip_in _ (In.pair (by omega) (by omega))
theorem clip_answersF (C : Code) (rows : ℕ) (z w : List ℕ → ZMod p) : clip [1, rows - 1] (answersF C rows z w) = answersF C rows z w := clip_clip _ _
/-- The value of a code word with its answers is its rows. -/
theorem value_encoded (G : Ground p) {C : Code} (h : C.exact) {rows c r : ℕ} (hc : c < C.len) (hr : r < rows) (z w : List ℕ → ZMod p) :
    valueF G.pt (encoded C.n C.len rows (domLeaf G) w) (answersF C rows z w) z rows C [c, r] = w [c, r] := by
  have word (i : ℕ) (hi : i < C.n) : encoded C.n C.len rows (domLeaf G) w [i, r] = evalF (fun c => w [c, r]) C.len (G.pt i) := by
    have := (CodesKit.exact_iff.1 h).2.2
    rw [encoded_at hi hr, domLeaf, clip_in _ (In.single (by omega))]; rfl
  obtain ⟨-, B, few, agree⟩ := CodesKit.row_iff.1 (value_row (pt := G.pt) h hr (CodesKit.row_iff.2
    ⟨fun j hj => answersF_at hj hr z w, ∅, Nat.zero_le _, fun i hi _ => word i hi⟩))
  exact exact_unique G.distinct h B few (fun i hi hB => (agree i hi hB).symm.trans (word i hi)) c hc
theorem System.decodes' (yes : S.accepts) : S.scheme.Decodes := fun _ w (τ : List ℕ → ZMod p) => by
  obtain ⟨hj, ht, h0, -⟩ := of_decide_eq_true yes
  have he : S.code.exact := (CodesKit.johnson_iff.1 (hj false : S.code.johnson)).1
  have hn : 0 < S.code.n := by have := CodesKit.exact_iff.1 he; omega
  refine ⟨⟨by simp, fun s hs => ?_⟩, fun point _ => ⟨?_, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact column_length h0 _ i
  · refine (writeLeaf_length _ _).trans ?_
    simp only [volume, System.scheme, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; omega
  · have key : S.payload (valueF S.pt (oracleLeaf S.code.n S.rows ((List.range S.code.n).map (column S.rows (S.wordOf τ w.1 false))))
        (readLeaf [1, S.rows - 1] (writeLeaf [1, S.rows - 1] (answersF S.code S.rows (samplePoints p point) (S.rowsOf τ w.1)))) (samplePoints p point) S.rows S.code) = w.1 := by
      rw [oracleLeaf_columns hn, readLeaf_writeLeaf, System.wordOf, show S.codeAt false = S.code from rfl, clip_encoded, clip_answersF,
        S.payload_congr ht h0 fun c hc _ r hr => value_encoded S.toGround he hc hr _ _, S.payload_rows ht, w.2.1]
    simp only [System.scheme, key]
    exact dif_pos (by rw [key]; exact w.2)
end KL
