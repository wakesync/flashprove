-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A client's leaf D times a vector: the meaning of noise.rs. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part. -/
import FV.Val
import KL.RequestFast
namespace FV.Op.Noise
open KL.Ends HashCore

/-- D[t, v] for a request that begins at row 32 (slot mod spans), when tokens are drawn in one race. -/
def entry (vocabulary spans slot : ℕ) (prompt output : List ℕ) (t v : ℕ) : ℤ := let r := request prompt output; let o := 32 * (slot % spans)
  if o ≤ t ∧ (r.promptLength - 1 ≤ t - o ∧ t - o < r.length - 1) ∧ v < vocabulary then r.lead (t - o) v else 0

/-- Request.noise, from any table of Gumbel values. The Rust doesn't compute the table: the program brings it. -/
def noiseBy (table : List ℕ) (seed temperature t v : ℕ) : ℕ := table.getD (Md.noiseSlot (Md.hw seed t v)) 0 * temperature / 256
def leadBy (noise : ℕ → ℕ) (next v : ℕ) : ℤ := (noise v : ℤ) - noise next + if v < next then 1 else 0
def entryBy (table : List ℕ) (vocabulary spans slot : ℕ) (prompt output : List ℕ) (t v : ℕ) : ℤ := let r := request prompt output; let o := 32 * (slot % spans)
  if o ≤ t ∧ (r.promptLength - 1 ≤ t - o ∧ t - o < r.length - 1) ∧ v < vocabulary then leadBy (noiseBy table r.seed r.temperature (t - o)) (r.token (t - o + 1)) v else 0

/-- The arguments are the slot, the prompt's words and the output, as numbers, and the vector's two factors, of which the second has
width entries and runs fastest. The words are as below. The rows under the last one are left at 0. -/
noncomputable def eval (x : List Val) (w : List ℕ) : Val := Val.table .F (w.getD 0 0) fun t => if t < w.getD 65541 0 then 0 else ∑ v ∈ Finset.range (w.getD 1 0),
  (entryBy (w.drop 5) (w.getD 2 0) (w.getD 3 0) ((x.getD 0 .none).nat 0) (x.getD 1 .none).nats (x.getD 2 .none).nats t v : Z) *
    ((x.getD 3 .none).f (v / w.getD 4 0) * (x.getD 4 .none).f (v % w.getD 4 0))

@[irreducible] def words (rows columns vocabulary spans width first : ℕ) : List ℕ := rows :: columns :: vocabulary :: spans :: width :: (noiseTable.get.toList ++ [first])

theorem eval_words (x : List Val) (rows columns vocabulary spans width first : ℕ) : eval x (words rows columns vocabulary spans width first) =
    Val.table .F rows fun t => if t < first then 0 else ∑ v ∈ Finset.range columns,
      (entry vocabulary spans ((x.getD 0 .none).nat 0) (x.getD 1 .none).nats (x.getD 2 .none).nats t v : Z) *
        ((x.getD 3 .none).f (v / width) * (x.getD 4 .none).f (v % width)) := by
  have size : noiseTable.get.toList.length = 65536 := by simp only [noiseTable, Thunk.get, Array.length_toList, Array.size_ofFn]
  have same : noiseBy (noiseTable.get.toList ++ [first]) = noiseAt := by
    funext s T t v
    rw [noiseAt_slot, noiseBy, ← table_at, List.getD_append _ _ _ _ (size ▸ slot_lt _)]
    generalize noiseTable.get = a
    simp [Array.getElem!_eq_getD]
  have last : (noiseTable.get.toList ++ [first]).getD 65536 0 = first := by rw [List.getD_append_right _ _ _ _ size.le, size]; rfl
  unfold words
  generalize noiseTable.get.toList ++ [first] = table at same last
  simp only [eval, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ, entryBy, same, last]
  rfl
end FV.Op.Noise
