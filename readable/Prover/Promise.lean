-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the witness of a batch or of a same-weights proof holds and meets. -/
import Direct.TwinPapers
import Direct.HonestKey
import Protocol.Index
noncomputable section
namespace Readable.Key
open KL KL.Klv KL.Bridge Direct Roll
variable (K : Key) (N : Labels) (L : Setup) (J : Roll.Job) (M : Meaning)
/-- The witness has the list of readers, any signs and any picks. -/
def promise (maskOf : (ℕ → ℕ → Direct.F) → Leaves Direct.F → Direct.Values) : Promise :=
  let U := (K.slim N).unfed; let list := (roll, rollShape (holders U) U.part.own)
  { wit := [list, (2 ^ 24 + 15, [7, period - 1]), Offer.array]
    reads := list :: J.shared U, owns := list :: U.part.own
    vow := J.vow U L, mine := Roll.Job.mine U, aim := J.Neatly U L
    held σ := Roll.Listed (holders U) U.part.own (σ roll) σ
    maskOf, secret g := if g then M.Shaped else M.Format, Fits := J.Fits }
end Key
namespace Twinned
open KL KL.Klv KL.Bond Direct Key
variable (K : Key) (t : Twinned) (W : Promise)
/-- Both matrices are the same, and the one reader has the bits 0 and the mask 0. -/
def promise : Promise := let C := K.weights; let shape := [C.columns + C.tails - C.tails - 1, C.rows + C.spare - 1]
  { wit := [], reads := [(wts, shape), (guardWts, shape)], owns := [(t.batch.told, [])]
    vow := ⟨(pairs K).map stated, []⟩, mine := ⟨[zero (leaf t.batch.told [])], []⟩
    aim σ := ∀ l, In l shape → σ wts l = σ guardWts l, held σ := σ t.batch.told [] = 0, maskOf := 0
    secret g := bif g then ⊤ else W.secret false, Fits := ⊤ }
end Readable.Twinned
