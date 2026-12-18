-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryEnds.lean: the logits of short requests don't read the settings for long ones. -/
import KL.Lineup
namespace KL.Ends.Model
open Finset
variable {S : Ten.Settings} {rows : ℕ}
theorem flat_logits (even : S.even) (early : S.early (rows + 1)) {B B' q q' w} {l : List ℕ} (few : l.length ≤ rows + 1) :
    ((Model.ofTen S).at B q).logits w l = ((Model.ofTen { S with longer := none }).at B' q').logits w l := by
  have e {u t} (k : t ≤ rows) : (Every.flat S).out w u t = (Every.flat { S with longer := none }).out w u t := by
    rw [(Every.flat_first even (early.mono (by omega))).1, Every.flat_none rfl]; simp only [Ten.body, Every.unread]
  funext v; exact congrArg (fun x : ℕ → ℤ => (1 * (∑ c ∈ range (Model.ofTen S).inputs, x c * w 0 "head/lines" [v, c]) - (Model.ofTen S).loss w v) / 2 ^ (S.unit - 10)) (e (t := l.length - 1) (by omega))
end KL.Ends.Model
