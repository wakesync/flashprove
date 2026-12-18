-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constants of a key up to a chunk, under the stock safeguard. -/
import Direct.Keyed
import Consts.Own
open KL KL.Klv KL.Bridge KL.Ends Readable Readable.Roll
namespace Consts.Fine
variable {S G base M A most} (h : Fine S G base A most M) {K : Key} {N : Labels} {E : List Bridge.Entry} {x text} (k : Meets S G base M K.terms K.slots K.spans K.verdicts)
  (plain : K.terms.prompted = none ∧ K.terms.test.told = 0) (indexed : K.batch.index.isSome)
include h k plain indexed
theorem constant : let L := lineup S E; let V := (K.slim N).unfed; let v := K.variant N L (K.job N L (.ofTen S) (honesty S)) (pairMeaning V L) none; let U := v.files.schedules.unfed
    (bif K.shared then ((K.spans = 32 ∨ 64 < K.spans ∧ K.spans ≤ 256) ∧ K.slots % (K.spans * 8) = 0) ∧ U.lists.map (·.2.1) = [false, true] ∧ (U.lists.map (·.1)).Nodup ∧
      ∀ q ∈ U.lists, q.1 ∉ publicOf U.part (listed U.data) ∧ U.part.data.lookup q.1 = some [K.slots - 1, K.spans - 1] ∧ ∀ j < K.spans, q.2.2[j]! = 0 else K.spans = 1) →
    Cut ((Model.ofTen S).at (bif K.shared then packedBatch V else unshared V L) K.terms.toManner) U.part.own → Snug (K.slim N) L → pairBlank v.files.schedules L = [] → v.Tied x text →
    K.Constant N L (.ofTen S) (honesty S) x text := by
  intro L V v U spans cut snug blank tied
  have s : U.spans = K.spans := if_neg (show ¬K.terms.prompted.isSome by simp [plain.1]); have s' : V.spans = K.spans := s
  have door : U.part.door.lets True := Door.opened_lets.2 trivial
  have a : Meets S G base M U.terms U.slots U.spans U.verdicts := s ▸ k; have b : Meets S G base M V.terms V.slots V.spans V.verdicts := a
  have c : U.classes = 42 := if_pos indexed
  cases h.model
  refine ⟨⟨snug, single_ten, nofun⟩, ?_, plain, (h.sides U E a).1, ?_, ?_, blank, tied⟩ <;> clear blank tied snug
  · show cond K.shared (Bridge.packedSizes U L) (Bridge.flatSizes U L) = []
    rw [← s] at spans; generalize K.shared = z at spans; cases z; exacts [h.flatSizes E a door c spans.le, h.packedSizes E a door c spans.1 spans.2]
  · show Roomy U L (cond K.shared _ _)
    rw [← s] at spans; generalize K.shared = z at spans; cases z; exacts [(h.whole U E a spans.le).2, (h.packed U E a (by have := spans.1.1; omega)).2]
  · generalize U.part.own = own at cut; unfold Key.job; replace spans : cond K.shared (1 < V.spans) (V.spans ≤ 1) := by
      rw [s']; generalize K.shared = z at spans; cases z; exacts [spans.le, by have := spans.1.1; show 1 < _; omega]
    generalize K.shared = z at spans cut; cases z; exacts [h.flat_kept E b spans cut, h.packed_kept b spans cut]
end Consts.Fine
