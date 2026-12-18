-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of long requests, by tokens and by heads. -/
import Direct.Fit
import Protocol.Long.Pieces
namespace Readable.Direct
open KL KL.Spec Model Long
open Nemotron (Axis.keyspan)
variable [M : Model] (P : Every.Plan)
abbrev longer : Ten.Longer := Every.longer M.settings
/-- A slot of all cards holds a request. -/
abbrev wholeBatch : Batch := ⟨1, M.slots, 8 * M.spans, false⟩
/-- The spans of a card. -/
def cardSpans : Axes :=
  [axis "high" (32 * M.spans / longer.keys), axis "in_chunk" (longer.keys / 128), axis "quarter0" 2, axis "quarter1" 2]
/-- The settings have the plan's widths. -/
class Widened : Prop where
  (cards : M.cards = 8) (rows : M.rows = 320) (experts : 8 ∣ dims.experts) (heads : dims.heads = 8)
  (whole : Readable.volume cardSpans = M.spans) (chunks : longer.chunk ∣ 256 * M.spans)
  laid : ∀ i, 0 < i → i ≤ layers → Every.laid M.settings P i = M.settings.block i
  (ok : Every.ok M.settings P wholeBatch) (sane : M.settings.sane') (warmed : M.settings.warmed (8 * M.spans))
class ByTokens : Prop extends Widened P where
  (spanAxes : M.spanAxes = cardSpans) (own : M.heads = home :: ownHeads) (turned : M.turned = false)
class ByHeads : Prop extends Widened P where
  (spanAxes : M.spanAxes = piece :: cardSpans) (own : M.heads = ownHeads) (turned : M.turned = true)
theorem ByTokens.byHeads [S : ByTokens P] : @ByHeads byHeads P :=
  @ByHeads.mk Long.byHeads P (@Widened.mk Long.byHeads P S.cards S.rows S.experts S.heads S.whole S.chunks S.laid S.ok S.sane
      S.warmed)
    (congrArg _ S.spanAxes) rfl rfl
/-- The model with its ends that a batch of long requests proves. -/
def longEnds (atOnce : ℕ) : Ends.Model := (Ends.Model.spreading M.settings (Every.body M.settings P) atOnce
  (Every.limitsOn M.settings (Every.byHeads M.settings P) P.marks.1 P.taker)).at wholeBatch M.terms.toManner
instance : Name home "home" := ⟨rfl, rfl, rfl⟩
instance : Names cardSpans ["high", "in_chunk", "quarter0", "quarter1"] := by unfold cardSpans; infer_instance
instance : Names ownHeads ["own0", "own1", "own2"] := by unfold ownHeads; exact names_of
instance : Stands wholeBatch.card [] 0 := ⟨rfl, rfl⟩
/-- What needs no plan. -/
class Spread8 : Prop where
  (cards : M.cards = 8) (heads : dims.heads = 8) (whole : Readable.volume cardSpans = M.spans) (slots : 0 < M.slots) (spans : 0
      < M.spans)
theorem Widened.site [S : Widened P] : (Every.site M.settings wholeBatch).ok := (of_decide_eq_true S.ok).1.2.2.1
theorem Widened.eight [S : Widened P] : Spread8 :=
  ⟨S.cards, S.heads, S.whole, S.site.2.1, by have : 48 < 8 * M.spans := S.site.2.2.2.2.2.2.1; omega⟩
variable [S : Spread8]
instance : Stands wholeBatch.slot [slot] 1 := ⟨rfl, by have := S.slots; simp [Batch.slot, slot, axis, Outline.slots]; omega⟩
theorem volume_spans {a : Axis} (h : a.size = M.cards) : Readable.volume (a :: cardSpans) = 8 * M.spans - 1 + 1 := by
  have := S.spans; rw [volume_cons, h, S.cards, S.whole]; omega
instance : Stands wholeBatch.span (card :: cardSpans) 2 := ⟨rfl, volume_spans rfl⟩
instance : Stands wholeBatch.span (piece :: cardSpans) 2 := ⟨rfl, volume_spans rfl⟩
theorem volume_heads {a : Axis} (h : a.size = M.cards) : Readable.volume (a :: ownHeads) = Ten.hA.top + 1 := by
  rw [volume_cons, h, ownHeads, volume_splitAxis (by simp), Ten.hA_size, S.cards]; exact Nat.mul_div_cancel' (S.heads ▸ dvd_rfl)
instance : Stands Ten.hA (card :: ownHeads) 12 := ⟨rfl, volume_heads rfl⟩
instance : Stands Ten.hA (home :: ownHeads) 12 := ⟨rfl, volume_heads rfl⟩
/-- Tokens, whose first axis of spans is the card or the piece. -/
abbrev longDict (a : Axis) : Dict :=
  [(wholeBatch.slot, [slot]), (wholeBatch.card, []), (wholeBatch.span, a :: cardSpans), (Spec.pos, [Model.pos])]
abbrev longGroups (a : Axis) : List Axes := [[], [slot], a :: cardSpans ++ [Model.pos]]
omit S in
theorem spells_long {a} : Spells (longDict a) wholeBatch.token (longGroups a) := .one (by simp) (.one (by simp) (.two (by
    simp) (by simp) .nil))
omit S
@[reducible] def ByTokens.seats [T : ByTokens P] : Seats wholeBatch where
  dict := longDict card
  groups := longGroups card
  listed := have := T.eight; have x : Listed (longDict card) _ _ := inferInstance; ⟨x.vars, x.names.wider, x.size⟩
  spells := spells_long
  axes := by simpa [tokens, position, Outline.spanAxes, T.spanAxes] using List.Perm.swap ..
  spans := by rw [show Outline.spanAxes = _ from T.spanAxes]; exact .wider
theorem ByTokens.parted [T : ByTokens P] : Parted := have := T.eight
  ⟨by rw [T.own]; exact .wider, by rw [T.own, volume_heads rfl, Ten.hA_size], T.cards, T.experts⟩
end Readable.Direct
