-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's sizes are those of a model whose requests lie on all cards (KL.Ends.Model.ofEvery). -/
import Direct.LongShape
import Direct.LongWiden
import Direct.HeadFit
namespace Readable.Direct
open KL KL.Spec Model Long
variable [M : Model]
theorem channels_width : Readable.volume channels = dims.width := (Stands.size (v := Ten.channel)).trans Ten.channel_size
theorem features_inputs : Readable.volume (features M.settings.code) = (Ten.body M.settings).inputs.top + 1 := by
  have a := Stands.size (v := M.settings.code.axis) (A := (features M.settings.code).take 1)
  have b := Stands.size (v := M.settings.code.column) (A := (features M.settings.code).drop 1)
  rw [← List.take_append_drop 1 (features _), volume_append, a, b]
  show _ = M.settings.code.features * M.settings.code.columns - 1 + 1
  have := Ten.Dims.sizes.1
  cases M.settings.code <;> simp [Ten.Coding.features, Ten.Coding.columns] <;> omega
variable (S : Ten.Settings) (P : Every.Plan) (n : ℕ)
def spreadEnds : Ends.Model := (Ends.Model.ofEvery S P n).at wholeBatch M.terms.toManner
/-- The text's settings are those of the line-up with the plan's widths. The rest is what KL.Bridge.sized and the text ask. -/
class LongSuits : Prop extends ByTokens P where
  (wide : M.settings = widened S P) (size : P.layers.size = S.layers.size) (marking : P.marking S) (shut : M.terms.shut = 0)
  (terms : (spreadEnds S P n).toTerms = M.terms) (ends : (spreadEnds S P n).ok) (ticks : (spreadEnds S P n).clamps → (spreadEnds S P n).ticks ≠ 0)
variable {S P n} [T : LongSuits S P n]
include T
theorem LongSuits.spread_layers : S.layers.size = layers := size_widened.symm.trans (congrArg (·.layers.size) T.wide).symm
theorem spread_rules : (spreadEnds S P n).body.rules wholeBatch = (Every.body M.settings P).rules wholeBatch := by
  rw [T.wide]; simp only [Every.body, layer_widened T.size, Array.size_mapIdx]; rfl
theorem spread_tabs : (spreadEnds S P n).body.tabs wholeBatch = (Every.body M.settings P).tabs wholeBatch := by
  rw [T.wide]; simp only [Every.body, tables_widened T.size, Array.size_mapIdx]; rfl
theorem spread_data : (spreadEnds S P n).body.data wholeBatch = Every.data M.settings P wholeBatch := by
  rw [T.wide, data_widened T.size]; rfl
theorem spread_promised : (Every.honest S P).promised wholeBatch = (Ten.honest M.settings).promised wholeBatch := by
  rw [T.wide, promised_widened T.size]; rfl
theorem spread_capped (i) : (spreadEnds S P n).body.cappedEx wholeBatch i =
    if i = 0 then 0 else (M.settings.outer (i - 1)).capped wholeBatch (i - 1) := by
  rw [T.wide]; simp only [Ten.Settings.outer, block_widened T.size]; rfl
theorem spread_limits (on : M.terms.clamps) : (spreadEnds S P n).ticks = P.marks.1 ∧ (spreadEnds S P n).limits.marks =
    (Every.limitsOn M.settings (Every.byHeads M.settings P) P.marks.1 P.taker).marks := by
  have c : (spreadEnds S P n).clamps = true := on
  have t := T.ticks c; rw [Ends.Model.ticks, if_pos c] at t ⊢
  have e : (spreadEnds S P n).limits = Every.limitsOn S (Every.byHeads S P) P.marks.1 P.taker :=
    if_pos ⟨fun z => t (show (Ends.spreadLimits S P).ticks = 0 by rwa [Ends.spreadLimits, if_neg (·.1 z)]), T.marking⟩
  rw [e, T.wide, marks_widened T.size]; exact ⟨rfl, rfl⟩
theorem LongSuits.position_long : position = cardSpans ++ [Model.pos] := congrArg (· ++ [Model.pos]) T.spanAxes
theorem LongSuits.positions_long : positions = 32 * M.spans := by rw [positions, T.position_long, volume_append, T.whole]; exact mul_comm ..
theorem volume_rows : Readable.volume (card :: position) = (spreadEnds S P n).rows := by
  rw [volume_cons, ← positions, T.positions_long, show card.size = 8 from T.cards]; exact mul_left_comm ..
instance : Fit (spreadEnds S P n) :=
  have e := T.eight; have d : dims = S.dims := congrArg (·.dims) T.wide; have w : M.settings.width = S.width := congrArg (·.width) T.wide
  have h := T.ends; have r : 0 < (spreadEnds S P n).rows := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) e.spans)
  { toSeats := ByTokens.seats P, cardAxes := [], rowAxes := card :: position
    grouped := by rw [T.position_long]; rfl
    rowListed := by
      have : Stands (spreadEnds S P n).row (card :: position) 40 := ⟨rfl, volume_rows.trans (Nat.sub_add_cancel r).symm⟩
      rw [T.position_long] at this ⊢
      have x : Listed [(wholeBatch.slot, [slot]), (wholeBatch.card, []), ((spreadEnds S P n).row, card :: (cardSpans ++ [Model.pos]))] _ _ := inferInstance
      exact ⟨x.vars, x.names.wider, x.size⟩
    terms := T.terms, cards := T.cards, rows := r
    byCard := by
      have p : 0 < 352 / S.width := Nat.div_pos (h.2.2.2.1.2.1.trans (by decide)) (Nat.size_pos.2 (by positivity))
      refine ⟨rfl, (mul_one _).trans T.cards, ?_, ?_, rfl⟩ <;>
        simp only [embeddingLines, cutLines, T.cards, List.extract, List.drop, List.take, volume_cons, volume_nil, axis, mul_one,
          show M.settings.dims.lines = S.dims.lines from congrArg (·.lines) d, w]
      · rfl
      · exact Nat.div_mul_cancel (largestDivisor_dvd p)
    patterns := rfl, clear := rfl, probes := congrArg (· + 1) T.spread_layers, spare := rfl, channels := channels_width.trans (d ▸ (@Ten.channel_size S.dims).symm)
    straight := rfl, room := S.dims.fit.2.2.2.2.1.trans S.dims.lines_eq.ge, cuts := h.cuts
    levelBits := by rw [Model.levelBits, channels_width, d, ← T.spread_layers]; rfl
    verdictBits := rfl, plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, vocabulary := d ▸ rfl, low := T.wide ▸ rfl, width := w.symm
    head := h.2.2.2.1, ticks := T.ticks, probed _ := rfl, out := congrArg (Nm.mk .cell · _) T.spread_layers
    guarded q := let x := h.2.2.2.2.2.2 q; ⟨x.1, x.2.2.2.1.1, x.2.2.2.2.2.2⟩ }
theorem spread_atOnce : (spreadEnds S P n).atOnce = n := rfl
theorem headed_spread [Y : Mannered] (used : dims.used = dims.tokens)
    (h : M.settings.width ≤ 24 ∧ 512 ∣ dims.lines ∧ largestDivisor (dims.lines / 256) 20 ≠ 16) : Headed (spreadEnds S P n) := by
  have d : dims = S.dims := congrArg (·.dims) T.wide
  have c : (spreadEnds S P n).cut = (dims.lines / 512 / largestDivisor (dims.lines / 512) 256, largestDivisor (dims.lines / 512) 256, 16) := by
    have : M.terms.heats = 0 := congrArg (·.heats) Y.manner
    rw [show M.settings.width = S.width from congrArg (·.width) T.wide, d] at h; rw [d]
    simp only [Ends.Model.cut, spreadEnds, Ends.Model.at, this, if_true, Ends.Model.ofEvery, Ends.Model.spreading, Ends.Model.ofTen, h.1, Ten.Dims.cut]
    rw [if_pos ⟨h.2.2, Nat.mod_eq_zero_of_dvd h.2.1⟩]; rfl
  refine { length := rfl, part := c ▸ mul_one _, block := c ▸ mul_one _, entry := c ▸ rfl, lane := rfl, slots := ⟨rfl, T.eight.slots⟩
           used := by rwa [d] at used, inputs := features_inputs.trans (by rw [T.wide]; rfl),
           under := fun W e o => Ends.Model.under_val T.ends ?_ }
  obtain ⟨-, a, b, c, d, -⟩ := T.ends.cuts.2; have : 0 < (spreadEnds S P n).lines := d ▸ by positivity
  have := o (spreadEnds S P n).word; simp at this; omega
omit T
/-- The model of Long.batchText. -/
@[reducible] def longModel (P : Every.Plan) : Model := { byTokens (Every.longer M.settings) with settings := widened M.settings P }
theorem longSuits {c} (cards : M.cards = 8) (plain : M.turned = false) (sizes : 8 ∣ dims.experts ∧ dims.heads = 8) (marking : P.marking M.settings)
    (plan : M.terms.shut = 0 ∧ Readable.volume cardSpans = M.spans ∧ longer.chunk ∣ 256 * M.spans) : let E := spreadEnds M.settings P n
    (Ends.Lineup.every ⟨M.settings, c⟩ P n).suits wholeBatch → E.toTerms = M.terms → E.ok → (E.clamps → E.ticks ≠ 0) →
    @LongSuits (longModel P) M.settings P n := fun s terms ok ticks => by
  simp only [Ends.Lineup.suits, Bool.and_eq_true, decide_eq_true_eq] at s
  have h := (of_decide_eq_true s.1.1).1.2.2.2.2.2.2
  exact @LongSuits.mk (longModel P) _ _ _ (@ByTokens.mk (longModel P) _ (@Widened.mk (longModel P) _ cards rfl sizes.1 sizes.2 plan.2.1 plan.2.2
    (fun _ _ _ => laid_widened h) (ok_widened s.1.1) (sane_widened s.2.1.1) ((warmed_widened h).trans s.1.2)) rfl rfl plain)
    rfl h marking plan.1 terms ok ticks
end Readable.Direct
