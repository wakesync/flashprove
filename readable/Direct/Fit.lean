-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the text's sizes are those of a model with its two ends (KL.Ends.Model). -/
import Direct.Shape
import Protocol.Safeguard
import KL.Lineup
namespace Readable.Direct
open KL KL.Spec Model Finset Function
section
variable [M : Outline]

/-- The safeguards that the text takes. -/
class Mannered : Prop where
  question : 0 < M.terms.question
  manner : M.terms.toManner = ⟨M.terms.question, true, 0, 0, 0, true, true, M.terms.clamps, M.terms.prompted,
    { clear := M.terms.test.clear, patterns := M.terms.test.patterns }, M.terms.start⟩
/-- The four digits of a token on the five axes V. -/
class Cut (K : ℕ × ℕ × ℕ) (V : Axes) : Prop where
  (length : V.length = 5) (part : Readable.volume (V.extract 0 1) = K.1) (block : Readable.volume (V.extract 1 2) = K.2.1)
  (entry : Readable.volume (V.extract 2 4) = K.2.2) (lane : V.extract 4 5 = [Model.lane])
def digitDict (K : ℕ × ℕ × ℕ) (V : Axes) : Dict := [(Ends.Model.part K, V.extract 0 1), (Ends.Model.block K, V.extract 1 2),
  (Ends.Model.entry K, V.extract 2 4), (Ends.Model.lane, V.extract 4 5)]
/-- The sizes of the ends, for any function. -/
class Agrees (E : Ends.Model) : Prop where
  (terms : E.toTerms = M.terms) (cards : M.cards = 8) (rows : 0 < E.rows) (byCard : Cut E.byCard embeddingLines)
  (patterns : E.patterns = M.terms.test.patterns) (clear : E.clear = M.terms.test.clear) (probes : E.body.probes = layers + 1)
  (spare : E.spare = 0) (channels : Readable.volume channels = E.channels) (cuts : E.Cuts E.byCard ∧ E.Cuts E.cut)
  (levelBits : E.levelBits = levelBits) (verdictBits : E.verdictBits = 82 + M.terms.test.wider + log2 E.rows)
  (straight : E.bent = false) (room : E.vocabulary ≤ E.lines)
  (head : E.low ≤ E.width ∧ E.width ≤ 62 ∧ 0 < E.atOnce) (ticks : E.clamps → E.ticks ≠ 0)
  guarded : E.question ≠ 0 → E.clear < E.vocabulary ∧ E.levelBits ≤ 80 ∧ 5 * (E.question + 2) ≤ E.channels
attribute [instance] Agrees.byCard
class EndsFit (E : Ends.Model) extends Seats E.toBatch, Agrees E where
  (cardAxes rowAxes : Axes) (grouped : groups = [cardAxes, [slot], rowAxes])
  rowListed : Listed [(E.slot, [slot]), (E.card, cardAxes), (E.row, rowAxes)] [1, 0, 40] ("slot" :: "card" :: spanNames ++ ["pos"])
section
variable (E : Ends.Model) [X : EndsFit E]
/-- A row of a slot. -/
def rowDict : Dict := [(E.slot, [slot]), (E.card, X.cardAxes), (E.row, X.rowAxes)]
instance : Listed (rowDict E) [1, 0, 40] ("slot" :: "card" :: spanNames ++ ["pos"]) := X.rowListed
abbrev rowGroups : List Axes := Seats.groups E.toBatch
variable {E} {D : Dict}
theorem Spells.row {ixs gs} (s : rowDict E ⊆ D) (h : Spells D ixs gs) :
    Spells D (.on [E.card] :: .on [E.slot] :: .on [E.row] :: ixs) (rowGroups E ++ gs) := by
  rw [rowGroups, X.grouped]; exact .one (s (by simp [rowDict])) (.one (s (by simp [rowDict])) (.one (s (by simp [rowDict])) h))
include X in
theorem EndsFit.named : Names tokens ("card" :: "slot" :: spanNames ++ ["pos"]) := have := X.spans; by unfold tokens position; infer_instance
instance : Stands E.channel channels 45 := ⟨rfl, X.channels⟩
instance : Stands Ends.Model.state [state] 50 := ⟨rfl, rfl⟩
instance : Stands Ends.Model.lane [Model.lane] 57 := ⟨rfl, rfl⟩
theorem volume_guardLines {a : Axis} (h : a.size = M.cards) : Readable.volume (a :: guardLines.tail) = E.line.top + 1 := by
  simp [guardLines, h, axis, X.cards, X.probes, X.spare, roundUp, ceilDiv]; omega
instance : Stands E.line guardLines 52 := ⟨rfl, volume_guardLines rfl⟩
variable [Y : Mannered]
theorem EndsFit.manner : E.toManner = ⟨M.terms.question, true, 0, 0, 0, true, true, M.terms.clamps, M.terms.prompted,
    { clear := M.terms.test.clear, patterns := M.terms.test.patterns }, M.terms.start⟩ := (congrArg (·.toManner) X.terms).trans Y.manner
theorem EndsFit.test : E.test = { clear := E.clear, patterns := E.patterns } := by
  rw [X.clear, X.patterns]; exact congrArg (·.test) X.manner
theorem EndsFit.facts : (E.question = M.terms.question ∧ E.question ≠ 0) ∧ (E.marked = true ∧ E.heats = 0 ∧ E.pool = 0 ∧ E.anchored = true) ∧
    E.many = 1 ∧ E.ranked = true ∧ E.flags = 4 + 2 * E.patterns := by
  have m := X.manner; have q : E.question = M.terms.question := congrArg (·.question) m; have := Y.question
  have a : E.many = 1 := by rw [Ends.Model.many, X.test]; rfl
  have h : E.heats = 0 := congrArg (·.heats) m
  refine ⟨⟨q, by omega⟩, ⟨congrArg (·.marked) m, h, congrArg (·.pool) m, congrArg (·.anchored) m⟩, a, ?_, ?_⟩
  · simp [Ends.Model.ranked, show E.strict = true from congrArg (·.strict) m, h, (X.guarded (by omega)).1]; omega
  · rw [Ends.Model.flags, Ends.Model.upper, a, X.test]; simp; omega
instance : Stands E.which [probe] 193 := ⟨rfl, by simp [X.facts.2.2.1, probe, axis]⟩
end
/-- The ends of requests in slots. -/
class InSlots [Packing] (E : Ends.Model) : Prop extends Agrees E where
  (batch : E.toBatch = slotBatch) (length : E.rows = 32 * M.spans)
variable [S : Slotted] [P : Packing] {E : Ends.Model} [I : InSlots E]
omit S in
theorem InSlots.sizes : E.cards = M.cards ∧ E.slots = M.slots ∧ E.spans = M.spans := by rw [I.batch]; exact ⟨rfl, rfl, rfl⟩
instance : Stands E.row position 40 := ⟨rfl, by
  have := S.spans; rw [position_eq]; show M.spans * (32 * 1) = E.rows - 1 + 1; rw [I.length]; omega⟩
instance : EndsFit E where
  toSeats := seatsOf E.toBatch I.sizes
  toAgrees := I.toAgrees
  cardAxes := [card]
  rowAxes := position
  grouped := rfl
  rowListed :=
    have z := (seatsOf E.toBatch I.sizes).listed.size
    have : Stands E.slot [slot] 1 := ⟨rfl, z (E.toBatch.slot, _) (.head _)⟩
    have : Stands E.card [card] 0 := ⟨rfl, z (E.toBatch.card, _) (.tail _ (.head _))⟩
    have x : Listed [(E.slot, [slot]), (E.card, [card]), (E.row, position)] _ _ := inferInstance
    ⟨x.vars, x.names.wider, x.size⟩
end

/-- How far the row p lies in its request. -/
def depth (E : Ends.Model) (L : Starts) (e : Env) (p : ℕ := 40) : ℕ := e (E.row p) - E.toBatch.start L (e E.card) (e E.slot) (e (E.row p))
/-- Row j belongs to the request of the row. -/
abbrev Fellow (E : Ends.Model) (L : Starts) (e : Env) (j : ℕ) : Prop :=
  E.toBatch.first L (e E.card) (e E.slot) (j / 32) = E.toBatch.first L (e E.card) (e E.slot) (e E.row / 32)
/-- The ends' public tensors have their values, under the layout L. -/
structure Rowed (E : Ends.Model) (L : Starts) (W : Spec.World) : Prop where
  data : Based E.data W
  back : ∀ {e lag p a}, Ok e → lag = 1 ∨ lag = 2 → p = 40 ∨ p = 42 → (E.back lag a p).val W e =
    if lag ≤ depth E L e p then (a 41).val W (update e (E.row 41) (e (E.row p) - lag)) else 0
  overRows : ∀ {e a}, Ok e → (E.overRows a).val W e = ∑ j ∈ range E.rows, if Fellow E L e j then (a 42).val W (update e (E.row 42) j) else 0
  byPosition : ∀ {e p a} {f : ℕ → ℤ}, Ok e → p < 60 → (∀ e l, (a l).val W e = f ((radix l).val e)) → (E.byPosition p a).val W e = f (depth E L e p)
theorem Rowed.flat {E : Ends.Model} {L W} (ok : E.ok) (D : Based E.data W) : Rowed E L W := by
  have p := ok.2.2.2.2.2.1.2.1; have r : 0 < E.rows := by have := ok.1.2.2.2.1; have := ok.2.1; omega
  refine ⟨D, fun {e _ q _} o l k => ?_, fun _ => ?_, fun _ _ h => ?_⟩
  · rw [Ends.Model.back_val D ok l k (by have := o (E.row q); simp at this; omega)]; simp [depth, Batch.start, Batch.first, p]
  · simp [Ends.Model.overRows_flat ok, Fellow, Batch.first, p, Nat.sub_add_cancel r]
  · simp [Ends.Model.byPosition_flat ok, h, depth, Batch.start, Batch.first, p]
theorem Rowed.shared {E : Ends.Model} {L W} (A : Ends.Model.Shared E L W) : Rowed E L W := by
  have r : 0 < E.rows := by have := A.sizes; omega
  refine ⟨A.data, fun o => A.back o, fun o => ?_, fun o => A.byPosition o⟩
  simp only [Ends.Model.overRows, A.packed, if_true, Ex.val_sum, Nat.sub_add_cancel r]
  exact sum_congr rfl fun j m => by rw [Ex.val_mul, A.together (o.update (by simp at m ⊢; omega))]; simp

variable [M : Model]
class Fit (E : Ends.Model) extends EndsFit E where
  (plain : E.bent = false ∧ E.gained = false ∧ E.framed = false ∧ E.eased = false ∧ E.late = 0 ∧ E.settled = false)
  (vocabulary : E.vocabulary = dims.tokens) (low : E.low = M.settings.unit - 10) (width : E.width = M.settings.width)
  (probed : ∀ i, E.body.probedName i = ⟨.cell, i, "stream/x"⟩) (out : E.body.outName = ⟨.cell, layers, "stream/features"⟩)
/-- The model with its ends that the text's batch proves. -/
def ends : Ends.Model := (Ends.Model.ofTen M.settings).at batch M.terms.toManner
/-- What KL.Bridge.sized and flatSizes ask. -/
class Suits : Prop extends Short where
  (suits : (Ends.Lineup.ten M.settings).ok batch) (broad : batch.broad) (longest : batch.longest = M.spans)
  (terms : ends.toTerms = M.terms) (ok : if M.packed then ends.shares else ends.ok) (ticks : ends.clamps → ends.ticks ≠ 0)
variable [S : Suits]
theorem Suits.settings : M.settings.ok ∧ M.settings.sane := by
  have := S.suits; simp only [Ends.Lineup.ok, Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2.1⟩
theorem Suits.sizes : ∃ k, (ends.alone k).ok ∨ ends.ok := ⟨1, by have := S.ok; split at this; exacts [.inl this.1, .inr this]⟩
instance : InSlots ends where
  batch := rfl
  length := rfl
  terms := S.terms
  cards := S.cards
  rows := Nat.mul_pos (by decide) S.spans
  byCard := by
    have w : 0 < 352 / M.settings.width := by
      obtain ⟨k, h | h⟩ := S.sizes <;> exact Nat.div_pos (h.2.2.2.1.2.1.trans (by decide)) (Nat.size_pos.2 (by positivity))
    refine ⟨rfl, (mul_one _).trans S.cards, ?_, ?_, rfl⟩ <;>
      simp only [embeddingLines, cutLines, S.cards, List.extract, List.drop, List.take, volume_cons, volume_nil, axis, mul_one]
    · rfl
    · exact Nat.div_mul_cancel (largestDivisor_dvd w)
  patterns := rfl
  clear := rfl
  probes := rfl
  spare := rfl
  channels := Stands.size (v := Ten.channel)
  straight := rfl
  room := M.settings.dims.fit.2.2.2.2.1.trans M.settings.dims.lines_eq.ge
  cuts := by obtain ⟨k, h | h⟩ := S.sizes <;> exact h.cuts
  levelBits := by rw [Model.levelBits, Stands.size (v := Ten.channel), Ten.channel_size]; rfl
  verdictBits := rfl
  head := by obtain ⟨k, h | h⟩ := S.sizes <;> exact h.2.2.2.1
  ticks := S.ticks
  guarded q := by obtain ⟨k, h | h⟩ := S.sizes <;> exact let x := h.2.2.2.2.2.2 q; ⟨x.1, x.2.2.2.1.1, x.2.2.2.2.2.2⟩
instance : Fit ends := { plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, vocabulary := rfl, low := rfl, width := rfl, probed _ := rfl, out := rfl }
end Readable.Direct
