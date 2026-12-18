-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the text's sizes are those of a model with its two ends (KL.Ends.Model). -/
import Dyadic.Shape
import Direct.Fit
namespace Readable.Direct.Dy
open KL KL.Spec Model Finset Function
variable [M : Bfloat]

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
class Fit (E : Ends.Model) extends Seats E.toBatch where
  (cardAxes rowAxes : Axes) (grouped : groups = [cardAxes, [slot], rowAxes])
  rowListed : Listed [(E.slot, [slot]), (E.card, cardAxes), (E.row, rowAxes)] [1, 0, 40] ("slot" :: "card" :: spanNames ++ ["pos"])
  (terms : { E.toTerms with rows := M.terms.rows, shut := M.terms.shut } = M.terms)
  (cards : M.cards = 8) (rows : 0 < E.rows) (byCard : Cut E.byCard embeddingLines)
  (patterns : E.patterns = M.terms.test.patterns) (clear : E.clear = M.terms.test.clear) (probes : E.body.probes = layers + 1)
  (spare : E.spare = 0) (channels : Readable.volume channels = E.channels) (cuts : E.Cuts E.byCard ∧ E.Cuts E.cut)
  (cut : E.cut = E.byCard) (verdictBits : E.toTerms = M.terms → E.verdictBits = 101 + log2 E.rows) (lines : E.vocabulary = E.lines)
  (plain : E.gained = false ∧ E.eased = true ∧ E.spread = false) (head : E.low = 0 ∧ E.width = 0 ∧ 0 < E.atOnce)
  guarded : E.question ≠ 0 → E.clear < E.vocabulary ∧ E.levelBits ≤ 80 ∧ 5 * (E.question + 2) ≤ E.channels
attribute [instance] Fit.byCard
section
variable (E : Ends.Model) [X : Fit E]
/-- A row of a slot. -/
def rowDict : Dict := [(E.slot, [slot]), (E.card, X.cardAxes), (E.row, X.rowAxes)]
instance : Listed (rowDict E) [1, 0, 40] ("slot" :: "card" :: spanNames ++ ["pos"]) := X.rowListed
abbrev rowGroups : List Axes := Seats.groups E.toBatch
variable {E} {D : Dict}
theorem Spells.row {ixs gs} (s : rowDict E ⊆ D) (h : Spells D ixs gs) :
    Spells D (.on [E.card] :: .on [E.slot] :: .on [E.row] :: ixs) (rowGroups E ++ gs) := by
  rw [rowGroups, X.grouped]; exact .one (s (by simp [rowDict])) (.one (s (by simp [rowDict])) (.one (s (by simp [rowDict])) h))
include X in
theorem Fit.named : Names tokens ("card" :: "slot" :: spanNames ++ ["pos"]) := have := X.spans; by unfold tokens position; infer_instance
instance : Stands E.channel channels 45 := ⟨rfl, X.channels⟩
instance : Stands Ends.Model.state [state] 50 := ⟨rfl, rfl⟩
instance : Stands Ends.Model.lane [Model.lane] 57 := ⟨rfl, rfl⟩
theorem volume_guardLines {a : Axis} (h : a.size = M.cards) : Readable.volume (a :: guardLines.tail) = E.line.top + 1 := by
  simp [guardLines, h, axis, Outline.cards, X.cards, X.probes, X.spare, roundUp, ceilDiv]; omega
instance : Stands E.line guardLines 52 := ⟨rfl, volume_guardLines rfl⟩
variable [Y : Mannered]
theorem Fit.manner : E.toManner = ⟨M.terms.question, true, 0, 0, 0, true, true, M.terms.clamps, M.terms.prompted,
    { clear := M.terms.test.clear, patterns := M.terms.test.patterns }, M.terms.start⟩ := (congrArg (·.toManner) X.terms).trans Y.manner
theorem Fit.test : E.test = { clear := E.clear, patterns := E.patterns } := by
  rw [X.clear, X.patterns]; exact congrArg (·.test) X.manner
theorem Fit.facts : (E.question = M.terms.question ∧ E.question ≠ 0) ∧ (E.marked = true ∧ E.heats = 0 ∧ E.pool = 0 ∧ E.anchored = true) ∧
    E.many = 1 ∧ E.ranked = true ∧ E.flags = 4 + 2 * E.patterns := by
  have m := X.manner; have q : E.question = M.terms.question := congrArg (·.question) m; have := Y.question
  have a : E.many = 1 := by rw [Ends.Model.many, X.test]; rfl
  have h : E.heats = 0 := congrArg (·.heats) m
  refine ⟨⟨q, by omega⟩, ⟨congrArg (·.marked) m, h, congrArg (·.pool) m, congrArg (·.anchored) m⟩, a, ?_, ?_⟩
  · simp [Ends.Model.ranked, show E.strict = true from congrArg (·.strict) m, h, (X.guarded (by omega)).1]; omega
  · rw [Ends.Model.flags, Ends.Model.upper, a, X.test]; simp; omega
instance : Stands E.which [probe] 193 := ⟨rfl, by simp [X.facts.2.2.1, probe, axis]⟩
end

omit M in
/-- A small world has the data, and differs only in cells and long tensors. -/
def Dated (D : Data) (W : Spec.World) : Prop := ∃ W', Based D W' ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = W' n
/-- The ends' public tensors have their values, under the layout L. -/
structure Rowed (E : Ends.Model) (L : Starts) (W : Spec.World) : Prop where
  data : Dated E.data W
  back : ∀ {e lag p a}, Ok e → lag = 1 ∨ lag = 2 → p = 40 ∨ p = 42 → (E.back lag a p).val W e =
    if lag ≤ depth E L e p then (a 41).val W (update e (E.row 41) (e (E.row p) - lag)) else 0
  overRows : ∀ {e a}, Ok e → (E.overRows a).val W e = ∑ j ∈ range E.rows, if Fellow E L e j then (a 42).val W (update e (E.row 42) j) else 0
  byPosition : ∀ {e p a} {f : ℕ → ℤ}, Ok e → p < 60 → (∀ e l, (a l).val W e = f ((radix l).val e)) → (E.byPosition p a).val W e = f (depth E L e p)
section
omit M
/-- Requests share slots by the layout L. -/
def Shared (E : Ends.Model) (L : Starts) (W : Spec.World) : Prop :=
  ∃ W', Ends.Model.Shared E L W' ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = W' n
open Ends.Model
variable {E : Ends.Model} {L : Starts} {W W' : Spec.World} {e : Env} {p : ℕ}
namespace Shared
variable (A : Shared E L W) (o : Ok e)
include A
theorem ok : (E.alone 1).ok := let ⟨_, A, _⟩ := A; A.ok
theorem packed : E.packed := let ⟨_, A, _⟩ := A; A.packed
theorem sizes : 0 < E.cards ∧ 0 < E.slots ∧ 0 < E.spans ∧ E.spans ≤ 256 ∧ E.rows = 32 * E.spans := let ⟨_, A, _⟩ := A; A.sizes
include o
theorem atRow {n a} (hp : p < n) : let u := update (update e (E.spanAt n) (e (E.row p) / 32)) (placeAt (n + 1)) (e (E.row p) % 32)
    Ok u ∧ (E.atRow p n a).val W e = (a (E.spanAt n) (placeAt (n + 1))).val W u := by
  have := A.sizes; have := o (E.row p)
  let F (i k : ℕ) := (a (E.spanAt n) (placeAt (n + 1))).val W (update (update e (E.spanAt n) i) (placeAt (n + 1)) k)
  refine ⟨(o.update (by simp only at *; omega)).update (by simp only; omega), sum_one (v := E.spanAt n)
    (g := fun i => F i (e (E.row p) % 32)) (by simp only at *; omega) fun i _ =>
    sum_one (v := placeAt (n + 1)) (g := fun k => _ * F i k) (by simp only; omega) fun k hk => ?_⟩
  simp only at hk
  simp [F, hp.ne, (hp.trans n.lt_succ_self).ne]; split_ifs <;> first | rfl | omega
theorem reads {u v} : let f := E.toBatch.first L (e E.card) (e E.slot) (e (E.spanAt u))
    ((E.reads "layout/first" (E.spanAt u) (E.spanAt v)).val W e = if e (E.spanAt v) = f then 1 else 0) ∧
    (E.reads "layout/depth" (E.spanAt u) (E.spanAt v)).val W e = if e (E.spanAt v) = e (E.spanAt u) - f then 1 else 0 :=
  let ⟨_, A, s⟩ := A; (A.reads o).imp (congrFun (s ⟨.data, _, _⟩ nofun nofun) _).trans (congrFun (s ⟨.data, _, _⟩ nofun nofun) _).trans
theorem byPosition {a} {F : ℕ → ℤ} (hp : p < 60) (h : ∀ e l, (a l).val W e = F ((radix l).val e)) :
    (E.byPosition p a).val W e = F (depth E L e p) := by
  obtain ⟨k, g⟩ := A.atRow o (a := fun u v => .sum (E.spanAt 64) (E.reads "layout/depth" u (E.spanAt 64) * a [E.spanAt 64, v])) hp
  have := k (E.spanAt 60); have le := Batch.first_le (B := E.toBatch) (L := L) (a := e E.card) (s := e E.slot) (j := e (E.row p) / 32)
  rw [Ends.Model.byPosition, if_pos A.packed, g]
  refine (sum_one (v := E.spanAt 64) (d := e (E.row p) / 32 - E.toBatch.first L (e E.card) (e E.slot) (e (E.row p) / 32))
    (g := fun i => F (32 * i + e (E.row p) % 32)) (by simp at this ⊢; omega) fun i hi => ?_).trans
    (congrArg F (by unfold depth Batch.start; omega))
  have a : E.row p ≠ E.spanAt 64 ∧ E.row p ≠ E.spanAt 60 := by simp; omega
  rw [Ex.val_mul, (A.reads (k.update hi)).2, h]; simp
end Shared
/-- A sum under public weights K, which are found by the sums of single indices. -/
theorem sum_weights {v : Var} {K a : Spec.Ex} {k : ℕ → ℤ} (s : ∀ n ∈ K.names, W n = W' n)
    (h : ∀ i ≤ v.top, (Spec.Ex.sum v (K * is v i)).val W' e = k i) :
    (Spec.Ex.sum v (K * a)).val W e = ∑ i ∈ range (v.top + 1), k i * a.val W (update e v i) := sum_congr rfl fun i m => by
  rw [Ex.val_mul, K.val_congr _ s, ← h i (Nat.le_of_lt_succ (mem_range.1 m))]; simp [mem_range.1 m]
theorem Rowed.of (P : Direct.Rowed E L W') (A : E.packed → Ends.Model.Shared E L W') (flat : E.spread = false)
    (r : 0 < E.rows) (same : ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = W' n) : Rowed E L W := by
  have s (k i) : W ⟨.data, i, k⟩ = W' ⟨.data, i, k⟩ := same _ nofun nofun
  refine ⟨⟨_, P.data, same⟩, fun {e lag p _} o l k => ?_, fun {e _} o => ?_, fun o l h => ?_⟩
  · have : e (E.row p) - lag ≤ E.rows - 1 := (Nat.sub_le ..).trans (o _)
    rw [Ends.Model.back, sum_weights (W' := W') ?_ fun i _ => P.back (a := fun _ => is (E.row 41) i) o l k]
    · split <;> simp [this]
    simp only [flat, Ends.Model.byPosition]; cases E.packed <;> simp [Ends.Model.atRow, Batch.reads, s]
  · cases p : E.packed; · simp [Ends.Model.overRows, Fellow, Batch.first, p, Nat.sub_add_cancel r]
    have := fun i => P.overRows (a := fun _ => is (E.row 42) i) o
    simp only [Ends.Model.overRows, p, if_true] at this ⊢
    rw [sum_weights (W' := W') (by simp [together, Ends.Model.atRow, Batch.reads, s]) fun i _ => this i, Nat.sub_add_cancel r]
    exact sum_congr rfl fun i m => by
      rw [sum_eq_single_of_mem i m fun j _ n => by simp [n]]; simp
  · cases p : E.packed; · simp [Ends.Model.byPosition, h, depth, Batch.start, Batch.first, p]
    exact Shared.byPosition ⟨_, A p, same⟩ o l h
end

/-- The function that the text's batch proves, and its ends. -/
def whole : Bf16.Whole := let runs := 2 ^ 18 / (32 * M.cards); let n := largestDivisor runs 20
  ⟨M.frame, batch, runs / n, n, max (M.atOnce / positions) 1, M.terms.toManner, false⟩
def ends : Ends.Model := whole.ends
/-- What speaks of a slot's rows fits. A request may take several slots. -/
class Slotted : Prop extends Short where
  (ok : whole.ok) (longest : batch.longest = M.spans) (nearly : { ends.toTerms with rows := M.terms.rows, shut := M.terms.shut } = M.terms)
class Suits : Prop extends Short where
  (ok : whole.ok) (longest : batch.longest = M.spans) (terms : ends.toTerms = M.terms)
instance [S : Suits] : Slotted := { S with nearly := S.terms ▸ rfl }
variable [S : Slotted]
theorem Slotted.broad : batch.broad := S.ok.2.2.1
theorem Slotted.sizes : (ends.alone 1).ok := S.ok.1
theorem Slotted.flat (p : M.packed = false) : ends.ok := have B := S.broad; let ⟨_, _, a, b, c, ⟨d, _, e⟩, f⟩ := S.ok.1
  ⟨⟨B.1, B.2.1, B.2.2.1, B.2.2.2.1, show batch.spans ≤ _ by have := B.2.2.2.2; omega, B.1, nofun⟩, rfl, a, b, c, ⟨d, p, e⟩, f⟩
theorem Slotted.shared (p : M.packed) {L W} (a : batch.admits L) (D : Based (ends.data ++ batch.layout L) W) : Ends.Model.Shared ends L W :=
  ⟨S.ok.1, S.broad, a, rfl, p, (Ends.Model.based_append D).1, (Ends.Model.based_append D).2, rfl, S.ok.2.2.2 p⟩
theorem rowed {L W} (a : batch.admits L) (D : Dated (ends.data ++ batch.layout L) W) : Rowed ends L W := let ⟨_, D, e⟩ := D
  .of (by cases p : M.packed; exacts [.flat (S.flat p) (Ends.Model.based_append D).1, .shared (S.shared p a D)]) (S.shared · a D) rfl
    (Nat.mul_pos (by decide) S.spans) e
theorem shared_ends (p : M.packed) {L W} (a : batch.admits L) (D : Dated (ends.data ++ batch.layout L) W) : Shared ends L W :=
  D.imp fun _ => .imp_left (S.shared p a)
instance : Stands ends.row position 40 := ⟨rfl, by
  have := S.spans; rw [position_eq]; show M.spans * (32 * 1) = 32 * M.spans - 1 + 1; omega⟩
instance : Fit ends where
  toSeats := inferInstanceAs (Seats batch)
  cardAxes := [card]
  rowAxes := position
  grouped := rfl
  rowListed := have x : Listed [(batch.slot, [slot]), (batch.card, [card]), (ends.row, position)] _ _ := inferInstance
    ⟨x.vars, ⟨x.names.sub.trans (List.Sublist.map _ (by decide +kernel)), x.names.bare⟩, x.size⟩
  terms := S.nearly
  cards := S.cards
  rows := Nat.mul_pos (by decide) S.spans
  byCard := ⟨rfl, mul_one _, mul_one whole.blocks, by
    simp only [embeddingLines, cutLines, List.extract, List.drop, List.take, volume_cons, volume_nil, axis, mul_one]
    exact Nat.div_mul_cancel (largestDivisor_dvd (n := whole.entries) four_pos), rfl⟩
  patterns := rfl
  clear := rfl
  probes := rfl
  spare := rfl
  channels := Stands.size (v := M.frame.d)
  cuts := S.sizes.cuts
  cut := rfl
  verdictBits _ := rfl
  lines := rfl
  plain := ⟨rfl, rfl, rfl⟩
  head := ⟨rfl, rfl, S.sizes.2.2.2.1.2.2⟩
  guarded q := let x := S.sizes.2.2.2.2.2.2 q; ⟨x.1, x.2.2.2.1.1, x.2.2.2.2.2.2⟩
end Readable.Direct.Dy
