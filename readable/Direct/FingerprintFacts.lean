-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What is known of a fingerprint between its steps. -/
import Direct.BinaryState
import Direct.FingerprintLuck
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting] (μ : Meanings) (Ω : Hashes) (θ : Tabs F) (b : Binary.V) (q : QueryState.V) (o : Oracles.V) (s : State)
local notation "c" => Setting.parameters.cards
/-- Pair number k of a place; 0 beyond the table's rows. -/
def Direct.Hashes.pair (t : Hashed) (card j1 a j2 k : ℕ) : E := if k < t.rows / 2 then Ω t card j1 a (t.rows / 2 * j2 + k) else 0
/-- The word that a pair of rows is held to: its own, or that of a source at the picked place. -/
def Printed.V.target (t : Printed.V) (card j1 a j2 k : ℕ) : E :=
  if t.queried.isEmpty then Ω.pair (Table.asHashed.V t.toTable) card j1 a j2 k else (t.queried.map fun x =>
    let u := x.1.table.toTable; let sides := x.2.shape[0]! / x.1.count; let side := card / (c / sides)
    ∑ d ∈ range x.1.count, if t.toTable.A * j1 + a = x.1.first + d then ∑ i1 ∈ range u.J1, ∑ e ∈ range u.A, ∑ i2 ∈ range u.J2,
      parities x.2.entry [x.1.count * side + d, digits.V [(side, sides), (i1, u.J1), (e, u.A), (i2, u.J2)]] *
        Ω.pair (Table.asHashed.V u) card i1 e i2 k else 0).sum
def Printed.V.Agrees (t : Printed.V) : Prop := ∀ card < c, ∀ j1 < t.slab.J1, ∀ a < t.slab.A, ∀ j2 < t.slab.J2, ∀ k < t.slab.rows / 2,
  spell 64 (t.slab.pair θ card j1 a j2 k) = t.target Ω card j1 a j2 k
def QueryState.V.picksOf (d : Queried.V) : LeafV := (q.queries[d.stage]!.picks.lookup d.table.toTable.id).get!
namespace Fingerprint.V
variable (f : Fingerprint.V)
def Of (printed : List (Table.V × List Queried.V)) : Prop :=
  f.tables.map (fun t => (t.toTable, t.queried)) = printed.map fun x => (x.1, x.2.map fun d => (d, q.picksOf d))
def coinsE : Factors (ℕ → E) := f.coins.map fun b n => spell 128 (b [·, n])
/-- The sum over the words. -/
def aim : E := printOf f.tables (·.slab) c (·.target Ω) f.coinsE
/-- Sizes fit, and roots hold the words. -/
structure Formed (hashed : List Hashed) (plainly : Prop := True) : Prop where
  (sized : f.Sized plainly) (bits : f.coins.All fun b => ∀ l, IsBit (b l))
  plain : plainly → ∀ t ∈ f.tables, t.toTable.coded = [] ∧ ∀ x ∈ t.queried, x.1.table.toTable.coded = []
  held : ∀ t ∈ f.tables, 2 ∣ t.slab.rows ∧ if t.queried.isEmpty then let u := Table.asHashed.V t.toTable; u ∈ hashed ∧ 2 ∣ u.rows ∧ u.rows ≤ t.slab.rows else
    t.slab.J2 = 1 ∧ ∀ x ∈ t.queried,
    let u := Table.asHashed.V x.1.table.toTable
    u ∈ hashed ∧ 2 ∣ u.rows ∧ u.rows ≤ t.slab.rows ∧ x.1.first + x.1.count ≤ Table.places.V t.toTable ∧ x.2.shape[0]! / x.1.count ∣ c
/-- The luck of step 1. -/
def Tells : Prop := printE f.slabs c f.coins θ = f.aim Ω → ∀ t ∈ f.tables, t.Agrees Ω θ
def Drawn (plainly : Prop := True) : Prop := f.Formed b.hashed plainly ∧ f.Tells Ω θ
/-- After step 2. -/
structure Roomed : Prop where
  (reads : f.Reads) (even : Even f.N.key ∧ Even f.parities.key ∧ Even f.halves.key) (shape : f.halves.shape = [c, 128 / c, 1]) (narrow : f.width ≤ 126)
def Placed : Prop := f.Roomed ∧ ∃ z ∈ o.bounded, z.numbers = f.halves ∧ z.width = f.width
/-- What step 4 adds, but for its factor. -/
def gap : E := spell 128 (f.parities.numbered μ 0) - f.aim Ω
def Fixed : Prop := (s.Fixed f.N.key ∧ s.Fixed f.parities.key ∧ s.Fixed f.halves.key) ∧ f.scale.shape = [2]
/-- The luck of the point and of the scale. -/
def Points : Prop := PointTells 6 384 (f.N.at μ 1 [·, ·]) (trueN f.slabs c f.coins θ) (f.point [0]) (f.point [1]) ∧
  (b.worth μ Ω (·.value) + Bin.ext f.scale.entry [] * f.gap μ Ω = 0 → b.worth μ Ω (·.value) = 0 ∧ f.gap μ Ω = 0)
def Pointed : Prop := f.Fixed s ∧ f.Points μ Ω θ b
/-- The state after step 4. -/
structure Weighed (b' : Binary.V) : Prop where
  same : b' = { b with terms := b'.terms, parities := b.parities ++ [(f.parities, f.scale)], done := b'.done }
  terms : ∀ x ∈ b'.terms, x ∈ b.terms ∨ x.1 ∈ b.hashed ∧ x.2.Linear x.1
  worth : ∀ Ω, termsWorth Ω b'.terms = termsWorth Ω b.terms - Bin.ext f.scale.entry [] * f.aim Ω

variable {μ Ω θ b o s f} {μ' : Meanings} {Ω' : Hashes} {b' : Binary.V} {s' : State} {plainly : Prop}
theorem Formed.mono {l l'} (h : f.Formed l plainly) (sub : l ⊆ l') : f.Formed l' plainly := { h with
  held t m := (h.held t m).imp_right fun g => by
    split_ifs at g ⊢; exacts [g.imp_left (sub ·), g.imp_right fun g x m => (g x m).imp_left (sub ·)] }
theorem Formed.target (h : f.Formed b.hashed plainly) (later : b.Later Ω b' Ω') : ∀ t ∈ f.tables, t.target Ω' = t.target Ω := fun t m => by
  have := (h.held t m).2
  funext card j1 a j2 k
  unfold Printed.V.target Hashes.pair
  split_ifs at this with e
  · rw [if_pos e, if_pos e, (later _ this.1).2]
  · rw [if_neg e, if_neg e]
    exact congrArg _ (List.map_congr_left fun x m => by dsimp only; rw [(later _ (this.2 x m).1).2])
theorem Drawn.later (h : f.Drawn Ω θ b plainly) (later : b.Later Ω b' Ω') : f.Drawn Ω' θ b' plainly :=
  ⟨h.1.mono fun t m => (later t m).1, fun e t m => by
    unfold Printed.V.Agrees; rw [h.1.target later t m]
    exact h.2 (e.trans (congrArg List.sum (List.map_congr_left fun t m => by dsimp only; rw [h.1.target later t m]))) t m⟩
theorem Pointed.stable (h : f.Pointed μ Ω θ b s) (room : f.Roomed) (ok : b.Shaped s)
    (g : ∀ key, Even key → s.Fixed key → s'.Fixed key ∧ μ' key = μ key) : f.Pointed μ' Ω θ b s' := by
  obtain ⟨⟨⟨a, d, e⟩, two⟩, luck⟩ := h; obtain ⟨a', d', e'⟩ := room.even
  refine ⟨⟨⟨(g _ a' a).1, (g _ d' d).1, (g _ e' e).1⟩, two⟩, ?_⟩
  unfold Points gap SecretV.numbered SecretV.at at *
  rwa [(g _ a' a).2, (g _ d' d).2, (ok.congr fun k u v => (g k u v).2).1]
theorem Weighed.worth_eq (h : f.Weighed b b') (μ Ω W) : b'.worth μ Ω W = b.worth μ Ω W + Bin.ext f.scale.entry [] * f.gap μ Ω := by
  rw [h.same]; simp only [Binary.V.worth, Binary.V.onBits, h.worth, gap, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; ring
theorem Weighed.bits {all} (h : f.Weighed b b') : b'.Bits μ all ↔ b.Bits μ all ∧ ∀ j < 128, IsBit (f.parities.numbered μ 0 j) := by
  rw [h.same]; simp only [Binary.V.Bits, List.forall_mem_append, List.forall_mem_singleton, and_right_comm]
theorem Weighed.shaped (h : f.Weighed b b') (ok : b.Shaped s) (room : f.Roomed) (fixed : f.Fixed s) : b'.Shaped s := by
  rw [h.same]
  exact { ok with terms x m := (h.terms x m).elim (ok.terms x) id
                  parities := List.forall_mem_append.2 ⟨ok.parities, List.forall_mem_singleton.2 ⟨room.reads.2.1, room.even.2.1, fixed.1.2.1, fixed.2⟩⟩ }
theorem Weighed.fine (h : f.Weighed b b') (ok : b.Fine Ω s) (room : f.Roomed) (fixed : f.Fixed s) : b'.Fine Ω s ∧ b.Later Ω b' Ω :=
  ⟨⟨h.shaped ok.toShaped room fixed, by rw [h.same]; exact ok.laid, by rw [h.same]; exact ok.good⟩, by rw [h.same]; exact fun _ m => ⟨m, rfl⟩⟩
/-- Tables that agree with their words give the sum over the words. -/
theorem aim_of_agrees (h : ∀ t ∈ f.tables, t.Agrees Ω θ) : printE f.slabs c f.coins θ = f.aim Ω := by
  rw [printE, print, slabs, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t m => ?_)
  simp only [Function.comp_apply, Slab.print, coinsE]
  refine sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => sum_congr rfl fun _ e => sum_congr rfl fun _ g => ?_
  simp only [mem_range] at a b d e g
  rw [h t m _ a _ b _ d _ e _ g]
/-- **Steps 1 to 4.** -/
theorem agrees [Decoding] (drawn : f.Drawn Ω θ b plainly) (placed : f.Placed o) (pointed : f.Pointed μ Ω θ b s) (weighed : f.Weighed b b') (dvd : c ∣ 128)
    (owes : o.Owes μ s) (tested : f.Tested μ θ) (debts : b'.Debts μ Ω) :
    b.Debts μ Ω ∧ ((∀ t ∈ f.slabs, t.Bits c θ) → ∀ t ∈ f.tables, t.Agrees Ω θ) := by
  obtain ⟨room, z, m, numbers, wide⟩ := placed
  obtain ⟨zero, gap⟩ := pointed.2.2 (weighed.worth_eq .. ▸ debts.1)
  obtain ⟨old, odd⟩ := weighed.bits.1 debts.2
  refine ⟨⟨zero, old⟩, fun bits => drawn.2 ((tested.spell drawn.1.bits bits room.narrow pointed.2.1 odd fun j hj => ?_).symm.trans (sub_eq_zero.1 gap))⟩
  have : j < c * (128 / c) := by rwa [Nat.mul_div_cancel' dvd]
  obtain ⟨n, lo, hi, e⟩ := owes.bounded z m (numbers ▸ pointed.1.1.2.2) [j / (128 / c), j % (128 / c), 0] (by
    rw [numbers, room.shape]
    exact .cons (Nat.div_lt_of_lt_mul (mul_comm c _ ▸ this)) (.cons (Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by simp [e] at this)) (.cons one_pos .nil)))
  rw [wide] at lo hi
  refine ⟨n, abs_le.2 ⟨lo, ?_⟩, numbers ▸ e⟩
  rcases e : f.width with _ | w <;> simp [e, pow_succ] at hi ⊢ <;> omega
end Fingerprint.V
namespace Direct
def printedOf (tables : List Placed.V) (copies : List Copy.V) : List (Table.V × List Queried.V) := tables.filterMap fun t =>
  (copies.find? (·.pieces.id = t.toTable.id)).elim (if t.toTable.hashed then some (t.toTable, []) else none)
    fun x => if x.source.isNone then some (x.whole, x.queried) else none
end Direct
end Readable
