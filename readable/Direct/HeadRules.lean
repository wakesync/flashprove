-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of the head, sorted as the text has them, and the values of its inputs. -/
import Direct.Tells
import Direct.HeadFit
import KL.ModelPacked
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL KL.Spec Model Finset Function
open Ends.Model (cell power)
variable (E : Ends.Model) (j : ℕ)
def leadEx : Spec.Ex := E.noiseValue j - E.untied j (E.there * E.ownNoise j)
def toldParts : List (String × ℕ × Spec.Ex) := [("G", 0, E.near j + E.pad j), ("K", 0, E.sign j 1 + E.sign j 3),
  ("token", 1, E.picked j (E.token - E.asked)), ("next", 1, E.picked j (E.next - E.closing * E.next)), ("judged", 1,
    E.sign j 0 + E.sign j 1),
  ("end", 1, E.sign j 2), ("D", 2, leadEx E j), ("closing", 1, E.picked j E.sixth)]
def toldBy (q : String × ℕ × Spec.Ex) : Spec.Ex :=
  E.told j q.1 ([Spec.Ix.on [E.row], .on [E.word]].take q.2.1) q.2.2 (if q.2.1 = 0 then .sum E.row else id)
/-- A turn's rules but for those on a client's arrays (E.telling j). -/
def turnCore : Rules := { E.turnRules j with zero := (E.turnRules j).zero.take 6 ++ (E.turnGuard j).zero.take 2 }
/-- What report lays and asks: the rules of the verdict but for its own table. -/
def reportRules : Rules := .all [
  Ends.Model.lay (E.rowCell "safeguard/hits" 40 [.on [E.which]]) (E.hitBits + 1)
    (E.byKind E.hitting (fun k => Ends.Model.led k.2 (E.windowed k.1) E.probing (E.figures 0)) + power E.hitBits),
  Ends.Model.lay (E.rowCell "safeguard/clear" 40) 96 (E.bowed E.clearBend (E.logit (.num E.clear)) + power 95),
  Ends.Model.lay (E.rowCell "safeguard/answer" 40) 97
    (E.sooner (E.chosen + power 95 - power E.low * ((E.rowCell "safeguard/clear" 40).number E.low (96 - E.low) + 1)) + power 96),
  Ends.Model.lay (E.rowCell "safeguard/named" 40) (Nat.clog 2 E.vocabulary) (.num (E.vocabulary - 1) - E.next), E.rankRules]
theorem Covers.of_perm {g : List Axes} {A} (n : A.Nodup) (p : g.flatten.Perm A) : Covers g A :=
  ⟨p.nodup_iff.2 n, p.subset, fun _ m _ => p.mem_iff.2 m⟩
theorem Dict.Valid.axes {D : Dict} (V : D.Valid) : Proper D.axes := ⟨V.nodup, V.bare, fun v m => by
  obtain ⟨q, a, b⟩ := List.mem_flatMap.1 m
  exact Nat.pos_of_dvd_of_pos (List.dvd_prod (List.mem_map_of_mem b)) ((V.size q a).symm ▸ Nat.succ_pos _ :
    0 < Readable.volume q.2)⟩
theorem Dict.Valid.reorder {D E : Dict} (V : E.Valid) (p : D.Perm E) : D.Valid :=
    ⟨(p.map _).nodup_iff.2 V.vars, (p.flatMap_right _).nodup_iff.2 V.nodup,
  fun a m => V.bare a ((p.flatMap_right _).mem_iff.1 m), fun q m => V.size q (p.mem_iff.1 m)⟩
theorem sums_iff {D : Dict} {u v A B} {f : Place → F} {g} (V : Dict.Valid ((u, A) :: (v, B) :: D))
    (h : ∀ η e, Match ((u, A) :: (v, B) :: D) η e → f η = g e) :
    (∀ η, InRange η → sumOn (A ++ B) f η = 0) ↔ ∀ e, Ok e → Spec.prime ∣ summed [u, v] g e :=
      V.tail.tail.forall_iff fun η e m => by
  rw [show A ++ B = Dict.axes [(u, A), (v, B)] by simp [Dict.axes], m.sumOn (E := [(u, A), (v, B)]) V h]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).trans (by rw [prime_val]; rfl)
section
variable [Setting] [Booked] [M : Outline] [X : EndsFit E] [Y : Mannered] {E j} {x : Both} {a : Tensor.V} {z : Spec.Ex}
theorem telling_eq : E.telling j = (toldParts E j).map (toldBy E j) := by
  simp only [Ends.Model.telling, X.facts.1.2, if_false, Ends.Model.turnRules, Ends.Model.dealt, X.facts.2.1.2.1, if_true]; rfl
theorem head_iff : (E.headRules j).Hold x.W ∧ (E.headGuard j).Hold x.W ↔ (turnCore E j).Hold x.W ∧
    ∀ z ∈ E.telling j, x.Zero z := by
  have split (l : List Spec.Ex) (n) : (∀ z ∈ l, x.Zero z) ↔ (∀ z ∈ l.take n, x.Zero z) ∧ ∀ z ∈ l.drop n, x.Zero z := by
    rw [← List.forall_mem_append, List.take_append_drop]
  simp only [Ends.Model.headRules, Ends.Model.headGuard, Ends.Model.bentRules, X.facts.2.1.2.1, X.straight, if_true,
    Bool.false_eq_true, if_false,
    x.hold_iff, turnCore, Ends.Model.telling, X.facts.1.2, List.forall_mem_append]
  rw [split (E.turnRules j).zero 6, split (E.turnGuard j).zero 2]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, _⟩ => ⟨⟨⟨a, d⟩, c⟩, b, e⟩, fun ⟨⟨⟨a, d⟩, c⟩, b, e⟩ => ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, nofun, nofun⟩⟩
theorem verdictRules_iff : E.verdictRules.Hold x.W ↔ (reportRules E).Hold x.W ∧
    (Ends.Model.lay (E.rowCell "safeguard/verdict" 40 [.on [E.flag]]) (E.verdictBits + 1)
      (E.excess + power E.verdictBits)).Hold x.W := by
  have b : E.test.bounds = [] := by rw [X.test]
  have n : Rules.Hold {} x.W := fun _ _ => ⟨nofun, nofun, nofun⟩
  simp only [Ends.Model.verdictRules, reportRules, hold_all, List.forall_mem_cons, X.straight, b, Bool.false_eq_true, if_false, n]
  simp; tauto
theorem headTabs_eq : E.headTabs = (List.range E.turns).map E.margins := by
  simp [Ends.Model.headTabs, Ends.Model.headTab, X.straight, X.facts.2.1.2.1]
theorem high_eq : E.high = E.width - E.low := by simp [Ends.Model.high, X.facts.2.1.2.1]
omit Y
variable [Lined] [Z : Topped E]
theorem is_there {y : Atom.V} {p : ℕ → Bool} (h : Shows y headAxes fun η => if p (index headAxes η) then 1 else 0) (D :
    Based E.data x.W)
    (s : ∀ i < E.lines, p i ↔ i < E.vocabulary) :
    Is x [(E.word, headAxes)] y (E.there.val x.W) := .shows h fun η e m => by
  obtain ⟨-, a, b, c, d, -⟩ := X.cuts.2; have : 0 < E.lines := d ▸ by positivity
  have lt : e E.word < E.lines := by have := m.ok E.word; simp at this; omega
  simp [Ends.Model.exists_at D lt, ← m.get List.mem_cons_self, s _ lt]
theorem Is.picked (lt : j < E.turns) {y : Atom.V} (p : Shows y ([fewAxis E j] ++ [slot]) fun η =>
      if index [slot] η = (List.range' (E.first j) (fewAxis E j).size).getD (index [fewAxis E j] η) 0 then 1 else 0)
    (h : Is x ((E.word, headAxes) :: rowDict E) a (z.val x.W)) :
    Is x (turnDict E j) (Tensor.summed.V (y * a) [slot]) ((E.picked j z).val x.W) := by
  have := stands_its lt
  refine .sum E.slot (f := (Spec.Ex.tie (shift (E.first j) (E.its j)) (var E.slot) * z).val x.W) (.mul (.shows p fun η e m => ?_)
    (h.mono (by simp [rowDict_eq, seatDict]))) (Dict.valid _)
  have u := m.range (fewAxis E j) ((p.2 0).1.axes.2.2 _ (by simp [p.1]))
  simp [m.get (v := E.its j) (A := [fewAxis E j]) (by simp), m.get List.mem_cons_self, u, shift, Aff.val, var, eq_comm]
/-- One part of a client's check. -/
theorem told_iff (lt : j < E.turns) (flat : E.packed = false) {key d} (le : d ≤ 2) (h : Is x (turnDict E j) a (z.val x.W)) :
    (∀ η, InRange η → sumOn (X.cardAxes ++ [fewAxis E j]) (fun ξ =>
      (x.W ⟨.own, 0, "number"⟩ [Readable.volume X.cardAxes * (E.first j + ξ (fewAxis E j)) + index X.cardAxes ξ] : F) *
        ((if d = 0 then sumOn X.rowAxes (a.val x.θ) else a.val x.θ) ξ - x.W ⟨.own, 0, key⟩ (([X.rowAxes, headAxes].take d).map (index · ξ)))) η = 0) ↔
      x.Zero (toldBy E j (key, d, z)) := by
  have := stands_its lt; have V : (turnDict E j).Valid := Dict.valid _
  simp only [toldBy, Ends.Model.told, flat, Bool.false_eq_true, if_false, Both.Zero,
    show ∀ a : Spec.Ex, .sum E.card (.sum (E.its j) a) = a.sums [E.card, E.its j] from fun _ => rfl, val_sums]
  refine sums_iff (D := [(E.word, headAxes), (E.row, X.rowAxes)])
    (V.reorder (by simp only [turnDict, seatDict]; grind)) fun η e m => ?_
  have s := (Ends.Model.turn_lt (Z.slots.1 ▸ Z.slots.2) X.head.2.2 lt m.ok).2
  have c := m.same _ List.mem_cons_self; have i := m.get (v := E.its j) (A := [fewAxis E j]) (by simp)
  have r := m.get (v := E.row) (A := X.rowAxes) (by simp); have w := m.get (v := E.word) (A := headAxes) (by simp)
  rw [Ex.val_mul, Ends.Model.picked_any s, Ex.val_sub]; push_cast; congr 2
  · simp [Ix.val_on, c, i]
  · split
    · exact Match.sumOn (E := [(E.row, X.rowAxes)]) (D := [(E.word, headAxes), (E.its j, [fewAxis E j]), (E.card, X.cardAxes)])
        (V.reorder (by simp only [turnDict, seatDict]; grind)) (fun η e m => h.2 η e (m.mono (by simp [seatDict]))) (m.mono (by
          simp)) |>
        (congrArg (sumOn · _ η) (List.append_nil _).symm).trans
    · exact h.2 η e (m.mono (by simp [seatDict]))
  · obtain _ | _ | _ | _ := d <;> simp [r, w] at le ⊢
end
variable [Setting] [Booked] [M : Model] {E} [X : Fit E] [Z : Headed E] {x : Both}
theorem lost_eq (v) : E.lost v = 0 := by simp [Ends.Model.lost, Z.used, X.plain]
theorem val_logit (v W e) : (E.logit v).val W e = (E.raw (E.headLine v)).val W e := by
  simp [Ends.Model.logit, lost_eq, Ends.Model.flat, Ends.Model.gaining, X.plain]
theorem val_chosen (W e) : E.chosen.val W e = (E.raw E.ownLine).val W e := by
  simp [Ends.Model.chosen, lost_eq, Ends.Model.flat, Ends.Model.gaining, Ends.Model.bowed, Ends.Model.picking, X.plain]
theorem is_real {y : Atom.V} (h : Shows y headLines fun η => if decide (index headLines η < dims.tokens) then 1 else 0) (D : Based E.data x.W) :
    Is x [(E.word, headLines)] y (E.there.val x.W) := is_there (p := (· < dims.tokens)) h D fun _ _ => by simp [X.vocabulary]
end Readable.Direct
