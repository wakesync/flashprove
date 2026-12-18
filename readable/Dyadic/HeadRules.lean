-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of the head, sorted as the text has them, and the values of its inputs. -/
import Dyadic.Declares
import Dyadic.HeadFit
import KL.ModelPacked
noncomputable section
namespace Readable.Direct.Dy
set_option linter.unusedSectionVars false
open KL KL.Spec Readable.Model Model Finset Function
open Ends.Model (cell power)
variable (E : Ends.Model) (j : ℕ)
def leadEx : Spec.Ex := E.noiseValue j - E.freed j
def toldParts : List (String × ℕ × Spec.Ex) := [("G", 0, E.near j + E.pad j), ("K", 0, E.sign j 1 + E.sign j 3),
  ("token", 1, E.picked j (E.token - E.asked)), ("next", 1, E.picked j (E.next - E.closing * E.next)), ("judged", 1, E.sign j 0 + E.sign j 1),
  ("end", 1, E.sign j 2), ("D", 2, leadEx E j), ("closing", 1, E.picked j E.sixth)]
def toldBy (q : String × ℕ × Spec.Ex) : Spec.Ex :=
  E.told j q.1 ([Spec.Ix.on [E.row], .on [E.word]].take q.2.1) q.2.2 (if q.2.1 = 0 then .sum E.row else id)
def telling : List Spec.Ex := (toldParts E j).map (toldBy E j)
/-- A turn's rules over the prime but for those on a client's arrays. -/
def turnCore : Rules := { zero := (E.scoring j 0).take 3 ++ (E.turnGuard j 100).zero.take 2, bits := [(E.score j, 55), (E.noise j, 15)] }
def leading (U : Bf16.Whole) : Spec.Ex := let at' := Ends.Model.is (Bf16.word 28)
  U.sooner (.upTo 11 (at' <| 17 + ·) * ((U.logitWords "ends/chosen").limbs - (U.logitWords "ends/clear").limbs) - at' 17)
/-- What report lays and asks: the rules of the verdict but for its own table. -/
def reportRules (U : Bf16.Whole) : Rules := let E := U.ends; .all [U.carries "safeguard/windows" 20 U.testing,
  U.signed "safeguard/hits" "safeguard/windows" 20, U.carries "safeguard/lead" 28 (leading U), U.signed "safeguard/answer" "safeguard/lead" 28,
  Ends.Model.lay (E.rowCell "safeguard/named" 40) (Nat.clog 2 E.vocabulary) (.num (E.vocabulary - 1) - E.next), E.ordering, E.forcing]
theorem rules_all {l : List Rules} {W} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, fun h e ok =>
  ⟨List.forall_mem_flatMap.2 fun R m => (h R m e ok).zero, List.forall_mem_flatMap.2 fun R m => (h R m e ok).bits,
    List.forall_mem_flatMap.2 fun R m => (h R m e ok).within⟩⟩
theorem Covers.of_perm {g : List Axes} {A} (n : A.Nodup) (p : g.flatten.Perm A) : Covers g A :=
  ⟨p.nodup_iff.2 n, p.subset, fun _ m _ => p.mem_iff.2 m⟩
theorem Dict.Valid.axes {D : Dict} (V : D.Valid) : Proper D.axes := ⟨V.nodup, V.bare, fun v m => by
  obtain ⟨q, a, b⟩ := List.mem_flatMap.1 m
  exact Nat.pos_of_dvd_of_pos (List.dvd_prod (List.mem_map_of_mem b)) ((V.size q a).symm ▸ Nat.succ_pos _ : 0 < Readable.volume q.2)⟩
theorem Dict.Valid.reorder {D E : Dict} (V : E.Valid) (p : D.Perm E) : D.Valid := ⟨(p.map _).nodup_iff.2 V.vars, (p.flatMap_right _).nodup_iff.2 V.nodup,
  fun a m => V.bare a ((p.flatMap_right _).mem_iff.1 m), fun q m => V.size q (p.mem_iff.1 m)⟩
theorem sums_iff [Setting] {D : Dict} {u v A B} {f : Place → F} {g} (V : Dict.Valid ((u, A) :: (v, B) :: D))
    (h : ∀ η e, Match ((u, A) :: (v, B) :: D) η e → f η = g e) :
    (∀ η, InRange η → Vanishes (sumOn (A ++ B) f η)) ↔ ∀ e, Ok e → Spec.prime ∣ summed [u, v] g e := V.tail.tail.forall_iff fun η e m => by
  rw [show A ++ B = Dict.axes [(u, A), (v, B)] by simp [Dict.axes], m.sumOn (E := [(u, A), (v, B)]) V h]
  exact cast_zero
variable [Setting] [Booked] [M : Bfloat] [X : Fit E] [Y : Mannered] {E j} {x : Both} {a : Tensor.V} {z : Spec.Ex}
theorem high_eq : E.high = 0 := by simp [Ends.Model.high, X.head.2.1]
omit Y
variable [Z : Headed E]
theorem Equals.picked (lt : j < E.turns) {y : Atom.V} (p : Shows y ([fewAxis E j] ++ [slot]) fun η =>
      if index [slot] η = (List.range' (E.first j) (fewAxis E j).size).getD (index [fewAxis E j] η) 0 then 1 else 0)
    {z : Spec.Dy} (h : Equals x ((E.word, headLines) :: rowDict E) a (z.val x.W)) :
    Equals x (turnDict E j) (Tensor.summed.V (y * a) [slot]) (Spec.Dy.val x.W · ⟨E.picked j z.ex, z.point⟩) := by
  have := stands_its lt
  refine (Equals.sum E.slot (.mul (Is.equals (f := (Spec.Ex.tie (shift (E.first j) (E.its j)) (var E.slot)).val x.W) (.shows p fun η e m => ?_))
    (h.mono (by simp [rowDict_eq, seatDict]))) (Dict.valid _)).congr fun _ _ _ => by
      simp only [Dy.val, Ends.Model.picked, Ex.val_sum, Ex.val_mul, Int.cast_sum, Int.cast_mul, sum_div, mul_div_assoc]
  have u := m.range (fewAxis E j) ((p.2 0).1.axes.2.2 _ (by simp [p.1]))
  simp [m.get (v := E.its j) (A := [fewAxis E j]) (by simp), m.get List.mem_cons_self, u, shift, Aff.val, var, eq_comm]
/-- One part of a client's check. -/
theorem told_iff (lt : j < E.turns) (flat : E.packed = false) {key d} (le : d ≤ 2) (h : Is x (turnDict E j) a (z.val x.W)) :
    (∀ η, InRange η → Vanishes (sumOn (X.cardAxes ++ [fewAxis E j]) (fun ξ =>
      (x.W ⟨.own, 0, "number"⟩ [Readable.volume X.cardAxes * (E.first j + ξ (fewAxis E j)) + index X.cardAxes ξ] : F) *
        ((if d = 0 then sumOn X.rowAxes (a.val x.θ) else a.val x.θ) ξ - x.W ⟨.own, 0, key⟩ (([X.rowAxes, headLines].take d).map (index · ξ)))) η)) ↔
      x.Zero (toldBy E j (key, d, z)) := by
  have := stands_its lt; have V : (turnDict E j).Valid := Dict.valid _
  simp only [toldBy, Ends.Model.told, flat, Bool.false_eq_true, if_false, Both.Zero,
    show ∀ a : Spec.Ex, .sum E.card (.sum (E.its j) a) = a.sums [E.card, E.its j] from fun _ => rfl, val_sums]
  refine sums_iff (D := [(E.word, headLines), (E.row, X.rowAxes)])
    (V.reorder (by simp only [turnDict, seatDict]; grind)) fun η e m => ?_
  have s := (Ends.Model.turn_lt (Z.slots.1 ▸ Z.slots.2) X.head.2.2 lt m.ok).2
  have c := m.same _ List.mem_cons_self; have i := m.get (v := E.its j) (A := [fewAxis E j]) (by simp)
  have r := m.get (v := E.row) (A := X.rowAxes) (by simp); have w := m.get (v := E.word) (A := headLines) (by simp)
  rw [Ex.val_mul, Ends.Model.picked_any s, Ex.val_sub]; push_cast; congr 2
  · simp [Ix.val_on, c, i]
  · split
    · exact Match.sumOn (E := [(E.row, X.rowAxes)]) (D := [(E.word, headLines), (E.its j, [fewAxis E j]), (E.card, X.cardAxes)])
        (V.reorder (by simp only [turnDict, seatDict]; grind)) (fun η e m => h.2 η e (m.mono (by simp [seatDict]))) (m.mono (by simp)) |>
        (congrArg (sumOn · _ η) (List.append_nil _).symm).trans
    · exact h.2 η e (m.mono (by simp [seatDict]))
  · obtain _ | _ | _ | _ := d <;> simp [r, w] at le ⊢
end Readable.Direct.Dy
