-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same under further settings. -/
import Consts.Own
open KL KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Says KL.Says.Further Readable Readable.Roll
namespace Consts
variable (X : Further) (D : Ends.Model) (Y : Honesty) (q : Ends.Terms) (n : ℕ)
structure Told (b : Branch) (promised : Spec.Rules) (own : List (ℕ × List ℕ)) (verdicts : ℕ) : Prop where
  ok : X.toTelling.ok D b
  apart : X.apart D X.place b
  spare : promised.only (X.spare D X.place) ∧ 2 ^ (X.bits fun _ => false).length ≤ verdicts
  own : ownInside q own ((X.on D X.place b).rules ++ promised)
abbrev ToldFlat := Told X D q D.branch (D.worked.honest Y.toHonest).promised
abbrev ToldBehind := Told X D q (Behind.onto D (Behind.ints D n) (Behind.twofold D D.branch)) (Behind.honestly D (Behind.ints D n) ((Behind.slack D).worked.honest Y.toHonest)).promised
structure Behinds (large : List String) : Prop where
  ok : Behind.ok D (Behind.ints D n) (Behind.twofold D D.branch)
  lean : Behind.ok D (Behind.ints D n) (Behind.twofold D (Maps.lean large D.branch))
  parts : (D.heats = 0 ∧ Behind.parts D) ∧ (request (filler q).1 (filler q).2).Valid q ∧ D.spans ≤ D.toBatch.longest
  eased : Behind.leaves D (Behind.ints D n) ⟨Behind.twofold D D.branch, [], [], {}, [], []⟩ (Y.promised D.toBatch) {} ∧ Behind.halved (Behind.slack D.worked) (Y.promised D.toBatch)
def unfiled : Filed := ⟨.empty, 0, 0, [], [], true, 2, 0⟩
def quiet : Further :=
  { thresholds := [none], counts := [none], shown := [], policy := none, last := "piece", fixes := {}, expressions := [], tokens := "", steps := unfiled, tells := true
    names := ["probe_0", "unclear", "saturated", "pattern_0_prompt", "pattern_0_output", "pattern_1_prompt", "pattern_1_output"].zipIdx }
def classified : Further := let bits := ["bit_0", "bit_1", "bit_2", "bit_3", "bit_4", "bit_5", "bit_6", "bit_7"]
  { quiet with shown := bits, last := "bit_8", names := bits.zipIdx, top := 8, classes := true }
variable {X D Y q n}
theorem Told.filed {b p o v} (h : Told X D q b p o v) (steps) : Told { X with steps } D q b p o v := ⟨h.1, h.2, h.3, h.4⟩
namespace Fine
variable {S G base M A most} (h : Fine S G base A most M) {U : Papers} (E : List Bridge.Entry) (k : Meets S G base M U.terms U.slots U.spans (2 ^ U.terms.bits)) (one : U.spans ≤ 1)
include h k one
theorem told_flat (t : ToldFlat X (M.at (flat U.terms U.slots U.spans) U.terms.toManner) (honesty S) U.terms U.part.own U.verdicts) :
    let L := lineup S E; let D := M.at (unshared U L) U.terms.toManner; let I := flatJob U L M (honesty S); let J := I.told U X D
    X.toTelling.ok D I.b ∧ Spare U X I D ∧ (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms U.part.own (J.b.rules ++ J.H.promised) := by
  have z := k.1.2.2.1.2.2; rw [if_pos one] at z; rw [← h.unshared_eq U E] at t z; cases h.model
  exact ⟨t.ok, ⟨⟨t.apart, t.spare.1⟩, t.spare.2⟩, fun _ => (Direct.coherent_ten h.ok (.of_ok z) default).mono (List.append_subset.2 ⟨List.subset_append_left .., List.nil_subset _⟩), t.own⟩
theorem told_behind (t : let B := flat U.terms U.slots U.spans; let D := M.at B U.terms.toManner
      ToldBehind X D (honesty S) U.terms n U.part.own U.verdicts ∧ Behinds D (honesty S) U.terms n ((Lineup.ten S).large B)) :
    let L := lineup S E; let D := M.at (unshared U L) U.terms.toManner; let I := behindJob U L M (honesty S) n; let J := I.told U X D
    (X.toTelling.ok D I.b ∧ Spare U X I D ∧ (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms U.part.own (J.b.rules ++ J.H.promised)) ∧
    (Behind.ok D (Behind.ints D n) (Behind.twofold D D.branch) ∧ D.heats = 0 ∧ Behind.parts D) ∧ Eased U L M (honesty S) n ∧ behindOk U L n := by
  have z := k.1.2.2.1.2.2; rw [if_pos one] at z; rw [← h.unshared_eq U E] at t z; cases h.model; obtain ⟨t, b⟩ := t
  exact ⟨⟨t.ok, ⟨⟨t.apart, t.spare.1⟩, t.spare.2⟩, fun _ => (Direct.coherent_ten_behind h.ok (.of_ok z) _ default).mono (List.append_subset.2 ⟨List.subset_append_left .., List.nil_subset _⟩), t.own⟩,
    ⟨b.ok, b.parts.1⟩, ⟨⟨b.parts.2.1, List.cons_ne_nil _ _, b.parts.2.2⟩, b.eased⟩, decide_eq_true (List.forall_mem_singleton.2 ⟨b.lean, b.parts.1⟩)⟩
end Fine
end Consts
