-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Housed
import Sets.Hidden128K.Facts
/- The checks on the class's layout, at any key with the published entries. -/
open KL KL.Bridge KL.Ends KL.Klv KL.Menu Consts Consts.Class
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem checks {T : Papers} {L : Bridge.Setup} {more} (door : T.part.door.lets True) (e : L.lineup = .menu P D) (laid : L.toLayout = ⟨[], [filed.map (·.1) ++ more]⟩)
    (other : ∀ y ∈ more, y.n.kind ≠ .weight ∧ ∀ t ∈ y.body, ∃ f ∈ t.fs, f.1 = .leaf guardWts) (shape : T.pair.shape = [268435455, 3151]) (ends : Ended (unshared T L) T.terms.toManner)
    (rows : (if P.reach.long then T.terms.rows else 1024) ≤ P.rows) : Cards.shapeFaults T L = [] ∧ Cards.roomFaults T L = [] ∧ Cards.estates T L = [] ∧ (Formed T L → pairBlank T L = []) ∧ L.empty 0 = [] ∧
      ((L.laid.headD []).find? (·.n = ⟨.weight, 0, "model/gain"⟩)).any fun x => List.Forall₂ (· ≤ ·) [0] (x.axes.map (·.top)) ∧ ontoBy T.part.door T.pair.modulus T.pair.shape [x] [] 0 [] = [] :=
  ⟨by simp only [Cards.shapeFaults, e, Door.spares_open door, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, chosen]; exact ⟨⟨⟨fulfilled, aloof, rows⟩, fun _ => differ.1, differ.2⟩, trivial⟩,
    Housed.checks (by rw [narrow_once, bodyOnce_eq, laws_eq, gated_eq, ungated_eq]; exact housed) door e laid other shape ⟨once_eq ends, once_data _ _⟩
      (fun h => ⟨reach.within_axes h, shapes_lie h⟩) ⟨line_eq, line_ok⟩ ⟨ok, aloof, served, by kern⟩⟩
end Hidden128
