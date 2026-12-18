-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeShared.lean: the third debt at every layout. -/
import KL.BridgePackedBack
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
variable (T : Papers) (L : Setup)
abbrev sharedBack := packedBack T L
/-- Requests have room at their numbers. -/
def roomy (m : (layouts T).Mode) (texts : List (List ℕ × List ℕ)) : Prop := (packedBatch T).places (starts T m.1) T.terms texts
/-- By branch, the verdict at each number. -/
noncomputable def verdicts (m : (layouts T).Mode) := (saids T L).map (· (starts T m.1))
theorem shared_total {P once batch} (c : sharedFaults T L once batch = []) (c' : sharedBack T L P once batch = []) :
    let S := T.packed (pairMeaning T L)
    (∃ m : (layouts T).Mode, ∀ w prompt reply, (pairMeaning T L).claim w prompt reply → roomy T m [(prompt, reply)]) ∧ S.Settled ∧ ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧
      (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ roomy T mode (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (verdicts T L mode)[L.branch x.1.1]?, W.verdict mode x = said (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) := by
  unfold verdicts
  exact ⟨(packed_room T L (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1).2, (packed_total T L c c').imp_right fun h x => (h x).imp fun W => .imp_right (.imp_right fun h m x => let ⟨q, a, b⟩ := h m x; ⟨_, by rw [List.getElem?_map, Option.mem_def.1 a]; rfl, b⟩)⟩
end KL.Bridge
