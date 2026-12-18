-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What batches in integers ask of the settings, up to a chunk. -/
import Direct.BatchDoorText
import Direct.BaseWorld
import Consts.Ten
import Consts.Runs
open KL KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec Readable Readable.Roll
namespace Consts
abbrev honesty (S : Settings) : Honesty := ⟨Ten.honest S, S.logit, Ten.blank S⟩
namespace Fine
variable {S G base M A most} (h : Fine S G base A most M) {U : Papers} (E : List Bridge.Entry) (k : Meets S G base M U.terms U.slots U.spans U.verdicts)
include h
theorem single : Single (lineup S E) M (honesty S) := ⟨h.model ▸ rfl, rfl, rfl⟩
variable (door : U.part.door.lets True) (classes : U.classes = 42)
include k door classes
theorem flatSizes (one : U.spans ≤ 1) : flatSizes U (lineup S E) = [] := by
  simp only [Bridge.flatSizes, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, Door.spares_open door]; exact ⟨⟨classes, (h.whole U E k one).1⟩, trivial⟩
theorem packedSizes (spans : (U.spans = 32 ∨ 64 < U.spans ∧ U.spans ≤ 256) ∧ U.slots % (U.spans * 8) = 0) (lists : U.lists.map (·.2.1) = [false, true] ∧ (U.lists.map (·.1)).Nodup ∧
    ∀ q ∈ U.lists, q.1 ∉ publicOf U.part (listed U.data) ∧ U.part.data.lookup q.1 = some [U.slots - 1, U.spans - 1] ∧ ∀ j < U.spans, q.2.2[j]! = 0) : packedSizes U (lineup S E) = [] := by
  have r : Bridge.reach U (lineup S E) = U.spans := (congrArg (·.spans) (h.unshared_eq U E)).trans (by simp only [flat, reachOf]; split_ifs <;> omega)
  have le := Nat.le_of_dvd k.2.1.1 (Nat.dvd_of_mod_eq_zero spans.2)
  refine Even.need_nil.2 (decide_eq_true ⟨⟨classes, runs_fit U (by omega) (fun q m j x => ((lists.2.2 q m).2.2 j x).trans_le (Nat.zero_le _)) (by omega)⟩, k.2.1.1, spans.2,
    ⟨spans.1.imp_right fun x => .inr ⟨⟨x.1, h.lengthy⟩, x.2⟩, (absurd door ·)⟩, k.2.2.1.2, (h.packed U E k (by omega)).1, lists.1, lists.2.1, fun q m => (lists.2.2 q m).imp (fun a _ => a) (.imp_right fun z j x y => ?_)⟩)
  exact (z j x).trans (if_pos (show j < 32 by omega)).symm
omit door classes
theorem flat_kept (one : U.spans ≤ 1) {own} (cut : Cut (M.at (unshared U (lineup S E)) U.terms.toManner) own) : let J := flatJob U (lineup S E) M (honesty S)
    (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms own (J.b.rules ++ J.H.promised) := by
  have z := k.1.2.2.1; rw [if_pos one, ← h.unshared_eq U E] at z; cases h.model; have o : Ends.Model.ok _ := z.2.2
  exact ⟨fun _ => (Direct.coherent_ten h.ok (.of_ok o) default).mono (List.append_subset.2 ⟨List.subset_append_left .., List.nil_subset _⟩),
    z.1 ▸ ten_inside ⟨o.1.1, o.1.2.2.1, o.1.2.2.2.1⟩ (Nat.eq_zero_of_add_eq_zero_right k.1.1.1.1) cut⟩
theorem packed_kept (many : 1 < U.spans) {own} (cut : Cut (M.at (packedBatch U) U.terms.toManner) own) : let J := packedJob U M (honesty S)
    (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside U.terms own (J.b.rules ++ J.H.promised) := by
  have z := k.1.2.2.1; rw [if_neg many.not_ge] at z; cases h.model; have o : Ends.Model.shares _ := z.2.2
  exact ⟨fun _ => Direct.coherent_ten h.ok (.of_shares o) _, z.1 ▸ ten_inside ⟨o.2.1.1, o.2.1.2.2.1, o.2.1.2.2.2.1⟩ (Nat.eq_zero_of_add_eq_zero_right k.1.1.1.1) cut⟩
end Fine
end Consts
