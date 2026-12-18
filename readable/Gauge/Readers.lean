-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The readers' checks. -/
import Gauge.Steps
import Protocol.Readers
namespace Readable.Gauge
variable [Setting] {ω : World}
def reading (holder o : Own) : Own := if 0 < o.number ∧ o.number < Setting.parameters.owns then o else holder
instance : Sem OwnCheck ℕ := ⟨fun ω x n => ∀ ω', ω ≤ ω' → ∀ read : Own → Leaf, den ω' read (⟨·.shape, 0⟩) → den ω' (x.rest (read <| reading x.holder ·)) n,
  fun le h _ l => h _ (le.trans l)⟩
@[denG] theorem den_ownCheck {o i n k f g} (h : den ω f g) : den ω (OwnCheck.mk o i n k f) (g fun x => ⟨(reading o x).shape, 0⟩) :=
  fun _ l _ d => h _ l _ _ (den_lam_same fun _ => d _ le_rfl _ _ rfl)
@[denG] theorem den_checkReaders {bits all l} (h : den ω all l) : den ω (checkReaders bits all) (V.upTo 1 (largest l) >>= fun _ => pure ()) := by
  intro ω' le s e _ _ m u
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u
  refine (?_ : den ω (checkReaders bits all) (pure ())) _ le _ _ _ _ m rfl
  refine den_reads fun ω le t _ p => ?_
  show den ω (require (decide (_ = t.owns ∧ _)) _ >>= _) _
  rw [p.parameters]
  by_cases own : bits.number = Setting.parameters.owns; swap; · rw [decide_eq_false (own ·.1)]; exact fun _ _ _ _ _ _ _ _ => show _ ∉ tests by decide
  have each : ∀ x ∈ all, den ω x 1 := by
    clear * - h k le; induction h with
    | nil => nofun
    | cons h _ ih => exact List.forall_mem_cons.2 ⟨fun _ l _ d => Graded.mono (h _ (le.trans l) _ d) le_rfl (le_of_max_le_left k), ih (le_of_max_le_right k)⟩
  have : ∀ c ∈ readersChecks bits all, den ω (checkOwn fun read => arr ; c read) (pure ()) := fun c m => den_checkOwn (v := ⟨[], onNone 1⟩) fun ω l read d => by
    have entry o is : den ω (read o is) 0 := den_leaf (den_app d rfl) _ le_rfl _ _ (den_blank (l := is.map fun _ => 0) (by simp))
    have hold (x : OwnCheck) : den ω (x.hold read) 0 := Graded.upTo fun _ => entry _ _
    refine den_arr (den_onNone ?_)
    simp only [readersChecks, List.mem_append, List.mem_cons, List.mem_map] at m
    obtain ⟨x, m, rfl⟩ | rfl | ⟨x, -, rfl⟩ := m
    · exact den_add (den_mul (hold x) (den_add (entry _ _) (show den ω (ite ..) 0 by split; exacts [den_zero, den_mul den_pow (entry _ _)]))) (by rw [own]; exact each x m _ l _ d)
    · exact Graded.mono (den_sub (total_le (List.forall_mem_map.2 fun x _ => hold x)) den_exNat) le_rfl (by decide)
    · exact Graded.mono (den_sub (den_mul (hold x) (entry _ _)) (entry _ _)) le_rfl (by decide)
  refine den_skip ?_
  generalize readersChecks bits all = cs at this
  induction cs with
  | nil => exact den_pure rfl
  | cons c cs ih => exact den_bind (M := P) (g := fun _ => pure ()) (this c (.head _)) fun _ l _ _ _ => Sem.mono l (ih fun c m => this c (.tail _ m))
end Readable.Gauge
