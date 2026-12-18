-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The readers' checks. -/
import Gauge.Advice.Steps
import Protocol.Readers
namespace Readable.Advised
variable [Setting] {ω : World}
def reading (holder o : Own) : Own := if 0 < o.number ∧ o.number < Setting.parameters.owns then o else holder
instance : Sem OwnCheck ℕ := ⟨fun ω x n => Viewed x.coin.name.2 ∧ ∀ ω', ω ≤ ω' → ∀ read : Own → Leaf, den ω' read (⟨·.shape, 0, false⟩) → den ω' (x.rest (read <| reading x.holder ·)) n,
  fun le => .imp_right fun h _ l => h _ (le.trans l)⟩
@[denA] theorem den_ownCheck {o i n k c f g} (u : den ω k c) (h : den ω f g) : den ω (OwnCheck.mk o i n k f) (g fun x => ⟨(reading o x).shape, 0, false⟩) :=
  ⟨u.2, fun _ l _ d => h _ l _ _ (den_lam_same fun _ => d _ le_rfl _ _ rfl)⟩
@[denA] theorem den_checkReaders {bits all l} (h : den ω all l) : den ω (checkReaders bits all) (V.test (largest l = 0) (pure ())) := by
  refine den_test fun k => den_reads fun ω le t _ p => den_skip fun own => ?_
  replace own : bits.number = Setting.parameters.owns := (of_decide_eq_true own).1.trans (congrArg (·.owns) p.parameters)
  have each : ∀ x ∈ all, den ω x 0 := by
    clear * - h k le; induction h with
    | nil => nofun
    | cons h _ ih => exact List.forall_mem_cons.2 ⟨(Nat.or_eq_zero_iff.1 k).1 ▸ Sem.mono le h, ih (Nat.or_eq_zero_iff.1 k).2⟩
  have : ∀ c ∈ readersChecks bits all, den ω (checkOwn fun read => arr ; c read) (pure ()) := fun c m => den_checkOwn (v := ⟨[], onNone 0⟩) fun ω l read d => by
    have entry o is : den ω (read o is) 0 := den_leaf (den_app d rfl) _ le_rfl _ _ (den_blank (l := is.map fun _ => 0) (by simp))
    have hold (x : OwnCheck) : den ω (x.hold read) 0 := Graded.upTo fun _ => entry _ _
    refine den_arr (den_onNone ?_)
    simp only [readersChecks, List.mem_append, List.mem_cons, List.mem_map] at m
    obtain ⟨x, m, rfl⟩ | rfl | ⟨x, -, rfl⟩ := m
    · exact den_add (x := 0) (y := 0) (den_mul (hold x) (den_add (entry _ _) (show den ω (ite ..) 0 by split; exacts [den_zero, den_mul (den_pow ⟨rfl, (each x m).1⟩) (entry _ _)])))
        (by rw [own]; exact (each x m).2 _ l _ d)
    · exact den_sub (total_le (List.forall_mem_map.2 fun x _ => hold x)) den_exNat
    · exact den_sub (den_mul (hold x) (entry _ _)) (entry _ _)
  generalize readersChecks bits all = cs at this
  induction cs with
  | nil => exact den_pure rfl
  | cons c cs ih => exact den_bind (M := P) (g := fun _ => pure ()) (this c (.head _)) fun _ l _ _ _ => Sem.mono l (ih fun c m => this c (.tail _ m))
end Readable.Advised
