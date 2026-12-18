-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Small steps for a stage with advice. -/
import Floats.Close
import Floats.Join
import Direct.StageFold
import Direct.StageBare
noncomputable section
namespace Readable.Direct
open Stand List Sumcheck
variable [Setting] {γ γ' : Ghost} {w w' : All} {x : Stage.V}
theorem Within.bits [Unclassed] (h : Within x γ w) (fine : γ.Fine w) {t} (m : t ∈ x.tables) (clean : t.toTable.Clean γ.θ) (l) : Bit (γ.θ t.toTable.id l) := by
  have e := h.laid.2.1.switch_mem (X := x.decoded γ w) (θ := γ.ref) (mem_map_of_mem m)
  rw [← h.switch, h.laid.2.2.1] at e
  replace e := (congrArg (KL.clip _) e).trans ((KL.clip_clip ..).trans e.symm)
  obtain ⟨-, -, -, p, q, u, v⟩ := h.laid.2.1.each _ (mem_map_of_mem m); have := Nat.mul_pos u v; have cards := fine.low.o.state.2.1
  by_cases k : KL.In l (t.slab.shape cardCount); swap; · exact .inl ((congrFun e l).symm.trans (if_neg k))
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨f, _ | ⟨g, ⟨⟩⟩⟩⟩⟩⟩ := k; rename_i n j1 i row lane
  have := (clean j1 (Nat.lt_of_le_pred p b) _ ((Nat.div_lt_iff_lt_mul v).2 (Nat.lt_of_le_pred this f)) i (Nat.lt_of_le_pred q c) n (by omega) lane
    (by omega)).1 _ (Nat.mod_lt row v)
  rw [← Nat.div_add_mod row t.slab.rows]; exact this
theorem RolledUp.later {f} (h : RolledUp x f γ w) (fine : γ.Fine w) (g : γ.Later w γ' w') (onU : w'.1.onU = w.1.onU)
    (rows : w'.1.Open {id | id ≺ γ'.base ∨ id = x.Y.id ∧ x.plain = none}) : RolledUp x f γ' w' := by
  obtain ⟨before, a, b, d, e, k, y, m, stage⟩ := h.fold
  have u := fine.onU; rw [m] at u; obtain ⟨_, _, u⟩ := u
  refine ⟨(h.toWithin.later fine g.low ⟨g.same.1, g.same.2.1, g.same.2.2.1⟩).1,
    ⟨g.riders.1.trans before, a, b, d, e, k, y, onU ▸ m, g.riders.2.2.2 ▸ stage⟩, rows, ?_⟩
  rw [g.same.2.1, g.same.2.2.2, g.low.keeps.at (before ▸ u.u.2.1)]; exact h.pays
theorem _root_.Readable.Page.V.Made.plain {p : Page.V} (h : p.Made) : p.table.Plain ∧ p.table.hashed := by
  obtain ⟨_, e⟩ := h.table; rw [e]; exact ⟨⟨rfl, (absurd rfl ·), four_pos, Nat.zero_le _, fun _ => rfl⟩, rfl⟩
def ridden (l : List Ride) (θ : Tabs F) (μ : Meanings) (n _i : ℕ) : Values := l[n]?.elim 0 (·.operand θ μ)
theorem value_riding (l : List Ride) (θ μ) : valueAll (l.map (·.summand)) (ridden l θ μ) = riding l θ μ := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [valueAll, riding, map_cons, length_cons, Finset.sum_range_succ', sum_cons] at *; rw [← ih, add_comm]; rfl
theorem owed_riding {l : List Ride} {left} (e : l.length = left.length) (θ μ) : owedAll (l.map (·.summand)) (ridden l θ μ) left =
    ((l.zip left).map fun q => q.2.owed q.1.summand fun _ => q.1.operand θ μ).sum := by
  induction l generalizing left with
  | nil => rfl
  | cons y l ih =>
    obtain _ | ⟨z, left⟩ := left; · cases e
    simp only [owedAll, map_cons, zip_cons_cons, length_cons, Finset.sum_range_succ', sum_cons] at *; rw [← ih (Nat.succ.inj e), add_comm]; rfl
end Readable.Direct
