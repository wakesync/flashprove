-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a batch needs of a function's schedule. -/
import Direct.BatchOrder
import Direct.BatchGoal
import Direct.OutputTrue
import Direct.BaseWorld
import Direct.Timetable
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [Outline] [Booked] {b : Branch} {promised : Rules} {G : Output.V → Prop} {T : Output.V → Tabs F → Arrays → Prop} {r : Relation.V} {n first : ℕ} {l : Log}
  {plans : List Planned.V} {θ : Tabs F} {w g : Tensors}
omit [Setting] [Outline] [Booked] in
theorem eq_of_small' {x y : ℤ} (h : Spec.prime ∣ x - y) (a : 2 * |x| < Spec.prime) (b : 2 * |y| < Spec.prime) : x = y :=
  sub_eq_zero.1 (zero_of_small h ((abs_sub x y).trans_lt (by omega)))
omit [Setting] [Outline] [Booked] in
theorem baseWorld_own {D own i k} (h : ∀ l, 2 * |own k l| < Spec.prime) : baseWorld D w g own ⟨.own, i, k⟩ = own k :=
  funext fun l => eq_of_small' (centred_dvd _) (centred_small _) (h l)
omit [Setting] [Outline] [Booked] in
theorem owning_eq {W own} {n : Nm} : owning W own n = if n.kind = .own then fun l => (own n.key l).valMinAbs else W n := by
  funext l; rw [owning, ite_apply]
abbrev outputs (plans : List Planned.V) : List Output.V := plans.flatMap (·.outputs)
theorem Staged.taken {l a ps} (h : Staged l a ps) : l.closings = closings ps ∧ l.dues = ps.flatMap (·.due) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @other _ _ _ v _ p ih => cases v <;> first | exact p.elim | simpa [Event.closing, Event.due] using! ih
  | apart _ ih => simpa [Event.closing, Event.due] using! ih
  | stage _ ih => simpa [Event.closing, Event.due] using! ih
theorem Staged.roots {l a ps} (h : Staged l a ps) : ∀ t ∈ a ++ ps.flatMap fun x => x.lasting ++ x.hashed, ∃ p ts, .hashed p ts ∈ l ∧ t ∈ ts := by
  induction h with
  | nil => simp
  | other _ _ ih => exact fun t m => let ⟨p, ts, a, b⟩ := ih t m; ⟨p, ts, by simp [a], b⟩
  | @apart _ _ _ p ts _ ih =>
    intro t m; by_cases k : t ∈ ts; · exact ⟨p, ts, by simp, k⟩
    obtain ⟨p, ts, a, b⟩ := ih t (by simpa [k] using m); exact ⟨p, ts, by simp [a], b⟩
  | @stage _ _ p _ ih =>
    intro t m; by_cases k : t ∈ p.hashed; · exact ⟨fun _ => true, _, by simp, k⟩
    obtain ⟨p, ts, a, b⟩ := ih t (by simpa [k, or_comm] using m); exact ⟨p, ts, by simp [a], b⟩
/-- The stages take what the log takes. -/
structure Taken' (l : Log) (ps : List Planned.V) : Prop where
  taken : l.closings = closings ps ∧ l.dues = ps.flatMap (·.due)
  roots : ∀ t ∈ ps.flatMap fun x => x.lasting ++ x.hashed, ∃ p ts, .hashed p ts ∈ l ∧ t ∈ ts
theorem Staged.planned {ps} (h : Staged l [] ps) : Taken' l ps := ⟨h.taken, h.roots⟩
/-- **The log and its stages are the branch's rules**, those on own arrays by the outputs. -/
def Renders (b : Branch) (promised : Rules) (G : Output.V → Prop) (T : Output.V → Tabs F → Arrays → Prop)
    (r : Relation.V) (n : ℕ) (l : Log) (plans : List Planned.V) : Prop :=
  ∃ H R, Entire r n l H R b.tabs ∧ Taken' l plans ∧ ∀ x, Based b.data x.W → Booked.worded x.W →
    (H x ∧ (x.honest → Rules.known b.rules promised x → R x)) ∧ (H.after l x → let told := ∀ o ∈ outputs plans, T o x.θ x.own
    (∀ o ∈ outputs plans, G o) ∧ (R x ∧ told → b.rules.Hold x.W) ∧ (x.honest → Rules.known b.rules promised x → told))
/-- From any state with just weights. -/
def SchedulesBy (b : Branch) (promised : Rules) (G : Output.V → Prop) (T : Output.V → Tabs F → Arrays → Prop) (m : RV (List Planned.V)) : Prop :=
  ∀ r n, r.tables = [] ∧ r.rules = #[] ∧ r.clamps = [] → Shaped r → (∀ w ∈ r.weights, ∀ i ∈ w.reads, i < n) →
    Gives (m r) n fun y n' => ∃ l, Steps r n l y.2 n' ∧ Renders b promised G T r n l y.1
variable (G T) in
/-- **What the batch of a class needs of its schedule**: as SchedulesBy, with the tables of the first roots. -/
def ClassSchedulesBy (b : Branch) (promised : Rules) (m : RV (List (List Table.V) × List Planned.V)) : Prop :=
  ∀ r n, r.tables = [] ∧ r.rules = #[] → Shaped r → (∀ w ∈ r.weights, ∀ i ∈ w.reads, i < n) →
    Gives (m r) n fun y n' => ∃ l, Steps r n l y.2 n' ∧ Renders b promised G T r n l y.1.2 ∧ (∀ x ∈ y.1.2, x.lasting = []) ∧
      ∀ t ∈ y.1.1.flatten, ∃ p ts, .hashed p ts ∈ l ∧ t ∈ ts
abbrev Schedules (b : Branch) (promised : Rules) (names : Axes) := SchedulesBy b promised (·.Good names) (·.True names)
/-- The tensors w and g lie under the numbers below first. -/
structure Lodged (r : Relation.V) (first : ℕ) (w g : Tensors) (θ : Tabs F) : Prop where
  (small : ∀ i k l, 2 * |w i k l| < Spec.prime) (small' : ∀ i k l, 2 * |g i k l| < Spec.prime)
  (low : ∀ a ∈ r.weights, ∀ i ∈ a.reads, i < first) (has : ∀ W : Spec.World, W.weights = w → W.guard = g → HasWeights r θ W)
  worded : ∀ W : Spec.World, W.weights = w → Booked.worded W
variable (h : Renders b promised G T r n l plans) (c : Coherent b.data) (k : Lodged r first w g θ)
def Lodged.both (D : Data) (own : Arrays) (honest : Bool) : Both :=
  ⟨θ, baseWorld D w g fun k l => (own k l).valMinAbs, honest, baseWorld_small k.small k.small'⟩
include c in
theorem Lodged.based (own honest) : Based b.data (k.both b.data own honest).W := baseWorld_based (own := fun k l => (own k l).valMinAbs) c k.small k.small'
theorem Lodged.filled {H R tabs D own honest} (E : Entire r n l H R tabs) : Booked.worded ((k.both D own honest).filled l).W :=
  k.worded _ (funext₂ fun _ _ => E.off nofun)
include h
theorem Renders.holding (k : Lodged r first w g θ) {θ'} (e : ∀ i < first, θ' i = θ i) : Lodged r first w g θ' :=
  let ⟨_, _, E, _⟩ := h; { k with has W a b := (k.has W a b).congr E k.low e }
theorem Renders.roots : ∀ x ∈ plans, ∀ t ∈ x.lasting ++ x.hashed, ∃ y ∈ closings plans, y.toGrid.table.base = t.base := fun x m t u => by
  obtain ⟨_, _, E, S, -⟩ := h
  obtain ⟨_, _, a, b⟩ := S.roots t (mem_flatMap.2 ⟨x, m, u⟩); exact S.taken.1 ▸ E.hashed a t b
theorem Renders.below {r' n'} (s : Steps r n l r' n') : ∀ y ∈ closings plans, y.id < n' := fun y m => by
  obtain ⟨_, _, E, S, -⟩ := h; have a : NumberedTables r n := by simp [NumberedTables, E.start.1, ids]
  exact ((s.moves a).nodup a).2 y (mem_append_left _ (S.taken.1 ▸ m))
include c k
theorem Renders.good : (ids (closings plans)).Nodup ∧ (∀ y ∈ closings plans, y.Good) ∧ (∀ a ∈ plans.flatMap (·.due), a.Fair) ∧
    ∀ o ∈ outputs plans, G o := by
  obtain ⟨H, R, E, S, all⟩ := h; have base own D := (all (k.both b.data own false) D (k.worded _ rfl)).1
  have D := k.based c 0 false
  have P := E.good (base _ D).1 (k.has _ rfl rfl)
  exact ⟨S.taken.1 ▸ E.nodup, S.taken.1 ▸ P.1, S.taken.2 ▸ P.2,
    ((all _ (c.based D (Both.filled _ l).small fun _ => E.off) (k.filled E)).2 (E.after (base _ D).1 (k.has _ rfl rfl))).1⟩
/-- **Tables that meet all constraints serve all whose outputs are true.** -/
theorem Renders.serves (met : ∀ x ∈ plans, x.Met θ false) : ServesBranch b w g fun own => ∀ o ∈ outputs plans, T o θ own := by
  obtain ⟨H, R, E, S, all⟩ := h; have base own D := (all (k.both b.data own false) D (k.worded _ rfl)).1
  refine ⟨((k.both b.data 0 false).filled l).W, funext₂ fun _ _ => E.off nofun, funext₂ fun _ _ => E.off nofun, fun own true => ?_⟩
  let x := k.both b.data own false
  have D : Based b.data x.W := k.based c ..
  have mine (key i) : (x.filled l).W ⟨.own, i, key⟩ = fun is => (own key is).valMinAbs := (E.off (k := ⟨.own, i, key⟩) nofun).trans
    (baseWorld_own (w := w) (g := g) (D := b.data) (own := fun k l => (own k l).valMinAbs) fun _ => least_valMinAbs _)
  have e : owning ((k.both b.data 0 false).filled l).W own = (x.filled l).W := funext fun n => by
    rw [owning_eq]; split_ifs with o
    · obtain ⟨_, i, key⟩ := n; cases o; exact (mine key i).symm
    · exact worldOf_congr (θ := θ) (baseWorld_other (w := w) (g := g) (D := b.data) (own := fun k l => (own k l).valMinAbs) (own' := fun k l => ((0 : Arrays) k l).valMinAbs) o)
  have D' := c.based D (x.filled l).small fun _ => E.off
  rw [e]; refine ⟨D', ((all _ D' (k.filled E)).2 (E.after (base _ D).1 (k.has _ rfl rfl))).2.1 ⟨E.sound (base _ D).1 (k.has _ rfl rfl) fun η s => ?_, ?_⟩⟩
  · rw [S.taken.1, S.taken.2]; exact ⟨forall_mem_flatMap.2 fun x m => (met x m η s).1, forall_mem_flatMap.2 fun x m => (met x m η s).2⟩
  · rwa [show (x.filled l).own = own from funext₂ fun key is => by simp [Both.own, mine]]
/-- **One setting.** -/
theorem Renders.forced (one : ∀ q ∈ b.tabs, q.One b.data b.Format) (f : b.Format w) (U : Tables first (closings plans)) {all y θ' η}
    (s : all ⊆ closings plans) (i : Inward first all) (m : y ∈ all) (u : y.hashed = false) (p : InRange η) (lit : y.toGrid.live η)
    (e : ∀ i ∈ y.reads, i ≠ y.id → θ' i = reference (closings plans) θ i) (q : y.AtPlace θ' false η) :
    ∀ j < y.toGrid.table.width, y.toGrid.at θ' η j = y.toGrid.at (reference (closings plans) θ) η j := by
  obtain ⟨H, R, E, S, all⟩ := h; have base own D := (all (k.both b.data own false) D (k.worded _ rfl)).1
  have D := k.based c 0 false
  rw [← S.taken.1] at *
  exact E.forced (base _ D).1 (k.has _ rfl rfl) k.low one D (fun q m => by simp [c.1 q m]) f U s i m u p lit e q
end Readable.Direct
