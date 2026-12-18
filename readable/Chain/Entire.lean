-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What follows from a whole log, for any function. -/
import Dyadic.Renders
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat Roll
variable [Setting] [Booked] [Bfloat] {s s' : Sites.V} {r r' : Relation.V} {n n' : ℕ} {plans : List Plan.V} {θ : Tabs F}
    {l b c : Log}
  {N : Nm → Prop} {H R : Known} {W : Spec.World} {x : Both}
theorem Steps.split (h : Steps r n (l ++ c) r' n') : ∃ u m, Steps r n l u m ∧ Steps u m c r' n' := by
  induction l generalizing r n with
  | nil => exact ⟨r, n, .nil le_rfl, h⟩
  | cons v l ih => cases h with | cons a b h => exact let ⟨u, m, p, q⟩ := ih h; ⟨u, m, .cons a b p, q⟩
/-- Constraints that are declared behind some stages hold if the other stages are met. -/
theorem Entire.behind (E : Entire N r n (l ++ (b ++ c)) H R []) {late} (L : Logged l plans) (L' :
    Logged (l ++ (b ++ c)) (plans ++ late))
    (k : Clamps b []) (G : ∀ v ∈ b ++ c, v.Good) (met : ∀ p ∈ late, p.Met x.θ x.honest) : ∀ v ∈ b, ∀ η, InRange η → v.At x η :=
        fun v i η o => by
  obtain ⟨r', n', S, e, f⟩ := E.steps; obtain ⟨u, m, p, q⟩ := S.split
  have z : NumberedTables r n := by simp [NumberedTables, E.start.1, ids]
  have M := q.moves ((p.moves z).apart z); have j := mem_append_left c i
  have t : Log.closings (b ++ c) = Dy.closings late := append_cancel_left (by simpa only [← L.1, Dy.closings,
      flatMap_append] using L'.1)
  have d : Log.dues (b ++ c) = late.flatMap (·.due) := append_cancel_left (by simpa only [← L.2, flatMap_append] using L'.2)
  have a := (k.inside v i).2 ⟨#[], [], [], [], [], [], [], []⟩
  cases v with
  | rule =>
    obtain ⟨y, p, q⟩ := mem_flatMap.1 (by simpa only [f, d, map_nil, append_nil] using (M.rules G).symm.subset (mem_append_right
        _ (mem_filterMap.2 ⟨_, j, rfl⟩)))
    exact (met y p).2 _ q η o
  | table | entry | own | whole => exact ((M.holds G x _ η o).1 fun y i _ =>
      let ⟨z, p, q⟩ := mem_flatMap.1 (by simpa only [e, t, append_nil] using i); (met z p).1 y q η o).2 _ j rfl
  | exact | site | named => simp [Event.Alters] at a
  | _ => trivial
variable (E : Entire N r n l H R [])
include E
theorem Entire.scheduled (S : Steps r n l r' n') (A : Alters s l s') (L : Logged l plans) (g : ∀ v ∈ l, v.Good) (cached :
    Cached s')
    (left : s'.exact = #[] ∧ s'.unchecked = [] ∧ r'.tables = [] ∧ r'.rules = #[] ∧ r'.unhashed = [])
    (start : s.exact = #[] ∧ s.all = [] ∧ s.copies = [] ∧ s.named ⊆ r.weights) : Scheduled n plans s' r' n' ∧
    (∃ more, s'.named = more ++ s.named ∧ ∀ a ∈ more, a.carried ∧ ∃ b, a.kind = .named b) ∧
    ∀ t ∈ plans.flatMap fun x => x.ahead ++ x.behind, t.paged = none := by
  obtain ⟨a, d, ⟨more, e, o⟩, f, j⟩ := A.facts; have z : NumberedTables r n := by simp [NumberedTables, E.start.1, ids]
  have flat {p} {ts : List Table.V} (m : .hashed p ts ∈ l) : ∀ t ∈ ts, t.paged = none := fun t u =>
      let ⟨y, v, e⟩ := E.hashed m t u
    (congrArg (·.paged) e).symm.trans ((E.good g).1 y v).1.plain.1
  exact ⟨⟨fun y m => g (.site y) (by simpa [start] using (d y).1 m), fun x m => j _ _ (L.sites x m).1, fun y m =>
      have m := L.tables ▸ m
      ⟨(E.good g).1 y m, E.le m, ((S.moves z).nodup z).2 y (mem_append_left _ m)⟩, fun x m => forall_mem_append.2
      ⟨fun y u => (E.good g).2 y (L.due ▸ mem_flatMap_of_mem m u), fun y u => g (.exact y) (by
        simpa [start] using (a y).1 (.inl (L.exact ▸ mem_flatMap_of_mem m u)))⟩,
      e ▸ forall_mem_append.2 ⟨fun y m => (g _ (o y m)).1, fun y m => (E.start.2.2.1 y (start.2.2.2 m)).1⟩, cached, left.1,
          left.2.1,
      f.trans start.2.2.1, left.2.2⟩, ⟨more, e, fun y m => (g _ (o y m)).2⟩, forall_mem_flatMap.2 fun x m =>
      let ⟨_, _, _, a, b⟩ := L.sites x m; forall_mem_append.2 ⟨flat a, flat b⟩⟩
theorem Entire.small (t : Tame θ) (z : ∀ i k, W ⟨.cell, i, k⟩ = 0) (i key is) (p : plain .cell key) :
    2 * |worldOf l θ W ⟨.cell, i, key⟩ is| < Spec.prime := by
  obtain ⟨_, told, -⟩ := E.means
  simp only [worldOf]; cases e : l.find? _ with
  | none => simp [z, Spec.prime_val]
  | some v =>
    have a := told.laid _ (mem_of_find?_eq_some e); have u := of_decide_eq_true (find?_some e :)
    cases v <;> cases u
    · rename_i y g; rcases show Bit (y.at θ (indicesAt g is.tail) (is.headD 0)) from t _ _ rfl with v | v <;>
        simp only [Option.elim, Event.value, v] <;> simp [Spec.prime_val]
    exacts [absurd a.2 (of_decide_eq_true p), nomatch a.2]
theorem Entire.owning (o : ∀ k, N k → k.kind ≠ .own) (a) : owning (worldOf l θ W) a = worldOf l θ (owning W a) :=
    funext fun k => by
  by_cases u : k.kind = .own
  · rw [E.off (o k · u)]; funext; simp [Direct.owning, u]
  · exact (owning_off u).trans (worldOf_congr (owning_off u).symm)
theorem Entire.fills : ∀ y ∈ l.closings, ∃ P, tablesOf l W θ y.id = y.toGrid.fill P := fun y m => by
  obtain ⟨t, tm, tb⟩ := mem_map.1 (E.closings.subset (mem_map_of_mem m)); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
  obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
  exact show ∃ P, tablesOf l _ θ y.toGrid.base.table.id = y.toGrid.base.fill P from tb ▸ ⟨_, (E.tablesOf_on vm :)⟩
end Readable.Direct.Dy
