-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a batch in bf16 needs of its schedule: it is in order, and its constraints are the function's rules. -/
import Dyadic.Timetable
import Dyadic.Meeting
import Dyadic.Worlds
import Dyadic.Reference
import Dyadic.OutputTrue
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat Roll
variable [Setting] [Booked] [Bfloat] (X : Bf16.Whole) (b : Branch) (G : Model.Output.V → Prop)
  (T : Model.Output.V → Tabs F → (String → Values) → Prop)
/-- **The log and its stages are the rules**, those on own arrays by the outputs. -/
def Rendered (r : Relation.V) (n : ℕ) (l : Log) (plans : List Plan.V) : Prop := ∃ H R, Entire Free r n l H R [] ∧ Logged l plans ∧
  (∃ W, H ⟨0, W, false, ⊤⟩ ∧ HasWeights r 0 W) ∧ (∀ x, H.after l x → ∀ o ∈ outputs plans, G o) ∧ ∀ x, Grounded X b.data x.W → H x ∧
    ((∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime) → b.rules.Hold x.W → X.exact.Hold x.W → X.more.Hold x.W → R x) ∧
    (H.after l x → R x → X.exact.Hold x.W ∧ (b.rules.Hold x.W ↔ ∀ o ∈ outputs plans, T o x.θ x.own))
/-- A run from states with just weights. -/
structure Ran (s : Sites.V) (r : Relation.V) (n : ℕ) (plans : List Plan.V) (s' : Sites.V) (r' : Relation.V) (n' : ℕ) : Prop where
  log : ∃ l, Steps r n l r' n' ∧ Alters s l s' ∧ Rendered X b G T r n l plans
  (cached : Cached s') (left : s'.exact = #[] ∧ s'.unchecked = [] ∧ r'.tables = [] ∧ r'.rules = #[] ∧ r'.unhashed = [])
  start : s.exact = #[] ∧ s.all = [] ∧ s.copies = [] ∧ s.named ⊆ r.weights
/-- The tensors w and g lie under the weights' numbers. -/
structure Lodged (r : Relation.V) (w g : Tensors) (θ : Tabs F) : Prop where
  (small : ∀ i k l, 2 * |w i k l| < Spec.prime) (small' : ∀ i k l, 2 * |g i k l| < Spec.prime) (format : X.Format w)
  has : ∀ D W, Grounded X D W → W.weights = w → W.guard = g → HasWeights r θ W
def lifted (own : Arrays) : String → Values := fun k l => Dya.lift (own k l)
variable {X b G T} {s s' : Sites.V} {r r' : Relation.V} {n n' : ℕ} {plans : List Plan.V} {w g : Tensors} {θ θ' : Tabs F} {l : Log}
theorem Tame.filled (t : Tame θ) {ys : List Ruled.V} (off : ∀ i ∉ ids ys, θ' i = θ i) (on : ∀ y ∈ ys, y.Good ∧ (∃ P, θ' y.id = y.toGrid.fill P) ∧
    ∀ η, InRange η → y.At θ' true η) : Tame θ' := fun i l five => by
  by_cases m : i ∈ ids ys; swap; · exact off i m ▸ t i l five
  obtain ⟨y, u, rfl⟩ := mem_map.1 m; obtain ⟨G, ⟨P, e⟩, a⟩ := on y u
  by_cases c : ∃ c, ∃ η, InRange η ∧ ∃ k < y.toGrid.table.width, l = y.toGrid.spot η k ∧ P η k c
  · obtain ⟨_, η, r, k, lt, rfl, -⟩ := c; exact (congrArg Bit (at_spot G.1)).mp ((a η r).1 k lt)
  · exact .inl (e ▸ dif_neg c)
theorem met_iff (L : Logged l plans) (A : Alters s l s') (e : s.exact = #[] ∧ s.all = [] ∧ s'.exact = #[]) {honest} :
    (Met l θ honest → ∀ x ∈ plans, x.Met θ honest) ∧ ((∀ y ∈ s'.all, ∃ x ∈ plans, y ∈ x.sites) → (∀ x ∈ plans, x.Met θ false) → Met l θ false) := by
  obtain ⟨a, c, -, -, d⟩ := A.facts; simp only [e, Array.not_mem_empty, not_mem_nil, or_false, false_or, L.exact] at a c
  simp only [Met, L.tables, L.due, ← a, ← c, forall_mem_flatMap]
  exact ⟨fun h x m => ⟨fun y u η r => (h η r).1 x m y u, fun y u η r => (h η r).2.1 x m y u, fun y u η r => (h η r).2.2.1 x m y u,
    fun y u η r => (h η r).2.2.2.1 y (d _ _ (L.sites x m).1 u)⟩, fun all h η r => ⟨fun x m y u => (h x m).1 y u η r, fun x m y u => (h x m).2 y u η r,
      fun x m y u => (h x m).3 y u η r, fun y u => let ⟨x, m, v⟩ := all y u; (h x m).4 y v η r, nofun⟩⟩
variable (h : Ran X b G T s r n plans s' r' n') (c : Coherent b.data) (k : Lodged X r w g θ)
include h
/-- **All is in order.** -/
theorem Ran.scheduled : Scheduled n plans s' r' n' ∧ (∃ more, s'.named = more ++ s.named ∧ ∀ a ∈ more, a.carried ∧ ∃ b, a.kind = .named b) ∧
    (∀ t ∈ plans.flatMap fun x => x.ahead ++ x.behind, t.paged = none) ∧ ∀ o ∈ outputs plans, G o := by
  obtain ⟨l, S, A, H, R, E, L, ⟨W, D, w⟩, all, -⟩ := h.log; have t : Tame 0 := fun _ _ _ => .inl rfl
  have g := E.events D w fun u _ => t.whole u
  obtain ⟨a, d, ⟨more, e, o⟩, f, j⟩ := A.facts; have z : NumberedTables r n := by simp [NumberedTables, E.start.1, ids]
  have flat {p} {ts : List Table.V} (m : .hashed p ts ∈ l) : ∀ t ∈ ts, t.paged = none := fun t u => let ⟨y, v, e⟩ := E.hashed m t u
    (congrArg (·.paged) e).symm.trans ((E.good g).1 y v).1.plain.1
  exact ⟨⟨fun y m => g (.site y) (by simpa [h.start] using (d y).1 m), fun x m => j _ _ (L.sites x m).1, fun y m => have m := L.tables ▸ m
      ⟨(E.good g).1 y m, E.le m, ((S.moves z).nodup z).2 y (mem_append_left _ m)⟩, fun x m => forall_mem_append.2
      ⟨fun y u => (E.good g).2 y (L.due ▸ mem_flatMap_of_mem m u), fun y u => g (.exact y) (by
        simpa [h.start] using (a y).1 (.inl (L.exact ▸ mem_flatMap_of_mem m u)))⟩,
      e ▸ forall_mem_append.2 ⟨fun y m => (g _ (o y m)).1, fun y m => (E.start.2.2.1 y (h.start.2.2.2 m)).1⟩, h.cached, h.left.1, h.left.2.1,
      f.trans h.start.2.2.1, h.left.2.2⟩, ⟨more, e, fun y m => (g _ (o y m)).2⟩, forall_mem_flatMap.2 fun x m =>
      let ⟨_, _, _, a, b⟩ := L.sites x m; forall_mem_append.2 ⟨flat a, flat b⟩, all _ (E.whole D w fun u _ => t.whole u).1⟩
include k
theorem Ran.lodged (e : ∀ i < n, θ' i = θ i) : Lodged X r w g θ' := ⟨k.1, k.2, k.3, fun D W a p q v m => by
  obtain ⟨l, -, -, H, R, E, -⟩ := h.log
  have u η : (v : Tensor.V).val θ' η = (v : Tensor.V).val θ η := by
    rw [val_atom, val_atom, (Atom.V.good_iff.1 (good_atom.1 (E.start.2.2.1 v m).1).1).1.reads _ _ fun i c => e i (E.start.2.2.2 v m i c)]
  exact (k.has D W a p q v m).imp (fun z n g b η r => (u η).trans (z n g b η r)) fun z n g b η r => (congrArg _ (u η)).trans (z n g b η r)⟩
include c
theorem Ran.grids : Grids n s'.all θ := fun θ' t e y m => by
  obtain ⟨l, -, A, H, R, E, -, -, -, all⟩ := h.log; have D := grounded c k.small k.small' k.format
  exact (E.whole (all ⟨θ', _, false, ⊤⟩ D).1 ((h.lodged k e).has _ _ D rfl rfl) fun u _ => t.whole u).2 (.site y)
    (by simpa [h.start] using (A.facts.2.1 y).1 m)
variable (p : Roll.Plainly short b.rules)
include p
/-- **Tables that meet all constraints serve all whose outputs are true.** -/
theorem Ran.serves (sites : ∀ y ∈ s'.all, ∃ x ∈ plans, y ∈ x.sites) (t : Tame θ) (met : ∀ x ∈ plans, x.Met θ false) :
    ServesIf (X.exact.Met X.late.longData) b w g fun own => ∀ o ∈ outputs plans, T o θ (lifted own) := by
  obtain ⟨l, S, A, H, R, E, L, -, -, all⟩ := h.log; have D := grounded c k.small k.small' k.format
  have done (W) (D : Grounded X b.data W) (u : W.weights = w) (v : W.guard = g) := have w := k.has _ _ D u v
    have d := (all ⟨θ, W, false, ⊤⟩ D).1; have a := (E.whole d w fun u _ => t.whole u).1
    have D' : Grounded X b.data (Both.filled ⟨θ, W, false, ⊤⟩ l).W := D.congr fun _ => E.off
    And.intro D' ((all _ D').2.2 a (E.sound (E.events d w fun u _ => t.whole u) a
      ((met_iff (honest := false) L A ⟨h.start.1, h.start.2.1, h.left.1⟩).2 sites met)))
  have := (done _ D rfl rfl).1.serves p c.1 (S := fun own => ∀ o ∈ outputs plans, T o θ (lifted own)) (fun i key is z => ?_)
    (done _ D rfl rfl).2.1 fun own true => ?_
  · convert this using 1 <;> funext i key
    exacts [(E.off (W := floatWorld X b.data w g) (k := ⟨.weight, i, key⟩) (by simp)).symm, (E.off (W := floatWorld X b.data w g) (k := ⟨.guard, i, key⟩) (by simp)).symm]
  · obtain ⟨_, told, -⟩ := E.means
    simp only [Both.filled, worldOf]; cases e : l.find? _ with
    | none => simp [floatWorld_cell, Spec.prime_val]
    | some v =>
      have a := told.laid _ (mem_of_find?_eq_some e); have u := of_decide_eq_true (find?_some e :)
      cases v <;> cases u
      · rename_i y g; rcases show Bit (y.at θ (indicesAt g is.tail) (is.headD 0)) from t _ _ rfl with v | v <;>
          simp only [Option.elim, Event.value, v] <;> simp [Spec.prime_val]
      exacts [absurd a.2 (of_decide_eq_true z), nomatch a.2]
  · have e : owning (worldOf l θ (floatWorld X b.data w g)) own = worldOf l θ (owning (floatWorld X b.data w g) own) := funext fun n => by
      by_cases o : n.kind = .own
      · rw [E.off (by simp [o])]; funext; simp [owning, o]
      · exact (owning_off o).trans (worldOf_congr (owning_off o).symm)
    refine e ▸ (done _ (D.owning c.1 own) rfl rfl).2.2.2 fun o m => ?_
    rw [show Both.own _ = lifted own from funext₂ fun _ _ => by simp only [Both.own, Both.filled, ← e]; rfl]; exact true o m
/-- **The prover's tables.** -/
theorem Ran.fulfils {S a₀} (v : ServesIf (Beyond X.late X.more) b w g S) (some : S a₀) : ∃ θ' : Tabs F,
    (∀ i ∉ ids (closings plans), θ' i = θ i) ∧ (∀ y ∈ closings plans, ∃ P, θ' y.id = y.toGrid.fill P) ∧ (∀ x ∈ plans, x.Met θ' true) ∧
    (∀ a ∈ s'.named, a ∉ s.named → ∀ η, InRange η → Slight ((a : Tensor.V).rat θ' η)) ∧
    ∀ a, S a → ∀ o ∈ outputs plans, T o θ' (lifted a) := by
  obtain ⟨l, -, A, H, R, E, L, -, -, all⟩ := h.log; have d := c.1
  obtain ⟨W, ⟨rfl, rfl⟩, D, small, long, rules⟩ := of_serves p v k.format some
  have holds a (m : S a) : R (Both.laid ⟨θ, owning W a, true, ⊤⟩ l) := (all _ (D.owning d a)).2.1
    (fun n l z => by simp only [Both.laid, owning]; split; exacts [valMinAbs_small _, small n l z]) (rules a m) (long a).1 (long a).2
  have done a m := E.complete (all ⟨θ, owning W a, true, ⊤⟩ (D.owning d a)).1 (k.has _ _ (D.owning d a) rfl rfl) (holds a m)
  have met := (met_iff L A ⟨h.start.1, h.start.2.1, h.left.1⟩).1 (done a₀ some).1; obtain ⟨more, e, o⟩ := A.facts.2.2.1
  refine ⟨_, fun i u => E.tablesOf_off (L.tables ▸ u), fun y m => ?_, met,
    fun a m u η r => ((done a₀ some).1 η r).2.2.2.2 a (o a ((mem_append.1 (e ▸ m)).resolve_right u)) rfl,
    fun a m o u => ?_⟩
  · obtain ⟨t, tm, tb⟩ := mem_map.1 (E.closings.subset (mem_map_of_mem (L.tables ▸ m))); obtain ⟨v, vm, vt⟩ := mem_filterMap.1 tm
    obtain ⟨k, g, rfl⟩ : ∃ k g, v = .table t k g := by cases v <;> cases vt; exact ⟨_, _, rfl⟩
    exact show ∃ P, tablesOf l _ θ y.toGrid.base.table.id = y.toGrid.base.fill P from tb ▸ ⟨_, (E.tablesOf_on vm :)⟩
  · have o (n : Nm) (f : Free n) : n.kind ≠ .own := by rcases f with f | ⟨f, -⟩ <;> simp [f]
    have := ((all _ (D.owning d a)).2.2 (done a m).2 (holds a m)).2.1 (rules a m) _ u
    exact E.tablesOf_congr (fun n f => (owning_off (a := a) (o n f)).trans (owning_off (a := a₀) (o n f)).symm) ▸ this
end Readable.Direct.Dy
