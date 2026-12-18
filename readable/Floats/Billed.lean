-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declarations ahead of the stages of a batch in bf16. -/
import Floats.Kind
import Floats.Taken
import Floats.Stocked
import Floats.Within
import Dyadic.Declared
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat
variable [Setting] [M : Bfloat] {kept : Shelves} {S : Sites.V} {r : Relation.V} {n lo : ℕ} {u v : Direct.Values}
    {θ : Tabs Direct.F}
theorem Shelves.exists_hold (d : (kept.map (·.1)).Nodup) (f : _ → Direct.Values) : ∃ θ : Tabs Direct.F, ∀ q ∈ kept,
    θ q.1 = f q.2 :=
  ⟨fun i => (kept.lookup i).elim 0 f, fun q m => by simp only [lookup_of_mem d m]; rfl⟩
theorem bitsOnly_twice : bitsOnly (bitsOnly θ) = bitsOnly θ := funext₂ fun _ _ => by unfold bitsOnly; split_ifs <;> simp_all
def Shelves.bill (kept : Shelves) (plans : List Plan.V) (S : Sites.V) (lo : ℕ) (θ : Tabs Direct.F) (p : Prop) : Bill := Bill.mk
  (largest (kept.map (·.1)) + 1) lo S.all (closings plans) (kept.map (·.1)) ((kept.filter (·.2.1.stack ≠ 0)).map (·.1)) S.named θ p #[]
variable (b : Branch) (met held : Spec.World → Prop) (G : Model.Output.V → Prop) (T : Said) (kept S r lo) in
/-- **What the stages start from.** -/
structure Billed (marks : List Table.V) (plans : List Plan.V) : Prop where
  ready : ∀ {u v θ}, kept.Hold u v θ → (kept.bill plans S lo θ (b.Format (Bfloat.weightsIn u))).Ready
  staged : ∀ θ p, let X := kept.bill plans S lo θ p
    AllStaged X.first X.all X.ys X.weights X.integers (marks.map (·.id)) [] plans ∧ ∀ x ∈ plans, X.Rooting x
  marks : ∀ t ∈ marks, ∃ y ∈ closings plans, y.hashed ∧ Table.asHashed.V y.toGrid.table = Table.asHashed.V t
  (between : Between S.all S r lo) (none : r.tables = [] ∧ S.copies = []) (good : ∀ o ∈ outputs plans, G o)
  (sited : ∀ y ∈ S.all, ∃ x ∈ plans, y ∈ x.sites) (kinds : ∀ y ∈ S.named,
  if y.carried then ¬y.kind matches .weight .. else ∀ i ∈ y.reads, i < lo)
  stock : (kept.map (·.1)).Nodup ∧ ∀ q ∈ kept, (q.2.2, q.2.1) ∈ Bfloat.stock
  renders : ∀ {u v θ Θ}, kept.Hold u v θ → Tame Θ → (∀ q ∈ kept, Θ q.1 = up S.named θ q.1) → b.Format (Bfloat.weightsIn u) →
    ∃ n, largest (kept.map (·.1)) < n ∧ Renders b met held {} T n S plans (Bfloat.weightsIn u) (guardIn v) Θ
variable [Judge] {s : Floats.V} {d : Descent.V} {w : All}
theorem wp_declared {b met held G T m} (C : Computes b met held {} G T m) (fit : Bfloat.Fit ∧ guardFits)
    (cards : M.cards = cardCount)
    (format : ∀ w, b.Format w → whole.Format w) (lines : whole.ends.lines = volume Model.embeddingLines) :
    wp (declaring (declareAll.V oracles)) ((⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], []⟩, ⟨[], #[], [], [],
        []⟩), s, d, w) fun kept p =>
    wp (declaring m) p fun y p => ∃ S r n, p = ((S, r), s, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧
      (wellPlanned.V S kept y.1 y.2 ∧ S.named.all (!·.kind.links) → Billed kept S r n b met held G T y.1 y.2) := by
  refine wp_declaring (gives_declareAll rfl) ?_
  rintro ⟨⟨kept, _⟩, r₀⟩ n le ⟨filed, some, -, e⟩; dsimp only at e; subst e
  refine wp_declaring (C _ _ _ _ filed (filter_subset_self _)) ?_
  rintro ⟨⟨⟨marks, plans⟩, S⟩, r⟩ lo le' ⟨sched, -, ⟨more, named, new⟩, paged, good, renders⟩
  refine ⟨_, _, _, rfl, le.trans le', fun ⟨well, links⟩ => ?_⟩
  dsimp only at *; change Shelves at kept
  have ids := filed.ids; simp only [map_map, Function.comp_def, forall_mem_map] at ids
  have lt q (m : q ∈ kept) : q.1 < largest (kept.map (·.1)) + 1 := Nat.lt_succ_of_le (Ring.le_largest (mem_map_of_mem m))
  have first : largest (kept.map (·.1)) < n := by
    obtain _ | ⟨q, l⟩ := kept; · cases some.nil_eq
    obtain ⟨q, m, e⟩ := mem_map.1 (max?_mem (xs := (q :: l).map (·.1)) (a := largest ((q :: l).map (·.1)))
        (by rw [map_cons, max?_cons']; simp [largest]))
    exact e ▸ (ids.2 q m).2
  replace sched : Scheduled (largest (kept.map (·.1)) + 1) plans S r lo :=
    { sched with tables y m := (sched.tables y m).imp_right (.imp_left first.trans_le) }
  obtain ⟨plated, sited, blind, roots, staged⟩ := planned sched well lt
  have between := sched.between (first.trans_le le') staged sited
  have all x : x ∈ weightsOf S.named ↔ x ∈ weightsOf r₀.weights ∧ x.2.2 = 0 := by
    simp only [named, weightsOf, Set.mem_ofPred, mem_append, mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨a, m, p, q, e⟩ => have m := m.resolve_left fun k => (new a k).2 (by rw [e.1]); ⟨⟨a, m.1, p, q, e⟩, e.2 ▸ m.2⟩,
      fun ⟨⟨a, m, p, q, e⟩, z⟩ => ⟨a, .inr ⟨m, e.2.trans z⟩, p, q, e⟩⟩
  have float x (m : x ∈ weightsOf S.named) : ∃ q ∈ kept, q.1 = x.1 ∧ q.2.1.stack = 0 := by
    obtain ⟨m, z⟩ := (all x).1 m; obtain ⟨_, c, e, y, k, -⟩ := (filed_named filed).1 m; obtain ⟨q, c', rfl⟩ := mem_map.1 c
    exact ⟨q, c', e, (filed_float filed c k).1 (by rwa [e, ← z])⟩
  have plain {u v θ} (h : kept.Hold u v θ) : ∃ θ' : Tabs Direct.F, (∀ q ∈ filedOf kept, θ' q.2 = Bfloat.stocked u v q.1) ∧
      ∀ q ∈ kept, θ q.1 = bitsOnly θ' q.1 :=
    (Shelves.exists_hold ids.1 fun q => Bfloat.stocked u v (q.2, q.1)).imp fun _ e => ⟨forall_mem_map.2 e, fun q m =>
        by rw [h q m, ← e q m]; rfl⟩
  replace renders {u v θ Θ} (h : kept.Hold u v θ) (t : Tame Θ) (e : ∀ q ∈ kept, Θ q.1 = up S.named θ q.1) := renders u v Θ t <| by
    obtain ⟨θ', a, c⟩ := plain h
    refine forall_mem_map.2 fun q m => ?_
    rw [e q m, up_congr (c q m), up, bitsOnly_twice]; exact filed_stocks filed all a _ (mem_map_of_mem m)
  refine ⟨fun h => ⟨plated, cards, ⟨first.trans_le le', fun y m => (sched.tables y m).2.2, fun x m i k =>
      (between.sites x m).2.2 i (.tail _ k)⟩,
    fun a m => ⟨sched.named a m, blind a m, by
      have := all_eq_true.1 links a m; revert this; cases a.kind <;> simp [Kind.V.links]⟩, fun x m =>
          let ⟨q, c, e, _⟩ := float x m; e ▸ ⟨mem_map_of_mem c, lt q c⟩,
    forall_mem_map.2 fun q m => funext fun l => ?_, fun one => ⟨?_, fun Θ t e => (renders h t (fun q m =>
        e _ (lt q m)) one).grids Θ t fun _ _ => rfl⟩⟩,
    fun _ _ => ⟨staged, fun x m t k => have k := mem_flatMap.2 ⟨x, m, k⟩; ⟨paged t k,
        mem_map.1 (roots (mem_map_of_mem (mem_append_right _ k)))⟩⟩,
    fun t m => ?_, between, ⟨sched.left.2.2.2.1, sched.left.2.2.1⟩, good, sited, named ▸ forall_mem_append.2 ⟨fun a m =>
        (if_pos (new a m).1).mpr (new a m).2,
      fun a m => have m := mem_of_mem_filter m; let ⟨_, _, _, _, _, k⟩ := filed.each a m
      (if_neg (by simp [k.plain])).mpr fun i c => (filed.low a m i c).trans_le le'⟩, ids.imp_right fun a q m => (a q m).1,
          fun h t e f => ⟨n, first, renders h t e f⟩⟩
  · obtain ⟨θ', -, c⟩ := plain h; rw [mem_filter] at m; dsimp only [Shelves.bill]
    rw [tabsP, up_congr (c q m.1), up, bitsOnly_twice, exactly, if_neg, Dya.into_lift]; · exact congrFun (c q m.1).symm l
    intro k; obtain ⟨p, a, e, z⟩ := float _ k.2; simp [← inj_on_of_nodup_map ids.1 a m.1 e, z] at m
  · obtain ⟨θ', a, c⟩ := plain h
    intro x m i; obtain ⟨q, k, e, -⟩ := float x m
    simpa [Shelves.bill, ← e, c q k, bitsOnly] using filed_limbed filed all a fit rfl lines (format _ one) x m i
  obtain ⟨y, k, e⟩ := mem_map.1 (roots (mem_map_of_mem (mem_append_left _ m)))
  obtain _ | ⟨x, l⟩ := plans; · cases k
  obtain ⟨z, c, e'⟩ := mem_map.1 ((mem_append.1 (staged.1.roots.subset (mem_append_right _ (mem_map_of_mem m)))).elim
    (map_subset _ (filter_subset _ staged.1.closes) ·) (staged.1.stays ·))
  rw [mem_filter] at c
  exact ⟨y, k, inj_on_of_nodup_map plated.nodup c.1 k (e'.trans (congrArg (·.id) e).symm) ▸ c.2, e⟩
theorem wp_register {least p} : wp (forIn kept PUnit.unit fun q _ =>
    (StateT.lift (StateT.lift (registerRows.V q.1 (.inl (q.2.1.plain, q.2.2)))) : YV _) >>=
    fun _ => pure (.yield ⟨⟩)) (p, s, Descent.start.V least, w) fun _ y => ∃ c, y = (p, s,
        { Descent.start.V least with commitments := c }, w) ∧
      ∀ n, ∀ x ∈ c n, ∃ q ∈ kept, q.1 = n ∧ x = .inl (q.2.1.plain, q.2.2) := by
  refine wp_for (M := YV) (fun _ y => ∃ c, y = (p, s, { Descent.start.V least with commitments := c }, w) ∧
    ∀ n, ∀ x ∈ c n, ∃ q ∈ kept, q.1 = n ∧ x = .inl (q.2.1.plain, q.2.2)) ⟨(Descent.start.V least).commitments, rfl, nofun⟩ ?_
  rintro _ q _ _ e ⟨c, rfl, h⟩
  refine wp_bind (wp_lift (wp_lift (wp_modifyGet (wp_pure ⟨rfl, _, rfl, fun n x m => ?_⟩))))
  by_cases z : n = q.1; exacts [⟨q, by simp [e], z.symm, by simpa [z, eq_comm] using m⟩, h n x (by simpa [z] using m)]
end Readable.Direct.Dy
