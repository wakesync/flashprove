-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declarations ahead of the stages of a batch with all kinds. After Floats/Billed. -/
import Floats.Billed
import Mixed.Kind
import Mixed.Taken
import Mixed.Stocked
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec List Bfloat
open Readable.Bfloat
variable [Setting] [Unclassed] [M : Readable.Mixed]
section
variable {r r₀ : Relation.V} {s : Sites.V} {n : ℕ}
theorem gives_all {l done} {width : _ → ℕ} (sub : l ⊆ Readable.Mixed.stock) (h : Filed done r₀ r n) :
    Gives ((l.mapM fun x => StateT.lift (declare.V x.1 (width x)) >>= fun o => pure (o, x.2, x.1) : XV _) s r) n fun y n' =>
      Filed (done ++ filedOf y.1.1) r₀ y.2 n' ∧ (filedOf y.1.1).map (·.1) = l ∧ y.1.2 = s := by
  induction l generalizing done r n with
  | nil => exact .pure ⟨by simpa using h, rfl, rfl⟩
  | cons x l ih =>
    rw [mapM_cons]; rw [cons_subset] at sub
    exact (h.declare sub.1).bind fun _ _ _ k => (ih sub.2 k).bind fun _ _ _ ⟨a, b, d⟩ => .pure ⟨(append_assoc .. ▸ a :), congrArg (x :: ·) b, d⟩
theorem gives_declareAll (e : r.weights = []) : Gives (Bfloat.declareAll.V Readable.Mixed.oracles s r) n fun y n' =>
    Filed (filedOf y.1.1) r y.2 n' ∧ ((filedOf y.1.1).map (·.1)).Perm Readable.Mixed.stock ∧
      y.1.2 = { s with named := y.2.weights.filter (·.bits = 0) } := by
  unfold Bfloat.declareAll.V
  dsimp only; generalize u : _ ++ _ :: _ = l
  have perm : l.Perm Readable.Mixed.stock := u ▸ perm_middle.trans (.cons _ (by
    rw [append_assoc, splitAt_eq]; exact (perm_append_comm.append_left _).trans (by rw [take_append_drop, take_append_drop])))
  refine (gives_all perm.subset (done := []) (.start e)).bind fun y _ _ ⟨a, b, d⟩ => .pure ⟨a, b ▸ perm, by rw [← d]⟩
end
variable [K : Blends] {kept : Shelves} {S : Sites.V} {r r₀ : Relation.V} {n lo : ℕ} {u v : Direct.Values} {θ : Tabs Direct.F}
variable (b : Branch) (met held : Spec.World → Prop) (G : Model.Output.V → Prop) (T : Said) (kept S r lo) in
/-- **What the stages start from.** -/
structure Billed (marks : List Table.V) (plans : List Plan.V) : Prop where
  ready : ∀ {u v θ}, kept.Hold u v θ → (kept.bill plans S lo θ (mix.Format (Readable.Mixed.weightsIn u))).Ready
  staged : ∀ θ p, let X := kept.bill plans S lo θ p
    AllStaged X.first X.all X.ys X.weights X.integers (marks.map (·.id)) [] plans ∧ ∀ x ∈ plans, X.Rooting x
  marks : ∀ t ∈ marks, ∃ y ∈ closings plans, y.hashed ∧ Table.asHashed.V y.toGrid.table = Table.asHashed.V t
  (between : Between S.all S r lo) (none : r.tables = [] ∧ S.copies = []) (good : ∀ o ∈ outputs plans, G o)
  (sited : ∀ y ∈ S.all, ∃ x ∈ plans, y ∈ x.sites) (kinds : ∀ y ∈ S.named, if y.carried then ¬y.kind matches .weight .. else ∀ i ∈ y.reads, i < lo)
  stock : (kept.map (·.1)).Nodup ∧ ∀ q ∈ kept, (q.2.2, q.2.1) ∈ Readable.Mixed.stock
  renders : ∀ {u v θ Θ}, kept.Hold u v θ → Tame Θ → (∀ q ∈ kept, Θ q.1 = up S.named θ q.1) → mix.Format (Readable.Mixed.weightsIn u) →
    ∃ n, largest (kept.map (·.1)) < n ∧ Renders b met held T n S plans (Readable.Mixed.weightsIn u) (guardIn v) Θ
theorem billed {b met held G T marks plans} (fit : Readable.Mixed.Fit ∧ guardFits) (cards : M.cards = cardCount)
    (lines : whole.ends.lines = volume Model.embeddingLines) (filed : Filed (filedOf kept) ⟨[], #[], [], [], []⟩ r₀ n) (some : kept ≠ []) (le' : n ≤ lo)
    (sched : Scheduled n plans S r lo) {more} (named : S.named = more ++ r₀.weights.filter (·.bits = 0))
    (new : ∀ a ∈ more, a.carried ∧ ¬a.kind matches .weight ..) (paged : ∀ t ∈ plans.flatMap fun x => x.ahead ++ x.behind, t.paged = none)
    (good : ∀ o ∈ outputs plans, G o) (renders : ∀ w g Θ, Tame Θ → Stocks (filedOf kept) Θ w g → mix.Format (Readable.Mixed.weightsIn w) →
      Renders b met held T n S plans (Readable.Mixed.weightsIn w) (guardIn g) Θ)
    (well : wellPlanned.V S kept marks plans) (links : S.named.all (!·.kind.links)) : Billed kept S r lo b met held G T marks plans := by
  have ids := filed.ids; simp only [map_map, Function.comp_def, forall_mem_map] at ids
  have lt q (m : q ∈ kept) : q.1 < largest (kept.map (·.1)) + 1 := Nat.lt_succ_of_le (Ring.le_largest (mem_map_of_mem m))
  have first : largest (kept.map (·.1)) < n := by
    obtain _ | ⟨q, l⟩ := kept; · cases some rfl
    obtain ⟨q, m, e⟩ := mem_map.1 (max?_mem (xs := (q :: l).map (·.1)) (a := largest ((q :: l).map (·.1))) (by rw [map_cons, max?_cons']; simp [largest]))
    exact e ▸ (ids.2 q m).2
  replace sched : Scheduled (largest (kept.map (·.1)) + 1) plans S r lo :=
    { sched with tables y m := (sched.tables y m).imp_right (.imp_left first.trans_le) }
  obtain ⟨plated, sited, blind, roots, staged⟩ := planned sched well lt
  have between := sched.between (first.trans_le le') staged sited
  have all x : x ∈ weightsOf S.named ↔ x ∈ weightsOf r₀.weights ∧ x.2.2 = 0 := by
    simp only [named, weightsOf, Set.mem_setOf, mem_append, mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨a, m, p, q, e⟩ => have m := m.resolve_left fun k => (new a k).2 (by rw [e.1]); ⟨⟨a, m.1, p, q, e⟩, e.2 ▸ m.2⟩,
      fun ⟨⟨a, m, p, q, e⟩, z⟩ => ⟨a, .inr ⟨m, e.2.trans z⟩, p, q, e⟩⟩
  have float x (m : x ∈ weightsOf S.named) : ∃ q ∈ kept, q.1 = x.1 ∧ q.2.1.stack = 0 := by
    obtain ⟨m, z⟩ := (all x).1 m; obtain ⟨_, c, e, y, k, -⟩ := (Readable.Mixed.filed_named filed).1 m; obtain ⟨q, c', rfl⟩ := mem_map.1 c
    exact ⟨q, c', e, (Readable.Mixed.filed_float filed c k).1 (by rwa [e, ← z])⟩
  have plain {u v θ} (h : kept.Hold u v θ) : ∃ θ' : Tabs Direct.F, (∀ q ∈ filedOf kept, θ' q.2 = Readable.Bfloat.stocked u v q.1) ∧ ∀ q ∈ kept, θ q.1 = bitsOnly θ' q.1 :=
    (Shelves.exists_hold ids.1 fun q => Readable.Bfloat.stocked u v (q.2, q.1)).imp fun _ e => ⟨forall_mem_map.2 e, fun q m => by rw [h q m, ← e q m]; rfl⟩
  replace renders {u v θ Θ} (h : kept.Hold u v θ) (t : Tame Θ) (e : ∀ q ∈ kept, Θ q.1 = up S.named θ q.1) := renders u v Θ t <| by
    obtain ⟨θ', a, c⟩ := plain h
    refine forall_mem_map.2 fun q m => ?_
    rw [e q m, up_congr (c q m), up, bitsOnly_twice]; exact Readable.Mixed.filed_stocks filed all a _ (mem_map_of_mem m)
  refine ⟨fun h => ⟨plated, cards, ⟨first.trans_le le', fun y m => (sched.tables y m).2.2, fun x m i k => (between.sites x m).2.2 i (.tail _ k)⟩,
    fun a m => ⟨sched.named a m, blind a m, by have := all_eq_true.1 links a m; revert this; cases a.kind <;> simp [Kind.V.links]⟩, fun x m => let ⟨q, c, e, _⟩ := float x m; e ▸ ⟨mem_map_of_mem c, lt q c⟩,
    forall_mem_map.2 fun q m => funext fun l => ?_, fun one => ⟨?_, fun Θ t e => (renders h t (fun q m => e _ (lt q m)) one).grids Θ t fun _ _ => rfl⟩⟩,
    fun _ _ => ⟨staged, fun x m t k => have k := mem_flatMap.2 ⟨x, m, k⟩; ⟨paged t k, mem_map.1 (roots (mem_map_of_mem (mem_append_right _ k)))⟩⟩,
    fun t m => ?_, between, ⟨sched.left.2.2.2.1, sched.left.2.2.1⟩, good, sited, named ▸ forall_mem_append.2 ⟨fun a m => (if_pos (new a m).1).mpr (new a m).2,
      fun a m => have m := mem_of_mem_filter m; let ⟨_, _, _, _, _, k⟩ := filed.each a m
      (if_neg (by simp [k.plain])).mpr fun i c => (filed.low a m i c).trans_le le'⟩, ids.imp_right fun a q m => (a q m).1, fun h t e f => ⟨n, first, renders h t e f⟩⟩
  · obtain ⟨θ', -, c⟩ := plain h; rw [mem_filter] at m; dsimp only [Shelves.bill]
    rw [tabsP, up_congr (c q m.1), up, bitsOnly_twice, exactly, if_neg, Dya.into_lift]; · exact congrFun (c q m.1).symm l
    intro k; obtain ⟨p, a, e, z⟩ := float _ k.2; simp [← inj_on_of_nodup_map ids.1 a m.1 e, z] at m
  · obtain ⟨θ', a, c⟩ := plain h
    intro x m i; obtain ⟨q, k, e, -⟩ := float x m
    simpa [Shelves.bill, ← e, c q k, bitsOnly] using Readable.Mixed.filed_limbed filed all a fit rfl ⟨K.mix, K.cards⟩ lines (by rwa [Bf16.Mix.Sizes.laid, if_pos K.mix]) x m i
  obtain ⟨y, k, e⟩ := mem_map.1 (roots (mem_map_of_mem (mem_append_left _ m)))
  obtain _ | ⟨x, l⟩ := plans; · cases k
  obtain ⟨z, c, e'⟩ := mem_map.1 ((mem_append.1 (staged.1.roots.subset (mem_append_right _ (mem_map_of_mem m)))).elim
    (map_subset _ (filter_subset _ staged.1.closes) ·) (staged.1.stays ·))
  rw [mem_filter] at c
  exact ⟨y, k, inj_on_of_nodup_map plated.nodup c.1 k (e'.trans (congrArg (·.id) e).symm) ▸ c.2, e⟩
/-- The oracle and part of the bits, and their number. -/
def Bits (kept : Shelves) (o part m : ℕ) : Prop := ∃ q ∈ kept, q.1 = o ∧ q.2.2[part]? = some Readable.Mixed.tenants ∧ m = volume Readable.Mixed.tenants.rows
variable [Judge] {s : Floats.V × Lodging.V} {d : Descent.V} {w : All}
theorem wp_declared : wp (Ho.declaring (declareAll.V Readable.Mixed.oracles))
    ((⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], []⟩, ⟨[], #[], [], [], []⟩), s, d, w) fun kept p => ∃ r n,
    p = ((⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], r.weights.filter (·.bits = 0)⟩, r), s, d, w.more w.2.d.links n) ∧
    w.2.s.count ≤ n ∧ Filed (filedOf kept) ⟨[], #[], [], [], []⟩ r n ∧ kept ≠ [] := by
  refine Ho.wp_declaring (gives_declareAll rfl) ?_
  rintro ⟨⟨kept, _⟩, r₀⟩ n le ⟨filed, some, e⟩; dsimp only at e; subst e
  exact ⟨_, _, rfl, le, filed, by rintro rfl; cases some.nil_eq⟩
theorem wp_function {b met held G T m} (C : Computes b met held G T m) (fit : Readable.Mixed.Fit ∧ guardFits) (cards : M.cards = cardCount)
    (lines : whole.ends.lines = volume Model.embeddingLines) (filed : Filed (filedOf kept) ⟨[], #[], [], [], []⟩ r₀ w.2.s.count) (some : kept ≠ []) :
    wp (Ho.declaring m) ((⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], r₀.weights.filter (·.bits = 0)⟩, r₀), s, d, w) fun y p =>
      ∃ S r n, p = ((S, r), s, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧
        (wellPlanned.V S kept y.1 y.2 ∧ S.named.all (!·.kind.links) → Billed kept S r n b met held G T y.1 y.2) := by
  refine Ho.wp_declaring (C _ _ _ _ filed (filter_subset_self _)) ?_
  rintro ⟨⟨⟨marks, plans⟩, S⟩, r⟩ lo le ⟨sched, -, ⟨more, named, new⟩, paged, good, renders⟩
  exact ⟨_, _, _, rfl, le, fun ⟨well, links⟩ => billed fit cards lines filed some le sched named new paged good renders well links⟩
theorem wp_opening {Q} (fit : Readable.Mixed.Fit) (filed : Filed (filedOf kept) ⟨[], #[], [], [], []⟩ r n) (h : ∀ o part m, Bits kept o part m →
    wp (giveBits.V o part m Readable.Mixed.sides) (s.2, d, w) fun _ p => Q () ((S, r), (s.1, p.1), p.2)) : wp Mixed.opening.V ((S, r), s, d, w) Q := by
  unfold Mixed.opening.V
  refine wp_bind (Ho.wp_declaring (P := fun y n => y.1.2 = S ∧ y.2 = r ∧ n = w.2.s.count ∧ y.1.1 ∈ r.weights ∧ y.1.1.name = "all/tenants") ?_ ?_)
  · show Gives (((r.weights.find? (·.name = "all/tenants")).getDM (StateT.lift V.fail) : RV _) r >>= _ >>= _) _ _
    cases e : r.weights.find? _; exacts [.fail, .pure ⟨rfl, rfl, rfl, mem_of_find?_eq_some e, by simpa using find?_some e⟩]
  rintro ⟨⟨a, S⟩, r⟩ _ - ⟨rfl, rfl, rfl, m, name⟩; dsimp only at *
  obtain ⟨_, p, j, y, u, t⟩ := filed.each a m; obtain ⟨q, k, rfl⟩ := mem_map.1 p; obtain ⟨_, kind⟩ := t.kind
  obtain rfl : y = Readable.Mixed.tenants := by
    replace name := t.name.symm.trans name; replace u := mem_of_getElem? u
    obtain e | e := mem_cons.1 (filed.ids.2 _ p).1
    · rw [show q.2.2 = _ from congrArg (·.1) e] at u; rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp at name
    have f := fitted fit.1
    refine inj_on_of_nodup_map (l := Readable.Mixed.declared) (f := (·.name)) ?_ (mem_flatten.2 ⟨_, (of_mem_zip e).1, u⟩)
      (by simp [Readable.Mixed.declared, Readable.Mixed.oracles, Readable.Bfloat.oracles]) name
    simpa [outline, map_flatten, Function.comp_def] using f.all.nodup_iff.1 f.nodup
  rw [kind]; exact wp_lift (Ho.wp_lodging (h _ _ _ ⟨q, k, rfl, u, t.axes ▸ by simp [Readable.Mixed.tenants, Model.axis]⟩))
omit [Judge] in
/-- **The format makes the limbs spell bits.** -/
theorem Bits.spelled {o part m} (h : Bits kept o part m) (fit : Readable.Mixed.Fit ∧ guardFits) (even : Readable.Mixed.Even)
    (stock : ∀ q ∈ kept, (q.2.2, q.2.1) ∈ Readable.Mixed.stock) (hold : kept.Hold u v θ) (F : mix.Format (Readable.Mixed.weightsIn u)) : ∀ j < m,
    let x := ∑ k ∈ Finset.range 4, (fraction (2 ^ (64 * k)) (2 ^ 133) : ℤ) * θ o [part, j, k]
    x = 0 ∧ Readable.Mixed.weightsIn u 0 "all/tenants" [j, 1] = 0 ∨ x = 1 ∧ Readable.Mixed.weightsIn u 0 "all/tenants" [j, 1] ≠ 0 := by
  obtain ⟨q, k, rfl, e, rfl⟩ := h; intro j lt; have m := stock q k
  have z := (Readable.Mixed.bits_iff m e).1 rfl
  have l := (F.1 _ (mem_append_right _ (.head _))).bit_limbs (ok_zero.update (v := ⟨_, 150⟩) (Nat.le_sub_one_of_lt (show j < Bf16.Mix.Sizes.bits whole.Z by
    show j < Bf16.Mix.Sizes.bits M.frame;
    simpa [Readable.Mixed.tenants, Model.axis, roundUp, ceilDiv, K.cards, Outline.layers, Bf16.Mix.Sizes.bits] using lt))) ⟨rfl, rfl, rfl⟩
  have read l (four : l < 4) : θ q.1 [part, j, l] = Readable.Mixed.weightsIn u 0 "all/tenants" [j, l] := by
    rw [hold q k, bitsOnly, if_neg (by simp), Readable.Bfloat.stocked, held_units.1, (Readable.Mixed.cutOff_eq fit m e).2, if_pos z,
      if_pos (by simpa [Readable.Mixed.tenants, Model.axis] using lt)]
    replace m := (mem_cons.1 m).resolve_left fun e => by rw [e] at z; cases z
    obtain ⟨i, o, a, d, c⟩ := Readable.Mixed.stock_at m
    obtain ⟨-, r⟩ := Readable.Mixed.limbs_read fit.1 a ((congrArg (·[part]?) d).trans e) c
      (Readable.Mixed.named_end (q := ("all/tenants", [volume Readable.Mixed.tenants.rows])) (mem_append_right _ (.head _)))
    exact ((r u [j] (.cons (Nat.le_sub_one_of_lt lt) .nil) l four).trans (by simp [KL.flat, tops, KL.volume, d])).symm
  simp [Bf16.Mix.bitsOf] at l
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, read _ (by decide : 0 < 4), read _ (by decide : 1 < 4),
    read _ (by decide : 2 < 4), read _ (by decide : 3 < 4)]
  obtain ⟨a, b, c, d | d⟩ := l <;> simp only [a, b, c, d, Int.cast_zero, mul_zero, add_zero, zero_add]
  exacts [.inl ⟨trivial, trivial⟩, .inr ⟨by decide +kernel, by decide⟩]
omit [Judge] in
theorem Bits.spells {o part m} (h : Bits kept o part m) (fit : Readable.Mixed.Fit ∧ guardFits) (even : Readable.Mixed.Even)
    (stock : ∀ q ∈ kept, (q.2.2, q.2.1) ∈ Readable.Mixed.stock) (hold : kept.Hold u v θ) (F : mix.Format (Readable.Mixed.weightsIn u)) (j) (lt : j < m) :
    ∑ k ∈ Finset.range 4, (fraction (2 ^ (64 * k)) (2 ^ 133) : ℤ) * θ o [part, j, k] = (Sides.read (some (o, part)) θ).val j 0 := by
  simp only [Sides.val, Sides.at, Sides.read, if_true, Option.mem_def, Option.some.injEq, exists_eq_left', decide_eq_true_eq]
  obtain ⟨e, -⟩ | ⟨e, -⟩ := h.spelled fit even stock hold F j lt <;> rw [e] <;> simp
theorem wp_register {least p} : wp (forIn kept PUnit.unit fun q _ => (StateT.lift (StateT.lift (registerRows.V q.1 (.inl (q.2.1.plain, q.2.2)))) : Ho.YV _) >>=
    fun _ => pure (.yield ⟨⟩)) (p, s, Descent.start.V least, w) fun _ y => ∃ c, y = (p, s, { Descent.start.V least with commitments := c }, w) ∧
      (∀ n, ∀ x ∈ c n, ∃ q ∈ kept, q.1 = n ∧ x = .inl (q.2.1.plain, q.2.2)) ∧ ∀ q ∈ kept, (c q.1).isSome := by
  refine wp_for (M := Ho.YV) (fun (done : Shelves) y => ∃ c : Assoc ℕ _, y = (p, s, { Descent.start.V least with commitments := c }, w) ∧
    (∀ n, ∀ x ∈ c n, ∃ q ∈ kept, q.1 = n ∧ x = .inl (q.2.1.plain, q.2.2)) ∧ ∀ q ∈ done, (c q.1).isSome) ?_ ?_
  · exact ⟨_, rfl, nofun, nofun⟩
  rintro _ q _ _ e ⟨c, rfl, h, g⟩
  refine wp_bind (wp_lift (wp_lift (wp_modifyGet (wp_pure ⟨rfl, _, rfl, fun n x m => ?_, forall_mem_append.2 ⟨fun z m => ?_, by simp⟩⟩))))
  swap; · by_cases k : z.1 = q.1 <;> simp [k, g z m]
  by_cases z : n = q.1; exacts [⟨q, by simp [e], z.symm, by simpa [z, eq_comm] using m⟩, h n x (by simpa [z] using m)]
end Readable.Direct.Dy.Mixed
