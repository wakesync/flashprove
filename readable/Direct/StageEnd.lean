-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Stages of riders, and the end of all stages. -/
import Direct.StageFold
import Direct.StagePage
import Direct.BinaryEnd
import Direct.IndexEnd
import Direct.QueriesClose
import Direct.Last
import Direct.RegionClose
import Direct.PagedQueries
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {β : Type} {γ : Ghost} {w : All} {r : F} {u v t : Low} {μ μ' μ'' : Meanings} {Ω Ω' Ω'' : Hashes}
theorem Low.Past.later (a : u.Past μ Ω μ' Ω' v) (b : v.Later μ' Ω' μ'' Ω'' t) : u.Past μ Ω μ'' Ω'' t :=
  let ⟨ν, a, e⟩ := a
  ⟨fun k => if Even k then μ'' k else ν k, a.trans { b with
    keeps k m := (b.keeps k m).imp_right fun x => ite_eq_right_iff.2 fun even => x.trans (e k even) }, fun _ even => (if_pos even).symm⟩
def Low.unsigned (u : Low) : Low := (u.b, u.d, { u.i with signs := none }, u.o, u.s)
/-- A lemma on O, below S. -/
theorem Low.Fine.spec (h : w.2.Fine μ Ω) {m : StateT Oracles.V V β} {facts t} (a : Spec m μ w.2.o w.2.s t 0 facts) (r) : wp (liftO m) w fun _ w' =>
    ∃ μ', w'.1 = w.1 ∧ w.2.Later μ Ω μ' Ω w'.2 ∧ w'.2.Fine μ' Ω ∧ (w'.2.Holds μ' Ω r → w.2.Holds μ Ω (r + t)) :=
  wp_fromO (a.use (r + (Iowed w.2.i μ + w.2.d.owed μ)) h.o fun _ _ _ _ l f _ e =>
    let ⟨x, y, z⟩ := h.below l l.keeps f h.d.1 rfl rfl; ⟨_, rfl, x, y, fun k => (z _ r True (by simpa [add_right_comm r] using e) k).1⟩)
theorem Housed.pages {a b terms n m} (h : Housed a b terms n m) : ∀ R ∈ a, R.toTable.J1 = R.labels.pages :=
  fun R u => (List.cons.inj (h.each R (List.mem_append_right _ u)).1.table.1).1
variable (fine : γ.Fine w) (far : Distant) (h : Between γ w)
include fine far h
theorem wp_ridersAlone {last} : wp (ridersAlone.V last) w fun _ w' => ∃ γ',
    w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ γ'.Fine w' ∧ Between γ' w' ∧ γ'.base = γ.base ∧ (∀ id, id ≺ γ.base → γ'.θ id = γ.θ id) ∧
    (last → w'.1.copies = []) ∧ (γ'.Holds w' r → γ.Holds w r) := by
  refine wp_bind (wp_get (wp_bind (wp_fromP (wp_require fun alone => wp_then (wp_beginStage (r := r) fine h (fun _ => γ.θ) 0 nofun
    fun _ _ => ⟨nofun, fun _ _ _ _ => rfl, fun _ _ => rfl⟩) fun x w₁ ⟨γ₁, l₁, f₁, begun, rows, base, plain, _, _, _, _, same, back⟩ => ?_))))
  refine wp_then (wp_beginRootC (r := r) f₁) fun _ w₂ ⟨γ₂, k₂, e⟩ => wp_then (wp_rootC (r := r) k₂.fine (begun.later f₁ k₂.later) ?_)
    fun y w₃ ⟨γ₃, l₃, s₃, f₃, b₃, rooted, _, has⟩ => wp_then (wp_fold (r := r) f₃ far rooted fun id z m => ?_) fun f w₄ ⟨γ₄, k₄, rolled, _⟩ =>
    wp_then (wp_stageQuery (r := r) k₄.fine rolled) fun _ w₅ ⟨γ₅, k₅, between, _, _, _, gone, _⟩ => wp_pure ⟨γ₅,
      (((l₁.later k₂.later.low).later l₃).later k₄.low).later k₅.low, k₅.fine, between, by simp only [k₅.same, k₄.same, s₃, k₂.later.same, base],
      fun id lt => ?_, fun e => gone (plain.trans e), fun k => ?_⟩
  · simpa only [Stages.V.Open, Stages.V.Has, Stage.V.Opens, e, k₂.later.same] using rows
  · rw [Stage.V.Opens, s₃.2.2, k₂.later.same.2.2.1]
    exact (has id z m).elim (fun m => rows id z (by simpa only [Stages.V.Has, e] using m)) (.inr ∘ .inl)
  · rw [k₅.same.1, k₄.same.1, s₃.1, k₂.later.same.1, (same id lt).2.1 nofun, (same id lt).1]
  · simpa using (back (by simpa using (k₂.holds (b₃ (k₄.holds (k₅.holds k)))).1)).2.2 nofun fun y m e => by
      simp [Option.isNone_iff_eq_none.1 (List.all_eq_true.1 alone y m)] at e
attribute [local irreducible] offsetsByAddress.V closeAddressed.V in
/-- Afterwards S adds nothing to the layers under it, if it is empty. -/
theorem wp_endStagesWith {first G} {P : Prop} (test : Testing first G) (old : ∀ ν, (∀ k, Even k → w.2.s.Fixed k → ν k = γ.μ k) → G ν → P) :
    wp (endStages.V first) w fun _ w' => ∃ μ Ω,
    w.2.unsigned.Past γ.μ γ.Ω μ Ω w'.2 ∧ w'.2.Fine μ Ω ∧ (Stages.empty.V w'.1 → w'.2.Holds μ Ω r → γ.Holds w r ∧ P) := by
  refine wp_then (wp_ridersAlone (r := r) fine far h) fun _ w₁ ⟨γ₁, l₁, f₁, ⟨_, _, _, _, _, _, pays⟩, _, _, gone, b₁⟩ =>
    wp_then (f₁.specB (spec_endBinary test fun ν e => old ν fun k u v => let ⟨_, x, y⟩ := l₁
      (e k u (x.keeps k v).1).trans ((y k u).trans (x.keeps k v).2)) r) fun _ w₂ ⟨_, _, _, _, _, _, _, k₂⟩ => wp_then (k₂.fine.spec spec_newSheet r) fun values w₃ ⟨_, _, _, _, _, k₃⟩ =>
    wp_bind (wp_then (wp_reduceAll (r := r + 0) k₃.fine) fun _ ⟨S, b, d, i, o, s⟩ ⟨γ₄, k₄, _⟩ => wp_pure ?_)
  have k := (add_zero r ▸ k₂ :).trans (k₃.trans k₄); have f := k.fine; have low := f.low
  refine wp_bind (wp_get (wp_bind (wp_fromD (wp_state.2 (wp_state.2 ?_)))))
  rw [closeQueries_eq]
  refine wp_bind ((Deferred.spec_closeTerms low.d.1).use (r + S.owed + (i.owed γ₄.μ + d.owed γ₄.μ) - d.waiting) low.o fun q μ₅ o₅ s₅ l₅ f₅ ⟨e, _⟩ b₅ => wp_pure ?_)
  obtain ⟨x₅, y₅, z₅⟩ := low.below l₅ l₅.keeps f₅ low.d.1.closed.1 rfl rfl
  refine wp_bind (wp_fromD (wp_mono (Deferred.wp_offsetsByAddress low.d.1.queries e f.plain.pages) ?_)); rintro l _ ⟨rfl, due, fits⟩
  let z := r + ((S.addressed ++ l).map (·.worth)).sum
  replace z₅ := z₅ (r + S.owed) z True (by rw [low.d.1.closed.2]; convert b₅ using 2 <;> simp [Iowed, z, due, Stages.V.owed]; ring)
  refine wp_bind (wp_fromD (wp_lift (wp_mono (wp_closeIndex f₅ y₅.i.1 y₅.i.2 (z + QueryState.V.owed { d with deferred := #[] } μ₅)) ?_)))
  rintro _ ⟨_, o₆, s₆⟩ ⟨μ₆, l₆, f₆, rfl, -, -, b₆⟩
  obtain ⟨x₆, y₆, -⟩ := y₅.below l₆ l₆.keeps f₆ y₅.d.1 rfl rfl
  have ended : Low.Fine (b, { d with deferred := #[] }, ⟨none, #[], i.kept⟩, o₆, s₆) μ₆ γ₄.Ω := { y₆ with i := ⟨by constructor <;> simp, y₆.i.2⟩ }
  refine wp_bind (wp_get (wp_bind (wp_get (wp_then (Low.Fine.spec ended (spec_closeAddressed (List.forall_mem_append.2 ⟨f.plain.addressed, (fits · · |>.2)⟩)) r)
    fun _ ⟨_, _, _, _, _, _⟩ ⟨μ₀, e, l₀, f₀, b₀⟩ => ?_))))
  refine wp_bind (wp_modifyGet (wp_then (Low.Fine.spec (μ := μ₀) (Ω := γ₄.Ω) (by exact f₀) spec_reducePlain r)
    fun _ w₇ ⟨_, e₇, l₇, f₇, b₇⟩ => wp_mono (f₇.spec spec_endOpening r) fun _ w₈ ⟨_, e₈, l₈, f₈, b₈⟩ => ⟨_, _, ?_, f₈, fun empty holds => ?_⟩))
  · obtain ⟨ν, a, e⟩ := ((l₁.later k.later.low).later x₅).later x₆
    refine ((Low.Past.later ⟨ν, ?_, e⟩ l₀).later l₇).later l₈
    exact { a with signs := fun m => absurd m Bool.false_ne_true }
  · rw [add_zero] at b₇ b₈; obtain ⟨a, -, debts⟩ := b₀ (b₇ (b₈ holds))
    have closed : S.onU = .none := by have := (of_decide_eq_true empty).2.2.2.1; cases e; rw [e₈, e₇] at this; exact Option.isNone_iff_eq_none.1 this
    have zero : γ₄.onU = S.owed := by have := f.onU; rwa [closed] at this
    obtain ⟨a, squares⟩ := b₆ (by convert a using 1; exact congrArg _ ((QueryState.V.stable y₅.d fun key _ => l₆.keeps key).2.symm.trans (zero_add _).symm))
    refine (k.holds ⟨?_, k.later.same.2.2.2.2 (pays (by simp [gone rfl]))⟩).imp (fun x => b₁ (by simpa using x)) And.left
    simpa [zero] using (z₅ ⟨by rwa [add_assoc, add_comm (QueryState.V.owed ..)] at a,
      squares, (binary_stable y₅.b l₆.keeps x₆.count).2.1 debts⟩).1
theorem wp_endStages : wp (endStages.V (pure ())) w fun _ w' => ∃ μ Ω,
    w.2.unsigned.Past γ.μ γ.Ω μ Ω w'.2 ∧ w'.2.Fine μ Ω ∧ (Stages.empty.V w'.1 → w'.2.Holds μ Ω r → γ.Holds w r) :=
  wp_mono (wp_endStagesWith fine far h testing_pure fun _ _ => id) fun _ _ ⟨_, _, a, b, d⟩ => ⟨_, _, a, b, fun x y => (d x y).1⟩
end Readable.Direct
