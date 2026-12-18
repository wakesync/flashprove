-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A commit proof with vacancies is sound. -/
import Mixed.Vacancies
import Mixed.HookSteps
import Direct.CommitProof
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset Model Stand Format
variable [Setting] [M : Mixed] {μ : Meanings} {o : Oracles.V} {s : State} {i : IndexState.V} {f : Frame} {oracles : List (List Shape × Kept)}
  {format : (String → Atom.V) → StateT Format.V V Unit} {C D : Values → Prop} {γ : Ghost} {w : All} {A A' : Prop} {weight : String → Atom.V}
local notation "c" => cardCount
variable (f oracles D) in
/-- The vacancies hold just if the matrix meets D. -/
structure Vacating (numbers : List ℕ) (weight : String → Atom.V) : Prop extends Tenanted weight where
  reads : ∀ q ∈ vacancies.V weight, ∃ o ∈ numbers, q.1.reads = [o]
  means : ∀ w θ, Holding f oracles numbers w θ → (Vacates (vacancies.V weight) (weight "all/tenants") θ ↔ D w)
variable (f oracles format C D) in
def StatesVacating : Prop := Makes (stateFormat.V (plainly oracles) format) fun y => Stated f oracles C y.1 y.2.2 ∧ Vacating f oracles D y.1 y.2.1
attribute [local instance] strictWalk
theorem hooks_sound {d₀ oracle} (h : Tenanted weight) (cards : c = M.cards) (takes : ∀ A, Taking (Ground γ w A) d₀)
    (a : A → Vacates (vacanciesOf weight oracle) (weight "all/tenants") γ.θ → A') :
    Hooks d₀ (Ground γ w A) (Ground γ w A') (joinVacancies.V weight oracle) := fun d _ r n =>
  goes_joinVacancies (Ground.floor False.elim) h cards ((takes _).near n) (fun e _ _ _ g => g.mono (a · (e ▸ nofun)) rfl) fun _ v r ⟨γ', g⟩ =>
    wp_fromP (wp_mono (wp_drawFolds (v.2.s.worth γ'.μ + (v.2.o.worth γ'.μ + γ'.rider v (r γ.θ) + 0)) (vacantLimbs (vacanciesOf weight oracle) (weight "all/tenants") γ.θ))
      fun y _ ⟨⟨u, z, e⟩, sized, luck⟩ => have k := (Gains.refl g.2.1.low.o.state.1).to_at u z
        ⟨sized, e ▸ .next g (by simpa only [add_zero] using g.2.1.stepP k (k.toKeeps _) (fun _ _ => rfl) fun x => luck (by
          rw [State.worth_at] at x; linear_combination x)) fun x t => a x ((h.naught cards).1 t)⟩)
theorem wp_proveVacant (st : StatesVacating f oracles format C D) (cards : c = M.cards ∧ f.cards = M.cards) (fine : o.Fine μ s) (index : IFine i μ o s) :
    let z := o.stack[0]!; z.oracle.code.length = f.length → 0 < z.limbs →
    wp (toDelegation.V (proveFormat.V f (plainly oracles) format joinVacancies.V) 0 0) (i, o, s) fun t p => ∃ μ',
      p.2.1.Fine μ' p.2.2 ∧ IFine p.1 μ' p.2.1 p.2.2 ∧ p.2.1.stack[0]!.oracle = z.oracle ∧ TiePinned t z.oracle μ' p.2.1 p.2.2 ∧
      (Indexing μ' p.1 p.2.1 p.2.2 0 → C (stackRows z) ∧ D (stackRows z)) := fun length limbs => by
  refine wp_toDelegation ?_
  rw [proveFormat_with]
  refine wp_bind (wp_fromP fun _ k a => le_antisymm ((st _ _ k rfl).loss fun _ ⟨x, n, le, ⟨q, lodged⟩, e⟩ => e ▸ (a _ _ ?_).le) zero_le)
  have more := fine.state.1.more le; obtain ⟨fine', later⟩ := fine_gains fine more
  refine wp_bind (wp_fromO ((spec_frontFrom (P := (· = x.1)) (.pure ⟨q, rfl⟩) cards.1 (stackRows o.stack[0]!)).use (Iowed i μ) fine'
    fun y μ' o' s' l h ⟨⟨q, own⟩, all, fixed, sets, pinned⟩ e => ?_))
  replace l := later_trans later l; rw [← own] at lodged; generalize x.2.1 = weight at lodged
  obtain ⟨given, good⟩ := q.fine
  obtain ⟨index, owed, -⟩ := index_stable index l.keeps l.stack
  have same := stack_same (x := o.stack) l.stack 0
  let θ := scene y f oracles (stackRows o.stack[0]!) μ'; let γ := Ghost.first μ' default θ 0; let w := All.start 0 i o' s'
  have holding : Holding f oracles y.1.1 _ θ := y.holding q.apart _
  have kept p (m : p ∈ oracles.zip y.1.1) : Serving (θ p.2) (takeRows.V (.inl (p.1.2.plain, p.1.1))) (Kept.close.V p.1.2.plain) μ' default w.2 :=
    have k := q.kept _ (List.of_mem_zip m).1
    have e : θ p.2 = held p.1.1.length (stackLimbs w.2.o.stack[p.1.2.stack]! p.1.2 p.1.1) := by
      rw [holding p m, k.2, cards.2, ← cards.1, ← length]; unfold stackLimbs stackRows; rw [← same.1]; rfl
    serving_kept k.1 (by rw [k.2]; exact same.2 ▸ limbs) (fun _ => e ▸ held_first) fun _ => e ▸ held_units
  have stands A r := Front.stands (I := Ground γ w A) (w := w) (r := r) (oracles := plainly oracles) (y := y) (least := 0)
    (by rw [List.zip_map_left]; exact List.forall_mem_map.2 fun p m => (kept p m).takes)
    (Serving.takes (by rw [show γ.θ _ = _ from Function.update_self ..]; exact serving_words fixed))
  have numbers : (y.1.1.zip ((plainly oracles).map (·.2))).map (·.1) = y.1.1 := List.map_fst_zip (by simp [q.length])
  have trees A := claims_treesOf (Ground.floor (γ₀ := γ) (w₀ := w) (A := A) False.elim) good sets.1 sets.2
  refine wp_mono (goes_hooked (J := fun l k => Ground γ w ((∀ a ∈ l, a.Zero θ) → (∀ o ∈ k, Vacates (vacanciesOf weight o) (weight "all/tenants") θ) →
      y.1.2.Holds θ ∧ Vacates (vacancies.V weight) (weight "all/tenants") θ)) (r := 0)
    (idle := fun m => ∀ μ o s, ∃ facts, Spec m μ o s 0 0 facts) (fun l k => ⟨fun ts _ _ _ a g => ?_, (trees _).1, fun _ a _ _ _ g => ?_, fun _ _ _ g => ?_⟩)
    (fun l k due later sub split => lowers (fun a m => have h := good.rules a (Array.mem_toList_iff.1 (sub m))
      ⟨h.axes.1, fun v m => ⟨h.axes.2.2 v m, (h.axes.2.1 v m).2⟩, h.terms⟩) (fun A => (stands A 0).1)
      fun a b d => a fun u m => (List.mem_append.1 (split m)).elim (b u) (d u))
    (fun l o k => hooks_sound lodged.toTenanted cards.1 (fun A => (stands A 0).1) fun a b d e => a d (List.forall_mem_cons.2 ⟨b, e⟩))
    (fun p m _ _ _ => ⟨_, spec_close ?_⟩) (fun _ _ _ _ => ⟨_, spec_closeWords⟩) (numbers.symm ▸ q.apart)
    (List.forall_mem_map.2 fun p m => numbers.symm ▸ all _ (List.of_mem_zip m).1) ((stands _ _).2 (.start (Ghost.fine_first h index zero_le) fun k rules vacant => ?_))) ?_
  · exact wp_mono (g.spec (left := fun ts θ => allWorth c ts (gapLeaves y.2.2.1.1 (entriesOf y.1.2 θ))) fun _ _ _ => spec_descendTrees _ fun t m => (a t m).1) fun _ _ k => ⟨k.1, k.2.mono And.left rfl⟩
  · exact (g.mono id (add_zero _)).pass (taken := 0) fun _ _ _ => a ..
  · exact (g.mono id (add_zero _)).pass (taken := 0) fun _ _ _ => ⟨_, spec_flush⟩
  · simp only [List.map_map] at m; obtain ⟨_, -, e⟩ := List.mem_map.1 (List.of_mem_zip m).2; exact e ▸ rfl
  · have k := (((Ghost.fine_first h index zero_le).holds_empty All.empty_start).1 k).1.1
    refine ⟨⟨(e (by rw [← owed, add_comm, ← (trees True).2]; simpa using! k)).2, fun a m => rules a (Array.mem_toList_iff.2 m)⟩, fun p m => ?_⟩
    obtain ⟨o, u, v⟩ := lodged.reads p m
    exact vacant o (List.mem_append_left _ (numbers.symm ▸ u)) p (List.mem_filter.2 ⟨m, decide_eq_true v⟩)
  rintro ⟨_, d⟩ v ⟨rfl, k⟩ a b
  obtain ⟨γ', l', g, k⟩ := Ground.exit k trivial a b
  exact ⟨γ'.μ, g.low.o, g.low.i, (stack_same l'.low.stack 0).1.trans same.1, pinned.later l'.low.keeps l'.low.tie,
    fun x => (k x nofun nofun).imp (q.means _ _ holding).1 (lodged.means _ _ holding).1⟩
/-- **The copy is tied, and the committed matrix meets C and D.** -/
theorem wp_vacantToTheEnd {z file} (st : StatesVacating f oracles format C D) (cards : c = M.cards ∧ f.cards = M.cards) (fine : o.Fine μ s) (index : IFine i μ o s)
    (first : o.stack[0]? = some z) (sizes : z.oracle.code.length = f.length ∧ 0 < z.oracle.code.randomness ∧ 0 < z.limbs ∧ z.oracle.rows ≠ 0)
    (pad : z.oracle.code.padStart ≤ z.oracle.code.randomness) :
    wp (toTheEnd.V file (proveFormat.V f (plainly oracles) format joinVacancies.V) none) (i, o, s) fun t _ =>
      Tied t z.oracle ∧ C (stackRows z) ∧ D (stackRows z) := by
  obtain rfl : o.stack[0]! = z := by simp [getElem!_def, first]
  refine wp_then (wp_proveVacant st cards fine index sizes.1 sizes.2.2.1) fun t ⟨i, o', s'⟩ ⟨μ', h, index, same, pinned, e⟩ => ?_
  refine wp_bind (wp_bind (wp_lift (wp_mono (wp_flushI h index) fun _ ⟨_, _⟩ ⟨_, h, index, a, b, _⟩ => wp_pure
    (wp_groundEnding (words := none) (k := fun _ => pure t) h index fun _ u v => wp_pure ⟨pinned.2.2 pad fun r lt => ?_, e (a u)⟩))))
  have m : o'.stack[0]! ∈ o'.stack := by
    by_cases k : 0 < o'.stack.size; · simp [k]
    rw [getElem!_neg o'.stack 0 k] at same; exact absurd (same ▸ rfl) sizes.2.2.2
  exact same ▸ (b v _ m r (same ▸ lt)).2 (same ▸ sizes.2.1) t pinned.1
end Readable.Direct
