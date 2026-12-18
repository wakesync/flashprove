-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Commit proofs are sound. -/
import Direct.CommitSteps
import Direct.CommitNames
import Direct.Serving
import Direct.Link
import Direct.GroundEnd
import Direct.Twins.CommitProof
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset Model Stand
variable [Setting] [M : Outline] {μ : Meanings} {o : Oracles.V} {s : State} {i : IndexState.V} {f : Frame} {oracles : List (List Shape × Kept)}
  {format : (String → Atom.V) → StateT Format.V V Unit} {C : Values → Prop} {γ : Ghost} {w : All} {A A' : Prop}
local notation "c" => cardCount
/-- What tensors mean: those of the matrix u, and the committed advice. -/
def scene {β} (y : (List ℕ × Format.V) × List Words × β) (f : Frame) (oracles : List (List Shape × Kept)) (u : Values) (μ : Meanings) : Tabs F :=
  Function.update (NumberedKept.tensors ((plainly oracles).zip y.1.1) f u) y.1.2.advice (wordsAt μ y.2.1)
theorem Front.holding {y : Front} (h : (y.1.2.advice :: y.1.1).Nodup) (u) : Holding f oracles y.1.1 u (scene y f oracles u μ) := fun q m => by
  rw [scene, Function.update_of_ne fun e : q.2 = y.1.2.advice => (List.nodup_cons.1 h).1 (e ▸ (List.of_mem_zip m).2)]
  exact holding_tensors h.of_cons q m
/-- The tie, as the end needs it. -/
def TiePinned (t : Tie.V) (x : Oracle.V) (μ : Meanings) (o : Oracles.V) (s : State) : Prop := o.tie = some t ∧ s.Fixed t.pads.key ∧
  (x.code.padStart ≤ x.code.randomness → (∀ r < x.rows, ∀ p < 2, t.gap μ x p r = 0) → Tied t x)
theorem TiePinned.later {t x μ' o' s'} (h : TiePinned t x μ o s) (k : Keeps μ s μ' s') (e : o.tie.isSome → o'.tie = o.tie) : TiePinned t x μ' o' s' :=
  ⟨(e (h.1 ▸ rfl)).trans h.1, (k _ h.2.1).1, by simpa only [Tie.V.gap, (k _ h.2.1).2] using h.2.2⟩
theorem spec_frontFrom {first} {P : List ℕ → Prop} (st : Makes first fun y => Stated f oracles C y.1 y.2.2 ∧ P y.1) (cards : c = M.cards) (u) : Spec (frontFrom f (plainly oracles) first) μ o s 0
    (fun y μ' => allWorth c y.2.2.1.2 (gapLeaves y.2.2.1.1 (entriesOf y.1.2 (scene y f oracles u μ'))))
    (fun y μ' o' s' => let x := y.1.2; (Stated f oracles C y.1.1 x ∧ P y.1.1) ∧ (∀ q ∈ Format.byOracle.V x, q.1.reads.head! ∈ x.advice :: y.1.1) ∧
      (∀ w ∈ y.2.1, Even w.key ∧ s'.Fixed w.key) ∧ (Pointed (Format.sets.V x) y.2.2.1.1 ∧ OnTops (membersOf x) y.2.2.1.2) ∧ TiePinned y.2.2.2 o.stack[0]!.oracle μ' o' s')
    fun y μ' => ∀ q ∈ y.1.2.members, ∀ n < volume q.1.axes, q.1.Among q.2 (scene y f oracles u μ') n := fun r h => by
  unfold frontFrom
  refine wp_bind (wp_lift fun _ k a => le_antisymm ((st _ _ k rfl).loss fun _ ⟨⟨numbers, _, x⟩, _, le, q, e⟩ => e ▸ (a _ _ ?_).le) zero_le)
  have k := (Leads.start h (r + 0)).gains (h.state.1.more le)
  obtain ⟨given, fine⟩ := q.1.fine
  refine wp_bind (wp_lift (wp_ghost (wp_bind (wp_lift (wp_require fun ⟨_, all⟩ => wp_bind (k.pass spec_commitWords fun words μ₁ _ _ k _ g => ?_))))))
  let θ := scene ((numbers, x), words, ()) f oracles u μ₁
  refine wp_bind (k.use (spec_batchInSets (entriesOf x θ) (entries_fit fine θ)) fun y μ₂ _ _ k l p => wp_bind (wp_get (wp_bind
    (k.pass spec_tie fun t μ₃ _ _ k' l' ⟨a, _, _, _, width, _, _, fixed, rows⟩ => wp_pure ?_))))
  have keeps := l.keeps.trans l'.keeps; have old w m := (g.2.2.2 w m).2.1
  have e : scene ((numbers, x), words, y, t) f oracles u μ₃ = θ := by simp only [θ, scene, wordsAt_congr fun w m => (keeps _ (old w m)).2]
  rw [List.map_fst_zip (by simp [q.1.length])] at all
  rw [(stack_same k.later.stack 0).1] at width rows
  refine ⟨μ₃, k'.1, k'.2, ⟨q, all, fun w m => ⟨(g.2.2.2 w m).1, (keeps _ (old w m)).1⟩, p, a, fixed, fun pad => tied_of_gaps pad width rows⟩, fun z => ?_⟩
  beta_reduce at z ⊢; rw [e] at z ⊢
  exact (k'.3 (by simpa using z)).imp_right fun z => (entries_listed fine θ).1 (cards ▸ z)
attribute [local instance] strictWalk
theorem lowers {d₀ due} (good : ∀ a ∈ due, a.Sound) (takes : ∀ A, Taking (Ground γ w A) d₀) (h : A → (∀ a ∈ due, a.Zero γ.θ) → A') :
    Lowers d₀ (Ground γ w A) (Ground γ w A') due := fun d _ r n s => by
  have via {A A' d v} (n : d₀.Near d) (s : StandsOn (Ground γ w A) d v r) (h : A → A') : StandsOn (Ground γ w A') d v r := ⟨s.1, (takes _).near n, s.2.2.mono h rfl⟩
  by_cases all : ∀ a ∈ due, a.Zero γ.θ
  · exact (goes_descend (Ground.floor False.elim) good (by simp) (fun _ _ k => (k.ne rfl).elim) (fun _ _ _ _ => Ground.joins fun a _ => a)
      (via n s (h · all))).mono fun _ _ _ q => ⟨q.1, q.2.1⟩
  · exact (goes_descend_fails (I' := Ground γ w False) (Ground.floor id) (Ground.floor False.elim) (Ground.floor id) good (by simp) (fun _ _ k => (k.ne rfl).elim)
      (fun _ => ⟨Ground.joins fun a _ => a, Ground.joins fun a _ => a, fun ne => Ground.joins fun _ => ne⟩) (.inl (by simpa using all))
      ((takes _).near n) (via n s fun _ => trivial)).mono fun _ _ _ q => ⟨q.1, via (n.trans q.1) q.2.1 nofun⟩
/-- Up to the delegation. -/
theorem wp_proveFormat (st : States f oracles format C) (cards : c = M.cards ∧ f.cards = M.cards) (fine : o.Fine μ s) (index : IFine i μ o s) :
    let z := o.stack[0]!; z.oracle.code.length = f.length → 0 < z.limbs →
    wp (toDelegation.V (proveFormat.V f (plainly oracles) format fun _ _ => pure ()) 0 0) (i, o, s) fun t p => ∃ μ',
      p.2.1.Fine μ' p.2.2 ∧ IFine p.1 μ' p.2.1 p.2.2 ∧ p.2.1.stack[0]!.oracle = z.oracle ∧ TiePinned t z.oracle μ' p.2.1 p.2.2 ∧
      (Indexing μ' p.1 p.2.1 p.2.2 0 → C (stackRows z)) := fun length limbs => by
  refine wp_toDelegation ?_
  rw [proveFormat_eq]
  refine wp_bind (wp_fromO ((spec_frontFrom (P := ⊤) (st.mono fun _ => (⟨·, trivial⟩)) cards.1 (stackRows o.stack[0]!)).use (Iowed i μ) fine fun y μ' o' s' l h ⟨⟨q, _⟩, all, fixed, sets, pinned⟩ e => ?_))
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
  refine wp_mono (goes_oracles (J := fun l => Ground γ w ((∀ a ∈ l, a.Zero θ) → y.1.2.Holds θ)) (r := 0)
    (idle := fun m => ∀ μ o s, ∃ facts, Spec m μ o s 0 0 facts) (fun l => ⟨fun ts _ _ _ a g => ?_, (trees _).1, fun _ a _ _ _ g => ?_, fun _ _ _ g => ?_⟩)
    (fun l due later sub split => lowers (fun a m => have h := good.rules a (Array.mem_toList_iff.1 (sub m))
      ⟨h.axes.1, fun v m => ⟨h.axes.2.2 v m, (h.axes.2.1 v m).2⟩, h.terms⟩) (fun A => (stands A 0).1)
      fun a b d => a fun u m => (List.mem_append.1 (split m)).elim (b u) (d u))
    (fun p m _ _ _ => ⟨_, spec_close ?_⟩) (fun _ _ _ _ => ⟨_, spec_closeWords⟩) (numbers.symm ▸ q.apart)
    (List.forall_mem_map.2 fun p m => numbers.symm ▸ all _ (List.of_mem_zip m).1) ((stands _ _).2 (.start (Ghost.fine_first h index zero_le) fun k rules => ?_))) ?_
  · exact wp_mono (g.spec (left := fun ts θ => allWorth c ts (gapLeaves y.2.2.1.1 (entriesOf y.1.2 θ))) fun _ _ _ => spec_descendTrees _ fun t m => (a t m).1) fun _ _ k => ⟨k.1, k.2.mono And.left rfl⟩
  · exact (g.mono id (add_zero _)).pass (taken := 0) fun _ _ _ => a ..
  · exact (g.mono id (add_zero _)).pass (taken := 0) fun _ _ _ => ⟨_, spec_flush⟩
  · simp only [List.map_map] at m; obtain ⟨_, -, e⟩ := List.mem_map.1 (List.of_mem_zip m).2; exact e ▸ rfl
  · have k := (((Ghost.fine_first h index zero_le).holds_empty All.empty_start).1 k).1.1
    exact ⟨(e (by rw [← owed, add_comm, ← (trees True).2]; simpa using! k)).2, fun a m => rules a (Array.mem_toList_iff.2 m)⟩
  rintro ⟨_, d⟩ v ⟨⟨rfl, -⟩, k⟩ a b
  obtain ⟨γ', l', g, k⟩ := Ground.exit k trivial a b
  exact ⟨γ'.μ, g.low.o, g.low.i, (stack_same l'.low.stack 0).1.trans same.1, pinned.later l'.low.keeps l'.low.tie,
    fun x => (q.means _ _ holding).1 (k x nofun)⟩
/-- **A commit proof is sound**: the copy is tied, and the committed matrix meets C. -/
theorem wp_toTheEnd {z file} (st : States f oracles format C) (cards : c = M.cards ∧ f.cards = M.cards) (fine : o.Fine μ s) (index : IFine i μ o s)
    (first : o.stack[0]? = some z) (sizes : z.oracle.code.length = f.length ∧ 0 < z.oracle.code.randomness ∧ 0 < z.limbs ∧ z.oracle.rows ≠ 0)
    (pad : z.oracle.code.padStart ≤ z.oracle.code.randomness) :
    wp (toTheEnd.V file (proveFormat.V f (plainly oracles) format fun _ _ => pure ()) none) (i, o, s) fun t _ => Tied t z.oracle ∧ C (stackRows z) := by
  obtain rfl : o.stack[0]! = z := by simp [getElem!_def, first]
  refine wp_then (wp_proveFormat st cards fine index sizes.1 sizes.2.2.1) fun t ⟨i, o', s'⟩ ⟨μ', h, index, same, pinned, e⟩ => ?_
  refine wp_bind (wp_bind (wp_lift (wp_mono (wp_flushI h index) fun _ ⟨_, _⟩ ⟨_, h, index, a, b, _⟩ => wp_pure
    (wp_groundEnding (words := none) (k := fun _ => pure t) h index fun _ u v => wp_pure ⟨pinned.2.2 pad fun r lt => ?_, e (a u)⟩))))
  have m : o'.stack[0]! ∈ o'.stack := by
    by_cases k : 0 < o'.stack.size; · simp [k]
    rw [getElem!_neg o'.stack 0 k] at same; exact absurd (same ▸ rfl) sizes.2.2.2
  exact same ▸ (b v _ m r (same ▸ lt)).2 (same ▸ sizes.2.1) t pinned.1
end Readable.Direct
