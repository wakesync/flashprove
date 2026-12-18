-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- finish keeps the form of a program. -/
import Direct.Finish
import Direct.Tidy
namespace Readable
open KL List
def Step.bare : Step → Step | .define id .. => .define id [] [] | x => x
variable {S : List ℕ} {O : List (ℕ × ℕ × ℕ)} {ts ts' : List Toss} {l l' pre pre' : List Step} {x : Step} {f : KL.Name → KL.Name}
theorem bare_congr {α : Type} (g : Step → α) (h : l'.map Step.bare = l.map Step.bare) (e : ∀ x, g x.bare = g x := by intro x; cases x <;> rfl) :
    l'.map g = l.map g := by simpa only [map_map, Function.comp_def, e] using congrArg (map g) h
theorem draws_bare (h : l'.map Step.bare = l.map Step.bare) : draws l' = draws l := by
  simpa [draws, countP_map] using congrArg (countP id) (bare_congr (·.isDraw) h)
theorem flat_bare {α : Type} (g : Step → List α) (h : l'.map Step.bare = l.map Step.bare) (e : ∀ x, g x.bare = g x := by intro x; cases x <;> rfl) :
    l'.flatMap g = l.flatMap g := congrArg flatten (bare_congr g h e)
theorem seenBy_bare (h : l'.map Step.bare = l.map Step.bare) : seenBy S ts l' = seenBy S ts l := by
  rw [seenBy, seenBy, draws_bare h, flat_bare (·.shows) h]
theorem Walk.alike (all : Forall₂ (fun x y => y.bare = x.bare ∧ ∀ pre, x.Ok S O ts pre → y.Ok S O ts pre) l l')
    (h : pre'.map Step.bare = pre.map Step.bare) (w : Walk S O ts pre l) : Walk S O ts pre' l' := by
  induction all generalizing pre pre' with
  | nil => trivial
  | cons a _ ih =>
    refine ⟨a.2 _ (w.1.move (seenBy_bare h ▸ Subset.refl _) (fun q m _ => flat_bare (·.oracle) h ▸ m) (draws_bare h ▸ Subset.refl _)
      (draws_bare h).ge fun _ => ⟨?_, ?_⟩), ih (by simp [h, a.1]) w.2⟩
    · simpa only [foldl_map] using congrArg (foldl (fun c (g : Bool → Bool) => g c) true) (bare_congr (fun x c => x.clears c) h)
    · simpa only [any_map] using! congrArg (any · id) (bare_congr (·.opensIndex) h)
theorem bare_renamed : (l.map (·.renamed f)).map Step.bare = l.map Step.bare := by
  rw [map_map]; exact map_congr_left fun x _ => by cases x <;> rfl
theorem Walk.renamed {π} (w : Walk S O ts [] l) : Walk S O ts [] (l.map (·.renamed (moving π))) := by
  refine .alike (forall₂_map_right_iff.2 (forall₂_same.2 fun x _ => ⟨by cases x <;> rfl, fun pre h => ?_⟩)) rfl w
  cases x <;> try exact h
  refine ⟨(ids_renamed _).symm ▸ h.1, ⟨?_, fun t m v u => ?_⟩, h.2.2⟩
  · rw [names_renamed]; exact forall_mem_map.2 fun k m => (h.2.1.1 k m).imp_right nofun
  · obtain ⟨t, m, u⟩ := mem_flatMap.1 (free_renamed _ ▸ mem_flatMap.2 ⟨t, m, u⟩); exact h.2.1.2 t m u
theorem Toss.Moved.ok {π t t'} (h : Toss.Moved π t t') (below : ∀ k < t.runs.size, π k < t.runs.size) (ok : t.Ok) : t'.Ok := by
  refine ⟨h.rest.1 ▸ ok.1, ?_, fun q m => ?_⟩
  · rw [(h.rest.2.2.map _).sum_eq, h.rest.2.2.all_eq]; exact ok.2.1
  · obtain ⟨q, m', rfl⟩ := mem_map.1 (h.made.mem_iff.1 m)
    have := ok.2.2 q m'
    exact ⟨by simpa [← Array.length_toList, h.rest.2.2.length_eq] using below _ (by simpa using this.1), (h.counts _).symm ▸ this.2⟩
/-- Toss by toss the same arrays are made. -/
def SameMade : List Toss → List Toss → Prop :=
  Forall₂ fun t t' => (t'.made.toList.map fun q => (q.1, q.2.2)).Perm (t.made.toList.map fun q => (q.1, q.2.2))
theorem SameMade.perm (h : SameMade ts ts') (r) : (madeBy ts' r).Perm (madeBy ts r) := by
  induction h generalizing r with
  | nil => rfl
  | cons a _ ih => cases r; exacts [.nil, a.append (ih _)]
theorem Tied.alike {z} (same : SameMade ts ts') (h : l'.map Step.bare = l.map Step.bare) : Tied l ts z → Tied l' ts' z := by
  rintro ⟨pre, post, rfl, a, b⟩
  obtain ⟨pre', post', rfl, e, -⟩ := map_eq_append_iff.1 (h.trans map_append)
  exact ⟨_, _, rfl, flat_bare (·.writes) e ▸ a, draws_bare e ▸ same.length_eq ▸ (SameMade.perm (forall₂_drop _ same) _).mem_iff.2 b⟩
variable {B : Start} {P Q : Program}
/-- Q has the form of P. -/
structure Program.Alike (P Q : Program) : Prop where
  steps : Q.steps.map Step.bare = P.steps.map Step.bare
  made : SameMade P.tosses Q.tosses
  fixed : Q.data = P.data ∧ Q.drawn = P.drawn
  index : ∃ π, Q.index = P.index.map fun q => (q.1, q.2.map (·.renamed (moving π)))
theorem Program.Alike.found (h : P.Alike Q) : Q.found B = P.found B ∧ Q.oracles B = P.oracles B := by
  obtain ⟨π, e⟩ := h.index
  simp only [Program.found, Program.oracles, base, h.fixed, e]; cases P.index <;> simp [indexSizes_renamed]
theorem Program.Alike.visible (h : P.Alike Q) : (Q.visible B).Perm (P.visible B) := by
  rw [Program.visible, h.found.1, seenBy_bare h.steps]; exact ((h.made.perm _).map _).append_left _
theorem Program.Alike.written (h : P.Alike Q) : Q.written.Perm P.written := by
  obtain ⟨π, e⟩ := h.index
  rw [Program.written, h.fixed.2, ← h.made.length_eq, flat_bare (·.writes) (l := P.definitions ++ P.steps)]
  · exact ((h.made.perm _).map _).append_left _
  · simp only [map_append, h.steps, definitions, e]; cases P.index <;> simp [-map_map, bare_renamed]
theorem Program.Alike.tidy (h : P.Alike Q) (y : P.Tidy B) (walk : Walk (P.found B) (P.oracles B) P.tosses [] Q.steps) (ok : ∀ t ∈ Q.tosses, t.Ok)
    (checks : ∀ c ∈ Q.checks, ∃ π, ∃ d ∈ P.checks, c = { d with terms := renamed (moving π) d.terms }) : Q.Tidy B := by
  obtain ⟨π, e⟩ := h.index
  have written := h.written
  refine ⟨h.found.1 ▸ h.found.2 ▸ walk.mono (Subset.refl _) (Subset.refl _) fun r => (h.made.perm r).symm.subset,
    ⟨(draws_bare h.steps).trans (y.tossed.1.trans h.made.length_eq), ok⟩, ⟨written.nodup_iff.2 y.new.1, fun i m => y.new.2 i (written.subset m)⟩,
    h.fixed.1 ▸ y.listed, fun c m => ?_, fun q m => ?_⟩
  · obtain ⟨π, d, m', rfl⟩ := checks c m
    obtain ⟨a, b, c⟩ := y.checks d m'
    exact ⟨a, (ids_renamed _).symm ▸ Subset.trans b (h.visible.append_right _).symm.subset,
      (names_renamed _).symm ▸ forall_mem_map.2 fun k m => h.made.length_eq ▸ c k m⟩
  · obtain ⟨q, m', rfl⟩ := Option.map_eq_some_iff.1 (e ▸ m)
    obtain ⟨a, b, ⟨c, r, body, last⟩, few, u, v, w, walk⟩ := y.index q m'
    refine ⟨a, ?_, ⟨c, r, _, by rw [getLast?_map, last]; rfl⟩, few, h.fixed.1 ▸ u, v, w, h.fixed.2 ▸ walk.renamed⟩
    exact (all_map.trans (congrArg _ (funext fun x => by cases x <;> rfl))).trans b

theorem mem_zipWith {α β γ : Type} {g : α → β → γ} {l m c} (h : c ∈ zipWith g l m) : ∃ q ∈ zip l m, g q.1 q.2 = c :=
  mem_map.1 (map_uncurry_zip_eq_zipWith ▸ h : c ∈ map (Function.uncurry g) _)
/-! ## The new order -/
variable {orders}
theorem Program.Orders.alike (h : P.Orders orders) : P.Alike (P.arranged orders) := by
  refine ⟨by rw [arranged_eq]; exact bare_renamed, ?_, ⟨rfl, rfl⟩, _, by rw [arranged_eq]⟩
  show SameMade _ (zipWith ..); unfold Orders at h; generalize P.tosses = ts, orders.toList = os at h
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (by simpa [-Array.toList_map, Function.comp_def] using (Toss.moved _ a).made.map fun q => (q.1, q.2.2)) ih
theorem Program.Orders.tidy (h : P.Orders orders) (y : P.Tidy B) : (P.arranged orders).Tidy B := by
  refine h.alike.tidy y (by rw [arranged_eq]; exact y.walk.renamed) (fun t m => ?_) (by rw [arranged_eq]; exact forall_mem_map.2 fun d m => ⟨_, d, m, rfl⟩)
  replace m := mem_zipWith m; obtain ⟨⟨t, o⟩, m, rfl⟩ := m
  have p := forall₂_zip h m; have len := p.length_eq.trans length_range
  refine (t.moved p).ok (fun k lt => ?_) (y.tossed.2 t (of_mem_zip m).1)
  rw [placeIn, if_pos (len ▸ lt), ← len]; exact idxOf_lt_length_of_mem (p.mem_iff.2 (mem_range.2 lt))

/-! ## The inputs -/
theorem mem_pieces {drawn q} : ∀ {l i r fed}, q ∈ pieces drawn l i r fed → (∃ id ∈ l.flatMap (·.shows), q.2.2 = some (.leaf id)) ∨
    (∃ k < r + draws l, q ∈ drawn k) ∨ ∃ y ∈ fed, y.1 < i + l.length ∧ q.2.2 = some (.leaf y.2.id)
  | x :: l, i, r, fed, m => by
    replace m := (mem_append.1 m).imp_left mem_append.1
    obtain (m | m) | m := m
    · split at m
      · split at m <;> simp at m; exact .inl ⟨_, .head _, m ▸ rfl⟩
      · exact .inr (.inl ⟨r, by simp [draws, Step.isDraw], m⟩)
      · cases m
    · replace m := mem_map.1 m; obtain ⟨y, m, rfl⟩ := m
      exact .inr (.inr ⟨y, takeWhile_subset _ m, by have := mem_takeWhile_imp m; simp at this ⊢; omega, rfl⟩)
    · refine (mem_pieces (l := l) (i := i + 1) m).imp (.imp fun _ => .imp_left (mem_append_right _)) (.imp (.imp fun k => .imp_left fun lt => ?_)
        (.imp fun y a => ⟨dropWhile_subset _ a.1, by simp; omega, a.2.2⟩))
      cases x <;> simp [draws, Step.isDraw] at lt ⊢ <;> omega
theorem inputs_ok {xs : List Piece} {id j} (h : ∀ q ∈ xs, ∀ y ∈ q.2.2, y.ids ⊆ seenBy S ts pre ∧ ∀ k ∈ y.names, k.1 < draws pre) :
    (Step.define id [j] (inputTerms xs j)).Ok S O ts pre := by
  have all : ∀ t ∈ inputTerms xs j, (∀ y ∈ t.fs, y.1.ids ⊆ seenBy S ts pre ∧ ∀ k ∈ y.1.names, k.1 < draws pre) ∧ t.free ⊆ [j] := fun t m => by
    replace m := mem_zipWith m; obtain ⟨⟨⟨shape, c, y⟩, first⟩, m, rfl⟩ := m
    refine ⟨forall_mem_cons.2 ⟨⟨nil_subset _, nofun⟩, forall_mem_map.2 fun y u => h _ (of_mem_zip m).1 y (by simpa using u)⟩, fun v u => ?_⟩
    obtain ⟨u, no⟩ := Term.mem_free.1 u
    dsimp only at u no; generalize mapIdx _ shape = vs at u no
    have : Aff.vars ((first : Ix) + radix vs) = vs := vars_radix vs
    cases y <;> simpa [Term.vars, this, no, flatMap_map] using u
  exact ⟨fun i m => let ⟨t, a, y, b, c⟩ := mem_ids.1 m; ((all t a).1 y b).1 c,
    ⟨fun k m => let ⟨t, a, y, b, c⟩ := mem_names.1 m; .inl (((all t a).1 y b).2 k c), fun t m => (all t m).2⟩, nodup_singleton _⟩
theorem padded_made (t : Toss) : t.padded.made = t.made := by unfold Toss.padded; split <;> rfl
theorem Toss.Ok.padded {t : Toss} (h : t.Ok) : t.padded.Ok := by
  unfold Toss.padded; split; swap; · exact h
  rename_i all
  refine ⟨h.1, ?_, fun q m => ?_⟩
  · have := h.2.1; erw [if_pos (Array.all_toList.trans all)] at this; simpa using Nat.succ_lt_succ this
  · have := h.2.2 q m
    rw [Array.toList_push, map_append, getD_append _ _ _ _ this.1, length_append]; exact ⟨by omega, this.2⟩
namespace Transcript
variable {s : Transcript} {fed}
/-- With an empty definition of the inputs. -/
def raw (s : Transcript) : Program := let p := s.delegated.elim 0 (·.1)
  { s.program #[] #[] with
    steps := s.steps.toList.take p ++ s.delegated.toList.map (.define ·.2.inputs[0]! [] []) ++ s.steps.toList.drop p
    tosses := s.tosses.toList }
theorem renamed_id (ts) : renamed (moving fun _ => id) ts = ts :=
  (map_congr_left fun t _ => congrArg (Term.mk _ _) ((map_congr_left fun ⟨h, _⟩ _ => by cases h <;> rfl).trans (map_id _))).trans (map_id _)
theorem alike : s.raw.Alike (s.program fed orders) := by
  refine ⟨by simp [raw, program, Function.comp_def, Step.bare], ?_, ⟨rfl, rfl⟩, fun _ => id, ?_⟩
  · exact forall₂_map_right_iff.2 (forall₂_same.2 fun t _ => padded_made t ▸ .refl _)
  · have (x : Step) : x.renamed (moving fun _ => id) = x := by cases x <;> simp [Step.renamed, renamed_id]
    simp [this, raw, program]
theorem tidy (y : s.raw.Tidy B) (seen : ∀ q ∈ fed, ∀ d ∈ s.delegated, q.1 ≤ d.1 →
    q.2.id ∈ seenBy (s.raw.found B) s.tosses.toList (s.steps.toList.take d.1)) : (s.program fed orders).Tidy B := by
  refine alike.tidy y ?_ (forall_mem_map.2 fun t m => (y.tossed.2 t m).padded) fun c m => ⟨_, c, m, by rw [renamed_id]⟩
  have walk := y.walk; have count := y.tossed.1
  generalize s.raw.found B = S, s.raw.oracles B = O at *
  simp only [raw, program, splitAt_eq] at walk count ⊢
  cases e : s.delegated <;> simp only [e] at walk count seen ⊢; · exact walk
  rename_i d
  simp only [Option.toList, map, Option.elim, walk_append, nil_append] at walk count ⊢
  refine ⟨⟨walk.1.1, inputs_ok (forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => nofun, fun q m y u => ?_⟩), trivial⟩,
    .alike (forall₂_same.2 fun _ _ => ⟨rfl, fun _ => id⟩) (by simp [Step.bare]) walk.2⟩
  obtain ⟨id, a, b⟩ | ⟨k, lt, a⟩ | ⟨z, a, lt, b⟩ := mem_pieces m
  · cases b.symm.trans u; exact ⟨cons_subset.2 ⟨mem_append_left _ (mem_append_right _ a), nil_subset _⟩, nofun⟩
  · rw [zero_add] at lt
    have big : k < s.tosses.size := by simp [draws] at count lt; omega
    obtain rfl | a := mem_cons.1 a
    · cases u; exact ⟨nil_subset _, forall_mem_singleton.2 lt⟩
    obtain ⟨j, -, rfl⟩ := mem_map.1 a
    cases u; cases c : Array.find? _ _
    · exact ⟨nil_subset _, forall_mem_singleton.2 lt⟩
    · have := Array.mem_of_find?_eq_some c
      rw [padded_made, getElem!_pos s.tosses k big] at this
      exact ⟨cons_subset.2 ⟨mem_append_right _ (mem_map.2 ⟨_, mem_flatMap.2 ⟨_, mem_take_iff_getElem.2 ⟨k, lt_min lt big, rfl⟩,
        mem_map_of_mem (Array.mem_toList_iff.2 this)⟩, rfl⟩), nil_subset _⟩, nofun⟩
  · cases b.symm.trans u
    exact ⟨cons_subset.2 ⟨seen z (by simpa using a) d rfl (by simp at lt; omega), nil_subset _⟩, nofun⟩
end Transcript
/-- **The finished program has the form of the run.** -/
theorem finish_tidy {s s'} (run : finish s = .ok P s') (y : s.raw.Tidy B) (seen : ∀ q ∈ s.fed, ∀ d ∈ s.delegated, q.1 ≤ d.1 →
    q.2.1.id ∈ seenBy (s.raw.found B) s.tosses.toList (s.steps.toList.take d.1)) :
    P.Tidy B ∧ (P.visible B).Perm (s.raw.visible B) ∧ ∀ z, Tied s.raw.steps s.tosses.toList z → Tied P.steps P.tosses z := by
  obtain ⟨-, -, fed, orders, sub, h, rfl⟩ := finish_ok run
  refine ⟨h.tidy (Transcript.tidy y fun q m => ?_), h.alike.visible.trans Transcript.alike.visible,
    fun z t => (t.alike Transcript.alike.made Transcript.alike.steps).alike h.alike.made h.alike.steps⟩
  obtain ⟨q, m', rfl⟩ := sub q m; exact seen q m'
end Readable
