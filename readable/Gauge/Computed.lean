-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- New computed arrays. -/
import Gauge.Written
namespace Readable.Gauge
open KL
theorem mem_ids {ts : List KL.Term} {i} : i ∈ ids ts ↔ ∃ t ∈ ts, ∃ f ∈ t.fs, i ∈ f.1.ids := by simp only [ids, List.mem_flatMap]
theorem rests_concat {l id vs body i} : rests (l ++ [.define id vs body]) i ↔ rests l i ∨ i = id ∧ ∃ j ∈ ids body, rests l j := by
  simp only [rests, dependent_append, dependent]; split <;> rename_i h
  · exact ⟨.inl, (·.resolve_right fun ⟨_, j, a, b⟩ => h j a b)⟩
  · rw [Std.HashMap.mem_insert, or_comm, beq_iff_eq, eq_comm, and_iff_left (by simpa using h)]
variable [Setting] {ω ω' : World} {s : Transcript} {e : State} {b : Bool} {k n : ℕ} {t : KL.Term} {ts : List KL.Term} {name : String}
theorem World.Has.back {i} (h : ω'.Has n i) (le : ω ≤ ω') (old : ω.old i) : ω.Has n i := ⟨old, le.2 i old ▸ h.2⟩
theorem World.Reads.back {i} (h : ω'.grade i ≤ n) (le : ω ≤ ω') (g : ω.Reads k i) : ω.Reads n i := ⟨g.1, g.later le ▸ h⟩
theorem World.Within.back (h : ω'.Within b n t) (le : ω ≤ ω') (g : ω.Within b k t) : ω.Within b n t := by
  cases b; swap; · exact fun f a => ⟨(g f a).1, fun i c => ((h f a).2 i c).back le ((g f a).2 i c).1⟩
  exact ⟨fun f a i c => .back (h.1 f a i c).2 le (g.1 f a i c), (congrArg _ (List.map_congr_left fun f a => (degree_later le (g.1 f a)).symm)).trans_le h.2⟩
theorem has_of_within (h : ∀ t ∈ ts, ω.Within false n t) {i} (m : i ∈ ids ts) : ω.Reads n i := let ⟨t, a, f, b, c⟩ := mem_ids.1 m; (h t a).1 f b i c
theorem within_one (h : ∀ i ∈ ids ts, ω.Reads 1 i) : ∀ t ∈ ts, ω.Within false 1 t := fun t a =>
  have all f c i d := h i (mem_ids.2 ⟨t, a, f, c, d⟩)
  ⟨all, (List.sum_eq_zero (List.forall_mem_map.2 fun f c => by
    have := all f c; unfold World.degree; split <;> first | rfl | simp [Nat.sub_eq_zero_of_le (this _ (.head _)).2])).le⟩
theorem exists_least (h : ∀ t ∈ ts, ω.Within b n t) : ∃ k, (∀ t ∈ ts, ω.Within b k t) ∧ ∀ ω', ω ≤ ω' → ∀ n, (∀ t ∈ ts, ω'.Within b n t) → k ≤ n :=
  ⟨_, Nat.sInf_mem (s := {n | ∀ t ∈ ts, ω.Within b n t}) ⟨n, h⟩, fun _ le _ g => Nat.sInf_le fun t a => (g t a).back le (h t a)⟩
theorem World.Fits.mono {x} (h : ω.Fits x) (le : ω ≤ ω') : ω'.Fits x := by
  cases x <;> try exact h
  · exact ⟨(Has.mono ⟨h.1, le_rfl⟩ le).1, fun t a => (h.2 t a).mono le (le.2 _ h.1).ge⟩
  · exact ⟨h.1.mono le, fun t a => (h.2 t a).mono le (le.2 _ h.1.1).ge⟩
abbrev nextId (s : Transcript) : ℕ := 2 ^ 44 + 16 * s.names.size
/-- The next array has the grade k. -/
def World.next (ω : World) (s : Transcript) (k : ℕ) : World := ⟨s.names.size + 1, Function.update ω.computed (nextId s) k⟩
theorem grade_next (i) : (ω.next s k).grade i = if i = nextId s then k else ω.grade i := by
  simp only [World.grade, World.next, Function.update_apply]; split_ifs <;> first | rfl | (unfold Computed nextId at *; omega)
theorem has_computed : (ω.next s k).Has k (nextId s) := ⟨⟨.inr (by unfold nextId; omega), fun _ => by simp [World.next, nextId]⟩, by simp [grade_next]⟩
variable (m : Means ω s e)
include m
theorem Means.le_next : ω ≤ ω.next s k := ⟨m.size.trans (Nat.le_succ _), fun i a => (grade_next i).trans (if_neg (by
  rintro rfl; have := a.2 (by unfold Computed nextId; omega); have := m.size; unfold nextId at *; omega))⟩
theorem Means.grown {steps x} (fits : ∀ x ∈ steps, (ω.next s k).Fits x) (tight : (∀ i, 2 ≤ (ω.next s k).grade i → ¬Masks i → rests steps.toList i) ∧
    ∀ pre id vs body post, steps.toList = pre ++ .define id vs body :: post → ∀ i ∈ ids body, 2 ≤ (ω.next s k).grade i → rests pre i) :
    Means (ω.next s k) { s with names := s.names.push x, steps } e := have le : ω ≤ ω.next s k := m.le_next
  { m with
    size := by simp [World.next]
    known a c := Sem.mono le (m.known a c), terms := m.terms.imp fun _ _ => .imp_right fun h w c _ l => h w c _ (le.trans l)
    steps := fits, tight, defined _ _ _ _ h _ l := m.defined _ _ _ _ h _ (le.trans l)
    read := ⟨(m.read.1 · · · · |>.mono le), (m.read.2.1 · · |>.mono le), (m.read.2.2.1 · · · · · |>.mono le), (m.read.2.2.2.1 · · · · |>.mono le),
      (m.read.2.2.2.2 · · · · |>.mono le)⟩ }
theorem Means.computed (one : k ≤ 1) {x} : Means (ω.next s k) { s with names := s.names.push x } e :=
  have old i (a : 2 ≤ (ω.next s k).grade i) : 2 ≤ ω.grade i := by rw [grade_next] at a; split at a; omega; exact a
  m.grown (fun x a => (m.steps x a).mono m.le_next) ⟨fun i a => m.tight.1 i (old i a), fun _ _ _ _ _ u i c a => m.tight.2 _ _ _ _ _ u i c (old i a)⟩
theorem Means.ghost (one : k ≤ 1) {g : Ghost} (h : ∀ i ∈ g.ids, ω.Has k i) {x} :
    Means (ω.next s k) { s with names := s.names.push x, steps := s.steps.push (.ghost (nextId s) g) } e :=
  (m.computed one).emit (.ghost _ g) ⟨has_computed.mono le_rfl one, fun i a => (h i a).mono m.le_next (by simp [grade_next])⟩ nofun
theorem Means.define {vs x} (h : ∀ t ∈ ts, ω.Within false k t) (no : ∀ i ∈ ids ts, ¬Masks i) (some : 2 ≤ k → ∃ i ∈ ids ts, 2 ≤ ω.grade i) :
    Means (ω.next s k) { s with names := s.names.push x, steps := s.steps.push (.define (nextId s) vs ts) } e := by
  refine m.grown (forall_push (fun x a => (m.steps x a).mono m.le_next) ⟨has_computed.1, fun t a => (h t a).mono m.le_next (by simp [grade_next])⟩) ?_
  rw [Array.toList_push]
  refine ⟨fun i a c => rests_concat.2 ?_, fun pre id us body post u i c a => ?_⟩
  · rw [grade_next] at a; split at a; exacts [.inr ⟨‹_›, (some a).imp fun j v => ⟨v.1, m.tight.1 j v.2 (no j v.1)⟩⟩, .inl (m.tight.1 i a c)]
  obtain rfl | ⟨post, y, rfl⟩ := post.eq_nil_or_concat'
  · obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' u rfl; exact m.tight.1 i ((has_of_within h c).later m.le_next ▸ a) (no i c)
  · have v := (List.append_inj' (u.trans (List.append_assoc _ (_ :: _) _).symm) rfl).1
    have := m.steps (.define id us body) (Array.mem_toList_iff.1 (by simp [v]))
    exact m.tight.2 _ _ _ _ post v i c ((has_of_within this.2 c).later m.le_next ▸ a)
omit m
theorem within_unmasked (h : ∀ t ∈ ts, ω.Within b n t) : (∀ t ∈ unmasked true ts, ω.Within b n t) ∧ ∀ i ∈ ids (unmasked true ts), ¬Masks i := by
  generalize e : (fun i => if decide (2 ^ 40 ≤ i ∧ i % 8 = 7) then wordsNumber else i) = r
  have is i : ¬Masks (r i) ∧ (¬Masks i → r i = i) ∧ ω.grade (r i) = ω.grade i ∧ (ω.Reads n i → ω.Reads n (r i)) := by
    subst e; dsimp only; split <;> rename_i c
    · have c : Masks i := of_decide_eq_true c
      have := (ω.mask (.inl rfl)).trans (ω.mask (.inr c)).symm
      exact ⟨by decide, (absurd c ·), this, fun u => ⟨.inr ⟨by decide, (absurd · (by decide))⟩, this ▸ u.2⟩⟩
    · exact ⟨fun d => c (decide_eq_true d), fun _ => rfl, rfl, id⟩
  have hd (h : Head) : (h.reid r).ids = h.ids.map r := by cases h <;> rfl
  rw [show unmasked true ts = ts.map (·.reid r) from e ▸ rfl]
  refine ⟨List.forall_mem_map.2 fun t a => ?_, fun i a => ?_⟩; swap
  · simp only [mem_ids, Term.reid, List.mem_map, exists_exists_and_eq_and, hd] at a; obtain ⟨_, -, _, -, j, -, rfl⟩ := a; exact (is j).1
  have := h t a; cases b
  · refine ⟨List.forall_mem_map.2 fun f c => hd _ ▸ List.forall_mem_map.2 fun i d => (is i).2.2.2 (this.1 f c i d), .trans (le_of_eq ?_) this.2⟩
    rw [Term.reid, List.map_map]; refine congrArg _ (List.map_congr_left fun ⟨f, l⟩ _ => ?_)
    cases f <;> cases l <;> simp [World.degree, Head.reid, is]
  · refine List.forall_mem_map.2 fun ⟨f, l⟩ c => ?_
    rw [show f.reid r = f by cases f <;> first | rfl | exact congrArg _ ((is _).2.1 ((this _ c).1 _ (.head _)))]; exact this _ c
omit [Setting] in
theorem overPrime_fs : (overPrime t).fs = t.fs.filter (halves · = none) := by
  unfold overPrime; dsimp only; split; swap; · rfl
  exact (List.filter_eq_self.2 fun f m => decide_eq_true (List.filterMap_eq_nil_iff.1 (List.isEmpty_iff.1 ‹_›) f m)).symm
theorem World.Within.overPrime (h : ω.Within false n t) : ω.Within false n (overPrime t) :=
  ⟨fun f a => h.1 f (List.mem_of_mem_filter (overPrime_fs ▸ a)), .trans (overPrime_fs ▸ (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) h.2⟩
omit [Setting] in
theorem ids_overPrime {i} : i ∈ ids (ts.map overPrime) → i ∈ ids ts := fun a => by
  simp only [mem_ids, List.mem_map, exists_exists_and_eq_and, overPrime_fs] at a ⊢; exact a.imp fun _ => .imp_right (.imp fun _ => .imp_left List.mem_of_mem_filter)
theorem unadvised (h : ∀ t ∈ ts, ω.Within b n t) : advisedIn ts = [] := by
  rw [advisedIn, List.filter_eq_nil_iff.2 fun i a c => ?_]; · rfl
  replace c := of_decide_eq_true c; cases b
  · obtain ⟨_ | ⟨_, -⟩, -⟩ := has_of_within h a <;> unfold Masks at * <;> omega
  · obtain ⟨t, p, f, q, r⟩ := mem_ids.1 a; have := ((h t p f q).2 i (List.mem_append_left _ r)).1.1; omega
/-- **A definition**, over the prime (field 0) or the binary field (1). -/
theorem Means.remember (m : Means ω s e) {a : Arr} {field step} (h : ∀ t ∈ a.body.2, ω.Within (field != 0) n t)
    (kind : field = 0 ∧ step = (.define · · <| List.map overPrime ·) ∨ field = 1 ∧ n ≤ 1 ∧ step = (.ghost · <| .sum · ·)) :
    let r := remember field name a step s.toWritten; ∃ ω', ω ≤ ω' ∧ ω'.Has n r.1 ∧ Means ω' { s with toWritten := r.2 } e := by
  obtain ⟨h, no⟩ := within_unmasked h
  have c : s.toWritten.classed = true := m.plain.2.2.2
  simp only [Readable.remember, bind, get, getThe, MonadStateOf.get, c]
  have none := unadvised h; rw [← c] at none
  generalize unmasked true a.body.2 = ts at h no
  rcases u : s.old (field, a.body.1, ts) with _ | id; swap
  · unfold Written.old at u; split at u; · cases u
    exact ⟨ω, le_rfl, m.defined _ _ _ _ u _ le_rfl _ h, m⟩
  dsimp only; erw [if_neg fun k : _ ∧ _ ≠ _ ∧ _ => k.2.1 none]
  obtain ⟨k, h, least⟩ := exists_least h
  have le := least _ le_rfl _ ‹∀ t ∈ ts, ω.Within _ n t›
  have : Means (ω.next s k) { s with names := s.names.push (nextId s, name), steps := s.steps.push (step (nextId s) a.body.1 ts) } e := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, one, rfl⟩ := kind
    · refine m.define (List.forall_mem_map.2 fun t a => (h t a).overPrime) (fun i a => no i (ids_overPrime a)) fun two => by_contra fun none => ?_
      refine absurd (two.trans (least _ le_rfl 1 (within_one fun i a => .back (Nat.le_of_not_lt fun lt => none ⟨i, ?_, lt⟩) le_rfl (has_of_within h a)))) (by decide)
      obtain ⟨t, p, f, q, r⟩ := mem_ids.1 a
      refine mem_ids.2 ⟨_, List.mem_map_of_mem p, f, overPrime_fs ▸ List.mem_filter.2 ⟨q, decide_eq_true ?_⟩, r⟩
      unfold halves; split <;> first | rfl | cases r | skip
      · exact if_neg (by rintro rfl; exact absurd (lt.trans_eq ω.half) (by decide))
      · contradiction
    · refine m.ghost (le.trans one) fun i u => ?_
      obtain ⟨j, d, rfl⟩ := List.mem_map.1 u
      obtain d | d := List.mem_append.1 (List.mem_of_mem_filter d)
      · obtain ⟨t, p, f, q, r⟩ := mem_ids.1 d; exact (h t p f q).2 j (List.mem_append_left _ r)
      · obtain ⟨c, y, rfl⟩ := List.mem_map.1 d; obtain ⟨t, p, y⟩ := List.mem_flatMap.1 y; obtain ⟨f, q, r⟩ := List.mem_flatMap.1 y
        exact (h t p f q).2 _ (List.mem_append_right _ (List.mem_map_of_mem r))
  refine ⟨_, m.le_next, has_computed.mono le_rfl le, { this with defined _ _ _ _ u := ?_ }⟩
  erw [Std.HashMap.getElem?_insert] at u; split at u; swap; · exact this.defined _ _ _ _ u
  cases u; cases eq_of_beq ‹_›; exact fun _ l _ g => has_computed.mono l (least _ (m.le_next.trans l) _ g)
end Readable.Gauge
