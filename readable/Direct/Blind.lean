-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A program without the definitions that rest on a model's words. -/
import Top.Blinded
import Direct.Counts
import Protocol.CircuitInputs
namespace Readable
open KL List Std
def Step.uses : Step → List ℕ | .define _ _ body => ids body | .ghost _ g => g.ids | .query _ f M .. => [f, M] | _ => []
def Start.worded (B : Start) : Start := { B with shown := wordsNumber :: B.shown }
/-- Steps read nothing that is written by them or later. -/
def InOrder : List Step → Prop
  | [] => True
  | x :: l => (∀ i ∈ x.uses, i ∉ (x :: l).flatMap (·.writes)) ∧ InOrder l
variable {S : List ℕ} {O : List (ℕ × ℕ × ℕ)} {ts : List Toss} {l pre : List Step} {x : Step} {d : HashSet ℕ} {i : ℕ}
theorem shows_writes : x.shows ⊆ x.writes := by unfold Step.shows; split <;> simp
theorem madeBy_all {r} : madeBy ts r ⊆ madeBy ts ts.length := fun _ m =>
  let ⟨t, a, b⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨t, take_length ▸ mem_of_mem_take a, b⟩
theorem Step.Ok.uses (h : x.Ok S O ts pre) : x.uses ⊆ S ++ O.map (·.1) ++ (madeBy ts ts.length).map (·.1) ++ pre.flatMap (·.writes) := by
  have seen : seenBy S ts pre ⊆ S ++ O.map (·.1) ++ (madeBy ts ts.length).map (·.1) ++ pre.flatMap (·.writes) := fun i m => by
    simp only [seenBy, mem_append, mem_flatMap] at m ⊢
    exact m.elim (·.elim (.inl ∘ .inl ∘ .inl) fun ⟨x, a, b⟩ => .inr ⟨x, a, shows_writes b⟩) fun m => .inl (.inr (map_subset _ madeBy_all m))
  unfold Step.Ok at h; split at h <;> try exact nil_subset _
  · obtain ⟨a, _, b, -⟩ := h
    refine cons_subset.2 ⟨?_, cons_subset.2 ⟨seen (mem_append_right _ (mem_map_of_mem (f := (·.1)) b)), nil_subset _⟩⟩
    simp only [mem_append, mem_flatMap] at a ⊢
    exact a.imp (fun a => .inl (.inr (mem_map_of_mem (f := (·.1)) a))) (.imp fun x => .imp_right fun m => by cases x <;> simp_all [Step.oracle, Step.writes])
  · exact Subset.trans h.1 seen
  · simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at h; exact Subset.trans h.2.2 seen
theorem Walk.inOrder : ∀ {l pre}, Walk S O ts pre l → ((pre ++ l).flatMap (·.writes)).Nodup →
    (∀ i ∈ l.flatMap (·.writes), i ∉ S ++ O.map (·.1) ++ (madeBy ts ts.length).map (·.1)) → InOrder l
  | [], _, _, _, _ => trivial
  | x :: l, pre, w, n, k => ⟨fun i m u => (mem_append.1 (w.1.uses m)).elim (k i u) fun v => (nodup_append.1 (flatMap_append ▸ n)).2.2 i v i u rfl,
      w.2.inOrder (by simpa using n) fun i m => k i (mem_append_right _ m)⟩
theorem rest_from {Q : ℕ → Prop} : ∀ {l : List Step} {d}, (∀ i ∈ d, Q i) → (∀ id vs body, .define id vs body ∈ l → ∀ i ∈ ids body, Q i → Q id) → ∀ i ∈ l.foldl Step.rest d, Q i
  | [], _, a, _ => a
  | x :: l, d, a, b => rest_from (l := l) (fun i m => by
      unfold Step.rest at m; split at m; swap; · exact a i m
      split at m; swap; · exact a i m
      obtain ⟨j, u, v⟩ := any_eq_true.1 ‹_›
      exact (HashSet.mem_insert.1 m).elim (eq_of_beq · ▸ b _ _ _ (.head _) j u (a j (of_decide_eq_true v))) (a i)) fun _ _ _ m => b _ _ _ (.tail _ m)
theorem rest_keeps : ∀ {l : List Step} {d}, i ∈ d → i ∈ l.foldl Step.rest d
  | [], _, a => a
  | x :: l, d, a => rest_keeps (l := l) (by unfold Step.rest; repeat' split; all_goals simp [a])
theorem rest_closed {id vs body} : ∀ {l : List Step} {d}, InOrder l → .define id vs body ∈ l → i ∈ ids body → i ∈ l.foldl Step.rest d → id ∈ l.foldl Step.rest d
  | _ :: l, _, o, .tail _ m, a, b => rest_closed (l := l) o.2 m a b
  | _ :: l, d, o, .head _, a, b => rest_keeps (l := l) <| by
    have := (rest_from (Q := fun j => j ∈ d ∨ j ∈ flatMap Step.writes (_ :: l)) (fun _ => .inl) (fun _ _ _ m _ _ _ => .inr (mem_flatMap.2 ⟨_, m, .head _⟩)) i b).resolve_right (o.1 i a)
    rw [Step.rest, if_pos (any_eq_true.2 ⟨i, a, decide_eq_true this⟩)]; simp
theorem reachable_cons {roots} : i ∈ (reachable (x :: l).toArray {} roots []).1 ↔ let R := (reachable l.toArray {} roots []).1
    i ∈ R ∨ (¬x matches .query ..) ∧ (∃ j ∈ x.writes, j ∈ R) ∧ i ∈ x.uses := by
  simp only [reachable, foldr_toArray', size_toArray, foldr_cons]
  generalize foldr _ _ l = R
  cases x <;> simp only [Step.uses, Step.writes] <;> (try split) <;> simp_all
theorem reachable_closed {roots} : ∀ {l : List Step}, InOrder l → let R := (reachable l.toArray {} roots []).1
    (∀ i ∈ roots, i ∈ R) ∧ ∀ x ∈ l, (¬x matches .query ..) → ∀ j ∈ x.writes, j ∈ R → ∀ i ∈ x.uses, i ∈ R
  | [], _ => by simp [reachable]
  | y :: l, o => by
    obtain ⟨a, b⟩ := reachable_closed o.2
    simp only [reachable_cons]
    refine ⟨fun i m => .inl (a i m), fun x m q j u v i w => ?_⟩
    replace v := v.resolve_right fun v => o.1 j v.2.2 (mem_flatMap.2 ⟨x, m, u⟩)
    exact (mem_cons.1 m).symm.imp (b x · q j u v i w) fun e : x = y => e ▸ ⟨q, ⟨j, u, v⟩, w⟩
theorem stays_or : (∀ d, x.stays d) ∧ (¬x matches .define ..) ∨ ∃ id vs body, x = .define id vs body := by cases x <;> simp [Step.stays]
theorem filter_stays {f : Step → Bool} (h : ∀ id vs body, f (.define id vs body) = false) : (l.filter (·.stays d)).filter f = l.filter f := by
  rw [filter_filter]; exact filter_congr fun x _ => by cases x <;> simp [Step.stays, h]
theorem draws_stays : draws (l.filter (·.stays d)) = draws l := by simp only [draws, countP_eq_length_filter]; rw [filter_stays fun _ _ _ => rfl]
theorem flatMap_stays {f : Step → List ℕ} (h : ∀ x, f x ⊆ x.writes) (m : i ∈ l.flatMap f) (no : i ∉ d) : i ∈ (l.filter (·.stays d)).flatMap f := by
  obtain ⟨x, a, b⟩ := mem_flatMap.1 m
  refine mem_flatMap.2 ⟨x, mem_filter.2 ⟨a, ?_⟩, b⟩
  obtain ⟨u, -⟩ | ⟨_, _, _, rfl⟩ := @stays_or x; exacts [u d, decide_eq_true (mem_singleton.1 (h _ b) ▸ no)]
theorem seenBy_stays (w : wordsNumber ∈ d) (m : i ∈ seenBy (wordsNumber :: S) ts l) (no : i ∉ d) : i ∈ seenBy S ts (l.filter (·.stays d)) := by
  simp only [seenBy, mem_append, mem_cons, draws_stays] at m ⊢
  exact m.imp_left (.imp (·.resolve_left (no <| · ▸ w)) (flatMap_stays (fun _ => shows_writes) · no))
theorem Walk.stays (w : wordsNumber ∈ d) : ∀ {l pre}, Walk (wordsNumber :: S) O ts pre l → (∀ x ∈ l, x.stays d → ∀ i ∈ x.uses, i ∉ d) →
    Walk S O ts (pre.filter (·.stays d)) (l.filter (·.stays d))
  | [], _, _, _ => trivial
  | x :: l, pre, h, k => by
    have ih := h.2.stays w fun y m => k y (.tail _ m)
    rw [filter_append, filter_cons] at ih; rw [filter_cons]
    split at ih <;> rename_i s <;> simp only [s, if_true, Bool.false_eq_true, if_false, filter_nil, append_nil] at ih ⊢; swap; · exact ih
    have sub (a : x.uses ⊆ seenBy (wordsNumber :: S) ts pre) : x.uses ⊆ _ := fun i m => seenBy_stays w (a m) (k x (.head _) s i m)
    have same (l : List Step) : let m := l.filter (·.stays d); m.flatMap (·.oracle) = l.flatMap (·.oracle) ∧ m.any (·.opensIndex) = l.any (·.opensIndex) ∧
        ∀ b, m.foldl Step.clears b = l.foldl Step.clears b := by
      induction l with | nil => simp | cons x l ih => ?_
      rw [filter_cons]; split; · simp [ih]
      obtain ⟨u, -⟩ | ⟨_, _, _, rfl⟩ := @stays_or x; exacts [absurd (u d) ‹_›, ih]
    refine ⟨?_, ih⟩
    have h := h.1
    unfold Step.Ok at h ⊢; simp only [same, draws_stays]; split at h <;> try exact h
    · exact ⟨sub h.1, h.2⟩
    · simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at h ⊢; exact ⟨h.1, h.2.1, sub h.2.2⟩
theorem without_stays : ∀ {l s s'}, InOrder l → (∀ x ∈ l, if x.stays d then ∀ i ∈ x.uses ++ x.writes, i ∉ d else ∃ i ∈ x.uses, i ∈ d) →
    (∀ i, if i ∈ d then i ∈ l.flatMap (·.writes) ++ s else (i ∈ s ↔ i ∈ s')) → without (l.filter (·.stays d)) s' = without l s
  | [], _, _, _, _, _ => rfl
  | x :: l, s, s', o, k, e => by
    have ih {s s'} := without_stays (s := s) (s' := s') o.2 fun y m => k y (.tail _ m)
    have k := k x (.head _); have o := o.1
    rw [filter_cons]; split at k <;> rename_i c
    · have same : x.uses.any (· ∈ s') = x.uses.any (· ∈ s) := Bool.eq_iff_iff.2 (by simp only [any_eq_true, decide_eq_true_eq]; grind)
      have a : without _ s' = without l s := ih (by grind)
      have b id : without _ (id :: s') = without l (id :: s) := ih (by grind)
      rw [if_pos c]; cases x <;> simp only [without, a, b] <;> exact same ▸ rfl
    · obtain ⟨u, -⟩ | ⟨id, _, _, rfl⟩ := @stays_or x; · exact absurd (u d) c
      obtain ⟨j, u, v⟩ := k
      rw [if_neg c, without]
      exact (ih (by grind [Step.writes, Step.stays])).trans (if_pos (any_eq_true.2 ⟨j, u, by grind⟩)).symm

namespace Program
variable {B : Start} {P : Program}
/-- **What the verifier reads doesn't rest on the words.** -/
structure Blind (P : Program) (roots : List ℕ) : Prop where
  order : InOrder P.steps
  steps : ∀ x ∈ P.steps, if x.stays (resting P.steps) then ∀ i ∈ x.uses ++ x.writes, i ∉ resting P.steps else ∃ i ∈ x.uses, i ∈ resting P.steps
  roots : ∀ i ∈ roots, i ∉ resting P.steps
theorem words_rest : wordsNumber ∈ resting l := rest_keeps (by simp)
theorem rests (m : i ∈ resting l) : i = wordsNumber ∨ ∃ vs body, .define i vs body ∈ l :=
  rest_from (Q := fun i => i = _ ∨ ∃ vs body, .define i vs body ∈ l) (by simp) (fun _ _ _ m _ _ _ => .inr ⟨_, _, m⟩) i m
theorem Tidy.writer (t : P.Tidy B) {y} (a : x ∈ P.steps) (b : y ∈ P.steps) (u : i ∈ x.writes) (v : i ∈ y.writes) : x = y := by
  have := t.new.1.of_append_left.of_append_right; rw [flatMap_append] at this
  by_contra ne; exact @Pairwise.forall _ _ _ ⟨fun _ _ => disjoint_symm⟩ (nodup_flatMap.1 this.of_append_right).2 _ a _ b ne _ u v
theorem Tidy.rests (t : P.Tidy B) (m : i ∈ resting P.steps) : i ∉ P.base ++ P.definitions.flatMap (·.writes) ++ (madeBy P.tosses P.tosses.length).map (·.1) ∧
    (i = wordsNumber ∨ Numbered i) := by
  have n := t.new; have l := forall_mem_map.2 t.listed.2 i; have w := n.2 i
  replace m := (Program.rests m).imp_right fun ⟨_, _, m⟩ => (mem_flatMap (f := Step.writes)).2 ⟨_, m, .head _⟩
  simp only [written, base, flatMap_append, nodup_append, mem_append, wordsNumber, Numbered, IsListed] at *; grind
def _root_.Readable.Start.Old (B : Start) : Prop := ∀ i ∈ B.shown ++ B.oracles.map (·.1), ¬Numbered i ∧ i ≠ wordsNumber
/-- The test: the words aren't reached from these arrays, among which are all that steps over other fields write. -/
theorem Tidy.blind (t : P.Tidy B.worded) (old : B.Old) {roots} (ghosts : ∀ id g, .ghost id g ∈ P.steps → id ∈ roots)
    (test : wordsNumber ∉ (reachable P.steps.toArray {} roots []).1) : P.Blind roots := by
  have n := t.new; have l := forall_mem_map.2 t.listed.2
  have first i (m : i ∈ P.found B ++ (P.oracles B).map (·.1)) : i ∈ P.base ∨ ¬Numbered i ∧ i ≠ wordsNumber := by
    have := old i; cases e : P.index <;> simp only [found, oracles, e, Option.toList, map_append, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, Numbered, wordsNumber] at * <;> grind
  have o : InOrder P.steps := t.walk.inOrder (flatMap_append ▸ n.1.of_append_left.of_append_right).of_append_right fun i m u => by
    have := first i; have := l i; have := n.2 i
    change i ∈ wordsNumber :: P.found B ++ (P.oracles B).map (·.1) ++ _ at u
    simp only [written, base, flatMap_append, nodup_append, mem_append, mem_cons, wordsNumber, Numbered, IsListed] at *; grind
  obtain ⟨a, b⟩ := reachable_closed (roots := roots) o
  have far i m u := test (rest_from (Q := fun i => i ∈ _ → _) (d := {wordsNumber}) (by simp) (fun _ _ _ m i u k v => k (b _ m nofun _ (.head _) v i u)) i m u)
  have only {x i} (m : x ∈ P.steps) (u : i ∈ x.writes) (v : i ∈ resting P.steps) : ∃ vs body, x = .define i vs body := by
    refine (Program.rests v).elim (fun e => absurd (n.2 i (by simp only [written, flatMap_append, mem_append, mem_flatMap]; grind)) ?_) fun ⟨_, _, w⟩ => ⟨_, _, t.writer m w u (.head _)⟩
    rw [e]; unfold Numbered; decide
  refine ⟨o, fun x m => ?_, fun i m u => far i u (a i m)⟩
  split <;> rename_i s
  · refine forall_mem_append.2 ⟨fun i u v => ?_, fun i u v => let ⟨_, _, e⟩ := only m u v; by simp [e, Step.stays, v] at s⟩
    cases x <;> try cases u
    case define => exact of_decide_eq_true s (rest_closed o m u v)
    case ghost => exact far i v (b _ m nofun _ (.head _) (a _ (ghosts _ _ m)) i u)
    all_goals obtain ⟨p, q, e⟩ := append_of_mem m; obtain ⟨-, ⟨c, _, k, -⟩, -⟩ := walk_append.1 (e ▸ t.walk); have r := t.rests v
    · refine (mem_append.1 c).elim (fun c => by have := first _ (mem_append_right _ (mem_map_of_mem c)); grind) fun c => ?_
      obtain ⟨y, u, w⟩ := mem_flatMap.1 c
      obtain ⟨_, _, rfl⟩ := only (x := y) (e ▸ mem_append_left _ u) (by cases y <;> simp_all [Step.oracle, Step.writes]) v; cases w
    · cases mem_singleton.1 ‹_›; exact r.1 (mem_append_right _ (mem_map_of_mem (madeBy_all k)))
  · obtain ⟨u, -⟩ | ⟨id, _, _, rfl⟩ := @stays_or x; · exact absurd (u _) s
    refine (rest_from (Q := fun j => j ∈ resting P.steps ∧ (j = id → _)) (d := {wordsNumber}) ?_ (fun j _ _ k i u v => ⟨rest_closed o k u v.1, ?_⟩) id (show id ∈ resting _ by simpa [Step.stays] using s)).2 rfl
    · simp only [HashSet.singleton_eq_insert, HashSet.insert_eq_insert, HashSet.mem_insert, HashSet.not_mem_empty, or_false, beq_iff_eq, forall_eq']
      refine ⟨words_rest, fun e => absurd (n.2 id (by simp only [written, flatMap_append, mem_append, mem_flatMap]; grind [Step.writes])) ?_⟩
      rw [← e]; unfold Numbered; decide
    · rintro rfl; cases t.writer m k (.head _) (.head _); exact ⟨i, u, v.1⟩
variable {roots} (b : P.Blind roots)
theorem written_blinded : P.blinded.written <+ P.written := ((Sublist.refl _).append (((Sublist.refl _).append filter_sublist).flatMap _)).append_right _
include b
theorem Blind.visible (m : i ∈ P.visible B.worded) (r : i ∈ roots) : i ∈ P.blinded.visible B := seenBy_stays words_rest m (b.roots i r)
theorem Blind.tidy (t : P.Tidy B.worded) (checks : ∀ c ∈ P.checks, ids c.terms ⊆ roots) : P.blinded.Tidy B :=
  { t with
    walk := t.walk.stays words_rest fun x m s i u => (if_pos s).mp (b.steps x m) i (mem_append_left _ u)
    tossed := ⟨draws_stays.trans t.tossed.1, t.tossed.2⟩, new := ⟨t.new.1.sublist written_blinded, fun i m => t.new.2 i (written_blinded.subset m)⟩
    checks c m := (t.checks c m).imp_right (.imp_left fun a i u => mem_append.2 ((mem_append.1 (a u)).imp_left (b.visible · (checks c m u)))) }
theorem Blind.seen (words : P.circuit.bind (·.words) = some wordsNumber) : P.blinded.seen = { P.seen with circuit := P.blinded.circuit } := by
  have : P.blinded.circuit.bind (·.words) = none := by unfold blinded; cases P.circuit <;> rfl
  simp only [Program.seen, this, words]; congr 1
  refine without_stays b.order b.steps fun i => ?_
  split <;> rename_i m
  · exact mem_append.2 ((Program.rests m).symm.imp (fun ⟨_, _, m⟩ => mem_flatMap.2 ⟨_, m, .head _⟩) mem_singleton.2)
  · simpa using fun e : i = _ => m (e ▸ words_rest)
omit b
theorem ruled_blinded {rule} (h : ∀ id n rows r, .commit id n rows r ∈ P.steps → rule r) : P.blinded.Ruled rule :=
  ⟨fun _ _ _ _ m => h _ _ _ _ (mem_of_mem_filter m), by unfold blinded; cases P.circuit <;> rfl⟩
theorem counted_blinded (h : P.Counted) : P.blinded.Counted := h.like (filter_stays fun _ _ _ => rfl) rfl 0 (forall₂_same.2 fun _ _ => ⟨rfl, rfl, le_rfl⟩)
theorem tied_blinded {z} (h : Tied P.steps P.tosses z) (rows : 13 ∉ resting P.steps) : Tied P.blinded.steps P.tosses z :=
  let ⟨p, q, e, a, c⟩ := h; ⟨_, _, by rw [← filter_append, ← e]; rfl, flatMap_stays (fun _ _ => id) a rows, by rwa [draws_stays]⟩
end Program
end Readable
