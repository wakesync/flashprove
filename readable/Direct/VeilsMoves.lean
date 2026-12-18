-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test of Protocol/ForProofs/Veils, on the compiler's moves. -/
import Protocol.ForProofs.Veils
import Direct.HonestPlan
namespace Readable.Direct
open KL List

/-- kept has the oracles of the start, and rules says by tree how leaves are hashed. -/
structure Listing.Hides (L : Listing) (x : Shown) (kept : List (ℕ × ℕ × ℕ)) (rules : List ℕ) (tie : List (ℕ × ℕ × ℕ)) (copyRows places : ℕ) : Prop where
  is : x.answers = answersIn L.covers ∧ x.opened = queried L.moves ∧ x.revealed = L.revealed
  apart : (L.moves.flatMap (·.news)).Nodup
  roomy : roomy [] [] L.moves
  keyed : L.covers.map (·.1) = L.moves.filterMap (fun | .send id _ | .commit id .. => some id | _ => none) ∧ L.covers.length ≤ 2 ^ 22
  sends : ∀ id s c, .send id s ∈ L.moves → (id, c) ∈ L.covers → id < 2 ^ 34 ∧ x.message copyRows id s c
  commits : ∀ q ∈ (commits L.moves).zipIdx, ∃ v, (q.1.1, .oracle v) ∈ L.covers ∧ q.1.1 < 2 ^ 34 ∧ 0 < q.1.2.2 ∧ x.oracle q.1.1 q.1.2.1 q.1.2.2 (rules.getD q.2 0) v
  oracles : ∀ q ∈ x.oracles, (q.1, .oracle q.2.2) ∈ L.covers ∧ ∃ n, .commit q.1 n q.2.1 ∈ L.moves
  points : ∀ q ∈ x.points, ∀ a s b, L.moves = a ++ .send q.1 s :: b → ∃ k, (q.2.1, k, q.2.2) ∈ madeIn a
  opened : ∀ q ∈ queriesIn L.moves, width q.1 = 16 ∧ q.2 ∈ kept ++ KL.commits L.moves
  tied : x.answers.filter (·.2.1 = copy) = tie ∧ asked L.moves KL.given ≤ places
  primes : (primesIn L.covers).length ≤ 2 ^ 12

theorem drawn_eq (ms : List Move) : drawn ms = (madeIn ms).map (·.1) := by
  rw [madeIn, map_flatMap]; exact flatMap_congr fun m _ => by cases m <;> rfl
theorem keys_news {α} {g : Move → Option α} {key : α → ℕ} (k : ∀ m, ∀ a ∈ g m, key a ∈ m.news) : ∀ ms : List Move, (ms.filterMap g).map key <+ ms.flatMap (·.news)
  | [] => .slnil
  | m :: ms => by
    rw [filterMap_cons, flatMap_cons]; split
    exacts [(keys_news k ms).trans (sublist_append_right ..), (singleton_sublist.2 (k m _ ‹_›)).append (keys_news k ms)]
theorem lookup_behind {α} {l m : List (ℕ × α)} {i} (h : ∀ q ∈ l, q.1 ≠ i) : (l ++ m).lookup i = m.lookup i := by
  rw [lookup_append, lookup_eq_none_iff.2 fun q u => by simpa using (h q u).symm]; rfl
theorem follows_of {ans z shape} : ∀ {l seen}, (∀ a m b, l = a ++ m :: b → ∀ q ∈ m.takes, q.1 = ans →
    (seen = true ∨ z ∈ a.flatMap showsOf) ∧ m = .send ans shape) → follows ans z shape seen l
  | [], _, _ => rfl
  | m :: l, _, h => decide_eq_true ⟨fun q u v => by obtain ⟨x, rfl⟩ := h [] m l rfl q u v; cases u; exact ⟨x.resolve_right nofun, rfl, rfl⟩,
      follows_of fun a n b e q u v => (h (m :: a) n b (e ▸ rfl) q u v).imp_left fun x => by simpa [or_assoc] using x⟩
theorem takes_news {m : Move} {q} (h : q ∈ m.takes) : q.1 ∈ m.news := by
  cases m <;> try (cases h <;> exact .head _)
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Move.news, e]
theorem made_shows {a : List Move} {q} (h : q ∈ madeIn a) : q.1 ∈ a.flatMap showsOf := by
  obtain ⟨m, u, v⟩ := mem_flatMap.1 h
  exact mem_flatMap.2 ⟨m, u, by cases m <;> first | exact mem_map_of_mem v | cases v⟩
theorem queried_eq {ms : List Move} {q} (h : q ∈ queried ms) : ∃ n rows, (q.1, q.2.1, n, rows) ∈ queriesIn ms := by
  obtain ⟨m, u, v⟩ := mem_filterMap.1 h; cases m <;> cases v; exact ⟨_, _, mem_filterMap.2 ⟨_, u, rfl⟩⟩
/-- The view with these answers and items in front. -/
abbrev Listing.view (L : Listing) (pre : List (ℕ × ℕ × ℕ)) (first : List Item) : View := { viewOf L.covers first L.moves with answers := pre ++ answersIn L.covers }

namespace Listing.Hides
variable {L : Listing} {x : Shown} {kept tie pre : List (ℕ × ℕ × ℕ)} {rules : List ℕ} {copyRows places id f z n rows : ℕ} {v : Veil} {first : List Item}
  (h : L.Hides x kept rules tie copyRows places)
include h
theorem one {m m'} (a : m ∈ L.moves) (b : m' ∈ L.moves) (u : id ∈ m.news) (w : id ∈ m'.news) : m = m' := by
  by_contra ne
  have : Std.Symm (Function.onFun List.Disjoint Move.news) := ⟨fun _ _ => List.Disjoint.symm⟩
  exact (nodup_flatMap.1 h.apart).2.forall a b ne u w
theorem low {m} (a : m ∈ L.moves) (u : id ∈ m.news) : 13 ≤ id := ((of_decide_eq_true (all_eq_true.1 (of_decide_eq_true h.roomy).2.2 m a)).1 id u).1
theorem keys : (L.covers.map (·.1)).Nodup := by
  rw [h.keyed.1, ← map_id (filterMap ..)]; exact h.apart.sublist (keys_news (fun m a u => by cases m <;> cases u <;> exact .head _) _)
theorem same {c c'} (a : (id, c) ∈ L.covers) (b : (id, c') ∈ L.covers) : c = c' := Option.some.inj ((lookup_of_mem h.keys a).symm.trans (lookup_of_mem h.keys b))
theorem words : ((KL.commits L.moves).map (·.1)).Nodup := h.apart.sublist (keys_news (fun m a u => by cases m <;> cases u <;> exact .head _) _)
theorem sent {s} (a : .send id s ∈ L.moves) : (sendsIn L.moves).lookup id = some s :=
  lookup_of_mem (h.apart.sublist (keys_news (fun m a u => by cases m <;> cases u <;> exact .head _) _)) (mem_sends.2 a)
theorem veil (a : (f, .oracle v) ∈ L.covers) : (veilsIn L.covers).lookup f = some v := by
  cases e : (veilsIn L.covers).lookup f with
  | none => simpa using lookup_eq_none_iff.1 e _ (mem_veils.2 a)
  | some w => cases h.same a (mem_veils.1 (mem_of_lookup e)); rfl
theorem word (a : .commit f n rows ∈ L.moves) : ∃ v rule, (f, .oracle v) ∈ L.covers ∧ f < 2 ^ 34 ∧ 0 < rows ∧ x.oracle f n rows rule v :=
  let ⟨i, e⟩ := mem_iff_getElem?.1 (mem_commits.2 a); let ⟨v, k⟩ := h.commits (_, i) (mem_zipIdx_iff_getElem?.2 e); ⟨v, _, k⟩
theorem cover {c} (a : (id, c) ∈ L.covers) : 13 ≤ id ∧ id < 2 ^ 34 ∧ ((∃ s, .send id s ∈ L.moves ∧ x.message copyRows id s c) ∨
    ∃ n rows v rule, .commit id n rows ∈ L.moves ∧ c = .oracle v ∧ 0 < rows ∧ x.oracle id n rows rule v) := by
  have : id ∈ L.covers.map (·.1) := mem_map.2 ⟨_, a, rfl⟩
  obtain ⟨m, u, w⟩ := mem_filterMap.1 (h.keyed.1 ▸ this)
  cases m <;> cases w <;> refine ⟨h.low u (.head _), ?_⟩
  · exact (h.sends _ _ _ u a).imp_right fun k => .inl ⟨_, u, k⟩
  · obtain ⟨v, rule, b, d, e⟩ := h.word u; exact ⟨d, .inr ⟨_, _, v, rule, u, h.same a b, e⟩⟩
theorem masked (a : (id, .masked) ∈ L.covers) : ∃ s, .send id s ∈ L.moves ∧ volume s ≤ 2 ^ 64 ∧ (width id ≠ 16 → s = [s.headD 0, 1] ∧ s.headD 0 < 2 ^ 21) :=
  ((h.cover a).2.2.resolve_right nofun).imp fun _ => .imp_right of_decide_eq_true
theorem veiled (a : (f, .oracle v) ∈ L.covers) : ∃ n rows rule, .commit f n rows ∈ L.moves ∧ 0 < rows ∧ x.oracle f n rows rule v := by
  obtain ⟨n, rows, _, rule, u, ⟨⟩, k⟩ := (h.cover a).2.2.resolve_left nofun; exact ⟨n, rows, rule, u, k⟩
theorem answer (a : (id, .answers f z) ∈ L.covers) : ∃ s how, .send id s ∈ L.moves ∧ width id = width f ∧ (∃ k, (z, k, how) ∈ madeIn L.moves) ∧
    (∀ a s b, L.moves = a ++ .send id s :: b → z ∈ a.flatMap showsOf) ∧ (f = copy ∧ s = [1, copyRows - 1] ∧ (id, f, z) ∈ tie ∨ ∃ n rows v, .commit f n rows ∈ L.moves ∧
      (f, .oracle v) ∈ L.covers ∧ Shown.outside (width f = 16) v.points how ∧ s.headD 0 < 2 ^ 64 ∧ s = answerShape f rows v) := by
  obtain ⟨s, u, k⟩ := (h.cover a).2.2.resolve_right nofun
  replace k := of_decide_eq_true k
  obtain ⟨w, ⟨z, how⟩, q, rfl, k⟩ := k
  have p := h.points _ (mem_of_lookup q)
  obtain ⟨b, d, e⟩ := append_of_mem u
  refine ⟨s, how, u, w, (p _ _ _ e).imp fun _ y => by rw [e, madeIn, flatMap_append]; exact mem_append_left _ y, fun _ _ _ e => (p _ _ _ e).elim fun _ => made_shows, ?_⟩
  split at k
  · exact .inl ⟨‹_›, k, h.tied.1 ▸ mem_filter.2 ⟨h.is.1 ▸ mem_answers.2 a, decide_eq_true ‹_›⟩⟩
  · obtain ⟨o, y, k⟩ := k; obtain ⟨c, n, g⟩ := h.oracles _ (mem_of_lookup y); exact .inr ⟨n, _, _, g, c, k⟩
theorem late (a : (id, .late z) ∈ L.covers) : (∃ n < 2 ^ 21, .send id (n :: if width id ≠ 16 then [1] else []) ∈ L.moves) ∧ copyRows = 0 ∧
    if width id ≠ 16 then z = dom else ∀ a s b, L.moves = a ++ .send id s :: b → ∃ k, (z, k, .prime) ∈ madeIn a := by
  obtain ⟨s, u, k⟩ := (h.cover a).2.2.resolve_right nofun
  obtain ⟨⟨lt, q⟩, k⟩ := of_decide_eq_true k
  split_ifs at k ⊢; exacts [⟨⟨_, lt, k.1 ▸ u⟩, q, k.2⟩, ⟨⟨_, lt, k.1 ▸ u⟩, q, h.points _ (mem_of_lookup k.2)⟩]
theorem made : ((madeIn L.moves).map (·.1)).Nodup := drawn_eq _ ▸ h.apart.sublist (Sublist.flatMap_right _ fun m _ => by cases m <;> simp [Move.news])
theorem lately : Lately L.covers L.moves := ⟨h.primes, fun q a => by
  obtain ⟨⟨n, -, u⟩, -, p⟩ := h.late (mem_late.1 a)
  refine ⟨fun w => by rw [if_pos w] at u p; exact ⟨p, n, u⟩, fun w => ?_⟩
  rw [if_neg (not_not.2 w)] at u p
  obtain ⟨b, d, e⟩ := append_of_mem u; obtain ⟨k, y⟩ := p _ _ _ e
  replace y : (q.2, k, .prime) ∈ madeIn L.moves := by rw [e, madeIn, flatMap_append]; exact mem_append_left _ y
  exact ⟨⟨n, u⟩, drawn_eq _ ▸ mem_map_of_mem (f := (·.1)) y, fun x m g => by rw [inj_on_of_nodup_map h.made m y g]⟩⟩
theorem answered {q} (a : q ∈ answersIn L.covers) : q.2.2 ∈ drawn L.moves ∧ (q.2.1 = copy ∧ q ∈ tie ∨ 13 ≤ q.2.1) := by
  obtain ⟨_, _, -, -, ⟨_, u⟩, -, k⟩ := h.answer (mem_answers.1 a)
  exact ⟨drawn_eq _ ▸ mem_map_of_mem (f := (·.1)) u, k.imp (.imp_right (·.2)) fun ⟨_, _, _, u, _⟩ => h.low u (.head _)⟩
theorem covering {sizes} (old : ∀ w ∈ sizes, w.1 < 13) (lent : ∀ q ∈ kept, q ∈ Direct.veiled L.moves sizes ∨ (q.1, q.2.1, q.2.2, 0) ∈ sizes)
    (copied : tie ≠ [] → 0 < copyRows ∧ ∃ n, (Direct.veiled L.moves sizes).lookup copy = some (n, copyRows)) : Covering L.moves L.covers sizes L.revealed := by
  refine ⟨⟨h.keys, fun ⟨id, c⟩ a b => ?_⟩, fun id a => ?_, fun ⟨id, f, z⟩ a => ?_, fun q a => (h.opened q a).imp_right fun k =>
    (mem_append.1 k).elim (lent _) fun k => .inl (mem_append_right _ k), fun q a => ?_, fun ⟨f, n, rows⟩ a => ?_⟩
  · cases c <;> cases b
    obtain ⟨_, -, k⟩ := (h.cover a).2.2.resolve_right nofun
    exact h.is.2.2 ▸ of_decide_eq_true k
  · obtain ⟨s, u, k⟩ := h.masked (mem_masked.1 a); exact ⟨s, h.sent u, k.imp_right fun k y => (k y).1⟩
  · obtain ⟨s, _, u, w, -, -, k⟩ := h.answer (mem_answers.1 a)
    refine ⟨w, .tail _ (h.answered a).1, ?_⟩
    rcases k with ⟨rfl, rfl, k⟩ | ⟨n, rows, v, c, -, -, k, rfl⟩
    · obtain ⟨pos, n, e⟩ := copied (ne_nil_of_mem k)
      exact ⟨_, e, .inr ⟨_, h.sent u, rfl, by simp, fun _ => Nat.sub_one_lt pos.ne'⟩⟩
    · obtain ⟨_, _, -, -, pos, -⟩ := h.word c
      refine ⟨(n, rows), (lookup_behind fun q m => ?_).trans (lookup_of_mem h.words (mem_commits.2 c)), .inr ⟨_, h.sent u, ?_, k, fun y => ?_⟩⟩
      · obtain ⟨w, y, rfl⟩ := mem_map.1 m; exact ((old w (mem_of_mem_filter y)).trans_le (h.low c (.head _))).ne
      · unfold answerShape; split <;> rfl
      · rw [answerShape, if_pos (w ▸ y)]; exact Nat.sub_one_lt pos.ne'
  · obtain ⟨_, _, _, u, -⟩ := h.veiled (mem_veils.1 a); exact mem_map_of_mem (f := (·.1)) (mem_commits.2 u)
  · obtain ⟨v, rule, c, -, -, k⟩ := h.word (mem_commits.1 a)
    obtain ⟨⟨k₁, k₂, k₃, k₄⟩, -, k₅, k₆⟩ := of_decide_eq_true k
    rw [h.is.1, h.is.2.1] at *
    refine ⟨v, h.veil c, ⟨k₁, k₂, k₃, ?_⟩, by dsimp only; split_ifs at k₆ ⊢ <;> omega, fun y q m e => h.is.2.2 ▸ k₅ y q ?_⟩
    · obtain ⟨q, m⟩ := exists_mem_of_ne_nil _ k₄
      obtain ⟨_, _, u⟩ := queried_eq (mem_of_mem_filter m)
      exact mem_map.2 ⟨_, u, of_decide_eq_true (mem_filter.1 m).2⟩
    · exact filter_append .. ▸ mem_filter.2 ⟨m, decide_eq_true e⟩
theorem sized {start own W shared reads} {front : List (ℕ × Covered)} (keys : (front.map (·.1)).Nodup)
    (old : ∀ q ∈ front, q.1 < 13 ∧ ∃ f ∈ W.map (·.id), ∃ z, q.2 = .answers f z) : Play.Sized ⟨L.moves, start, own, W, front ++ L.covers, shared, reads⟩ := by
  refine ⟨map_append ▸ nodup_append.2 ⟨keys, h.keys, forall_mem_map.2 fun q a => forall_mem_map.2 fun q' b => ((old q a).1.trans_le (h.cover b).1).ne⟩,
    forall_mem_append.2 ⟨fun ⟨id, c⟩ a => ?_, fun ⟨id, c⟩ a => ⟨(h.cover a).2.1, ?_⟩⟩, fun a id s b e => ?_⟩
  · obtain ⟨lt, f, u, z, rfl⟩ := old _ a; exact ⟨lt.trans (by norm_num), .inl u⟩
  · cases c
    case masked => exact (h.masked a).imp fun _ => .imp_right (.imp_right fun k y => (k y).1)
    case late => exact ⟨(h.late a).1, fun _ _ _ e => by have := (h.late a).2.2; split at this; exacts [this ▸ .head _, (this _ _ _ e).elim fun _ u => .tail _ (made_shows u)]⟩
    case oracle =>
      obtain ⟨n, rows, _, u, -, k⟩ := h.veiled a
      obtain ⟨⟨k₁, k₂, k₃, -⟩, -, -, k₆⟩ := of_decide_eq_true k
      exact ⟨n, rows, u, k₂, k₁.trans_le k₂, k₃, fun y => ((if_neg y).mp k₆).1.1⟩
    case' answers => refine .inr ?_
    all_goals exact ((h.cover a).2.2.resolve_right nofun).imp fun _ => And.left
  · have u : .send id s ∈ L.moves := (show L.moves = _ from e) ▸ mem_append_right _ (.head _)
    obtain ⟨⟨_, c⟩, m, rfl⟩ := mem_map.1 (h.keyed.1 ▸ mem_filterMap.2 ⟨_, u, rfl⟩ : id ∈ L.covers.map (·.1))
    refine ⟨c, mem_append_right _ m, ?_⟩
    rintro f z rfl
    obtain ⟨s', _, u', w, -, p, k⟩ := h.answer m
    cases h.one u u' (.head _) (.head _)
    refine ⟨mem_append_right _ (p _ _ _ e), fun v n rows y g => ⟨w, ?_⟩⟩
    have low := h.low g (.head _)
    rcases k with ⟨rfl, -⟩ | ⟨_, _, _, g', y', -, -, k⟩; · cases low.trans_lt (by decide : copy < 13) |>.false
    cases h.one g g' (.head _) (.head _)
    cases h.same ((mem_append.1 y).resolve_left fun y => (old _ y).1.not_ge low) y'; exact k
/-- What is sealed is revealed; front has the covers of the start. -/
theorem sealed {front : List (ℕ × Covered)} (old : ∀ q ∈ front, ∃ f < 13, ∃ z, q.2 = .answers f z) : (∀ id, (id, .solved) ∈ front ++ L.covers → id ∈ L.revealed) ∧
    ∀ o v, (o, .oracle v) ∈ front ++ L.covers → v.uniform.1 < v.uniform.2 → (∀ id z, (id, .answers o z) ∈ front ++ L.covers → id ∈ L.revealed) ∧
      ∀ id M s i r, .query id o M s i r ∈ L.moves → id ∈ L.revealed := by
  refine ⟨fun id a => ?_, fun o v a lt => ?_⟩ <;> replace a := (mem_append.1 a).resolve_left fun a => (nomatch old _ a)
  · obtain ⟨_, -, k⟩ := (h.cover a).2.2.resolve_right nofun
    exact h.is.2.2 ▸ of_decide_eq_true k
  obtain ⟨_, _, _, -, -, k⟩ := h.veiled a
  have k := (of_decide_eq_true k).2.2.1 lt
  rw [h.is.1, h.is.2.1, h.is.2.2] at k
  refine ⟨fun id z b => k (id, o, z) (mem_append_left _ (mem_filter.2 ⟨mem_answers.2 ((mem_append.1 b).resolve_left fun b => ?_), decide_eq_true rfl⟩)),
    fun _ _ _ _ _ b => k _ (mem_append_right _ (mem_filter.2 ⟨mem_queried b, decide_eq_true rfl⟩))⟩
  obtain ⟨_, y, _, ⟨⟩⟩ := old _ b; exact y.not_ge (h.cover a).1
theorem few : (L.moves.flatMap (itemsOf L.covers)).length ≤ 2 ^ 43 := by
  have : ∀ l ⊆ L.moves, (l.flatMap (itemsOf L.covers)).length ≤ 2 ^ 21 * (l.filterMap fun | .send id _ | .commit id .. => some id | _ => none).length := fun l sub => by
    induction l with
    | nil => rfl
    | cons m l ih =>
      have ih := ih fun _ u => sub (.tail _ u); have u := sub (.head _)
      cases m <;> try exact ih
      all_goals simp only [flatMap_cons, length_append, filterMap_cons, length_cons, mul_add, add_comm (length (itemsOf _ _))]; refine add_le_add ih ?_; rw [itemsOf]
      · split_ifs with a b; rotate_left 2
        · cases e : lookup _ (lateIn _); · simp
          obtain ⟨_, lt, u'⟩ := (h.late (mem_late.1 (mem_of_lookup e))).1
          cases h.one u u' (.head _) (.head _); simpa using Nat.succ_le_of_lt lt
        · simp
        obtain ⟨_, u', -, k⟩ := h.masked (mem_masked.1 a)
        cases h.one u u' (.head _) (.head _); simpa using Nat.succ_le_of_lt (k b).2
      · cases lookup _ (veilsIn _); · simp
        rw [Option.toList_some, flatMap_singleton]; split; · simp
        exact (length_map _).trans_le ((length_filter_le ..).trans (by simp))
  have e := congrArg length h.keyed.1; have := this _ (Subset.refl _); have := h.keyed.2
  rw [length_map] at e; omega
theorem plain (lt : f < 13) : (L.view pre first).extra f = 0 := by
  have : (veilsIn L.covers).lookup f = none := lookup_eq_none_iff.2 fun q u => by simpa using (lt.trans_le (h.cover (mem_veils.1 u)).1).ne
  exact (congrArg (·.getD 0) (lookup_map (fun i (v : Veil) => v.points - if width i = 16 then 2 else 1) ..)).trans (by rw [this])
theorem item {lo cnt T} (a : .rows f lo cnt T ∈ L.moves.flatMap (itemsOf L.covers)) : ∃ v n rows, .commit f n rows ∈ L.moves ∧
    (f, .oracle v) ∈ L.covers ∧ T = if width f = 16 then v.tails else if rows = 16 then v.tails else v.tails - 2 := by
  obtain ⟨m, u, a⟩ := mem_flatMap.1 a
  cases m <;> simp only [itemsOf, not_mem_nil, mem_flatMap, Option.mem_toList] at a
  · revert a; unfold lateItem; cases lookup _ (lateIn _) <;> split_ifs <;> simp
  obtain ⟨v, e, a⟩ := a
  split at a
  · cases mem_singleton.1 a; exact ⟨v, _, _, u, mem_veils.1 (mem_of_lookup e), (if_neg ‹_›).symm⟩
  · obtain ⟨_, -, ⟨⟩⟩ := mem_map.1 a; exact ⟨v, _, _, u, mem_veils.1 (mem_of_lookup e), (if_pos (not_not.1 ‹_›)).symm⟩
/-- An oracle's random coefficients have room. -/
theorem room {rule} (old : ∀ q ∈ pre, q.2.1 < 13) (a : (f, .oracle v) ∈ L.covers) (k : x.oracle f n rows rule v) : let V := L.view pre first
    V.extra f = v.points - (if width f = 16 then 2 else 1) ∧
    V.points (queried L.moves) f + (if rule = 0 then 0 else 2) ≤ V.reach f (if width f = 16 then v.tails else if rows = 16 then v.tails else v.tails - 2) := by
  intro V
  have low := (h.cover a).1
  have e : V.extra f = v.points - if width f = 16 then 2 else 1 :=
    (congrArg (·.getD 0) (lookup_map (fun i (v : Veil) => v.points - if width i = 16 then 2 else 1) ..)).trans (h.veil a ▸ rfl)
  have s : V.skip f = v.skip := (if_neg (by simp [KL.given, copy]; omega)).trans ((congrArg (·.getD 0) (lookup_map (fun _ (v : Veil) => v.skip) ..)).trans (h.veil a ▸ rfl))
  have u : V.answers.filter (·.2.1 = f) = x.answers.filter (·.2.1 = f) := by
    rw [h.is.1]; exact (filter_append ..).trans (congrArg (· ++ _) (filter_eq_nil_iff.2 fun q m => by simpa using ((old q m).trans_le low).ne))
  obtain ⟨-, -, -, k⟩ := of_decide_eq_true k
  refine ⟨e, ?_⟩
  rw [View.points, View.reach, View.weight, e, s, u, ← h.is.2.1, padRoom]
  generalize length _ = A, List.sum (α := ℕ) _ = B, (if rule = 0 then 0 else 2) = C at *
  by_cases wide : width f = 16 <;> simp only [wide, if_true, if_false] at k ⊢
  · rw [one_mul, Nat.sub_add_cancel k.1.1]; split_ifs at k ⊢ <;> omega
  · have := Nat.mul_le_mul_left ((extTop + 1) * (v.points - 1) + 2) k.1.2.2.2.1
    simp only [extTop] at *; split_ifs at k ⊢ <;> omega
theorem fresh {lo cnt T} (old : ∀ q ∈ pre, q.2.1 < 13) (a : .rows f lo cnt T ∈ L.moves.flatMap (itemsOf L.covers)) :
    13 ≤ f ∧ (L.view pre first).points (queried L.moves) f ≤ (L.view pre first).reach f T := by
  obtain ⟨v, _, _, u, c, rfl⟩ := h.item a; obtain ⟨_, _, _, u', -, k⟩ := h.veiled c
  cases h.one u u' (.head _) (.head _)
  exact ⟨(h.cover c).1, (Nat.le_add_right ..).trans (h.room old c k).2⟩
theorem drew {a b c d} (m : .residue a b c d ∈ L.moves.flatMap (itemsOf L.covers)) : c ∈ drawn L.moves := by
  obtain ⟨m, -, a⟩ := mem_flatMap.1 m
  cases m <;> try cases a
  · exact h.lately.residue a
  · obtain ⟨_, -, a⟩ := mem_flatMap.1 a; split at a <;> simp at a
theorem numbered {start} (k : (L.wit.map (·.1)).Nodup ∧ ∀ i ∈ start ++ L.wit.map (·.1), i < 2 ^ 44 ∨ i % 8 = 0) : Direct.roomy start (L.wit.map (·.1)) L.moves :=
  decide_eq_true ⟨k.1, k.2, (of_decide_eq_true h.roomy).2.2⟩
end Listing.Hides

section
variable {L : Listing} {x : Shown} {copyRows places : ℕ} {S : Pair}
  (h : L.Hides x [(KL.given, (S.codeAt true).n, S.rows), (guardWord, (S.guard.codeAt true).n, S.guard.rows)] S.cards [] copyRows places)
include h
/-- **A batch.** -/
theorem Listing.Hides.batch (numbers : (L.wit.map (·.1)).Nodup ∧ ∀ i ∈ S.begin.ids ++ L.wit.map (·.1), i < 2 ^ 44 ∨ i % 8 = 0) : L.batch S := by
  have ans q (a : q ∈ answersIn L.covers) := (h.answered a).imp_right (·.resolve_left nofun)
  refine decide_eq_true ⟨decide_eq_true ⟨⟨h.numbered numbers, h.lately⟩, fun q a => ?_⟩, h.covering (by simp [KL.given, guardWord]) (by simp) (absurd rfl),
    decide_eq_true ⟨h.few.trans (by norm_num), decide_eq_true ⟨fun q a => (ans q a).1, all_eq_true.2 fun i a => ?_⟩, h.words, fun ⟨⟨f, n, rows⟩, i⟩ a pos => ?_⟩⟩
  · have := (ans q a).2; simp [KL.given, guardWord]; omega
  · cases i <;> try rfl
    exacts [decide_eq_true (h.fresh (pre := []) (first := []) nofun a).2, decide_eq_true (h.drew a)]
  obtain ⟨v, c, -, -, k⟩ := h.commits _ a
  obtain ⟨e, r⟩ := h.room (pre := []) (first := []) nofun c k
  obtain ⟨⟨k₁, k₂, k₃, -⟩, ⟨k₄, k₅⟩, -, k₆⟩ := of_decide_eq_true k
  have rule : S.cards.getD i 0 ≠ 0 ∧ S.parts i = 1 := by
    simp only [Programs.parts] at pos ⊢; generalize S.cards.getD i 0 = y at pos k₄; revert pos; revert y; decide
  have item y (m : y ∈ itemsOf L.covers (.commit f n rows)) : y ∈ (viewOf L.covers [] L.moves).items := mem_flatMap.2 ⟨_, mem_commits.1 (fst_mem_of_mem_zipIdx a), m⟩
  simp only [itemsOf, h.veil c, Option.toList_some, flatMap_singleton] at item
  simp only [rule, if_false, h.is.1] at r k₆ ⊢
  refine ⟨k₅ rule.1, decide_eq_true ⟨?_, ?_⟩⟩
  · rintro ⟨id, f, z⟩ m rfl
    obtain ⟨_, how, -, -, ⟨j, u⟩, -, ⟨-, -, ⟨⟩⟩ | ⟨_, _, _, -, c', out, -⟩⟩ := h.answer (mem_answers.1 m)
    cases h.same c c'
    refine ⟨(ans _ m).1, fun y w g => ?_⟩
    cases inj_on_of_nodup_map h.made w u g
    change View.extra (viewOf ..) f = _ - if width f = 16 then 2 else 1 at e
    cases how <;> try cases out
    all_goals simp only [Shown.outside, View.weight, e, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at out ⊢; simp only [out.1, if_true, if_false, true_and] at k₆ ⊢; omega
  by_cases wide : width f = 16 <;> simp only [wide, if_true, if_false, ne_eq, not_true, not_false_iff] at r k₆ item ⊢
  · refine ⟨one_dvd _, by omega, fun a _ u _ => any_eq_true.2 ⟨_, mem_filter.2 ⟨item _ (mem_map.2 ⟨_, mem_filter.2 ⟨.tail _ (.head _), decide_eq_true (by omega)⟩, rfl⟩),
      decide_eq_true ⟨r, (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans k₃⟩⟩, decide_eq_true ⟨rfl, ?_⟩⟩⟩
    obtain rfl : a = 0 := by omega
    dsimp only; omega
  · refine ⟨trivial, by omega, le_rfl, k₆.1.2.2.2.1, any_eq_true.2 ⟨_, mem_filter.2 ⟨item _ (.head _),
      decide_eq_true ⟨r, (Nat.mul_le_mul_right _ (by split <;> omega)).trans k₃⟩⟩, decide_eq_true ⟨rfl, rfl, ?_, by split <;> omega⟩⟩⟩
    split_ifs at k₆ ⊢ with e; · subst e; omega
    exact ⟨(show v.tails - 2 + 2 = v.tails by omega).symm ▸ k₃, by omega⟩
theorem Listing.Hides.batch_sized {vow mine maskKen maskOf} : (L.batchRig S vow mine maskKen maskOf).P.Sized := h.sized (front := []) .nil nofun
end

/-- A one-time proof or a link hides, and its start and sizes fit. -/
structure Listing.Starts (L : Listing) (S : Programs) : Prop where
  hides : ∃ x rules, L.Hides x [(KL.given, (S.codeAt false).n, S.rows)] rules [((S.offline false).ans, copy, (S.offline false).z)] S.rows S.code.skip
  sizes : 0 < S.code.skip ∧ S.code.skip + 2 ≤ S.tail ∧ S.tail * S.rows ≤ 2 ^ 64 ∧ 0 < S.rows
  fresh : ∀ i ∈ [tail₀, tail₁, copyVal], i ∉ (S.start false).ids
  numbers : (L.wit.map (·.1)).Nodup ∧ ∀ i ∈ (S.start false).ids ++ L.wit.map (·.1), i < 2 ^ 44 ∨ i % 8 = 0
  lies : ∃ goal checks, (S.offline false).moves = trusting L.moves goal checks
namespace Listing.Starts
variable {L : Listing} {S : Programs} (s : L.Starts S)
include s
theorem sized {vow} : (L.onceRig S vow).P.Sized := let ⟨_, _, h⟩ := s.hides
  h.sized (front := [_]) (nodup_singleton _) (forall_mem_singleton.2 ⟨by decide, _, .head _, _, rfl⟩)
theorem tied : PlanTied L.moves L.covers (S.offline false).ans (S.offline false).z := by
  obtain ⟨_, _, h⟩ := s.hides
  refine ⟨fun q a => (h.answered a).2.elim (fun k => ⟨k.1 ▸ by decide, fun _ => mem_singleton.1 k.2⟩) fun k => ⟨?_, fun e => ?_⟩, fun q a e => ?_⟩
  · unfold KL.given; omega
  · unfold copy at e; omega
  obtain ⟨_, _, u⟩ := queried_eq a
  rcases mem_cons.1 (h.opened _ u).2 with k | k
  · cases e.symm.trans (congrArg (·.1) k)
  · have := h.low (mem_commits.1 k) (.head _); unfold copy at e; omega
theorem points {first} : ∀ f ∈ [KL.given, copy], (L.view [(givenAns, KL.given, givenZ)] first).points [] f = 2 := by
  obtain ⟨_, _, h⟩ := s.hides
  have a : (answersIn L.covers).filter (·.2.1 = KL.given) = [] := filter_eq_nil_iff.2 fun q m => by simpa using (s.tied.1 q m).1
  have b := h.is.1 ▸ h.tied.1
  refine forall_mem_cons.2 ⟨?_, forall_mem_singleton.2 ?_⟩ <;> rw [View.points, View.weight, h.plain (by decide)] <;> simp only [filter_append, a, b] <;> rfl
theorem unasked : asked L.moves copy = 0 := by rw [asked, filter_eq_nil_iff.2 fun q m => by simpa using s.tied.2 q m]; rfl
/-- **A one-time proof.** -/
theorem once {spare served} (a : spare ≤ S.code.skip - asked L.moves KL.given) (b : served ≤ S.code.skip) : L.once S spare served := by
  obtain ⟨x, _, h⟩ := s.hides
  obtain ⟨z₁, z₂, z₃, z₄⟩ := s.sizes
  have pos : 0 < S.tail := by omega
  have e := h.is.1 ▸ h.tied.1
  obtain ⟨_, _, u, w, ⟨_, made⟩, early, k⟩ := h.answer (mem_answers.1 (mem_of_mem_filter ((Perm.of_eq e).mem_iff.2 (.head _))))
  obtain ⟨-, rfl, -⟩ := k.resolve_right fun ⟨_, _, _, u, _⟩ => absurd (h.low u (.head _)) (by decide)
  obtain ⟨⟨c₁, c₂⟩, c₃, c₄, c₅, c₆, c₇⟩ := h.covering (sizes := [(KL.given, (S.codeAt false).n, S.rows, S.tail), (copy, (S.codeAt true).n, S.rows, S.tail)])
    (by simp [KL.given, copy]) (by simp [veiled, pos]) fun _ => ⟨z₄, _, by simp [veiled, pos, lookup, KL.given, copy]; rfl⟩
  have p := s.points (first := [.rows KL.given 0 S.rows S.tail, .rows copy 0 S.rows S.tail])
  have p₁ := p _ (.head _); have p₂ := p _ (.tail _ (.head _)); have q₁ := h.tied.2; have q₂ := s.unasked
  have old : ∀ q ∈ [(givenAns, KL.given, givenZ)], q.2.1 < 13 := by decide
  refine decide_eq_true ⟨⟨pos, z₃, s.fresh⟩, decide_eq_true ⟨h.numbered s.numbers, follows_of fun l m r g q y t => ?_,
    ⟨w, eq_nil_iff_forall_not_mem.2 fun q a => z₄.ne' (h.late (mem_late.1 a)).2.1⟩, (filter_congr fun q m => ?_).trans e⟩,
    ⟨⟨nodup_cons.2 ⟨fun m => ?_, c₁⟩, forall_mem_cons.2 ⟨nofun, c₂⟩⟩, c₃, forall_mem_cons.2 ⟨⟨rfl, .head _, _, by simp [veiled, pos]; rfl, .inl rfl⟩, c₄⟩, c₅, c₆, fun o m => ?_⟩,
    s.tied, ⟨mem_sends.2 u, made_shows made⟩, decide_eq_true ⟨?_, decide_eq_true ⟨forall_mem_cons.2 ⟨.head _, fun q m => .tail _ (h.answered m).1⟩, all_eq_true.2
      (forall_mem_cons.2 ⟨decide_eq_true ?_, forall_mem_cons.2 ⟨decide_eq_true ?_, fun i m => ?_⟩⟩)⟩, .inr (all_eq_true.2
      (forall_mem_cons.2 ⟨decide_eq_true fun _ => ?_, forall_mem_cons.2 ⟨decide_eq_true fun _ => ?_, fun i m => ?_⟩⟩))⟩⟩
  · cases h.one (g ▸ mem_append_right _ (.head _)) u (t ▸ takes_news y) (.head _)
    exact ⟨.inr (early _ _ _ g), rfl⟩
  · simp [(s.tied.1 q m).1]
  · obtain ⟨q, m, y⟩ := mem_map.1 m; exact absurd (y ▸ (h.cover m).1) (by decide)
  · have ne : KL.given ≠ o.1 := ((by decide : KL.given < 13).trans_le (h.low (mem_commits.1 m) (.head _))).ne
    refine (c₇ o m).imp fun v => .imp_right (.imp_right (.imp (fun y => ?_) fun y t => forall_mem_cons.2 ⟨(absurd · ne), y t⟩))
    erw [filter_cons_of_neg (by simpa using ne)]; exact y
  · exact (Nat.add_le_add_right h.few 2).trans (by norm_num)
  · exact (congrArg (· + asked L.moves KL.given + spare) p₁).trans_le (show _ ≤ S.tail by omega)
  · exact (congrArg (· + asked L.moves copy + served) p₂).trans_le (show _ ≤ S.tail by omega)
  · cases i <;> try rfl
    · obtain ⟨y, t⟩ := h.fresh (first := []) old m
      exact decide_eq_true (by beta_reduce; rw [if_neg (by unfold KL.given; omega), if_neg (by unfold copy; omega)]; exact t)
    · exact decide_eq_true (h.drew m)
  · exact ⟨(congrArg (· + S.code.skip) p₁).trans_le (by omega), show _ + spare ≤ _ by omega⟩
  · exact ⟨(congrArg (· + S.code.skip) p₂).trans_le (by omega), show _ + served ≤ _ by omega⟩
  · cases i <;> try rfl
    have := (h.fresh (first := []) old m).1
    exact decide_eq_true fun y => by simp [KL.given, copy] at y; omega
/-- The places that a scroll leaves. -/
theorem room {vow} (y : Prover (L.onceRig S vow)) : (∀ f ∈ [KL.given, copy], y.scroll.1.view.points [] f = 2) ∧
    ∀ f ∈ [KL.given, copy], Klv.Scrolls.room y.scroll S (S.offline false).moves f = S.code.skip - asked L.moves f := by
  refine ⟨s.points (first := []), fun f m => ?_⟩
  obtain ⟨_, _, e⟩ := s.lies
  have : queried (S.offline false).moves = queried L.moves := by simp [e, trusting, queried]
  rw [Klv.Scrolls.room, this, Code.reach, if_neg s.sizes.1.ne']
  change _ - (View.points _ [] f + asked _ f) = _
  erw [s.points (first := (L.onceRig S vow).firstItems) f m]; omega
end Listing.Starts
/-- **All one-time proofs and links** pass, at the places that the plans count. -/
theorem Provers.tested {S : Pair} {first link batch} (x : Provers S first link batch) (a : ∀ g, (first g).Starts (S.side g)) (b : ∀ g, (link g).Starts (S.atLink.side g)) :
    (∀ g, let served := Klv.Scrolls.opens S * x.scrolls.serves S; (first g).once (S.side g) (x.scrolls.spare S) served ∧ (link g).once (S.atLink.side g) 0 served) ∧
    ∀ t ∈ [x.scrolls.model, x.scrolls.guard, x.scrolls.link, x.scrolls.guardLink], ∀ f ∈ [KL.given, copy], t.1.view.points [] f ≤ 16 := by
  have u g := (a g).room (x.once g); have v g := (b g).room (x.renew g)
  refine ⟨fun g => ?_, by
    rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩) f m
    exacts [((u _).1 f m).trans_le (by decide), ((u _).1 f m).trans_le (by decide), ((v _).1 f m).trans_le (by decide), ((v _).1 f m).trans_le (by decide)]⟩
  have served : Klv.Scrolls.opens S * x.scrolls.serves S ≤ (S.side g).code.skip := (Nat.mul_div_le ..).trans ((min_le_left ..).trans (by
    cases g
    exacts [(min_le_left ..).trans (((u false).2 _ (.tail _ (.head _))).trans_le (Nat.sub_le ..)), (min_le_right ..).trans (((u true).2 _ (.tail _ (.head _))).trans_le (Nat.sub_le ..))]))
  refine ⟨(a g).once ?_ served, (b g).once (Nat.zero_le _) (by cases g <;> exact served)⟩
  cases g
  exacts [(min_le_left ..).trans_eq ((u false).2 _ (.head _)), (min_le_right ..).trans_eq ((u true).2 _ (.head _))]
end Readable.Direct
