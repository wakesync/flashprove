-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test on covers, and what the view fixes. -/
import Direct.HonestPlanScene
import KL.Bare
namespace Readable.Direct
open KL Function
local notation "F" => ZMod prime

def sendsIn (ms : List Move) : List (ℕ × List ℕ) := ms.filterMap fun | .send id s => some (id, s) | _ => none
/-- Columns, oracle, positions and rows. -/
def queriesIn (ms : List Move) : List (ℕ × ℕ × ℕ × ℕ) := ms.filterMap fun | .query id f _ _ i r => some (id, f, i.top + 1, r.top + 1) | _ => none
section
variable (ms : List Move) (covers : List (ℕ × Covered)) (kept : List (ℕ × ℕ × ℕ × ℕ)) (revealed : List ℕ)
/-- The oracles with random coefficients, with positions and rows. kept has number, positions, rows and tails. -/
def veiled : List (ℕ × ℕ × ℕ) := (kept.filter (0 < ·.2.2.2)).map (fun w => (w.1, w.2.1, w.2.2.1)) ++ commits ms
/-- **Every message has a cover that fits, and every committed oracle has random coefficients and is opened.** Of rows that
these don't cover, only the last checks read answers and columns. -/
def Covering : Prop := let sends := sendsIn ms; let answers := answersIn covers; let veils := veilsIn covers; let queries := queriesIn ms
  let coded := veiled ms kept; let points := givenZ :: drawn ms; let words := commits ms; let shows := answers ++ queried ms
  ((covers.map (·.1)).Nodup ∧ ∀ q ∈ covers, q.2 matches .solved → q.1 ∈ revealed) ∧
  (∀ id ∈ maskedIn covers, ∃ s ∈ sends.lookup id, volume s ≤ 2 ^ 64 ∧ (width id ≠ 16 → s = [s.headD 0, 1])) ∧
  (∀ q ∈ answers, width q.1 = width q.2.1 ∧ q.2.2 ∈ points ∧ ∃ o ∈ coded.lookup q.2.1,
    q = (givenAns, KL.given, givenZ) ∨ ∃ s ∈ sends.lookup q.1, s = [s.headD 0, s.getD 1 0] ∧ s.headD 0 < 2 ^ 64 ∧ (width q.1 = 16 → s.getD 1 0 < o.2)) ∧
  (∀ q ∈ queries, width q.1 = 16 ∧ (q.2 ∈ coded ∨ (q.2.1, q.2.2.1, q.2.2.2, 0) ∈ kept)) ∧
  (∀ q ∈ veils, q.1 ∈ words.map (·.1)) ∧
  ∀ o ∈ words, ∃ v ∈ veils.lookup o.1, (0 < v.tails ∧ v.tails ≤ v.length ∧ v.tails * o.2.2 ≤ 2 ^ 64 ∧ o.1 ∈ queries.map (·.2.1)) ∧
    (if width o.1 = 16 then 2 ≤ v.points ∧ v.uniform.1 ≤ v.uniform.2 ∧ v.uniform.2 ≤ o.2.2 else
      v.uniform.2 = 0 ∧ (o.2.2 ≠ 16 → v.skip = 0) ∧ 2 ≤ v.tails ∧ 1 ≤ v.points ∧ v.length ≤ 2 ^ 32 ∧ (answers.filter (·.2.1 = o.1)).length ≤ 1) ∧
    (v.uniform.1 < v.uniform.2 → ∀ q ∈ shows, q.2.1 = o.1 → q.1 ∈ revealed)
set_option synthInstance.maxSize 4000 in
instance : Decidable (Covering ms covers kept revealed) := by unfold Covering; extract_lets; infer_instance
variable {ms covers}
theorem mem_sends {id s} : (id, s) ∈ sendsIn ms ↔ .send id s ∈ ms :=
  List.mem_filterMap.trans ⟨fun ⟨m, a, b⟩ => by cases m <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem mem_commits {f n r} : (f, n, r) ∈ commits ms ↔ .commit f n r ∈ ms :=
  List.mem_filterMap.trans ⟨fun ⟨m, a, b⟩ => by cases m <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem mem_masked {id} : id ∈ maskedIn covers ↔ (id, .masked) ∈ covers :=
  List.mem_filterMap.trans ⟨fun ⟨⟨_, m⟩, a, b⟩ => by cases m <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem mem_answers {id f z} : (id, f, z) ∈ answersIn covers ↔ (id, .answers f z) ∈ covers :=
  List.mem_filterMap.trans ⟨fun ⟨⟨_, m⟩, a, b⟩ => by cases m <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem mem_veils {f v} : (f, v) ∈ veilsIn covers ↔ (f, .oracle v) ∈ covers :=
  List.mem_filterMap.trans ⟨fun ⟨⟨_, m⟩, a, b⟩ => by cases m <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
theorem late_mem (apart : (covers.map (·.1)).Nodup) {id s i q} (c : (id, .late q) ∈ covers) (le : i ≤ s.headD 0) : lateItem id q i ∈ itemsOf covers (.send id s) := by
  have same {a b} (u : (id, a) ∈ covers) (v : (id, b) ∈ covers) : a = b := Option.some.inj ((lookup_of_mem apart u).symm.trans (lookup_of_mem apart v))
  rw [itemsOf, if_pos fun k => nomatch same c (mem_masked.1 k)]
  cases e : (lateIn covers).lookup id; · simpa using List.lookup_eq_none_iff.1 e _ (mem_late.2 c)
  cases same c (mem_late.1 (mem_of_lookup e)); exact List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le le))
theorem of_late {id s x} (n : id ∉ maskedIn covers) (m : x ∈ itemsOf covers (.send id s)) : ∃ q, (id, .late q) ∈ covers ∧ ∃ i ≤ s.headD 0, x = lateItem id q i := by
  rw [itemsOf, if_pos n] at m; revert m; cases e : (lateIn covers).lookup id; · nofun
  exact fun m => let ⟨i, u, v⟩ := List.mem_map.1 m; ⟨_, mem_late.1 (mem_of_lookup e), i, Nat.le_of_lt_succ (List.mem_range.1 u), v.symm⟩
theorem Lately.residue (h : Lately covers ms) {id s j i q n} (m : .residue j i q n ∈ itemsOf covers (.send id s)) : q ∈ drawn ms := by
  by_cases k : id ∈ maskedIn covers; · rw [itemsOf, if_neg (not_not.2 k)] at m; split at m <;> simp at m
  obtain ⟨_, c, _, -, e⟩ := of_late k m
  unfold lateItem at e; split at e <;> cases e; exact ((h.2 _ (mem_late.2 c)).2 ‹_›).2.1
end
theorem lookup_map {α β : Type} (g : ℕ → α → β) (i) : ∀ l : List (ℕ × α), (l.map fun q => (q.1, g q.1 q.2)).lookup i = (l.lookup i).map (g i)
  | [] => rfl
  | (a, b) :: l => by
    by_cases e : i = a
    · simp [e]
    · simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e, lookup_map g i l]
/-- The shape that a move fixes. -/
def fixing : Move → List (ℕ × List ℕ)
  | .send id s => [(id, s)] | .commit f n r => if 0 < n ∧ 0 < r then [(f, [n - 1, r - 1])] else [(f, []), (f, [0])] | .query id _ _ s _ r => [(id, [s.top, r.top])] | _ => []
theorem run_fixing {cfg y} : ∀ {ms : List Move} {z}, run cfg ms z = some y → z.fixed ⊆ y.fixed ∧
    ms.Pairwise (fun a b => ∀ i ∈ a.news, i ∉ b.news) ∧ ∀ m ∈ ms, (∀ i ∈ m.news, i ∉ z.ids) ∧ fixing m ⊆ y.fixed
  | [], _, h => by cases h; exact ⟨fun _ => id, .nil, nofun⟩
  | m :: ms, z, h => by
    obtain ⟨x, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, v, w⟩ := run_fixing h; have s := step_cases a
    refine ⟨fun _ e => u (s.fixed_sub e), .cons (fun b e i c d => (w b e).1 i d (s.news.1 ▸ List.mem_append_left _ c)) v,
      List.forall_mem_cons.2 ⟨⟨s.news.2.2, List.Subset.trans ?_ u⟩, fun b e => (w b e).imp_left fun k i c d => k i c (s.ids d)⟩⟩
    cases s <;> simp_all [fixing]

namespace Rig
variable (R : Rig)
def sizes : List (ℕ × ℕ × ℕ × ℕ) := R.P.kept.map fun w => (w.id, w.n, w.rows, w.tails)
/-- The kept words. Answers skip k columns. -/
structure Lent (k : ℕ) : Prop where
  apart : (R.P.kept.map (·.id)).Nodup
  oracles : R.start.z.oracles ⊆ R.P.kept.map (·.id)
  each : ∀ w ∈ R.P.kept, (w.id, [w.n - 1, w.rows - 1]) ∈ R.start.z.fixed ∧ 0 < w.n ∧ 0 < w.rows ∧ width w.id = 16 ∧ w.narrow = false ∧ w.points = 2 ∧
    w.uniform.2 = 0 ∧ (∀ h h' : Hid, h.leaves = h'.leaves → w.load h = w.load h') ∧ (if R.batch then w.tails = 0 else 0 < w.tails ∧ w.id ∈ [KL.given, KL.copy] ∧ w.skip = k) ∧
    (w.id = KL.given → (givenAns, [1, w.rows - 1]) ∈ R.start.z.fixed)
  old : [KL.given, KL.copy] ⊆ R.start.z.ids ∧ givenAns ∈ R.P.start ∧ givenAns ∉ R.cfg.book.base
  tails : ∀ q ∈ R.tails, (q.2.1, .random q.1 [q.2.2.1 - 1, q.2.2.2 - 1]) ∈ R.start.made ∧ q.1 < 2 ^ 44
  first : ¬R.batch → (givenAns, .answers KL.given givenZ) ∈ R.P.covers
variable {R} {k : ℕ} {revealed : List ℕ} {G : Ground prime} {σ σ' : Leaves F} {ρ : Coins F} (ok : R.Ok)
include ok
theorem left_eq : R.P.moves ⊆ R.start.left ∧ drawn R.start.left = drawn R.P.moves ∧ queried R.start.left = queried R.P.moves ∧
    (commits R.start.left = commits R.P.moves ∧ madeIn R.start.left = madeIn R.P.moves) ∧
    ∀ id f M s i r, .query id f M s i r ∈ R.start.left → .query id f M s i r ∈ R.P.moves := by
  obtain ⟨g, c, e⟩ := ok.left
  simp [e, trusting, drawn, queried, commits, madeIn]
theorem news : R.P.moves.Pairwise (fun a b => ∀ i ∈ a.news, i ∉ b.news) ∧ ∀ m ∈ R.P.moves, (∀ i ∈ m.news, i ∉ R.start.z.ids) ∧ fixing m ⊆ R.fin.fixed := by
  obtain ⟨-, a, b⟩ := run_fixing ok.ran; obtain ⟨g, c, e⟩ := ok.left
  exact ⟨(List.pairwise_append.1 (e ▸ a :)).1, fun m h => b m ((left_eq ok).1 h)⟩
theorem start_ids : R.P.start ⊆ R.start.z.ids := fun i h => (ok.tidy.shown i (ok.play.1 ▸ h)).1
theorem shows_shown {m i} (h : m ∈ R.P.moves) (e : i ∈ showsOf m) : i ∈ R.fin.shown := ok.shown (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, h, e⟩))
/-- The public side, from what a simulator's leaves meet. -/
theorem opens {tosses} (domain : σ dom = domLeaf G) (draws : ∀ i ∈ drawn R.start.left, σ i = (tossed G tosses R.start.left).leaves i)
    (clipped : ∀ q ∈ R.fin.fixed, q.1 ∈ R.fin.shown → q.1 ∈ R.cfg.book.base ∨ clip q.2 (σ q.1) = σ q.1)
    (defined : ∀ id ps ts, .define id ps ts ∈ R.start.left → id ∈ R.fin.shown → σ id = bodyVal σ (tossed G tosses R.start.left).coins ps [] ts)
    (ghosts : ∀ id g, .ghost (.is id g) ∈ R.start.left → id ∈ R.fin.shown → σ id = g.val σ) : R.Open G σ (tossed G tosses R.start.left).coins ∧
    ∀ q ∈ R.start.z.fixed, q.1 ∈ R.P.start → q.1 ∉ R.cfg.book.base → clip q.2 (σ q.1) = σ q.1 := by
  have cut m (h : m ∈ R.P.moves) q (a : q ∈ fixing m) (b : q.1 ∈ showsOf m) (c : q.1 ∈ m.news) :=
    (clipped q (((news ok).2 m h).2 a) (shows_shown ok h b)).resolve_left fun x => ((news ok).2 m h).1 _ c (start_ids ok (ok.base x))
  exact ⟨⟨domain, drew_tossed ok draws, fun _ _ _ h => defined _ _ _ ((left_eq ok).1 h) (shows_shown ok h (.head _)),
    fun _ _ h => ghosts _ _ ((left_eq ok).1 h) (shows_shown ok h (.head _)), fun _ _ h => cut _ h _ (.head _) (.head _) (.head _),
    fun _ _ _ _ _ _ h => cut _ h _ (.head _) (.head _) (.head _)⟩,
    fun q a b => (clipped q ((run_fixing ok.ran).1 a) (ok.shown (List.mem_append_left _ b))).resolve_left⟩
variable (kp : R.Lent k) (cov : Covering R.P.moves R.P.covers R.sizes revealed) {rule c}
omit ok in
theorem mem_veiled {o} : o ∈ veiled R.P.moves R.sizes ↔ (∃ w ∈ R.P.kept, 0 < w.tails ∧ o = (w.id, w.n, w.rows)) ∨ .commit o.1 o.2.1 o.2.2 ∈ R.P.moves :=
  List.mem_append.trans (or_congr ⟨fun h => by
    obtain ⟨_, a, rfl⟩ := List.mem_map.1 h; obtain ⟨a, b⟩ := List.mem_filter.1 a; obtain ⟨w, d, rfl⟩ := List.mem_map.1 a
    exact ⟨w, d, of_decide_eq_true b, rfl⟩, fun ⟨w, a, b, e⟩ => e ▸ List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem a, decide_eq_true b⟩, rfl⟩⟩ mem_commits)
omit ok in
theorem mem_items {x} : x ∈ (R.view rule c).items ↔ (∃ w ∈ R.P.kept, 0 < w.tails ∧ x = .rows w.id 0 w.rows w.tails) ∨ ∃ m ∈ R.P.moves, x ∈ itemsOf R.P.covers m :=
  List.mem_append.trans (or_congr (by simp [firstItems, eq_comm, and_assoc]) List.mem_flatMap)
include cov kp
omit ok in
/-- A covered row lies in an item. -/
theorem block {o} (h : o ∈ veiled R.P.moves R.sizes) {y} (lt : width o.1 = 16 → y < o.2.2) (veils : R.P.veils o.1 y) :
    ∃ lo cnt T, .rows o.1 lo cnt T ∈ (R.view rule c).items ∧ if width o.1 = 16 then lo ≤ y ∧ y < lo + cnt else o.2.2 ≤ 2 ^ 64 := by
  rcases mem_veiled.1 h with ⟨w, a, b, rfl⟩ | h
  · have := (kp.each w a).2.2.2.1
    exact ⟨_, _, _, mem_items.2 (.inl ⟨w, a, b, rfl⟩), (if_pos this).mpr ⟨Nat.zero_le _, by simpa using lt this⟩⟩
  obtain ⟨v, e, ⟨pos, -, vol, -⟩, g, -⟩ := cov.2.2.2.2.2 o (mem_commits.2 h)
  have item x (m : x ∈ itemsOf R.P.covers (.commit o.1 o.2.1 o.2.2)) := (mem_items (rule := rule) (c := c)).2 (.inr ⟨_, h, m⟩)
  simp only [itemsOf, Option.mem_def.1 e, Option.toList_some, List.flatMap_singleton] at item
  by_cases wide : width o.1 = 16
  · simp only [wide, if_true, ne_eq, not_true, if_false] at g item ⊢
    have := lt wide
    rcases veils v (mem_veils.1 (mem_of_lookup e)) with u | u
    · exact ⟨0, _, _, item _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨.head _, decide_eq_true (by omega)⟩, rfl⟩), by omega⟩
    · exact ⟨_, _, _, item _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨.tail _ (.head _), decide_eq_true (by omega)⟩, rfl⟩), by omega⟩
  · simp only [wide, if_true, ne_eq, not_false_iff, if_false] at item ⊢
    exact ⟨_, _, _, item _ (.head _), (Nat.le_mul_of_pos_left _ pos).trans vol⟩
/-- Runs that agree on items, start, tosses and the columns of words that lie in the witness are alike. -/
theorem alike (a : R.Open G σ ρ) (a' : R.Open G σ' ρ)
    (cut : ∀ τ ∈ [σ, σ'], ∀ q ∈ R.start.z.fixed, q.1 ∈ R.P.start → q.1 ∉ R.cfg.book.base → clip q.2 (τ q.1) = τ q.1)
    (start : ∀ i ∈ R.P.start ++ drawn R.P.moves, R.batch ∨ i ≠ givenAns → σ i = σ' i) (values : ∀ id, .value id ∈ (R.view rule c).items → σ id = σ' id)
    (parts : ∀ q ∈ (R.view rule c).items.flatMap (Item.parts ((R.view rule c).answers ++ queried R.P.moves)), PartAgrees σ σ' q)
    (lent : R.batch → ∀ id f M s i r, .query id f M s i r ∈ R.P.moves → f ∈ R.P.kept.map (·.id) → σ id = σ' id) :
    R.P.Alike (R.scene σ ρ) (R.scene σ' ρ) ∧ ∀ i ∈ R.P.start, σ i = σ' i := by
  have inside {id s} (x : clip s (σ id) = σ id) (y : clip s (σ' id) = σ' id) l (h : In l s → σ id l = σ' id l) : σ id l = σ' id l := by
    rw [← x, ← y]; unfold clip; split; exacts [h ‹_›, rfl]
  have two {o} (h : o ∈ veiled R.P.moves R.sizes) {q} (m : q ∈ (R.view rule c).answers ++ queried R.P.moves) (e : q.2.1 = o.1) {u v}
      (x : clip [u, v] (σ q.1) = σ q.1) (y : clip [u, v] (σ' q.1) = σ' q.1) (fit : if width q.1 = 16 then v < o.2.2 else width o.1 ≠ 16 ∧ u < 2 ^ 64)
      l (veils : R.P.veils o.1 (l.getD 1 0)) : σ q.1 l = σ' q.1 l := inside x y l fun hl => by
    obtain ⟨i, hi, j, hj, rfl⟩ := hl.two
    obtain ⟨lo, cnt, T, item, g⟩ := block (rule := rule) (c := c) kp cov h (y := j) (fun w => by split at fit; exacts [hj.trans_lt fit, absurd w fit.1]) veils
    have := (parts _ (List.mem_flatMap.2 ⟨_, item, List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true e⟩)⟩)).1
    by_cases w : width o.1 = 16 <;> by_cases w' : width q.1 = 16 <;> simp only [w, w', slip, if_true, if_false, ne_eq, not_true, not_false_iff, false_and, true_and] at this g fit
    exacts [this [i] j g.1 g.2, this [i] j (Nat.zero_le _) (by omega), this [j] i (Nat.zero_le _) (by omega)]
  have seen {m id} (h : m ∈ R.P.moves) (e : id ∈ showsOf m) : (R.scene σ ρ).τ id = σ id ∧ (R.scene σ' ρ).τ id = σ' id :=
    ⟨a.shows ok _ (List.mem_flatMap.2 ⟨m, h, e⟩), a'.shows ok _ (List.mem_flatMap.2 ⟨m, h, e⟩)⟩
  have first i (h : i ∈ R.P.start) : σ i = σ' i := by
    by_cases x : R.batch ∨ i ≠ givenAns; · exact start i (List.mem_append_left _ h) x
    obtain ⟨once, rfl⟩ := (not_or.1 x).imp_right not_not.1
    have m := mem_answers.2 (kp.first once)
    obtain ⟨-, -, o, e, -⟩ := cov.2.2.1 _ m
    have new n r (y : Move.commit KL.given n r ∈ R.P.moves) := ((news ok).2 _ y).1 _ (.head _) (kp.old.1 (.head _))
    obtain ⟨w, hw, -, u'⟩ := (mem_veiled.1 (mem_of_lookup e)).resolve_right (new _ _)
    obtain ⟨u, rfl⟩ := Prod.mk.inj u'
    obtain ⟨-, -, pos, -, -, -, -, -, -, fixed⟩ := kp.each w hw
    refine funext fun l => two (mem_of_lookup e) (List.mem_append_left _ m) rfl (cut _ (.head _) _ (fixed u.symm) h kp.old.2.2)
      (cut _ (.tail _ (.head _)) _ (fixed u.symm) h kp.old.2.2) ((if_pos rfl).mpr (Nat.sub_lt pos one_pos)) l fun v y => ?_
    obtain ⟨⟨_, n, r⟩, y, rfl⟩ := List.mem_map.1 (cov.2.2.2.2.1 _ (mem_veils.2 y))
    exact (new _ _ (mem_commits.1 y)).elim
  have drew i (h : i ∈ drawn R.P.moves) : σ i = σ' i := start i (List.mem_append_right _ h) <| .inr <| by
    rintro rfl; obtain ⟨m, x, y⟩ := List.mem_flatMap.1 h
    exact ((news ok).2 m x).1 _ (drawn_news m (by simpa [drawn] using y)) (start_ids ok kp.old.2.1)
  refine ⟨⟨scene_raw ok drew, fun i h => scene_congr ok (first i h), fun id h => scene_congr ok ?_,
    fun id f z h l veils => ?_, fun id f M s i r h l veils => ?_, fun id q h => ?_⟩, first⟩
  · obtain ⟨s, e, -, thin⟩ := cov.2.1 id (mem_masked.2 h)
    have m := mem_sends.1 (mem_of_lookup e)
    have item x (y : x ∈ itemsOf R.P.covers (.send id s)) := (mem_items (rule := rule) (c := c)).2 (.inr ⟨_, m, y⟩)
    simp only [itemsOf, mem_masked.2 h, not_true, if_false] at item
    by_cases w : width id = 16 <;> simp only [w, if_true, if_false] at item; · exact values _ (item _ (.head _))
    refine funext fun l => inside (a.sent _ _ m) (a'.sent _ _ m) l fun hl => ?_
    obtain ⟨i, hi, j, -, rfl⟩ := In.two (thin w ▸ hl :)
    simpa only [slip, w, if_false] using (parts _ (List.mem_flatMap.2 ⟨_, item _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))), .head _⟩)).1 [j] i le_rfl i.lt_succ_self
  · obtain ⟨w, -, o, e, x | ⟨s, x, y, u, v⟩⟩ := cov.2.2.1 _ (mem_answers.2 h)
    · cases x; exact congrFun (scene_congr ok (first _ kp.old.2.1)) l
    have m := mem_sends.1 (mem_of_lookup x)
    rw [(seen m (.head _)).1, (seen m (.head _)).2]
    exact two (mem_of_lookup e) (List.mem_append_left _ (mem_answers.2 h)) rfl (y ▸ a.sent _ _ m) (y ▸ a'.sent _ _ m) (by split; exacts [v ‹_›, ⟨w ▸ ‹_›, u⟩]) l veils
  · rw [(seen h (.head _)).1, (seen h (.head _)).2]
    obtain ⟨w, x | x⟩ := cov.2.2.2.1 _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)
    · exact two x (q := (id, f, s.top + 1)) (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)) rfl (a.opened _ _ _ _ _ _ h) (a'.opened _ _ _ _ _ _ h)
        ((if_pos w).mpr r.top.lt_succ_self) l veils
    · obtain ⟨w, hw, e⟩ := List.mem_map.1 x
      simp only [Prod.mk.injEq] at e
      have := (kp.each w hw).2.2.2.2.2.2.2.2.1
      split at this; swap; · omega
      rw [lent ‹_› _ _ _ _ _ _ h (e.1 ▸ List.mem_map_of_mem hw)]
  · have part {s i} (m : .send id s ∈ _) le := parts (id, i, i + 1) (List.mem_flatMap.2 ⟨_, (mem_items (rule := rule) (c := c)).2
      (.inr ⟨_, m, late_mem (i := i) cov.1.1 h le⟩), by unfold lateItem; split <;> simp [Item.parts, *]⟩)
    by_cases w : width id = 16
    · obtain ⟨⟨n, m⟩, made, -⟩ := (ok.late.2 _ (mem_late.2 h)).2 w
      refine ⟨scene_congr ok (funext fun l => inside (a.sent _ _ m) (a'.sent _ _ m) l ?_), scene_congr ok (drew _ made)⟩
      rintro (_ | ⟨hi, ⟨⟩⟩)
      simpa only [slip, w, if_true, List.nil_append] using (part m hi).1 [] _ le_rfl (Nat.lt_succ_self _)
    obtain ⟨⟨⟩, n, m⟩ := (ok.late.2 _ (mem_late.2 h)).1 w
    refine ⟨scene_congr ok (funext fun l => inside (a.sent _ _ m) (a'.sent _ _ m) l ?_), scene_congr ok (first _ (ok.points.2.2.1 (.head _)))⟩
    rintro (_ | ⟨hi, -⟩)
    simpa only [slip, w, if_false] using (part m hi).1 _ _ le_rfl (Nat.lt_succ_self _)
/-- **All that is shown follows.** -/
theorem fixes {valid serves} (T : Strategy R.P valid serves) {K : Known} (start : ∀ i ∈ R.P.start ++ drawn R.P.moves, R.batch ∨ i ≠ givenAns → i ∈ K.whole)
    (values : ∀ id, .value id ∈ (R.view T.rule c).items → id ∈ K.whole)
    (parts : K.parts = (R.view T.rule c).items.flatMap (Item.parts ((R.view T.rule c).answers ++ queried R.start.left)))
    (lent : R.batch → ∀ id f M s i r, .query id f M s i r ∈ R.P.moves → f ∈ R.P.kept.map (·.id) → id ∈ K.whole) :
    K.Fixes R.cfg R.start.left R.fin (R.view T.rule c) := by
  intro p _ G tosses σ σ' e same x y i shown
  obtain rfl : prime = p := ok.prime.symm.trans e
  have each {σ} (x : Passing G R.cfg tosses R.start.left R.fin (R.view T.rule c) σ) := opens ok x.domain x.draws x.clipped x.defined x.ghosts
  have good {σ} (x : Passing G R.cfg tosses R.start.left R.fin (R.view T.rule c) σ) : let s := R.scene σ (tossed G tosses R.start.left).coins; T.rule s ∧ R.P.Passes s :=
    ⟨(ruling_iff ok ((each x).2 _ ok.points.2.1 (ok.points.2.2.1 (.tail _ (.head _))) ok.points.2.2.2)).1 (x.made _ _ (.head _) rfl),
      ((each x).1.passes ok).2 fun c m => have := List.mem_filter.1 (ok.play.2.2.1 ▸ m :); x.checks c this.1 this.2⟩
  obtain ⟨like, first⟩ := alike ok kp cov (each x).1 (each y).1 (List.forall_mem_cons.2 ⟨(each x).2, List.forall_mem_singleton.2 (each y).2⟩)
    (fun i m b => same.1 i (start i m b)) (fun i m => same.1 i (values i m)) ((left_eq ok).2.2.1 ▸ parts ▸ same.2) fun b _ _ _ _ _ _ m n => same.1 _ (lent b _ _ _ _ _ _ m n)
  refine (List.mem_append.1 ((fin_shown ok).1 shown)).elim (first i) fun m => ?_
  rw [← (each x).1.shows ok i m, ← (each y).1.shows ok i m, T.unique _ _ ((each x).1.fits ok) ((each y).1.fits ok) (good x).1 (good y).1 (good x).2 (good y).2 like]
end Rig
end Readable.Direct
