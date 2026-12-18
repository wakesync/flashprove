-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the prover of a play that shows the words to the prover of the play without them. -/
import Direct.HonestBlindRun
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function Play
def undimmed (dark : ℕ → Bool) : Move → Bool | .define id .. => !dark id | _ => true
/-- P is Q without the array W and the definitions of dark arrays, which nothing else reads. -/
structure Darkened (Q P : Play) (W : ℕ) (dark : ℕ → Bool) : Prop where
  (ordered : Q.Ordered) (formed : P.Formed)
  moves : P.moves = Q.moves.filter (undimmed dark)
  start : ∀ i, i ∈ Q.start ↔ i = W ∨ i ∈ P.start
  same : Q.own = P.own ∧ Q.kept = P.kept ∧ Q.covers = P.covers ∧ Q.shared = P.shared ∧ Q.reads = P.reads
  words : dark W ∧ ∀ i ∈ P.shows P.moves, ¬dark i
  checks : ∀ c ∈ P.shared ++ P.reads, ∀ i ∈ ids c.terms, ¬dark i
  positions : ∀ id f M s i r, .query id f M s i r ∈ P.moves → ¬dark M
  points : ∀ id f z, (id, .answers f z) ∈ P.covers → ¬dark id ∧ ¬dark z
namespace Darkened
variable {Q P W dark} (B : Darkened Q P W dark) {x y z : Scene} {h : Hid} {a b : List Move} {m : Move} {w : Values} {id : ℕ}
theorem rounds_lit : rounds (a.filter (undimmed dark)) = rounds a := by
  rw [rounds, List.countP_filter]; exact List.countP_congr fun m _ => by cases m <;> simp [undimmed]
include B
theorem mem (l : undimmed dark m := by rfl) : m ∈ P.moves ↔ m ∈ Q.moves := by simp [B.moves, l]
theorem up (e : P.moves = a ++ m :: b) : ∃ a' b', Q.moves = a' ++ m :: b' ∧ a'.filter (undimmed dark) = a := by
  obtain ⟨a₁, l, u, rfl, v⟩ := List.filter_eq_append_iff.1 (B.moves ▸ e)
  obtain ⟨a₂, b', rfl, n, -⟩ := List.filter_eq_cons_iff.1 v
  exact ⟨a₁ ++ a₂, b', by simp [u], by rw [List.filter_append, List.filter_eq_nil_iff.2 n, List.append_nil]⟩
theorem shown (c : m ∈ P.moves) {i} (u : i ∈ showsOf m) : ¬dark i := B.words.2 i (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, c, u⟩))
theorem down {i} (c : i ∈ Q.shows Q.moves) (u : ¬dark i) : i ∈ P.shows P.moves := by
  refine List.mem_append.2 ((List.mem_append.1 c).imp (fun c => ((B.start i).1 c).resolve_left (by rintro rfl; exact u B.words.1)) fun c => ?_)
  obtain ⟨m, c, d⟩ := List.mem_flatMap.1 c
  exact List.mem_flatMap.2 ⟨m, (B.mem (by cases m <;> first | rfl | (cases List.mem_singleton.1 d; simpa [undimmed] using u))).2 c, d⟩
theorem covered {c} (u : (id, c) ∈ P.covers) (sent : c.sent) : ¬dark id := by
  have := (B.formed.covers _ u).2
  cases c; exacts [B.shown this.choose_spec.1 (.head _), B.shown this.choose_spec (.head _), B.shown this.choose_spec (.head _), (B.points _ _ _ u).1, sent.elim,
    B.shown this.1.choose_spec.2 (.head _)]
theorem prime {q} (u : (id, .late q) ∈ P.covers) : ¬dark q := by
  obtain ⟨⟨_, -, s⟩, k⟩ := (B.formed.covers _ u).2; obtain ⟨a, b, e⟩ := List.append_of_mem s
  exact B.words.2 q ((List.mem_cons.1 (k _ _ _ e)).elim (· ▸ List.mem_append_left _ B.formed.domain) fun m =>
    List.mem_append_right _ (by rw [e, List.flatMap_append]; exact List.mem_append_left _ m))
omit B in
/-- z has the words w, and is x in all that is lit. -/
def Lifts (_ : Darkened Q P W dark) (x : Scene) (w : Values) (z : Scene) : Prop := Q.Fits z ∧ z.raw = x.raw ∧ z.τ W = w ∧ ∀ i, ¬dark i → z.τ i = x.τ i
theorem exists_lift (fx : P.Fits x) (w) : ∃ z, B.Lifts x w z := by
  have off i (u : i ∈ P.start) : update x.τ W w i = x.τ i := update_of_ne (by rintro rfl; exact B.words.2 _ (List.mem_append_left _ u) B.words.1) ..
  obtain ⟨z, fz, raw, start, told⟩ := exists_fits B.ordered (update x.τ W w) x.raw (by rw [off _ B.formed.domain]; exact fx.domain)
    (fun a _ _ _ _ b e => rounds_lit (dark := dark) ▸ (fx.draws _ _ _ _ _ _ (by rw [B.moves, e, List.filter_append]; rfl)).1) (fun _ m _ => x.τ (showsOf m).head!) fun _ _ _ _ _ => rfl
  refine ⟨z, fz, raw, (start _ ((B.start _).2 (.inl rfl))).trans (update_self ..), fun i n => ?_⟩
  let y : Scene := ⟨fun i => if dark i then 0 else z.τ i, z.raw⟩
  have lift i (u : i ∈ P.shows P.moves) : y.τ i = z.τ i := if_neg (B.words.2 i u)
  have one {m i} (c : m ∈ P.moves) (u : i ∈ showsOf m) : y.τ i = z.τ i := if_neg (B.shown c u)
  have sub {m} (c : m ∈ P.moves) : m ∈ Q.moves := List.mem_of_mem_filter (B.moves ▸ c)
  have fy : P.Fits y := by
    refine ⟨by simpa only [Scene.ground, lift _ (List.mem_append_left _ B.formed.domain)] using fz.domain, fun a _ _ _ _ b e => ?_, fun _ _ _ c => ?_, fun _ _ c => ?_,
      fun _ _ c => one c (.head _) ▸ fz.sent _ _ (sub c), fun _ _ _ _ _ _ c => one c (.head _) ▸ fz.opened _ _ _ _ _ _ (sub c), fun i n => ite_eq_left_iff.2 fun u => fz.hidden i fun c => n (B.down c u)⟩
    · obtain ⟨a', _, e', rfl⟩ := B.up e
      rw [rounds_lit]; exact (fz.draws _ _ _ _ _ _ e').imp_right fun u q c => (one (e ▸ List.mem_append_right _ (.head _)) (List.mem_map_of_mem c)).trans (u q c)
    · obtain ⟨a, b, e⟩ := List.append_of_mem c
      rw [one c (.head _), fz.defined _ _ _ (sub c)]; exact bodyVal_leaves fun j u => (lift j (shows_mono ⟨_, e.symm⟩ (B.formed.defined _ _ _ _ _ e u))).symm
    · obtain ⟨a, b, e⟩ := List.append_of_mem c
      rw [one c (.head _), fz.ghosts _ _ (sub c)]; exact ghost_leaves fun j u => (lift j (shows_mono ⟨_, e.symm⟩ (B.formed.ghosts _ _ _ _ e u))).symm
  refine (if_neg n).symm.trans (index_eq fy fx (shown_eq B.formed fy fx raw (fun i u => (lift i (List.mem_append_left _ u)).trans
    ((start i ((B.start i).2 (.inr u))).trans (off i u))) List.prefix_rfl fun m c l i u => (one c u).trans ?_) _root_.id)
  obtain ⟨a, b, e⟩ := List.append_of_mem (sub c)
  cases m <;> cases l <;> cases List.mem_singleton.1 u
  exacts [((told _ _ _ e).1 _ _ rfl).trans (fx.sent _ _ c), ((told _ _ _ e).2 _ _ _ _ _ _ rfl).trans (fx.opened _ _ _ _ _ _ c)]
omit B in
def lift (B : Darkened Q P W dark) (x : Scene) (w : Values) : Scene := @Classical.epsilon _ ⟨x⟩ (B.Lifts x w)
theorem lifts (fx : P.Fits x) : B.Lifts x w (B.lift x w) := Classical.epsilon_spec (B.exists_lift fx w)
variable {B} {x' y' : Scene}
theorem Lifts.start (u : B.Lifts x w x') (i) (c : i ∈ Q.start) : x'.τ i = update x.τ W w i := by
  obtain rfl | c := (B.start i).1 c; · rw [update_self, u.2.2.1]
  have := B.words.2 i (List.mem_append_left _ c); rw [update_of_ne (by rintro rfl; exact this B.words.1), u.2.2.2 i this]
theorem Lifts.starts (u : B.Lifts x w x') (v : B.Lifts y w y') (e : ∀ i ∈ P.start, x.τ i = y.τ i) (i) (c : i ∈ Q.start) : x'.τ i = y'.τ i := by
  rw [u.start i c, v.start i c, update_apply, update_apply]; exact ite_congr rfl (fun _ => rfl) fun n => e i (((B.start i).1 c).resolve_left n)
theorem Lifts.ground (u : B.Lifts x w x') : x'.ground = x.ground := congrArg groundOf (u.2.2.2 _ (B.words.2 _ (List.mem_append_left _ B.formed.domain)))
theorem Lifts.past (u : B.Lifts x w x') (v : B.Lifts y w y') (pre : a <+: Q.moves) (p : P.Past (a.filter (undimmed dark)) x y) : Q.Past a x' y' :=
  past_of B.ordered u.1 v.1 (u.starts v fun i c => p.1 i (List.mem_append_left _ c)) pre (fun r c => by rw [u.2.1, v.2.1, p.2 r (rounds_lit.symm ▸ c)]) fun a' m b e c l _ i d => by
    have l : undimmed dark m := by cases m <;> cases l <;> rfl
    have := B.shown ((B.mem l).2 (by simp [e])) d
    rw [u.2.2.2 i this, v.2.2.2 i this, p.1 i (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_filter.2 ⟨c.subset (by simp), l⟩, d⟩))]
theorem Lifts.alike (u : B.Lifts x w x') (v : B.Lifts y w y') (e : P.Alike x y) : Q.Alike x' y' := by
  have veils : Q.veils = P.veils := by unfold Play.veils; rw [B.same.2.2.1]
  refine ⟨by rw [u.2.1, v.2.1, e.raw], u.starts v e.start, fun i c => ?_, fun i f z c => ?_, fun i f M s j r c => ?_, fun i q c => ?_⟩
  · rw [B.same.2.2.1] at c; rw [u.2.2.2 i (B.covered c trivial), v.2.2.2 i (B.covered c trivial), e.masked i c]
  · rw [B.same.2.2.1] at c; rw [u.2.2.2 i (B.covered c trivial), v.2.2.2 i (B.covered c trivial), veils]; exact e.answers i f z c
  · rw [← B.mem] at c; rw [u.2.2.2 i (B.shown c (.head _)), v.2.2.2 i (B.shown c (.head _)), veils]; exact e.columns _ _ _ _ _ _ c
  · rw [B.same.2.2.1] at c; rw [u.2.2.2 i (B.covered c trivial), v.2.2.2 i (B.covered c trivial), u.2.2.2 q (B.prime c), v.2.2.2 q (B.prime c)]; exact e.late i q c
theorem Lifts.check (u : B.Lifts x w x') {c} (n : c ∈ P.shared ++ P.reads) (mine) : c.check (Q.mix x'.τ mine) x'.ρ = c.check (P.mix x.τ mine) x.ρ := by
  rw [show x'.ρ = x.ρ by unfold Scene.ρ; rw [u.2.1]]
  exact Claim.check_congr fun i m => by rw [Play.mix, Play.mix, B.same.1, u.2.2.2 i (B.checks c n i m)]
theorem Lifts.passes (u : B.Lifts x w x') : Q.Passes x' ↔ P.Passes x := by
  rw [Play.Passes, B.same.2.2.2.1, show x'.ρ = x.ρ by unfold Scene.ρ; rw [u.2.1]]
  exact forall₂_congr fun c n => by rw [Claim.check_congr fun i m => u.2.2.2 i (B.checks c (List.mem_append_left _ n) i m)]

variable (B) {right valid serves} (S : Partial Q right valid serves) (words : Leaves F → Values)
omit B
def Ran (z : Scene) (h : Hid) : Prop := Q.Fits z ∧ Q.Follows S.say z h ∧ right z.τ h.leaves
/-- **Bare messages follow from the strings and the lit start.** -/
def Open (start : List ℕ) : Prop := ∀ y z h h', Ran S y h → Ran S z h' → y.raw = z.raw → (∀ i ∈ start, y.τ i = z.τ i) → ∀ id, (id, .bare) ∈ Q.covers → y.τ id = z.τ id
def Near (start : List ℕ) (id : ℕ) (x z : Scene) : Prop :=
  (∃ h, Ran S z h) ∧ (∀ i ∈ start, z.τ i = x.τ i) ∧ ∀ r < rounds (Q.moves.takeWhile (id ∉ showsOf ·)), z.raw r = x.raw r
def told (start : List ℕ) (id : ℕ) (x : Scene) : Values := if c : ∃ z, Near S start id x z then c.choose.τ id else 0
theorem told_congr {start} (e : ∀ i ∈ start, x.τ i = y.τ i) (raw : ∀ r < rounds (Q.moves.takeWhile (id ∉ showsOf ·)), x.raw r = y.raw r) :
    told S start id x = told S start id y := by
  rw [told, told, show Near S start id x = Near S start id y from funext fun z => propext (and_congr_right' (and_congr
    (forall₂_congr fun i c => by rw [e i c]) (forall₂_congr fun r c => by rw [raw r c])))]
def say (id : ℕ) (x : Scene) (h : Hid) : Values := if (id, .bare) ∈ P.covers then told S P.start id x else S.say id (B.lift x (words h.leaves)) h
include B
theorem before (e : Q.moves = a ++ m :: b) (u : id ∈ showsOf m) : Q.moves.takeWhile (id ∉ showsOf ·) = a := by
  rw [e, List.takeWhile_append_of_pos (p := (id ∉ showsOf ·)) fun n c => decide_eq_true fun d => (B.ordered.new _ _ _ e).2 id u (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, c, d⟩))]
  simp [u]
variable {S words} (open' : Open S P.start)
include open'
theorem told_eq (c : (id, .bare) ∈ Q.covers) (near : Near S P.start id x z) : told S P.start id x = z.τ id := by
  have some : ∃ z, Near S P.start id x z := ⟨z, near⟩
  rw [told, dif_pos some]; obtain ⟨⟨h', fy, fol, ok⟩, start, raw⟩ := some.choose_spec; generalize some.choose = y at *
  obtain ⟨⟨h, ran⟩, start', raw'⟩ := near
  obtain ⟨u, fu, folu, rawu, startu⟩ := exists_run B.ordered S fy ran.1 fol.kept
  obtain ⟨s, n⟩ := (B.ordered.covers _ c).2; obtain ⟨a, b, e⟩ := List.append_of_mem n
  rw [B.before e (.head _)] at raw raw'
  rw [← open' u z h' h ⟨fu, folu, S.reads _ _ startu ▸ ok⟩ ran rawu (fun i v => by rw [startu i ((B.start i).2 (.inr v)), start i v, start' i v]) id c]
  refine ((past_of (a := a ++ [.send id s]) B.ordered fu fy startu ⟨b, by simp [e]⟩ (fun r v => ?_) fun a m b e _ l p i v => ?_).1 id (shows_snoc.2 (.inr (.head _)))).symm
  · replace v : r < rounds a := by simpa [rounds] using v
    rw [rawu, raw r v, raw' r v]
  · rw [folu.tells B.ordered fu l (by simp [e]) i v, fol.tells B.ordered fy l (by simp [e]) i v, tells_causal B.ordered S e fu fy p]
theorem ran (fx : P.Fits x) (fol : P.Follows (B.say S words) x h) (ok : right (update x.τ W (words h.leaves)) h.leaves) : Ran S (B.lift x (words h.leaves)) h := by
  have u := B.lifts (w := words h.leaves) fx
  have fol' : Q.Follows (fun id _ => B.say S words id x) (B.lift x (words h.leaves)) h := by
    refine ⟨fun i s c n => ?_, fun v c i p d => ?_, fun i f M s j r c => ?_⟩
    · rw [← B.mem] at c; rw [B.same.2.1, B.same.2.2.1] at n; rw [u.2.2.2 i (B.shown c (.head _)), fol.sent i s c n]
    · rw [B.same.2.2.1] at d; rw [u.2.2.2 i (B.points _ _ _ d).1, u.2.2.2 p (B.points _ _ _ d).2, fol.kept v (B.same.2.1 ▸ c) i p d]
    · rw [← B.mem] at c; rw [u.2.2.2 i (B.shown c (.head _)), u.2.2.2 M (B.positions _ _ _ _ _ _ c), fol.opened _ _ _ _ _ _ c, Play.word, Play.word, B.same.2.1, u.ground]
  replace ok := (S.reads _ _ u.start).symm ▸ ok
  obtain ⟨z, fz, folz, raw, start⟩ := exists_run B.ordered S u.1 u.1 fol'.kept
  suffices z = B.lift x (words h.leaves) from ⟨u.1, this ▸ folz, ok⟩
  have := past_of B.ordered fz u.1 start List.prefix_rfl (fun _ _ => by rw [raw]) fun a m b e _ l p i v => by
    have c : m ∈ Q.moves := by simp [e]
    by_cases bare : (i, .bare) ∈ Q.covers
    · obtain ⟨s, n⟩ := (B.ordered.covers _ bare).2
      rw [B.ordered.said fol' n bare nofun, say, if_pos (B.same.2.2.1 ▸ bare), B.told_eq open' bare ⟨⟨h, fz, folz, S.reads _ _ start ▸ ok⟩,
        fun j d => (start j ((B.start j).2 (.inr d))).trans (u.2.2.2 j (B.words.2 j (List.mem_append_left _ d))), fun _ _ => by rw [raw, u.2.1]⟩]
    rw [folz.tells B.ordered fz l c i v, fol'.tells B.ordered u.1 l c i v, tells_causal B.ordered S e fz u.1 p]
    cases m <;> cases l <;> cases List.mem_singleton.1 v <;> simp only [tells, Play.word, say, ← B.same.2.2.1, if_neg bare]
    obtain d | ⟨_, _, d⟩ := (B.ordered.query _ _ _ _ _ _ _ _ e).2
    · obtain ⟨w, n, rfl⟩ := List.mem_map.1 d; rw [B.ordered.found n]; rfl
    · replace d := e.symm ▸ List.mem_append_left _ d
      rw [if_neg fun n : (_, Covered.bare) ∈ _ => nomatch B.ordered.once _ (B.ordered.covers _ n).2.choose_spec _ d _ (.head _) (.head _)]
  exact congrArg₂ Scene.mk (funext fun i => index_eq fz u.1 this.1 _root_.id) raw
/-- **The prover without the words.** -/
def prover (reads : ∀ τ τ', (∀ i ∈ Q.start, τ i = τ' i) → valid τ = valid τ' ∧ serves τ = serves τ') :
    Partial P (fun τ l => right (update τ W (words l)) l) (fun τ h => valid (update τ W (words h.leaves)) h) fun τ h => serves (update τ W (words h.leaves)) h where
  reads τ τ' e := funext fun l => congrFun (S.reads _ _ fun i c => by
    rw [update_apply, update_apply]; exact ite_congr rfl (fun _ => rfl) fun n => e i (((B.start i).1 c).resolve_left n)) l
  gives _ _ := S.gives _ _
  say := B.say S words
  ledger x l := S.ledger (B.lift x (words l)) l
  causal a m b id s e t x y fx fy p := funext fun h => by
    obtain ⟨a', b', e', rfl⟩ := B.up e
    refine ite_congr rfl (fun c => told_congr S (fun i u => p.1 i (List.mem_append_left _ u)) fun r u => p.2 r ?_) fun _ =>
      congrFun (S.causal _ _ _ _ _ e' t _ _ (B.lifts fx).1 (B.lifts fy).1 ((B.lifts fx).past (B.lifts fy) ⟨_, e'.symm⟩ p)) h
    obtain rfl | ⟨_, _, rfl, -⟩ := B.formed.takes (say := 0) (by simp [e]) t
    · rwa [rounds_lit, ← B.before e' (.head _)]
    · cases B.formed.once _ (B.formed.covers _ c).2.choose_spec _ (e ▸ List.mem_append_right _ (.head _)) id (.head _) (.head _)
  shaped m c id s t x h := by
    have := S.shaped m (List.mem_of_mem_filter (B.moves ▸ c)) id s t
    unfold say told; split_ifs with bare some; rotate_left
    · exact ⟨Play.clip_zero _, fun _ _ => by simp⟩
    · exact this ..
    rw [← B.same.2.2.1] at bare; obtain ⟨⟨g, -, fol, -⟩, -⟩ := some.choose_spec
    rw [B.ordered.said fol (B.ordered.covers _ bare).2.choose_spec bare nofun]; exact this ..
  bare id c x h h' := (if_pos c).trans (if_pos c).symm
  closed x h fx fol ok := let ⟨a, b, c⟩ := B.ran open' fx fol ok; S.closed _ h a b c
  kept x h fx fol ok := let ⟨a, b, c⟩ := B.ran open' fx fol ok; B.same.2.1 ▸ S.kept _ h a b c
  masked x h fx fol ok id s u v := let ⟨a, b, c⟩ := B.ran open' fx fol ok; S.masked _ h a b c id s (B.mem.1 u) (B.same.2.2.1 ▸ v)
  oracle x h fx fol ok f n rows v u c := by
    obtain ⟨a, b, d⟩ := B.ran open' fx fol ok
    refine (S.oracle _ h a b d f n rows v (B.mem.1 u) (B.same.2.2.1 ▸ c)).imp fun w => .imp_right (.imp_right (.imp (fun e => ?_) fun e id z g => ?_))
    · rw [say, if_neg (fun n => by cases B.formed.same c n), e, (B.lifts fx).ground]
    · rw [← (B.lifts fx).2.2.2 id (B.points _ _ _ g).1, e id z (B.same.2.2.1 ▸ g), (B.lifts fx).2.2.2 z (B.points _ _ _ g).2]
  one x y h h' fx fy fol fol' ok ok' like e := let ⟨a, b, c⟩ := B.ran open' fx fol ok; let ⟨a', b', c'⟩ := B.ran open' fy fol' ok'
    S.one _ _ h h' a a' b b' c c' ((B.lifts fx).alike (e ▸ B.lifts fy) like) e
  unique z h y fz fol ok pz fy bare py like := by
    obtain ⟨a, b, c⟩ := B.ran open' fz fol ok
    have u := B.lifts (w := words h.leaves) fz; have v := B.lifts (w := words h.leaves) fy
    have := S.unique _ h _ a b c (u.passes.2 pz) v.1 (fun id d _ => .inr ?_) (v.passes.2 py) (u.alike v like)
    · exact funext fun i => index_eq fz fy (fun i n => by rw [← u.2.2.2 i (B.words.2 i n), this, v.2.2.2 i (B.words.2 i n)]) _root_.id
    rw [B.same.2.2.1] at d; rw [u.2.2.2 id (B.covered d trivial), v.2.2.2 id (B.covered d trivial)]
    refine (bare id d h).elim (fun e => ?_) _root_.id
    rw [e, B.formed.said fol (B.formed.covers _ d).2.choose_spec d nofun, say, say, if_pos d, if_pos d, told_congr S like.start fun _ _ => by rw [like.raw]]
  complete x h fx fol ok luck := by
    obtain ⟨a, b, -⟩ := B.ran open' fx fol (S.gives _ _ ok)
    have u := B.lifts (w := words h.leaves) fx; have e := reads _ _ u.start
    exact (S.complete _ h a b (e.1 ▸ ok) (luck.imp_right fun k i q c => u.2.2.2 q (B.prime (B.same.2.2.1 ▸ c)) ▸ k i q (B.same.2.2.1 ▸ c))).imp u.passes.1
      fun g mine s c n => (u.check (List.mem_append_right _ n) mine).symm.trans (g mine (e.2 ▸ s) c (B.same.2.2.2.2 ▸ n))
  late x h fx fol ok id s q m c := by
    obtain ⟨a, b, d⟩ := B.ran open' fx fol ok; have u := B.lifts (w := words h.leaves) fx
    rw [← u.2.2.2 q (B.prime c), ← u.2.2.2 id (B.covered c trivial)]; exact S.late _ h a b d id s q (B.mem.1 m) (B.same.2.2.1 ▸ c)
end Darkened
end Readable.Direct
