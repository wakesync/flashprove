-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The papers of a key have the parameters of its text. -/
import Direct.Accepted
import Direct.Sees
import Top.Iop
import Proofs.Checks.ScriptsEq
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements ScriptsEq
variable {m : ℕ → (ℕ → ℕ) → List ℕ → Scalar} {u : List ℕ} {h : Hidden}
def ruled (l : List Step) (rs : List ℕ) : Prop := ∀ n, rs.getD n 0 = (l.filterMap fun | .commit _ _ _ rule => some rule | _ => none).getD n 0
theorem told_ids {id g a} (k : ((KL.Fact.is id g).told (· ⊆ a)).isSome) : g.ids ⊆ a ∧ ∀ b, g.ids ⊆ b → Script.Computable b g := by
  simp only [KL.Fact.told, Option.isSome_ite, decide_eq_true_eq] at k
  refine ⟨k.2.2, fun b s => ?_⟩
  have := told_eq b id g; by_contra n; rw [if_neg n] at this
  cases this.symm.trans (if_pos ⟨k.1, k.2.1, decide_eq_true s⟩)
theorem schedule_steps {E : Step → List Step} {tail e r}
    (opens : ∀ x, E x = [x] ∨ ∃ id M t n k vs vs' ts ts', x = .query id KL.indexWord M t n k ∧ E x = [.define KL.indexColumns vs ts, .define id vs' ts'] ∧ KL.ids ts = [M, KL.indexWord] ∧ KL.ids ts' = [KL.indexColumns])
    (last : ∀ (z : Script.State) rs, z.branches = [[]] → scheduleOf m u tail z rs = ⟨[], e, r⟩) (l : List Step) :
    ∀ ts a b (z : Script.State) rs, Sees l ts a b → (a ⊆ z.shown ∧ z.shown ⊆ KL.indexColumns :: a) → (KL.indexColumns :: a).Disjoint b → z.branches = [[]] → ruled l rs →
      scheduleOf m u (movesFrom h (l.flatMap E) ts ++ tail) z rs = ⟨stepsOf m (((without l b).flatMap E).filter (!·.hides)) ts, e, r⟩ := by
  induction l with
  | nil => exact fun _ _ _ z rs _ _ _ k _ => last z rs k
  | cons x l ih =>
    intro ts a b z rs s sub dis one ru
    have more {n : List ℕ} : n ++ a ⊆ n ++ z.shown ∧ n ++ z.shown ⊆ KL.indexColumns :: (n ++ a) := by have := sub; simp only [List.subset_def] at *; grind
    have off {n : List ℕ} (k : n.Disjoint b) : (KL.indexColumns :: (n ++ a)).Disjoint b := by have := dis; simp only [List.Disjoint] at *; grind
    have hid {id} (k : id ∉ KL.indexColumns :: a) : (KL.indexColumns :: a).Disjoint (id :: b) := by have := dis; simp only [List.Disjoint] at *; grind
    have no {n : List ℕ} (k : n.any (· ∈ b)) : ¬n ⊆ z.shown := fun c => let ⟨i, x, y⟩ := List.any_eq_true.1 k; dis (sub.2 (c x)) (of_decide_eq_true y)
    have go {ts n x} {y : Script.State} {rs} (s : Sees l ts (n ++ a) b) (k : n.Disjoint b) (ru : ruled l rs) (sh : y.shown = n ++ z.shown := by rfl) (br : y.branches = z.branches := by rfl) :
        (let R := scheduleOf m u (movesFrom h (l.flatMap E) ts ++ tail) y rs; { R with steps := x :: R.steps }) = ⟨x :: stepsOf m (((without l b).flatMap E).filter (!·.hides)) ts, e, r⟩ := by
      rw [ih _ _ b y rs s (sh ▸ more) (off k) (br.trans one) ru]
    rcases opens x with o | ⟨id, M, t, n, k, vs, vs', p, q, rfl, o, x, y⟩; swap
    · have c := List.Subset.trans (s.1 rfl) sub.1
      simp only [without, List.flatMap_cons, o, List.cons_append, List.nil_append, movesFrom, scheduleOf, Script.State.after, ids_eq, x, y, c, if_true, List.cons_subset, List.mem_cons, true_or, List.nil_subset, and_self]
      erw [ih ts (id :: a) b ⟨id :: KL.indexColumns :: z.shown, _, z.branches⟩ rs s.2.2 (by have := sub; simp only [List.subset_def] at this ⊢; grind) (off (n := [id]) (by simpa using s.2.1)) one ru]; rfl
    rw [List.flatMap_cons, o]
    cases x
    case draw =>
      simp only [without, List.flatMap_cons, o]
      cases ts; · exact last z rs one
      exact go s.2 s.1 ru
    case send => simp only [without, List.flatMap_cons, o]; exact go (n := [_]) s.2 (by simpa using s.1) ru
    case query => simp only [without, List.flatMap_cons, o]; exact go (n := [_]) s.2.2 (by simpa using s.2.1) ru
    case commit =>
      simp only [without, List.flatMap_cons, o, List.cons_append, List.nil_append, movesFrom, scheduleOf, show rs.headD 0 = _ from (by cases rs <;> rfl : _ = rs.getD 0 0).trans (ru 0)]
      exact go (n := []) (rs := rs.tail) s nofun fun n => (by cases rs <;> rfl : _ = rs.getD (n + 1) 0).trans (ru _)
    case define =>
      simp only [Sees] at s; simp only [without, List.cons_append, List.nil_append, movesFrom, scheduleOf, Script.State.after, ids_eq]
      split at s <;> rename_i c
      · simp only [c, no c, if_true, if_false]; exact ih _ _ _ _ rs s.2 sub (hid s.1) one ru
      · simp only [c, List.Subset.trans s.1 sub.1, if_true, if_false, Bool.false_eq_true, List.flatMap_cons, o]
        exact go (n := [_]) s.2.2 (by simpa using s.2.1) ru
    case ghost id g =>
      simp only [Sees] at s; simp only [without]
      by_cases y : (Step.ghost id g).hides
      · simp only [y, Bool.true_or, if_true] at s ⊢
        unfold Step.hides at y; split at y <;> cases y
        rename_i y; cases y; exact ih _ _ _ _ rs s.2 sub (hid s.1) one ru
      rw [List.cons_append, List.nil_append, movesFrom]; swap; · rintro _ _ rfl; exact y rfl
      simp only [y, Bool.false_or] at s; simp only [y, Bool.false_or, List.cons_append, scheduleOf, Script.State.after]
      split at s <;> rename_i c
      · have : ¬Script.Computable z.shown g := fun k => no c (told_ids (id := id) (by rw [told_eq, if_pos k]; rfl)).1
        simp only [c, this, if_true, if_false, Bool.false_eq_true]; exact ih _ _ _ _ rs s.2 sub (hid s.1) one ru
      · have k := told_ids s.1
        simp only [c, k.2 _ (List.Subset.trans k.1 sub.1), if_true, if_false, Bool.false_eq_true, List.flatMap_cons, o, List.cons_append, List.nil_append, List.filter_cons, y, Bool.not_false]
        exact go (n := [_]) s.2.2 (by simpa using s.2.1) ru
theorem schedule_eq {K : Key} {P : Program} {goal} {z : Script.State} {rs} (s : P.Sees z.shown) (one : z.branches = [[]]) (ru : ∀ n, rs.getD n 0 = P.rules.getD n 0) :
    scheduleOf (matricesOf K.kinds) u (KL.trusting (P.moves h) goal P.checks) z rs = K.schedule P.seen u := by
  obtain ⟨dis, fr, s⟩ := s
  obtain ⟨E, opens, lines⟩ : ∃ E : Step → List Step, (∀ x, E x = [x] ∨ ∃ id M t n k vs vs' ts ts', x = .query id KL.indexWord M t n k ∧ E x = [.define KL.indexColumns vs ts, .define id vs' ts'] ∧
      KL.ids ts = [M, KL.indexWord] ∧ KL.ids ts' = [KL.indexColumns]) ∧ ∀ l, { P with steps := l }.lines = P.front ++ l.flatMap E := by
    unfold Program.front Program.lines; dsimp only; cases P.index
    · exact ⟨([·]), fun _ => .inl rfl, by simp⟩
    refine ⟨_, ?_, fun l => by simp only [List.flatMap_nil, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    intro x; split; exacts [.inr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩, .inl rfl]
  have front l : (P.front ++ l).flatMap E = P.front ++ l.flatMap E ∧ without (P.front ++ l) P.secret = P.front ++ without l P.secret ∧ (ruled l rs → ruled (P.front ++ l) rs) := by
    revert fr; generalize P.front = f; intro fr; induction f with
    | nil => exact ⟨rfl, rfl, id⟩
    | cons x f ih =>
      obtain ⟨⟨_, _, b, rfl, d⟩, fs⟩ := List.forall_mem_cons.1 fr
      have : ¬(KL.ids b).any (· ∈ P.secret) := by simpa [List.Disjoint] using d
      refine ⟨?_, by simp only [List.cons_append, without, if_neg this, ih fs], (ih fs).2.2⟩
      rw [List.cons_append, List.flatMap_cons, (ih fs).1, (opens _).resolve_right (by simp)]; rfl
  rw [KL.trusting, Program.moves, List.append_assoc, show P.lines = _ from lines _, ← (front _).1,
    schedule_steps (e := (split u P.checks).1.map (·.terms)) (r := (split u P.checks).2.map (·.terms)) opens ?_ _ _ _ _ _ _ s ⟨List.Subset.refl _, List.subset_cons_self ..⟩ dis one ((front _).2.2 ru), (front _).2.1, (front _).1, ← lines]; · rfl
  induction h.last with
  | nil => intro z rs k; simp [pickMoves, scheduleOf, Script.State.after, k, split, ids_eq]
  | cons _ _ ih => exact ih

theorem lookup_data {α β} (f : α → Option β) {i : ℕ} : ∀ {l : List (ℕ × α)}, (l.map (·.1)).Nodup → (l.filterMap fun q => (f q.2).map (q.1, ·)).lookup i = (l.lookup i).bind f
  | [], _ => rfl
  | (j, x) :: l, n => by
    obtain ⟨a, n⟩ := List.nodup_cons.1 n
    have ih := lookup_data f (i := i) n
    by_cases e : i = j
    · subst e; have : l.lookup i = none := List.lookup_eq_none_iff.2 fun q m => bne_iff_ne.2 fun e => a (List.mem_map.2 ⟨q, m, e.symm⟩)
      cases k : f x <;> simp [List.filterMap_cons, k, ih, this]
    · cases k : f x <;> simp [List.filterMap_cons, k, ih, List.lookup_cons, beq_false_of_ne e]
theorem lookup_mapped {α β} (f : α → β) (i : ℕ) (l : List (ℕ × α)) : (l.map fun q => (q.1, f q.2)).lookup i = (l.lookup i).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨j, x⟩ := x; simp only [List.map_cons, List.lookup_cons, ih]; cases i == j <;> rfl
theorem lookup_mem {α : Type} {i : ℕ} {l : List (ℕ × α)} {x} (k : l.lookup i = some x) : i ∈ l.map (·.1) := List.mem_map_of_mem (f := (·.1)) (KL.mem_of_lookup k)
theorem Program.lookups {P : Program} (n : (P.data.map (·.1)).Nodup) (files i) :
    (P.listed files).lookup i = (P.data.lookup i).bind (fun q => match q.2 with | .digit d low width => some (.digit (files d) low width) | .dense l => some (.dense l) | .pick l => some (.pick l) | _ => none) ∧
    P.lists.lookup i = (P.data.lookup i).bind (fun q => match q.2 with | .first l => some (false, l) | .depth l => some (true, l) | _ => none) ∧ P.shapes.lookup i = (P.data.lookup i).map (tops ·.1) := by
  refine ⟨.trans ?_ (lookup_data _ n), .trans ?_ (lookup_data _ n), lookup_mapped (fun q : List ℕ × _ => tops q.1) ..⟩ <;>
    refine congrArg (fun f => List.lookup i (List.filterMap f _)) (funext ?_) <;> rintro ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl

/-- Without what no verifier reads. -/
abbrev asRead (Φ : Statements.Parameters) : Statements.Parameters := { Φ with weights := { Φ.weights with radius := 0 }, safeguard := { Φ.safeguard with radius := 0 }, logits _ := 0 }
abbrev Labels.named (N : Labels) (g : Bool) := Named.mk (N.label g) (N.proofLabel g) (N.indexLabel g)
abbrev Labels.free (N : Labels) (w s : (List ℕ → Scalar) → Prop) (indexCommitments : ByteArray) : Free := ⟨N.named false w, N.named true s, N.batchLabel, N.batchIndexLabel, N.files, indexCommitments⟩
namespace Key.Sees
variable {K : Key} {N : Labels} {H : Hiding} {A : Asides} (s : K.Sees N)
include s
theorem format (g c) {X : Free} (files : X.files = N.files) : K.seen.format X (K.seen.side g) (N.named g c) = { formatOf (K.papers N H A) g c with radius := 0 } := by
  let C := K.side g; let T := K.papers N H A; let S := formatOf T g c
  obtain ⟨drawn, lists, apart, exact⟩ := s.data g
  have near : C.commit.near.filter (·.2.exact) = C.commit.near := by revert exact; cases C.commit.near <;> simp
  have index : S.index = if C.commit.index.isSome then some (N.indexLabel g) else none := by
    refine .trans (b := (C.commit.near.filter (·.2.exact)).map fun _ => if C.commit.index.isSome then N.indexLabel g else []) (by cases g <;> rfl) ?_
    rw [near, Program.near]; cases C.commit.index <;> rfl
  have proof : S.proof = fun l _ => let P := (C.program l).seen; ⟨K.schedule P [], P.result.1, P.result.2⟩ := funext₂ fun l b => by
    let z := Script.start (halfOf T g) (halfOf T g).part S.index.isSome
    have : z.shown = (((K.slim N).pair.side g).start false).shown := by
      refine .trans (b := [0, 2, 3] ++ (if ((C.commit.near.filter (·.2.exact)).map fun _ => (halfOf T g).indexFrame).isSome then [2 ^ 24, 2 ^ 24 + 5, 2 ^ 24 + 6] else []) ++ C.commit.shapes.map (·.1)) (by cases g <;> rfl)
        (.trans (b := [0, 2, 3] ++ ((C.commit.near.filter (·.2.exact)).elim [] fun q => [(KL.indexZ, [1]), (KL.indexErrors, [q.2.n - 1, q.1 - 1]), (KL.indexNought, [q.2.len - 1, q.1 - 1])]).map (·.1) ++ C.commit.shapes.map (·.1)) ?_ (by cases g <;> rfl))
      cases C.commit.near.filter _ <;> rfl
    have e := schedule_eq (K := K) (u := []) (h := C.hidden l (H.once g l)) (goal := K.onceGoal N A g l) (z := z) (rs := []) (this ▸ (s.once g l).1) (by cases g <;> rfl) fun n => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; cases k : (C.program l).rules[n]?; exacts [rfl, ((s.once g l).2 _ (List.mem_of_getElem? k)).symm]
    dsimp only; rw [← e]; cases g <;> cases l <;> cases b <;> rfl
  have arrays : S.arrays = fun string i => K.array [] string (C.commit.origin N.files i) := funext₂ fun string i => by
    obtain ⟨a, b, d⟩ := Program.lookups apart N.files i
    refine .trans (b := publicArraysOf T g C.commit.shapes (C.commit.listed N.files) string i) (by cases g <;> rfl) ?_
    have fed x (k : C.commit.data.lookup i = some x) : g = true → T.index.made.lookup i = none := by
      rintro rfl; by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; exact s.unfed (lookup_mem k) (lookup_mem n)
    rw [lists] at b; unfold publicArraysOf Program.origin; rw [drawn, a, d]; revert b fed
    rcases C.commit.data.lookup i with _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rintro ⟨⟩ fed
    · dsimp only [List.lookup, Option.map, Option.elim]; split <;> rfl
    all_goals cases g; exacts [rfl, by rw [fed _ rfl rfl]; rfl]
  let f (r c' x y z) : CommitmentFormat := { S with rows := r, columns := c', radius := 0, IsSecret M := c (arrayOf M), proof := x, arrays := y, index := z }
  have e := (congr (congr (congr (congrArg₂ f (show C.rows = S.rows by cases g; exacts [(congrArg (_ + ·) s.spans.1).symm, (Nat.add_sub_cancel ..).symm])
    (show C.columns = S.columns by cases g <;> exact (Nat.add_sub_cancel ..).symm)) proof.symm) arrays.symm) index.symm)
  refine .trans ?_ e
  have := s.spans.1
  cases g <;> simp only [Key.format, files, f, C, Committed.program, apply_ite Program.seen]
  · erw [this]; rfl
  · rfl
theorem shape : K.seen.shape = batchShapeOf (K.papers N H A) K.shared := by
  obtain ⟨-, a, b, c⟩ := s.spans
  have e : K.batch.earliest = K.batch.lists.map (·.2.2) := by
    rw [Program.lists, List.map_filterMap]; refine congrArg (List.filterMap · _) (funext ?_); rintro ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl
  show K.shape = _
  simp only [Key.shape, batchShapeOf, papers, thin, papersBy, Key.shared, e]
  revert b c; cases K.terms.prompted.isSome <;> cases K.batch.lists <;> simp +contextual [a, Function.comp_def]
theorem parameters {L further x} {M : ConstrainedModel} (ends : M.model.tokens = K.terms.vocabulary ∧ M.model.firstToken = K.terms.start) :
    K.seen.parameters (N.free M.IsWeights M.IsSafeguard x) = asRead (parametersOf (K.files N H A L further) M) := by
  let T := K.papers N H A; let Φ := parametersOf (K.files N H A L further) M; let P := K.batch
  have track : (batchShapeOf T K.shared).track = K.spans := congrArg (·.track) s.shape.symm
  have arrays (l : List (ℕ × Bool × Array ℕ)) (layout : List ℕ) (f : Origin → Origin) (k : (∀ i ≠ 2 ^ 40, l.lookup i = P.lists.lookup i) ∧ f = id ∨ l = [] ∧ f = Origin.unplaced) :
      publicArraysOf T true T.part.data (l.map (fun q => (q.1, .pick (layout.mapIdx fun k e => if q.2.1 then k % K.spans - e else e).toArray)) ++ T.data) = fun string i => K.array layout string (f (P.origin N.files i)) := funext₂ fun string i => by
    obtain ⟨n, far⟩ := s.apart
    obtain ⟨R, e, e'⟩ : ∃ R, T.part.data = R ++ P.drawn.map (fun q => (q.1, q.2.2.shape)) ++ P.shapes ∧ (K.slim N).part.book.base = T.part.data.map (·.1) := ⟨_, rfl, rfl⟩
    rw [e', e] at n far
    simp only [List.map_append, List.nodup_append, Program.shapes, List.map_map, Function.comp_def] at n
    obtain ⟨a, b, d⟩ := Program.lookups n.2.1 N.files i
    have none : f .zero = .zero ∧ f .secret = .secret ∧ (∀ a b, f (.drawn a b) = .drawn a b) ∧ ∀ a b, f (.listed a b) = .listed a b := by rcases k with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    unfold publicArraysOf Program.origin
    rw [show T.index.made = P.drawn from rfl, show T.data = P.listed N.files from rfl, List.lookup_append, lookup_mapped (fun q : Bool × Array ℕ => KL.Klv.Datum.pick (layout.mapIdx fun k e => if q.1 then k % K.spans - e else e).toArray), a]
    cases y : T.part.data.lookup i
    · rw [e] at y; simp only [List.lookup_append, Option.or_eq_none_iff, lookup_mapped (fun q : ℕ × KL.Made => q.2.shape), d, Option.map_eq_none_iff] at y
      simp only [y]; split <;> simp only [none] <;> rfl
    have ne : i ≠ 2 ^ 40 := fun z => far (e ▸ z ▸ lookup_mem y)
    cases w : P.drawn.lookup i; swap; · simp only [none]; rfl
    rw [e] at y; simp only [List.lookup_append, lookup_mapped (fun q : ℕ × KL.Made => q.2.shape), d, w] at y
    cases v : P.data.lookup i
    · rw [v] at b; rcases k with ⟨k, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [k i ne, b]; skip] <;> dsimp only <;> split <;> rfl
    have : R.lookup i = .none := by by_contra z; obtain ⟨_, z⟩ := Option.ne_none_iff_exists'.1 z; exact n.2.2 _ (List.mem_append_left _ (lookup_mem z)) _ (lookup_mem v) rfl
    rw [v] at b y; rw [this] at y; cases y
    rename_i q; rcases k with ⟨k, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [k i ne, b]; skip] <;> obtain ⟨_, _ | _ | _ | _ | _⟩ := q <;> rfl
  have batch : Φ.batch = fun _ => K.schedule P.seen P.brought := funext fun b => by
    rw [← schedule_eq (h := H.batch) (goal := K.batchGoal N A) (z := Script.batchStart T) (rs := P.rules) s.batch.1 rfl fun _ => rfl]
    refine congr (congrArg₂ (scheduleOf _ · · _) (congrArg _ List.map_map) (by cases b <;> rfl)) (if_neg fun k => s.batch.2 k.2)
  have laid : Φ.arrays = fun p string i => K.array (BatchLayout.entries p) string (P.origin N.files i) := funext fun p => by
    refine .trans ?_ (arrays (if K.shared then T.lists else []) _ id (.inl ⟨fun i ne => ?_, rfl⟩))
    · rw [← track, apply_ite (List.map _)]; rfl
    · have e : K.batch.earliest = K.batch.lists.map (·.2.2) := by
        rw [Program.lists, List.map_filterMap]; refine congrArg (List.filterMap · _) (funext ?_); rintro ⟨_, _, _ | _ | _ | _ | _⟩ <;> rfl
      have := s.spans.2.2.2
      simp only [T, P, papers, thin, papersBy, Key.shared, e]
      revert this; cases K.terms.prompted.isSome <;> cases K.batch.lists <;> simp [List.lookup_cons, show (i == 1099511627776) = false from beq_false_of_ne ne]
  rw [s.shape (H := H) (A := A)]
  let f (w g t u a b c) (own : List ℕ) : Statements.Parameters := { Φ with
    weights := w, safeguard := g, logits _ := 0, tokens := t, firstToken := u, batch := a, arrays := b, index := some (N.batchIndexLabel, c), unveilArrays := 7 :: own
    clientArrays _ slot prompt output := let r := request prompt output; let B := batchShapeOf T K.shared
      if B.WellFormedFor r then some fun i index => B.clientArray K.terms.marked slot r (own.idxOf i) index else none
    bitsArrays _ slot bits i index := if i = P.told then bits else if own.idxOf i = 9 ∧ index.headD 0 = slot then 1 else 0 }
  exact congr (congr (congr (congr (congr (congr (congrArg₂ f (s.format false _ rfl) (s.format true _ rfl)) ends.1.symm) ends.2.symm) batch.symm) laid.symm) (arrays [] [] _ (.inr ⟨rfl, rfl⟩)).symm) (by symm; exact List.map_map)
end Key.Sees
end Readable
