-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Render.lean: a proof written at given labels is the rendering of its moves.
- replayA: from the moves alone, with what is shown of each tree (root, digests beside an opening, salts), the file and the questions of the transcript.
- run_replay: where every search finds its number, runA at labels gives replayA's file and the result of the play at the labels of the cells;
  its log is replayA's log and the logs of the trees that were sent, in some order.
-/
import Hide.Twin2.RunAddr

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

variable {A Name α β : Type}

private theorem labRun_bind (ω : A → Digest) (k : α → Addr A β) : ∀ p : Addr A α,
    labRun ω (p >>= k) = ((labRun ω (k (labRun ω p).1)).1, (labRun ω p).2 ++ (labRun ω (k (labRun ω p).1)).2)
  | .done _ => rfl
  | .query a x next => by
    have := labRun_bind ω k (next (ω a))
    simp only [Addr.bind_eq, Addr.bind, labRun, Addr.cons] at this ⊢
    rw [this]; rfl

private theorem labRun_pure (ω : A → Digest) (r : α) : labRun ω (pure r : Addr A α) = (r, []) := rfl

private theorem labRun_ask (ω : A → Digest) (a : A) (x : Bytes) : labRun ω (ask a x) = (digestBytes (ω a), [(a, bits x, ω a)]) := rfl

theorem labRun_mapM_fst (ω : A → Digest) (f : β → Addr A α) : ∀ l : List β, (labRun ω (l.mapM f)).1 = l.map fun b => (labRun ω (f b)).1
  | [] => rfl
  | b :: l => by simp only [List.mapM_cons, labRun_bind, labRun_pure, labRun_mapM_fst ω f l, List.map_cons]

/-- What a file shows of a tree beside the contents of opened leaves. -/
structure Shown where
  root : Bytes
  beside : List ℕ → Bytes
  salt : ℕ → Bytes

def Shown.opening (shown : Shown) (places : List ℕ) (contents : List Bytes) : Bytes :=
  (places.zip contents).flatMap (fun p => shown.salt p.1 ++ p.2) ++ shown.beside places

/-- The tree over these leaves shows this. -/
def Shown.Of (shown : Shown) (tree : Tree) (leaves : Leaves) : Prop :=
  tree.root = shown.root ∧ ∀ places, tree.opening places = shown.opening places (places.map fun place => (leaves place).2)

theorem perm_move {X Y R P Q : List β} (h : R.Perm (P ++ Q)) : (X ++ (Y ++ R)).Perm (Y ++ P ++ (X ++ Q)) := by
  refine ((h.append_left _).append_left _).trans ?_
  rw [← List.append_assoc Y, ← List.append_assoc X, ← List.append_assoc (Y ++ P)]
  exact List.perm_append_comm.append_right _

/-- The tosses so far. -/
def tossCount (moves : List (Move Name)) : ℕ := moves.countP fun | .coins _ | .draw _ => true | _ => false

theorem values_eq (τ : Tosses) (moves : List (Move Name)) (n : ℕ) :
    Strategy.play.values τ moves n = (List.range n).map fun j => digestBytes (τ (tossCount moves) j) := rfl

variable (ω : A → Digest) (i : Ad → A)

/-- The coins of a proof at labels. -/
def tossesAt : Tosses := fun toss j => ω (i (.cell toss j))

/-- The number that a search finds: it reads the labels alone. -/
def hit (work bits : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | tries + 1, first => if number (digestBytes (ω (i (.try work first)))) % 2 ^ bits = 0 then some first else hit work bits tries (first + 1)

theorem labRun_searchA (work bits : ℕ) (state : Bytes) : ∀ tries first, (labRun ω (searchA i work bits state tries first)).1 = hit ω i work bits tries first
  | 0, _ => rfl
  | tries + 1, first => by
    simp only [searchA, hit, labRun_bind, labRun_ask]
    split_ifs
    · rfl
    · exact labRun_searchA work bits state tries (first + 1)

/-- Every search finds its number; the argument counts the proofs of work so far. -/
def Finds : List (Move Name) → ℕ → Prop
  | [], _ => True
  | .work bits :: rest, works => (hit ω i works bits (2 ^ (bits + 9)) 0).isSome ∧ Finds rest (works + 1)
  | _ :: rest, works => Finds rest works

variable [DecidableEq Name] (shows : ℕ → TreeShape → Shown)

/-- The file and the transcript's questions, from the moves. "shows" gives what the tree with a number shows. -/
def replayA : List (Move Name) → Transcript → List (Name × Shown) → Bytes → Ctr → Addr A Bytes
  | [], _, _, file, _ => pure file
  | .message bytes :: rest, t, seen, file, c => replayA rest { t with pending := t.pending ++ bytes } seen (file ++ bytes) c
  | .oracle name shape :: rest, t, seen, file, c => do
    let (t', c') ← absorbA i t c "root" (shows c.trees shape).root
    replayA rest t' ((name, shows c.trees shape) :: seen) (file ++ (shows c.trees shape).root) { c' with trees := c'.trees + 1 }
  | .coins count :: rest, t, seen, file, c => do
    let (t, c) ← flushA i t c
    let _ ← (List.range count).mapM fun j => cellA i c.tosses j t.state (Cell.coin (t.counter + j))
    replayA rest { t with counter := t.counter + count } seen file { c with tosses := c.tosses + 1 }
  | .draw cells :: rest, t, seen, file, c => do
    let (t, c) ← flushA i t c
    let _ ← (cells.zipIdx).mapM fun cell => cellA i c.tosses cell.2 t.state cell.1
    let (t, c) ← absorbA i t c "drawn" []
    replayA rest t seen file { c with tosses := c.tosses + 1 }
  | .answer names places marked found :: rest, t, seen, file, c => do
    let openings := ((names.filterMap (seen.lookup ·)).zip found).flatMap fun p => p.1.opening places p.2
    let (t, c) ← if marked then absorbA i t c "open" [] else flushA i t c
    replayA rest t seen (file ++ openings) c
  | .work bits :: rest, t, seen, file, c => do
    let (t, c) ← flushA i t c
    let found ← searchA i c.works bits t.state (2 ^ (bits + 9)) 0
    let nonce := littleEndian 8 (found.getD 0)
    let (t, c) ← absorbA i t c "c" nonce
    replayA rest t seen (file ++ nonce) { c with works := c.works + 1 }

/-- The logs of trees that are numbered from k. -/
def treeLogs (sent : Oracles Name) (k : ℕ) : List (Entry A) :=
  (sent.zipIdx k).flatMap fun o => (labRun ω (buildA i o.2 o.1.2.1 o.1.2.2)).2

/-- These trees, built at the labels, show what "shows" says. -/
def Show (sent : Oracles Name) (k : ℕ) : Prop :=
  ∀ o ∈ sent.zipIdx k, (shows o.2 o.1.2.1).Of (labRun ω (buildA i o.2 o.1.2.1 o.1.2.2)).1 o.1.2.2

/-- Trees, what they show and the oracles under them, name by name. -/
inductive Alike : List (Name × Tree) → List (Name × Shown) → Oracles Name → Prop
  | nil : Alike [] [] []
  | cons {name tree shown shape leaves trees seen oracles} : Shown.Of shown tree leaves → Alike trees seen oracles →
      Alike ((name, tree) :: trees) ((name, shown) :: seen) ((name, shape, leaves) :: oracles)

theorem flush_ctr (t : Transcript) (c : Ctr) : let z := (labRun ω (flushA i t c)).1
    z.2.trees = c.trees ∧ z.2.tosses = c.tosses ∧ z.2.works = c.works := by
  unfold flushA; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem absorb_ctr (t : Transcript) (c : Ctr) (label : String) (data : Bytes) : let z := (labRun ω (absorbA i t c label data)).1
    z.2.trees = c.trees ∧ z.2.tosses = c.tosses ∧ z.2.works = c.works := by
  unfold absorbA; rw [labRun_bind]; exact flush_ctr ω i t c

theorem cell_fst (toss j : ℕ) (state : Bytes) (cell : Cell) : (labRun ω (cellA i toss j state cell)).1 = digestBytes (tossesAt ω i toss j) := by
  cases cell <;> rfl

omit ω i shows in
theorem Alike.openings {trees : List (Name × Tree)} {seen oracles} (alike : Alike trees seen oracles) (places : List ℕ) : ∀ names : List Name,
    (names.filterMap (trees.lookup ·)).flatMap (·.opening places) =
      ((names.filterMap (seen.lookup ·)).zip ((names.filterMap (oracles.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2)).flatMap
        fun p => p.1.opening places p.2 := by
  have one : ∀ name, (trees.lookup name = none ∧ seen.lookup name = none ∧ oracles.lookup name = none) ∨
      ∃ tree shown oracle, trees.lookup name = some tree ∧ seen.lookup name = some shown ∧ oracles.lookup name = some oracle ∧ Shown.Of shown tree oracle.2 := fun name => by
    induction alike with
    | nil => exact .inl ⟨rfl, rfl, rfl⟩
    | @cons n _ _ _ _ _ _ _ of _ ih =>
      simp only [List.lookup_cons]
      cases name == n
      · exact ih
      · exact .inr ⟨_, _, _, rfl, rfl, rfl, of⟩
  intro names
  induction names with
  | nil => rfl
  | cons name names ih =>
    rcases one name with ⟨a, b, c⟩ | ⟨tree, shown, oracle, a, b, c, of⟩
    · simp only [List.filterMap_cons, a, b, c, ih]
    · simp only [List.filterMap_cons, a, b, c, ih, List.map_cons, List.zip_cons_cons, List.flatMap_cons, of.2]

/-- **The run at labels is the rendering of the play's moves.** -/
theorem run_replay (given : Oracles Name) : ∀ (s : Strategy Name α) (t : Transcript) (trees : List (Name × Tree)) (file : Bytes) (c : Ctr)
    (moves : List (Move Name)) (sent : Oracles Name) (seen : List (Name × Shown)),
    c.tosses = tossCount moves → Alike trees seen (sent.reverse ++ given) →
    let play := s.play (tossesAt ω i) given moves sent
    ∃ new more, play.moves = moves ++ new ∧ play.sent = sent ++ more ∧ (Finds ω i new c.works → Show ω i shows more c.trees →
      (labRun ω (runA i s t trees file c)).1 = ((labRun ω (replayA i shows new t seen file c)).1, play.result) ∧
      (labRun ω (runA i s t trees file c)).2.Perm ((labRun ω (replayA i shows new t seen file c)).2 ++ treeLogs ω i more c.trees)) := by
  intro s
  induction s with
  | done result => exact fun _ _ _ _ _ _ _ _ _ => ⟨[], [], by simp [Strategy.play], by simp [Strategy.play], fun _ _ => ⟨rfl, .refl _⟩⟩
  | message bytes next ih =>
    intro t trees file c moves sent seen count alike
    obtain ⟨new, more, e, e', h⟩ := ih { t with pending := t.pending ++ bytes } trees (file ++ bytes) c (moves ++ [.message bytes]) sent seen (by simp [count, tossCount]) alike
    exact ⟨.message bytes :: new, more, e.trans (by simp), e', h⟩
  | oracle name shape leaves next ih =>
    intro t trees file c moves sent seen count alike
    by_cases of : (shows c.trees shape).Of (labRun ω (buildA i c.trees shape leaves)).1 leaves
    · have k := absorb_ctr ω i t c "root" (shows c.trees shape).root
      generalize hz : labRun ω (absorbA i t c "root" (shows c.trees shape).root) = z at k
      obtain ⟨new, more, e, e', h⟩ := ih z.1.1 ((name, (labRun ω (buildA i c.trees shape leaves)).1) :: trees) (file ++ (shows c.trees shape).root)
        { z.1.2 with trees := z.1.2.trees + 1 } (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)]) ((name, shows c.trees shape) :: seen)
        (by simp [k.2.1, count, tossCount]) (by simpa using Alike.cons of alike)
      refine ⟨.oracle name shape :: new, (name, shape, leaves) :: more, e.trans (by simp), e'.trans (by simp), fun finds shown => ?_⟩
      obtain ⟨a, b⟩ := h (k.2.2 ▸ finds) (k.1 ▸ fun o m => shown o (List.mem_cons_of_mem _ m))
      simp only [runA, replayA, labRun_bind, of.1, hz]
      refine ⟨a, ?_⟩
      rw [treeLogs, List.zipIdx_cons, List.flatMap_cons]
      exact perm_move (b.trans (.of_eq (by rw [treeLogs, ← k.1])))
    · obtain ⟨new, more, e, e', -⟩ := ih t ((name, ⟨[], fun places => (⟨[], fun _ => [], fun _ => []⟩ : Shown).opening places (places.map fun place => (leaves place).2)⟩) :: trees) file
        c (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)]) ((name, ⟨[], fun _ => [], fun _ => []⟩) :: seen)
        (by simp [count, tossCount]) (by simpa using Alike.cons ⟨rfl, fun _ => rfl⟩ alike)
      exact ⟨.oracle name shape :: new, (name, shape, leaves) :: more, e.trans (by simp), e'.trans (by simp), fun _ shown => absurd (shown _ List.mem_cons_self) of⟩
  | coins n next ih =>
    intro t trees file c moves sent seen count alike
    have k := flush_ctr ω i t c
    generalize hz : labRun ω (flushA i t c) = z at k
    obtain ⟨new, more, e, e', h⟩ := ih (Strategy.play.values (tossesAt ω i) moves n) { z.1.1 with counter := z.1.1.counter + n } trees file
      { z.1.2 with tosses := z.1.2.tosses + 1 } (moves ++ [.coins n]) sent seen (by simp [k.2.1, count, tossCount]) alike
    refine ⟨.coins n :: new, more, e.trans (by simp), e', fun finds shown => ?_⟩
    obtain ⟨a, b⟩ := h (k.2.2 ▸ finds) (k.1 ▸ shown)
    have v : (labRun ω ((List.range n).mapM fun j => cellA i z.1.2.tosses j z.1.1.state (Cell.coin (z.1.1.counter + j)))).1 =
        Strategy.play.values (tossesAt ω i) moves n := by simp only [labRun_mapM_fst, cell_fst, values_eq, k.2.1, count]
    simp only [runA, replayA, labRun_bind, hz, v]
    refine ⟨a, ?_⟩
    simp only [List.append_assoc]
    exact ((b.trans (.of_eq (by rw [← k.1]))).append_left _).append_left _
  | draw cells next ih =>
    intro t trees file c moves sent seen count alike
    have k := flush_ctr ω i t c
    generalize hz : labRun ω (flushA i t c) = z at k
    have k' := absorb_ctr ω i z.1.1 z.1.2 "drawn" []
    generalize hz' : labRun ω (absorbA i z.1.1 z.1.2 "drawn" []) = z' at k'
    obtain ⟨new, more, e, e', h⟩ := ih (Strategy.play.values (tossesAt ω i) moves cells.length) z'.1.1 trees file
      { z'.1.2 with tosses := z'.1.2.tosses + 1 } (moves ++ [.draw cells]) sent seen (by simp [k'.2.1, k.2.1, count, tossCount]) alike
    refine ⟨.draw cells :: new, more, e.trans (by simp), e', fun finds shown => ?_⟩
    obtain ⟨a, b⟩ := h ((k'.2.2.trans k.2.2) ▸ finds) ((k'.1.trans k.1) ▸ shown)
    have v : (labRun ω ((cells.zipIdx).mapM fun cell => cellA i z.1.2.tosses cell.2 z.1.1.state cell.1)).1 =
        Strategy.play.values (tossesAt ω i) moves cells.length := by
      simp only [labRun_mapM_fst, cell_fst, values_eq, k.2.1, count]
      rw [List.range_eq_range', ← List.zipIdx_map_snd 0 cells, List.map_map]; rfl
    simp only [runA, replayA, labRun_bind, hz, v, hz']
    refine ⟨a, ?_⟩
    simp only [List.append_assoc]
    exact (((b.trans (.of_eq (by rw [← k'.1.trans k.1]))).append_left _).append_left _).append_left _
  | answer names places marked next ih =>
    intro t trees file c moves sent seen count alike
    have k : let z := (labRun ω (if marked then absorbA i t c "open" [] else flushA i t c)).1
        z.2.trees = c.trees ∧ z.2.tosses = c.tosses ∧ z.2.works = c.works := by
      cases marked
      exacts [flush_ctr ω i t c, absorb_ctr ω i t c _ _]
    generalize hz : labRun ω (if marked then absorbA i t c "open" [] else flushA i t c) = z at k
    obtain ⟨new, more, e, e', h⟩ := ih z.1.1 trees (file ++ (names.filterMap (trees.lookup ·)).flatMap (·.opening places)) z.1.2
      (moves ++ [.answer names places marked _]) sent seen (by simp [k.2.1, count, tossCount]) alike
    refine ⟨_ :: new, more, e.trans (List.append_assoc ..), e', fun finds shown => ?_⟩
    obtain ⟨a, b⟩ := h (k.2.2 ▸ finds) (k.1 ▸ shown)
    have r : ∀ {γ : Type} (f : Transcript × Ctr → Addr A γ), (if marked then absorbA i t c "open" [] >>= f else flushA i t c >>= f) =
        (if marked then absorbA i t c "open" [] else flushA i t c) >>= f := fun f => by split_ifs <;> rfl
    simp only [runA, replayA, r, labRun_bind, hz, ← alike.openings places names]
    refine ⟨a, ?_⟩
    simp only [List.append_assoc]
    exact (b.trans (.of_eq (by rw [← k.1]))).append_left _
  | work bits next ih =>
    intro t trees file c moves sent seen count alike
    have k := flush_ctr ω i t c
    generalize hz : labRun ω (flushA i t c) = z at k
    have k' := absorb_ctr ω i z.1.1 z.1.2 "c" (littleEndian 8 ((hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).getD 0))
    generalize hz' : labRun ω (absorbA i z.1.1 z.1.2 "c" (littleEndian 8 ((hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).getD 0))) = z' at k'
    obtain ⟨new, more, e, e', h⟩ := ih true z'.1.1 trees (file ++ littleEndian 8 ((hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).getD 0))
      { z'.1.2 with works := z'.1.2.works + 1 } (moves ++ [.work bits]) sent seen (by simp [k'.2.1, k.2.1, count, tossCount]) alike
    refine ⟨.work bits :: new, more, e.trans (by simp), e', fun finds shown => ?_⟩
    obtain ⟨a, b⟩ := h ((k'.2.2.trans k.2.2) ▸ finds.2) ((k'.1.trans k.1) ▸ shown)
    have some : (hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).isSome = true := k.2.2 ▸ finds.1
    have ne : hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0 ≠ none := Option.isSome_iff_ne_none.1 some
    simp only [runA, replayA, labRun_bind, hz, labRun_searchA, hz', some, ne, false_and, if_false, List.append_nil]
    refine ⟨a, ?_⟩
    simp only [List.append_assoc]
    exact (((b.trans (.of_eq (by rw [← k'.1.trans k.1]))).append_left _).append_left _).append_left _

end HashCore.Hide.Twin2
