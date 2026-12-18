-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RunBlind.lean: what a run at labels reads of the trees that it is given.
- run_blind, write_blind: the result and the log read neither the trees nor the file so far.
- run_inside, write_inside: where the searches succeed, the file reads the trees at the answers among the moves only.
- Tree.cut: a tree that opens nothing outside its leaves; trees built over leaves that agree inside have one cut.
-/
import Hide.Twin2.RenderWrite

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin2 Addr

variable {A Name α : Type} [DecidableEq Name] (ω : A → Digest) (i : Ad → A)

theorem marked_bind {γ : Type} (marked : Bool) (t : Transcript) (c : Ctr) (f : Transcript × Ctr → Addr A γ) :
    (if marked then absorbA i t c "open" [] >>= f else flushA i t c >>= f) = (if marked then absorbA i t c "open" [] else flushA i t c) >>= f := by split_ifs <;> rfl

theorem run_blind : ∀ (s : Strategy Name α) (t : Transcript) (trees trees' : List (Name × Tree)) (file file' : Bytes) (c : Ctr),
    (labRun ω (runA i s t trees file c)).1.2 = (labRun ω (runA i s t trees' file' c)).1.2 ∧ (labRun ω (runA i s t trees file c)).2 = (labRun ω (runA i s t trees' file' c)).2 := by
  intro s
  induction s with
  | done _ => exact fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  | message _ _ ih => exact fun _ _ _ _ _ _ => ih ..
  | answer _ _ _ _ ih => intros; simp only [runA, marked_bind, labRun_bind]; exact ⟨(ih ..).1, congrArg _ (ih ..).2⟩
  | coins _ _ ih | oracle _ _ _ _ ih => intros; simp only [runA, labRun_bind]; exact ⟨(ih ..).1, congrArg _ (congrArg _ (ih ..).2)⟩
  | draw _ _ ih | work _ _ ih => intros; simp only [runA, labRun_bind]; exact ⟨(ih ..).1, congrArg _ (congrArg _ (congrArg _ (ih ..).2))⟩

omit i in
theorem write_blind (i : Bool → Ad → A) (attempts : Attempts Name α) (retry : Bool) (label : String) (statement : Bytes → Bytes) (trees trees' : List (Name × Tree)) :
    let a := labRun ω (writeA i attempts retry label statement trees)
    let b := labRun ω (writeA i attempts retry label statement trees')
    a.1.1 = b.1.1 ∧ a.1.2.2 = b.1.2.2 ∧ a.2 = b.2 := by
  have one := fun second => run_blind ω (i second) (attempts second).2 (labRun ω (chainA (i second) 0 (littleEndian 32 0) label (statement (attempts second).1))).1 trees trees' [] [] ⟨0, 1, 0, 0⟩
  simp only [writeA, labRun_bind, labRun_pure, (one false).1, (one false).2]
  split_ifs
  · simp only [labRun_bind, labRun_pure, (one true).1, (one true).2, and_self]
  · exact ⟨rfl, (one false).1, rfl⟩

/-- The two lists open alike at these places under these names. -/
def OpenAlike (trees trees' : List (Name × Tree)) (names : List Name) (places : List ℕ) : Prop :=
  ∀ name ∈ names, (trees.lookup name).map (·.opening places) = (trees'.lookup name).map (·.opening places)

theorem run_inside (given : Oracles Name) : ∀ (s : Strategy Name α) (t : Transcript) (trees trees' : List (Name × Tree)) (file : Bytes) (c : Ctr)
    (moves : List (Move Name)) (sent : Oracles Name), c.tosses = tossCount moves →
    ∃ new, (s.play (tossesAt ω i) given moves sent).moves = moves ++ new ∧ (Finds ω i new c.works →
      (∀ names places marked found, .answer names places marked found ∈ new → OpenAlike trees trees' names places) →
      labRun ω (runA i s t trees file c) = labRun ω (runA i s t trees' file c)) := by
  intro s
  induction s with
  | done _ => exact fun _ _ _ _ _ _ _ _ => ⟨[], (List.append_nil _).symm, fun _ _ => rfl⟩
  | message bytes next ih =>
    intro t trees trees' file c moves sent count
    obtain ⟨new, e, h⟩ := ih { t with pending := t.pending ++ bytes } trees trees' (file ++ bytes) c (moves ++ [.message bytes]) sent (by simp [count, tossCount])
    exact ⟨_ :: new, e.trans (List.append_assoc ..), fun f a => h f fun _ _ _ _ m => a _ _ _ _ (List.mem_cons_of_mem _ m)⟩
  | oracle name shape leaves next ih =>
    intro t trees trees' file c moves sent count
    generalize ht : (labRun ω (buildA i c.trees shape leaves)).1 = tree
    have k := absorb_ctr ω i t c "root" tree.root
    generalize hz : labRun ω (absorbA i t c "root" tree.root) = z at k
    obtain ⟨new, e, h⟩ := ih z.1.1 ((name, tree) :: trees) ((name, tree) :: trees') (file ++ tree.root) { z.1.2 with trees := z.1.2.trees + 1 }
      (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)]) (by simp [k.2.1, count, tossCount])
    refine ⟨_ :: new, e.trans (List.append_assoc ..), fun f a => ?_⟩
    simp only [runA, labRun_bind, ht, hz]
    rw [h (k.2.2 ▸ f) fun _ _ _ _ m n mn => by
      simp only [List.lookup_cons]
      cases n == name
      exacts [a _ _ _ _ (List.mem_cons_of_mem _ m) n mn, rfl]]
  | coins n next ih =>
    intro t trees trees' file c moves sent count
    have k := flush_ctr ω i t c
    generalize hz : labRun ω (flushA i t c) = z at k
    obtain ⟨new, e, h⟩ := ih (Strategy.play.values (tossesAt ω i) moves n) { z.1.1 with counter := z.1.1.counter + n } trees trees' file
      { z.1.2 with tosses := z.1.2.tosses + 1 } (moves ++ [.coins n]) sent (by simp [k.2.1, count, tossCount])
    refine ⟨_ :: new, e.trans (List.append_assoc ..), fun f a => ?_⟩
    have v : (labRun ω ((List.range n).mapM fun j => cellA i z.1.2.tosses j z.1.1.state (Cell.coin (z.1.1.counter + j)))).1 =
        Strategy.play.values (tossesAt ω i) moves n := by simp only [labRun_mapM_fst, cell_fst, values_eq, k.2.1, count]
    simp only [runA, labRun_bind, hz, v]
    rw [h (k.2.2 ▸ f) fun _ _ _ _ m => a _ _ _ _ (List.mem_cons_of_mem _ m)]
  | draw cells next ih =>
    intro t trees trees' file c moves sent count
    have k := flush_ctr ω i t c
    generalize hz : labRun ω (flushA i t c) = z at k
    have k' := absorb_ctr ω i z.1.1 z.1.2 "drawn" []
    generalize hz' : labRun ω (absorbA i z.1.1 z.1.2 "drawn" []) = z' at k'
    obtain ⟨new, e, h⟩ := ih (Strategy.play.values (tossesAt ω i) moves cells.length) z'.1.1 trees trees' file
      { z'.1.2 with tosses := z'.1.2.tosses + 1 } (moves ++ [.draw cells]) sent (by simp [k'.2.1, k.2.1, count, tossCount])
    refine ⟨_ :: new, e.trans (List.append_assoc ..), fun f a => ?_⟩
    have v : (labRun ω ((cells.zipIdx).mapM fun cell => cellA i z.1.2.tosses cell.2 z.1.1.state cell.1)).1 =
        Strategy.play.values (tossesAt ω i) moves cells.length := by
      simp only [labRun_mapM_fst, cell_fst, values_eq, k.2.1, count]
      rw [List.range_eq_range', ← List.zipIdx_map_snd 0 cells, List.map_map]; rfl
    simp only [runA, labRun_bind, hz, v, hz']
    rw [h ((k'.2.2.trans k.2.2) ▸ f) fun _ _ _ _ m => a _ _ _ _ (List.mem_cons_of_mem _ m)]
  | answer names places marked next ih =>
    intro t trees trees' file c moves sent count
    have k : let z := (labRun ω (if marked then absorbA i t c "open" [] else flushA i t c)).1
        z.2.trees = c.trees ∧ z.2.tosses = c.tosses ∧ z.2.works = c.works := by
      cases marked
      exacts [flush_ctr ω i t c, absorb_ctr ω i t c _ _]
    generalize hz : labRun ω (if marked then absorbA i t c "open" [] else flushA i t c) = z at k
    obtain ⟨new, e, h⟩ := ih z.1.1 trees trees' (file ++ (names.filterMap (trees.lookup ·)).flatMap (·.opening places)) z.1.2
      (moves ++ [.answer names places marked _]) sent (by simp [k.2.1, count, tossCount])
    refine ⟨_ :: new, e.trans (List.append_assoc ..), fun f a => ?_⟩
    have o : ∀ l : List (Name × Tree), (names.filterMap (l.lookup ·)).flatMap (·.opening places) = (names.filterMap fun n => (l.lookup n).map (·.opening places)).flatten :=
      fun l => by rw [← List.map_filterMap, List.flatMap_def]
    have same := (o trees).trans ((congrArg List.flatten (List.filterMap_congr (a _ _ _ _ List.mem_cons_self))).trans (o trees').symm)
    simp only [runA, marked_bind, labRun_bind, hz, ← same]
    rw [h (k.2.2 ▸ f) fun _ _ _ _ m => a _ _ _ _ (List.mem_cons_of_mem _ m)]
  | work bits next ih =>
    intro t trees trees' file c moves sent count
    have k := flush_ctr ω i t c
    generalize hz : labRun ω (flushA i t c) = z at k
    have k' := absorb_ctr ω i z.1.1 z.1.2 "c" (littleEndian 8 ((hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).getD 0))
    generalize hz' : labRun ω (absorbA i z.1.1 z.1.2 "c" (littleEndian 8 ((hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).getD 0))) = z' at k'
    obtain ⟨new, e, h⟩ := ih true z'.1.1 trees trees' (file ++ littleEndian 8 ((hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).getD 0))
      { z'.1.2 with works := z'.1.2.works + 1 } (moves ++ [.work bits]) sent (by simp [k'.2.1, k.2.1, count, tossCount])
    refine ⟨_ :: new, e.trans (List.append_assoc ..), fun f a => ?_⟩
    have some : (hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0).isSome = true := k.2.2 ▸ f.1
    have ne : hit ω i z.1.2.works bits (2 ^ (bits + 9)) 0 ≠ none := Option.isSome_iff_ne_none.1 some
    simp only [runA, labRun_bind, hz, labRun_searchA, hz', some, ne, false_and, if_false, List.append_nil]
    rw [h ((k'.2.2.trans k.2.2) ▸ f.2) fun _ _ _ _ m => a _ _ _ _ (List.mem_cons_of_mem _ m)]

omit i in
/-- A first attempt alone reads the given trees at its answers only. The moves may be those of a play over any oracles. -/
theorem write_inside (i : Bool → Ad → A) (attempts : Attempts Name α) (label : String) (statement : Bytes → Bytes) {trees trees' : List (Name × Tree)} (given : Oracles Name) :
    let moves := ((attempts false).2.play (tossesAt ω (i false)) given [] []).moves
    Finds ω (i false) moves 0 → (∀ names places marked found, .answer names places marked found ∈ moves → OpenAlike trees trees' names places) →
      labRun ω (writeA i attempts false label statement trees) = labRun ω (writeA i attempts false label statement trees') := by
  intro moves finds alike
  obtain ⟨new, e, h⟩ := run_inside ω (i false) given (attempts false).2 (labRun ω (chainA (i false) 0 (littleEndian 32 0) label (statement (attempts false).1))).1 trees trees' [] ⟨0, 1, 0, 0⟩ [] [] rfl
  obtain rfl : moves = new := e
  simp only [writeA, labRun_bind, h finds alike, Bool.false_eq_true, false_and, if_false]

/-- The tree, opened inside so many leaves only. -/
def cutTree (leaves : ℕ) (tree : Tree) : Tree := ⟨tree.root, fun places => if ∀ place ∈ places, place < leaves then tree.opening places else []⟩

omit [DecidableEq Name] in
theorem cut_build (k : ℕ) (shape : TreeShape) {a b : Leaves} (same : ∀ place < shape.leaves, a place = b place) :
    cutTree shape.leaves (labRun ω (buildA i k shape a)).1 = cutTree shape.leaves (labRun ω (buildA i k shape b)).1 := by
  simp only [labRun_build, cutTree]
  congr 1
  funext places
  split_ifs with h
  · rw [contents_congr shape fun p m => same p (h p m)]
  · rfl

end HashCore.Hide.Twin2
