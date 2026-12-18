-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RenderWrite.lean: one proof as Attempts.write makes it, at labels.
- TL.shown, showsAt: what a tree shows, from its labels and salts. attemptA: the first state and the replay of the moves.
- write_replay: where the searches succeed and the first attempt is kept (or no second is made), writeA gives the options, the replayed file and the
  play's result; its log is attemptA's and the sent trees', in some order.
- quiet_build, quiet_write, quiet_release: these logs hold no input of the uses 6, 23, 24, 26. Off kept paths nothing is said.
-/
import Hide.Twin2.RenderFacts
import Hide.Twin2.Release
import Hide.Twin2.Tags

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin2 Addr

variable {A Name α β : Type}

def TL.shown (t : TL) (shape : TreeShape) (salt : ℕ → Bytes) : Shown := ⟨t.root shape, t.beside shape, fun place => (salt place).take shape.rule.saltLength⟩

variable (ω : A → Digest) (i : Ad → A)

theorem shown_of (k : ℕ) (shape : TreeShape) (leaves : Leaves) :
    ((TL.of ω i k).shown shape fun place => (leaves place).1).Of (labRun ω (buildA i k shape leaves)).1 leaves := by
  rw [labRun_build]
  refine ⟨rfl, fun places => congrArg (· ++ _) ?_⟩
  rw [contents, ← List.map_prod_left_eq_zip, List.flatMap_map]; rfl

/-- What the trees of a proof show, by number, with these salts. -/
def showsAt (salts : ℕ → ℕ → Bytes) (k : ℕ) (shape : TreeShape) : Shown := (TL.of ω i k).shown shape (salts k)

/-- The salts of the oracles that were sent. -/
def saltsOf (sent : Oracles Name) (k place : ℕ) : Bytes := (sent[k]?.map fun o => (o.2.2 place).1).getD []

theorem show_sent (sent : Oracles Name) : Show ω i (showsAt ω i (saltsOf sent)) sent 0 := fun o m => by
  have e : saltsOf sent o.2 = fun place => (o.1.2.2 place).1 := funext fun place => by rw [saltsOf, List.mem_zipIdx_iff_getElem?.1 m]; rfl
  rw [showsAt, e]
  exact shown_of ω i ..

theorem treeLogs_eq (sent : Oracles Name) (k : ℕ) :
    treeLogs ω i sent k = (sent.zipIdx k).flatMap fun o => lift i o.2 ((TL.of ω i o.2).log o.1.2.1 o.1.2.2) := by
  simp only [treeLogs, labRun_build]

variable [DecidableEq Name]

/-- The proof from the moves: the first state, then the replay. -/
def attemptA (shows : ℕ → TreeShape → Shown) (label : String) (statement : Bytes) (moves : List (Move Name)) (seen : List (Name × Shown)) : Addr A Bytes := do
  replayA i shows moves (← chainA i 0 (littleEndian 32 0) label statement) seen [] ⟨0, 1, 0, 0⟩

omit i in
/-- **A kept first attempt is the replay of its moves.** -/
theorem write_replay (i : Bool → Ad → A) (attempts : Attempts Name α) (retry : Bool) (label : String) (statement : Bytes → Bytes) {trees seen given}
    (alike : Alike trees seen given) :
    let play := (attempts false).2.play (tossesAt ω (i false)) given [] []
    let replay := labRun ω (attemptA (i false) (showsAt ω (i false) (saltsOf play.sent)) label (statement (attempts false).1) play.moves seen)
    Finds ω (i false) play.moves 0 → (retry = true → play.result.2 = true) →
      (labRun ω (writeA i attempts retry label statement trees)).1 = ((attempts false).1, replay.1, play.result) ∧
      (labRun ω (writeA i attempts retry label statement trees)).2.Perm (replay.2 ++ treeLogs ω (i false) play.sent 0) := by
  intro play replay finds kept
  obtain ⟨new, more, e, e', h⟩ := run_replay ω (i false) (showsAt ω (i false) (saltsOf play.sent)) given (attempts false).2
    (labRun ω (chainA (i false) 0 (littleEndian 32 0) label (statement (attempts false).1))).1 trees [] ⟨0, 1, 0, 0⟩ [] [] seen rfl alike
  obtain rfl : play.moves = new := e
  obtain rfl : play.sent = more := e'
  obtain ⟨a, b⟩ := h finds (show_sent ω _ _)
  have no : ¬ (retry = true ∧ ¬ play.result.2 = true) := fun n => n.2 (kept n.1)
  simp only [replay, attemptA, writeA, labRun_bind, labRun_pure, a, List.append_nil]
  rw [if_neg no]
  exact ⟨rfl, by simpa only [labRun_pure, List.append_nil, List.append_assoc] using b.append_left _⟩

/-! ## No input of the seals' uses -/

/-- Not of the uses that the simulator programs. -/
def Quiet4 (x : BitString) : Prop := ¬ HasUse [6, 23, 24, 26] x

omit [DecidableEq Name] ω i in
theorem quiet_tagged {u : ℕ} (hu : u < 128) (other : u ∉ [6, 23, 24, 26]) (x : Bytes) : Quiet4 (bits (tagged u x)) := fun ⟨v, m, _, e⟩ =>
  other ((tagged_use hu (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega) (bits_inj e)).1 ▸ m)

omit [DecidableEq Name] ω i in
theorem quiet_even {x : Bytes} (h : Even x.length) : Quiet4 (bits x) := fun ⟨_, _, _, e⟩ => tagged_even h (bits_inj e).symm

omit [DecidableEq Name] ω i in
theorem quiet_states : ∀ u ∈ [2, 3, 8, 12, 44], ∀ x, Quiet4 (bits (tagged u x)) := fun u m x => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  exact quiet_tagged (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) x

omit [DecidableEq Name] ω i in
theorem length_digestBytes (d : Digest) : (digestBytes d).length = 32 := by simp [digestBytes, littleEndian]

omit [DecidableEq Name] in
theorem quiet_level (tree height : ℕ) : ∀ (k : ℕ) (level : List Bytes), (∀ x ∈ level, x.length = 32) →
    Only ω Quiet4 (levelA i tree height k level) ∧ ∀ x ∈ (labRun ω (levelA i tree height k level)).1, x.length = 32
  | _, [], h | _, [_], h => ⟨.pure _, h⟩
  | k, left :: right :: rest, h => by
    have ih := quiet_level tree height (k + 1) rest fun x m => h x (by simp [m])
    refine ⟨(Only.ask (quiet_even ⟨32, by simp [h left, h right]⟩)).bind (ih.1.bind (.pure _)), ?_⟩
    simp only [levelA, labRun_bind, labRun_ask, labRun_pure]
    exact List.forall_mem_cons.2 ⟨length_digestBytes _, ih.2⟩

omit [DecidableEq Name] in
theorem quiet_levels (tree : ℕ) : ∀ (height up : ℕ) (level : List Bytes), (∀ x ∈ level, x.length = 32) → Only ω Quiet4 (levelsA i tree up height level)
  | 0, _, _, _ => .pure _
  | height + 1, up, level, h => (quiet_level ω i tree up 0 level h).1.bind ((quiet_levels tree height _ _ (quiet_level ω i tree up 0 level h).2).bind (.pure _))

omit [DecidableEq Name] in
theorem quiet_fours (tree : ℕ) : ∀ (k : ℕ) (level : List Bytes), (∀ x ∈ level, x.length = 32) →
    Only ω Quiet4 (foursA i tree k level) ∧ ∀ x ∈ (labRun ω (foursA i tree k level)).1, x.length = 32
  | _, [], _ | _, [_], _ | _, [_, _], _ | _, [_, _, _], _ => ⟨.pure _, nofun⟩
  | k, a :: b :: c :: d :: rest, h => by
    have ih := quiet_fours tree (k + 1) rest fun x m => h x (by simp [m])
    refine ⟨(Only.ask (quiet_even ⟨64, by simp [h a, h b, h c, h d]⟩)).bind (ih.1.bind (.pure _)), ?_⟩
    simp only [foursA, labRun_bind, labRun_ask, labRun_pure]
    exact List.forall_mem_cons.2 ⟨length_digestBytes _, ih.2⟩

omit [DecidableEq Name] in
theorem quiet_build (k : ℕ) {shape : TreeShape} {leaves : Leaves} (carries : shape.Carries leaves) : Only ω Quiet4 (buildA i k shape leaves) := by
  have long : ∀ x ∈ (labRun ω ((List.range shape.leaves).mapM fun place => leafA i k place shape.rule (leaves place).1 (leaves place).2)).1, x.length = 32 := by
    simp only [labRun_mapM, labRun_leafA]
    exact fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact length_digestBytes _
  refine (Only.mapM fun place m => ?_).bind ?_
  · have regular := carries.1
    have size := carries.2.2.2 place (List.mem_range.1 m)
    unfold TreeShape.Regular at regular
    cases rule : shape.rule with
    | salted _ _ => exact .ask (quiet_tagged (by omega) (by simp) _)
    | whole => rw [rule] at regular; exact .ask (quiet_even (size ▸ regular))
    | parts count =>
      refine (Only.mapM fun j _ => .ask ?_).bind (.ask ?_)
      · split_ifs with h
        exacts [quiet_even ⟨64, h⟩, quiet_tagged (by omega) (by simp) _]
      · split_ifs with h
        · subst h
          exact quiet_even ⟨128, by simp [labRun_mapM, labRun_ask, List.length_flatten, Function.comp_def, length_digestBytes]⟩
        · exact quiet_tagged (by omega) (by simp) _
  · dsimp only
    split_ifs
    · exact (quiet_fours ω i k 0 _ long).1.bind ((quiet_levels ω i k _ _ _ (quiet_fours ω i k 0 _ long).2).bind (.pure _))
    · exact (quiet_levels ω i k _ _ _ long).bind (.pure _)

omit i in
/-- **A kept regular attempt asks none of the four uses.** -/
theorem quiet_write (i : Bool → Ad → A) (attempts : Attempts Name α) (retry : Bool) (label : String) (statement : Bytes → Bytes) {trees seen given}
    (alike : Alike trees seen given) {shapes} (regular : (attempts false).2.Regular shapes 0) :
    let play := (attempts false).2.play (tossesAt ω (i false)) given [] []
    Finds ω (i false) play.moves 0 → (retry = true → play.result.2 = true) → Only ω Quiet4 (writeA i attempts retry label statement trees) := by
  intro play finds kept
  refine ⟨fun e m => ?_⟩
  rcases List.mem_append.1 ((write_replay ω i attempts retry label statement alike finds kept).2.subset m) with m | m
  · exact ((only_chain quiet_states ..).bind (replay_only ω _ quiet_states ..)).all e m
  · obtain ⟨o, mo, m⟩ := List.mem_flatMap.1 m
    exact (quiet_build ω _ _ (regular_sent _ given _ _ _ [] [] regular nofun o.1 (List.fst_mem_of_mem_zipIdx mo))).all e m

end HashCore.Hide.Twin2
