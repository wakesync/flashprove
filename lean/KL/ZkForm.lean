-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ZkForm.lean: the provers of plans have the form that the compiler asks for zero knowledge and completeness. -/
import KL.Service
import KL.Compile
import KL.ZkFormKit
import KL.WorkIop
import KL.BareHides
set_option linter.unusedSectionVars false
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode)
noncomputable abbrev System.layouts := Iop.FamilyLayout.at (T := S.honestTypes H T proof) S.family S.layout
noncomputable abbrev System.dressed := (S.laws H W T proof first false).honest.dress (S.layouts H T proof) (S.uniform H W T proof first)

theorem Programs.ends_runs {S : Programs} {batch ms more rules} (h : S.ends batch ms more rules) : (run (S.cfg batch) ms (S.start batch)).isSome := by
  unfold Programs.ends at h
  revert h
  cases run (S.cfg batch) ms (S.start batch)
  exacts [nofun, fun _ => rfl]
theorem Programs.runs {S : Programs} (yes : S.accepts) (b : Bool) :
    (run (S.cfg false) (S.offline b).moves (S.start false)).isSome ∧ (run (S.cfg true) (S.online b) (S.start true)).isSome := by
  obtain ⟨-, -, -, -, -, h⟩ := of_decide_eq_true yes
  obtain ⟨-, -, a, -, c⟩ := h b
  exact ⟨ends_runs (of_decide_eq_true a).1, ends_runs c⟩
theorem System.positive (yes : S.accepts) (b : Bool := true) : 0 < (S.codeAt b).n ∧ 0 < S.rows := by
  obtain ⟨hj, -, h0, -⟩ := of_decide_eq_true yes
  have := CodesKit.exact_iff.1 (CodesKit.johnson_iff.1 (hj b)).1
  exact ⟨by omega, h0⟩
theorem System.once_follows (yes : S.accepts) (w drawn second point) :
    Follows (S.cfg false) (S.start false) (S.offline second).moves (S.attemptOnce H W false w drawn second point) :=
  prover_follows _ _ _ _ _ _ _ _ _ _ _ (Programs.runs yes second).1
theorem System.batch_follows (yes : S.accepts) (mode w drawn tape texts index second) :
    Follows (S.cfg true) (S.start true) (S.online second) (S.attemptBatch H W false mode w drawn tape texts index second) :=
  prover_follows _ _ _ _ _ _ _ _ _ _ _ (Programs.runs yes second).2
theorem System.low' (batch ms j) : ((S.tossesOf batch ms).map (·.1)).getD j 0 ≤ 55 ∧ ∀ bits, S.works batch ms bits → ((S.tossesOf batch ms).map (·.1)).getD j 0 ≤ bits := by
  rw [List.getD_eq_getElem?_getD]
  cases e : ((S.tossesOf batch ms).map (·.1))[j]? with
  | none => exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | some w =>
    obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    exact ⟨tosses_work _ _ _ q m, fun _ h => of_decide_eq_true h q m⟩
theorem System.trees_start (yes : S.accepts) (batch) {shape more} (wide : shape.leaves = (S.codeAt batch).n) (few : ∀ id ≠ dom, List.lookup id more = none) :
    Trees (S.start batch) ((given, shape) :: more) := by
  refine ⟨fun id new => ?_, List.cons_subset.2 ⟨by simp [State.ids, Programs.start], List.nil_subset _⟩, List.forall_mem_singleton.2 fun a b e => ⟨_, List.lookup_cons_self, ?_⟩⟩
  · rw [List.lookup_cons, show (id == given) = false from beq_false_of_ne fun e => new (by simp [e, State.ids, Programs.start])]
    exact few id fun e => new (by simp [e, State.ids, Programs.start])
  · have := (S.positive yes batch).1
    obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj (show some [(S.codeAt batch).n - 1, S.rows - 1] = some [a, b] from e))
    omega
theorem System.salted_word (yes : S.accepts) (tree) (f : List ℕ → ZMod p) (b : Bool := true) : Salted (given, Iop.Size.tree ⟨(S.codeAt b).n, 16 * S.rows⟩ (.salted tree false, false), fun i => ([], column S.rows f i)) :=
  ⟨nofun, (S.positive yes b).1, trivial, (S.sizes yes b).1.trans (by norm_num), nofun, fun _ _ => column_length (S.positive yes).2 _ _⟩

theorem System.few_release (yes : S.accepts) (w drawn) :
    Few ((S.scheme.dress S.schemeLayout).release [] (((S.provers H W T proof false).committers w drawn).model.dress S.schemeLayout)) S.proverSizes.start Any := by
  have runs (root point second) : Runs ((((S.provers H W T proof false).committers w drawn).model.dress S.schemeLayout).attempts [] root point second).2
      (1 + effort (S.offline second).moves) := ((S.once_follows H W yes w drawn second point).runs fun x => by rw [Nat.zero_add]; rfl).answer
  unfold Committed.release
  refine Counted.step (build_few (small_salted (S.sizes yes).1) rfl _) (fun _ _ => Counted.step (few_mapM (c := (S.codeAt true).n * 41) fun _ _ => build_few (small_salted (S.sizes yes true).1) rfl _)
    (fun copies long => Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := 1) _ _ (long'.trans long).le)
    (fun _ _ => Counted.step (few_point _ _) (fun _ _ => Counted.step (build_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (a := 3) (P := Any)
      (Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => few_digest _) (by omega)) (fun _ _ =>
    Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => Counted.step (few_write (runs _ _ false) (runs _ _ true) _ _ _ _)
      (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) (show (S.codeAt false).n * 41 ≤ _ by simp only [Programs.proverSizes]; omega)
  all_goals simp only [*, Programs.proverSizes, Iop.Scheme.dress, System.scheme, Iop.Size.tree, Committed.sealShape, List.length_range, Nat.clog_one_right]; omega

theorem System.formSmall (yes : S.accepts) (small : S.small) (admits) : (S.dressed H W T proof first).Small admits S.proverSizes where
  draws := ⟨fun _ => trivial, fun _ _ => trivial⟩
  oneRelease _ _ _ := rfl
  slots _ := ⟨of_decide_eq_true small, le_rfl⟩
  offline w string coins _ drawn _ := by
    refine ⟨FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := S.proverSizes.start) (P := Any) (Counted.step (a := 0) (P := (· = [])) (done rfl) ?_ (Nat.zero_le _))
      (fun _ _ => done trivial) le_rfl), List.forall_mem_singleton.2 ⟨⟨rfl, ⟨List.forall_mem_singleton.2 ⟨_, rfl, List.forall_mem_singleton.2 Nat.one_pos⟩, ?_⟩, fun tosses => ?_⟩,
      S.salted_word yes _ _ false, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => ?_⟩, Nat.one_pos, rfl, fun _ _ _ => S.salted_word yes _ _⟩⟩
    · rintro _ rfl
      exact Counted.step (S.few_release H W T proof yes w drawn) (fun _ _ => done trivial) le_rfl
    · exact (S.once_follows H W yes w drawn false _).regular (fun j => (S.low' _ _ j).1) (S.trees_start yes false rfl fun id ne =>
        List.lookup_eq_none_iff.2 (List.forall_mem_singleton.2 (bne_iff_ne.2 ne)))
    · have := (S.once_follows H W yes w drawn false (digestBytes (coins 0).point)).play (work := (S.layoutOf false (S.offline false).moves).work) tosses
      have le : spokenIn (S.offline false).moves ≤ S.longest := le_max_of_le_left (Door.le_weigh ..)
      refine ⟨(this ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (this ..).1).trans ?_), (this ..).2.trans ?_⟩
      exacts [show 1 + _ ≤ 2 * S.longest + 1 by omega, show 2 * (1 + _) ≤ 4 * S.longest + 2 by omega, show 0 + _ ≤ S.longest by omega]
    · show (digestBytes _ ++ digestBytes _ ++ writeLeaf _ _).length = 64 + 32 * S.rows
      have := (S.positive yes).2
      rw [List.length_append, List.length_append, length_digestBytes, length_digestBytes, writeLeaf_length]
      simp only [volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; omega
  online before _ tape _ := by
    have follows index := S.batch_follows H W yes before.batch.mode before.secrets before.randomness tape (before.batch.members.map fun member => (member.1.prompt, member.1.output)) index false
    refine ⟨⟨rfl, (follows _).regular' (fun j => (S.low' _ _ j).1) (S.trees_start yes true rfl fun _ _ => rfl), fun tosses => ?_⟩,
      fun _ _ => FewAlg.queryBound (few_first ((follows _).runs' fun x => by rw [Nat.zero_add]; rfl) _ _ _)⟩
    have index := fun index => (follows index).play' (cards := (S.cards.getD · 0)) (work := (S.layoutOf true (S.online false)).work) tosses
    have le : spokenIn (S.online false) ≤ S.longest := le_max_of_le_right (Door.le_weigh ..)
    refine ⟨(index ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (index ..).1).trans ?_), (index ..).2.trans ?_⟩
    exacts [show 0 + _ ≤ 2 * S.longest + 1 by omega, show 2 * (0 + _) ≤ 4 * S.longest + 2 by omega, show 0 + _ ≤ S.longest by omega]

theorem System.formWithin (yes : S.accepts) : (S.dressed H W T proof first).Within S.trees (2 ^ 35) where
  two := ⟨Nat.le_add_left _ _, by norm_num⟩
  offline w _ _ drawn := List.forall_mem_singleton.2 ⟨(S.sizes yes).1, fun _ => (S.sizes yes true).1, Nat.le_add_left 2 _, _,
    shapes_fit ((le_max_of_le_left (Door.le_weigh ..)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (Programs.runs yes false).1, (S.once_follows H W yes w drawn false _).sends⟩
  online mode w drawn tape texts := ⟨(Nat.le_add_left _ _).trans (Nat.le_add_right _ _), _,
    shapes_fit' ((le_max_of_le_right (Door.le_weigh ..)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (Programs.runs yes false).2,
    fun _ _ _ => (S.batch_follows H W yes mode w drawn tape texts _ false).sends'⟩

theorem System.apart (yes : S.accepts) : (S.laws H W T proof first false).honest.Apart (S.layouts H T proof) :=
  have distinct (batch ms) : (S.layoutOf batch ms).Distinct := fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  ⟨fun _ => ⟨rfl, .nil⟩, fun _ => ⟨distinct _ _, distinct _ _, fun _ => distinct true []⟩, fun _ => ⟨show dom ≠ given by decide, nofun⟩,
    fun _ w _ _ drawn => List.forall_mem_singleton.2 ((S.once_follows H W yes w drawn false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩)⟩

theorem part_salted {α : Type} (play : Iop.Play ℕ α) (batch ms position) : play.part (S.layoutOf batch ms) position = none := by
  exact Option.bind_eq_none_iff.2 fun _ _ => rfl
theorem unguessable_none {Ω View Position : Type} {law : PMF Ω} {kept} {view : Ω → View} {part : Ω → Position → Option Bytes} {Opens error} (none : ∀ ω x, part ω x = none) :
    Unguessable law kept view part Opens error := by
  constructor <;> intros <;> simp [none, eventProbability]
theorem System.unguessable (yes : S.accepts) (plans : H.accepts S.toPrograms) (branch : ∀ w, W.branch w < S.batch.rules.length) (admits) :
    (S.laws H W T proof first false).honest.LeavesUnguessable (S.layouts H T proof) admits (S.guess H) :=
  ⟨fun _ _ _ _ => unguessable_none fun _ (i, _) => Option.bind_eq_none_iff.2 fun _ _ => by split <;> exact part_salted S _ _ _ _,
    fun before tosses _ => S.guess_online H W T proof first yes plans before (branch _) tosses⟩
theorem System.fitFound (yes : S.accepts) (light : S.light) : (S.provers H W T proof false).FitFound S.layout := fun _ _ _ _ _ _ low =>
  have once second j := (S.low' false (S.offline second).moves j).2 _ (of_decide_eq_true light second).1
  ⟨rfl, ⟨show dom ≠ given by decide, nofun⟩, ⟨show 1 < 2 ^ 32 by norm_num, low.trans_lt (S.sizes yes).2, rfl⟩, fun second => ⟨once second, once second⟩,
    fun _ _ _ _ j => (S.low' true _ j).2 _ (of_decide_eq_true light _).2⟩
end KL
