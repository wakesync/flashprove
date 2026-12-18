-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardForm.lean: the provers with a safeguard have the form that the compiler asks. -/
import KL.GuardBare
import KL.GuardCompile
import KL.ZkForm
set_option linter.unusedSectionVars false
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal
variable {p : ℕ} [Big p]

namespace System
variable (S : System p) (H : Plans) (W : Witness S) (name : ℕ) (a b c : String) (yes : S.accepts) (w : S.Weights) (drawn : S.Drawn H)
noncomputable abbrev holder := Iop.Scheme.Prover.dress (scheme := S.renamed name)
  ⟨w, S.tailOf H drawn 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H drawn 1) w.1), fun _ => S.attemptOnce H W false w drawn⟩ (S.labelled a b c)
include yes
theorem named_release : Few (((S.renamed name).dress (S.labelled a b c)).release [] (S.holder H W name a b c w drawn)) S.proverSizes.start Any := by
  have runs (root point second) : Runs ((S.holder H W name a b c w drawn).attempts [] root point second).2
      (1 + effort (S.offline second).moves) := ((S.once_follows H W yes w drawn second point).runs fun x => by rw [Nat.zero_add]; rfl).answer
  unfold Committed.release
  refine Counted.step (build_few (small_salted (S.sizes yes).1) rfl _) (fun _ _ => Counted.step (few_mapM (c := (S.codeAt true).n * 41) fun _ _ => build_few (small_salted (S.sizes yes true).1) rfl _)
    (fun copies long => Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := 1) _ _ (long'.trans long).le)
    (fun _ _ => Counted.step (few_point _ _) (fun _ _ => Counted.step (build_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (a := 3) (P := Any)
      (Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => few_digest _) (by omega)) (fun _ _ =>
    Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => Counted.step (few_write (runs _ _ false) (runs _ _ true) _ _ _ _)
      (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) (show (S.codeAt false).n * 41 ≤ _ by simp only [Programs.proverSizes]; omega)
  all_goals simp only [*, Programs.proverSizes, Iop.Scheme.dress, System.scheme, Iop.Size.tree, Committed.sealShape, List.length_range, Nat.clog_one_right]; omega

theorem named_small (string coins) {n x y z} (le : spokenIn (S.offline false).moves ≤ n) : let held := (S.holder H W name a b c w drawn).held string coins
    held.attempts.Small [held.anchor, held.sealed] ⟨2 * n + 1, 4 * n + 2, n, x, y, z⟩ ∧ Salted held.anchor ∧ Salted held.sealed ∧ 0 < held.copies ∧
      held.copies = 1 ∧ ∀ copy, 1 ≤ copy → copy ≤ held.copies → Salted (held.copy copy) := by
  refine ⟨⟨rfl, ⟨List.forall_mem_singleton.2 ⟨_, rfl, List.forall_mem_singleton.2 Nat.one_pos⟩, ?_⟩, fun tosses => ?_⟩,
    S.salted_word yes _ _ false, ⟨nofun, Nat.one_pos, trivial, Nat.one_le_two_pow, nofun, fun _ _ => ?_⟩, Nat.one_pos, rfl, fun _ _ _ => S.salted_word yes _ _⟩
  · exact (S.once_follows H W yes w drawn false _).regular (fun j => (S.low' _ _ j).1) (S.trees_start yes false rfl fun id ne =>
      List.lookup_eq_none_iff.2 (List.forall_mem_singleton.2 (bne_iff_ne.2 ne)))
  · have := (S.once_follows H W yes w drawn false (digestBytes coins.point)).play (work := (S.layoutOf false (S.offline false).moves).work) tosses
    refine ⟨(this ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (this ..).1).trans ?_), (this ..).2.trans ?_⟩
    exacts [show 1 + _ ≤ 2 * n + 1 by omega, show 2 * (1 + _) ≤ 4 * n + 2 by omega, show 0 + _ ≤ n by omega]
  · show (digestBytes _ ++ digestBytes _ ++ writeLeaf _ _).length = 64 + 32 * S.rows
    have := (S.positive yes).2
    rw [List.length_append, List.length_append, length_digestBytes, length_digestBytes, writeLeaf_length]
    simp only [volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; omega
end System

namespace Guarded
variable (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.safe.Weights) (first : S.Mode)
noncomputable abbrev laidAll := Iop.FamilyLayout.at (T := S.honestKinds H T proof) S.bitChecked S.laid
noncomputable abbrev clad := (S.customs H W T proof safeguard first false).honest.dress (S.laidAll H T proof) (S.even H W T proof safeguard first)
theorem lengths : spokenIn (S.offline false).moves ≤ S.widest ∧ spokenIn (S.guard.offline false).moves ≤ S.widest ∧ spokenIn (S.online false) ≤ S.widest :=
  ⟨le_max_of_le_left (le_max_of_le_left (Door.le_weigh ..)), le_max_of_le_right (le_max_of_le_left (Door.le_weigh ..)), le_max_of_le_left (le_max_of_le_right (Door.le_weigh ..))⟩
variable (yes : S.passes)
include yes
theorem both_follows (mode x drawn tape texts index index' second) :
    Follows S.config S.begin (S.online second) (S.attemptBoth H W false mode x drawn tape texts index index' second) :=
  prover_follows _ _ _ _ _ _ _ _ _ _ _ (Option.isSome_of_eq_some (Pair.ran yes second).1)
theorem trees_begin {shape shape'} (wide : shape.leaves = (S.codeAt true).n) (wide' : shape'.leaves = (S.guard.codeAt true).n) : Trees S.begin [(given, shape), (guardWord, shape')] := by
  have old i hi := ((Pair.tidy yes).oracles i hi).1
  refine ⟨fun id new => List.lookup_eq_none_iff.2 fun q hq => bne_iff_ne.2 fun e => new (old _ (e ▸ List.mem_map_of_mem (f := (·.1)) hq)), old,
    List.forall_mem_cons.2 ⟨fun a b e => ⟨_, rfl, ?_⟩, List.forall_mem_singleton.2 fun a b e => ⟨_, rfl, ?_⟩⟩⟩
  · have : 0 < (S.codeAt true).n := (S.model.positive (sides yes).1).1
    obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj (show some [(S.codeAt true).n - 1, S.rows - 1] = some [a, b] from e))
    omega
  · have : 0 < (S.guard.codeAt true).n := (S.safe.positive (sides yes).2).1
    obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj (show some [(S.guard.codeAt true).n - 1, S.guard.rows - 1] = some [a, b] from e))
    omega
theorem cladSmall (small : 0 < S.slots) (admits) : (S.clad H W T proof safeguard first).Small admits S.toPair.sizes where
  draws := ⟨fun _ => trivial, fun _ _ => trivial⟩
  oneRelease _ _ _ := rfl
  slots _ := ⟨small, le_rfl⟩
  offline x string coins _ drawn _ := by
    refine ⟨FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := S.toPair.sizes.start) (P := Any)
      (Counted.step (a := 0) (P := (· = [])) (done rfl) ?_ (Nat.zero_le _)) (fun _ _ => done trivial) le_rfl),
      List.forall_mem_cons.2 ⟨S.model.named_small _ _ given _ _ _ (sides yes).1 _ _ _ _ S.lengths.1,
        List.forall_mem_singleton.2 (S.safe.named_small _ _ guardWord _ _ _ (sides yes).2 _ _ _ _ S.lengths.2.1)⟩⟩
    rintro _ rfl
    exact Counted.step (S.model.named_release _ _ given _ _ _ (sides yes).1 _ _) (fun _ _ => Counted.step (S.safe.named_release _ _ guardWord _ _ _ (sides yes).2 _ _)
      (fun _ _ => done trivial) (Nat.le_sub_of_add_le' (Nat.le_add_right _ _))) (le_add_right (Nat.le_add_right _ _))
  online before _ tape _ := by
    have follows index index' := S.both_follows H W yes before.batch.mode before.secrets before.randomness tape
      (before.batch.members.map fun member => (member.1.prompt, member.1.output)) index index' false
    refine ⟨⟨rfl, (follows _ _).regular' (fun j => (S.work_le _ j).1) (S.trees_begin yes rfl rfl), fun tosses => ?_⟩,
      fun _ _ => FewAlg.queryBound (few_first ((follows _ _).runs' fun x => by rw [Nat.zero_add]; rfl) _ _ _)⟩
    have index := fun index index' => (follows index index').play' (cards := (S.cards.getD · 0)) (work := (S.batchLayout false).work) tosses
    have le := S.lengths.2.2
    refine ⟨(index ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (index ..).1).trans ?_), (index ..).2.trans ?_⟩
    exacts [show 0 + _ ≤ 2 * S.widest + 1 by omega, show 2 * (0 + _) ≤ 4 * S.widest + 2 by omega, show 0 + _ ≤ S.widest by omega]
theorem cladWithin : (S.clad H W T proof safeguard first).Within S.forest (2 ^ 35) :=
  have le : S.widest ≤ S.forest := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have a := (sides yes).1; have b := (sides yes).2
  { two := ⟨Nat.le_add_left _ _, by norm_num⟩
    offline := fun _ _ _ _ => List.forall_mem_cons.2 ⟨⟨(S.model.sizes a).1, fun _ => (S.model.sizes a true).1, Nat.le_add_left 2 _, _,
      shapes_fit (S.lengths.1.trans le) (Programs.runs a false).1, (S.model.once_follows _ _ a _ _ false _).sends⟩,
      List.forall_mem_singleton.2 ⟨(S.safe.sizes b).1, fun _ => (S.safe.sizes b true).1, Nat.le_add_left 2 _, _,
        shapes_fit (S.lengths.2.1.trans le) (Programs.runs b false).1, (S.safe.once_follows _ _ b _ _ false _).sends⟩⟩
    online := fun mode x drawn tape texts => ⟨(Nat.le_add_left _ _).trans (Nat.le_add_right _ _), _,
      shapes_fit' (S.lengths.2.2.trans le) (Option.isSome_of_eq_some (Pair.ran yes false).1), fun _ _ _ => (S.both_follows H W yes mode x drawn tape texts _ _ false).sends'⟩ }
theorem setApart : (S.customs H W T proof safeguard first false).honest.Apart (S.laidAll H T proof) :=
  have distinct (tree work marked) : Iop.Layout.Distinct ⟨tree, work, fun _ => some .place, marked⟩ := fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  ⟨fun _ => ⟨rfl, .nil⟩, fun _ => ⟨distinct _ _ _, distinct _ _ _, fun _ => distinct _ _ _⟩, fun _ => ⟨show dom ≠ given by decide, by rintro _ ⟨⟩; exact show dom ≠ given by decide⟩,
    fun _ _ _ _ _ => List.forall_mem_cons.2 ⟨(S.model.once_follows _ _ (sides yes).1 _ _ false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩,
      List.forall_mem_singleton.2 ((S.safe.once_follows _ _ (sides yes).2 _ _ false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩)⟩⟩
end Guarded
end KL
