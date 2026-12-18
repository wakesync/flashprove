-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoots.lean: one commitment for the weights and one for the safeguard, over several setups of KL/Final. A root is told once; a setup's own commitments come later, with a twin or a bond. -/
import KL.FinalMore
import KL.BondServe
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal

/-- For each stack the files of its root. Without them the setup's own commitment is the one that is told. -/
structure Roots where
  (weights safeguard : Option Bond.Root)
noncomputable section
variable (setup : Setup) (roots : Roots)
/-- The check of the setup's commitment against the told one: a bond for the safeguard, a twin for the weights. -/
def compares (root : Option Bond.Root) (guard : Bool) : Commitment → Commitment → Bond.Given → Test := Rooted.check setup.schedules setup.layout root guard setup.kernel.bareKinds id
/-- The setup's secrets have the tensors of these rows: all of the safeguard's, and of the weights' those that the root lists. -/
def SameWeights (rows : Rows) (weights : setup.Weights) : Prop := Rooted.Weighs setup.schedules setup.layout roots.weights rows weights.1
def SameSafeguard (rows : Rows) (safeguard : setup.Safeguard) : Prop := Rooted.Guards setup.schedules setup.layout roots.safeguard rows safeguard.1
end

namespace Proof
variable (setup : Setup)
theorem owed : Owed setup.schedules setup.meaning.Format := by
  have mid {a b c : Bool} (h : a && (b && c)) : b := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  have k (path : PublicFiles) (h : rest path ()) : Owed path.schedules path.meaning.Format := by
    obtain ⟨⟨T, _, Y, once, batch⟩, _ | ⟨X, a⟩, _ | _⟩ := path
    · exact owed_of T (pair_debts T.unfed Y (List.isEmpty_iff.1 (mid (show Thin.rest T Y once batch () from h) : pairCheck T.thin.unfed Y once batch ())))
    · exact owed_packed T (shared_debts T.unfed Y (List.isEmpty_iff.1 (mid (show Thin.Packed.rest T Y once batch () from h) : Packed.agrees once batch T.thin.unfed Y ())))
    · exact (congrArg (Owed T ·.Format) (Says.Further.unfed_meaning (X := X) (T := T) (L := Y))).mp <| owed_of T (Says.Further.debts (T := T.unfed) ((X.thin_faults T Y once batch false).symm.trans (List.isEmpty_iff.1 (mid (show X.rest T Y once batch a false () from h) : (X.faultsBy T.thin.unfed Y once batch false).isEmpty))))
    · exact (congrArg (Owed T ·.Format) (Says.Further.unfed_meaning (X := X) (T := T) (L := Y))).mp <| owed_packed T (Says.Further.shared_debts (T := T.unfed) ((X.thin_shared ..).symm.trans (List.isEmpty_iff.1 (mid (show X.rest T Y once batch a true () from h) : (X.sharedFaults T.thin.unfed Y once batch).isEmpty))))
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 setup.accepted; rw [ahead_eq] at h; exact k _ (before_ok h).2.2.2.2
theorem rows : Reads setup.extractor (·.1) setup.schedules.model setup.schedules.model.shape ∧ Reads setup.safeguardExtractor (·.1) setup.schedules.guard setup.schedules.pair.bare :=
  reads setup.schedules setup.meaning setup.kernel.bareKinds id
end Proof

variable (setup : Setup) (roots : Roots)
/-- The program klo answers as the check does under BLAKE2b (KL/BondMain). -/
theorem compares_eq (root guard log told own files) : Rooted.verifier setup.schedules setup.layout root guard log told own files = (compares setup root guard told own (files.given guard told own)).evaluate blake2b :=
  Rooted.answers ..

/-! ## What the roots fix -/

/-- A root that names its function lists all tensors; one of rows alone may. -/
theorem weightsAreTheRoots (root) (told : roots.weights = some root) (whole : ¬root.alone ∨ root.whole setup.layout) (rows weights) (same : SameWeights setup roots rows weights) :
    weights.function = setup.functions[root.layout.branch rows]? ∧ weights.tensors = root.layout.at .weight rows rows := by
  rw [SameWeights, told] at same; have k := whole.elim (fun n => let k := Rooted.whole same n; ⟨k.branch, k.tensors⟩) (Rooted.listed same)
  exact ⟨congrArg (setup.functions[·]?) k.1, k.2⟩
/-- **One root for both functions in bf16**: what its frame names and what a twin must carry don't depend on the ending. -/
theorem oneRootAtEveryLength_bf16 (root : Bond.Root) (schedules : Papers) (layout : Layout) (frame blocks entries atOnce piece setting) :
    let short : Bridge.Setup := ⟨layout, .exact frame blocks entries atOnce⟩; let long : Bridge.Setup := ⟨layout, .far frame blocks entries piece setting⟩
    root.bytes schedules short = root.bytes schedules long ∧ root.fits schedules short false = root.fits schedules long false := ⟨rfl, rfl⟩
/-- The files as the told commitments' frames read them. -/
def Roots.view (roots : Roots) (files : Papers × Bridge.Setup) : Papers × Bridge.Setup :=
  let guarded := roots.safeguard.elim files fun root => (root.texts files.1, root.laid files.2)
  roots.weights.elim guarded fun root => (root.named guarded.1, root.read guarded.2)
theorem Proof.seen {setup : Setup} {roots : Roots} (named : ∀ root ∈ roots.weights, ¬root.alone) {x w y s} (a : SameWeights setup roots x w) (b : SameSafeguard setup roots y s) :
    let T := setup.schedules; let Y := setup.layout; let V := roots.view (T, Y)
    (tied V.1 V.2 ∧ V.2.lineup = Y.lineup ∧ ∀ Z, Bridge.reach V.1 Z = Bridge.reach T Z) ∧ logits T Y w.1 = logits V.1 V.2 x ∧ next T Y Player.sampled w.1 = next V.1 V.2 Player.sampled x ∧
    (pairMeaning T Y).claim w.1 = (pairMeaning V.1 V.2).claim x ∧ (roots.safeguard.isSome → (pairMeaning T Y).IsRight w.1 s.1 = (pairMeaning V.1 V.2).IsRight x y) := by
  have t := Proof.tie setup
  obtain ⟨_ | R, _ | R'⟩ := roots
  · cases (a : w.1 = x); exact ⟨⟨t, rfl, fun _ => rfl⟩, rfl, rfl, rfl, nofun⟩
  · cases (a : w.1 = x); have k := Rooted.means b; exact ⟨⟨k.1, rfl, fun _ => rfl⟩, (k.2.2.2.2 _).1, (k.2.2.2.2 _).2 _, congrFun k.2.1 _, fun _ => k.2.2.2.1 _⟩
  · have k := (Rooted.whole a (named R rfl)).means t; exact ⟨⟨k.1, rfl, fun _ => rfl⟩, k.2.1, k.2.2.1 _, k.2.2.2.1, nofun⟩
  have j := Rooted.means b; have k := ((Rooted.whole a (named R rfl)).bonded b.2.1).means j.1
  exact ⟨⟨k.1, rfl, fun _ => rfl⟩, (j.2.2.2.2 _).1.trans k.2.1, ((j.2.2.2.2 _).2 _).trans (k.2.2.1 _), (congrFun j.2.1 _).trans k.2.2.2.1, fun _ => (j.2.2.2.1 _).trans (congrFun k.2.2.2.2 _)⟩
/-- **7 under roots.** Two setups under one root of the weights, with one ending, have one function; under one root of the safeguard too, and at one length, also one relation and verdict. Not for roots of rows alone. -/
theorem rootsFixTheClaims (other : Setup) (roots' : Roots) (named : (∀ root ∈ roots.weights, ¬root.alone) ∧ ∀ root ∈ roots'.weights, ¬root.alone) (ending : setup.ending = other.ending) :
    let view := roots.view (setup.schedules, setup.layout); let view' := roots'.view (other.schedules, other.layout)
    ∀ (_sameFrame : view.1.model.frame = view'.1.model.frame)
      (_noCollision : ∀ guard, hexDigest (reading view.1 view.2 guard) = hexDigest (reading view'.1 view'.2 guard) → reading view.1 view.2 guard = reading view'.1 view'.2 guard)
      rows guarded guarded' weights weights' safeguard safeguard', SameWeights setup roots rows weights ∧ SameSafeguard setup roots guarded safeguard → SameWeights other roots' rows weights' ∧ SameSafeguard other roots' guarded' safeguard' →
    setup.nextToken weights = other.nextToken weights' ∧ weights.function.map (·.logits weights.tensors) = weights'.function.map (·.logits weights'.tensors) ∧
    (view.1.guard.frame = view'.1.guard.frame → Single.rows setup.schedules setup.layout = Single.rows other.schedules other.layout → setup.ValidOutput weights = other.ValidOutput weights' ∧
      (roots.safeguard.isSome ∧ roots'.safeguard.isSome → guarded = guarded' → setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard')) := by
  intro V V' frame apart x y y' w v s s' a b
  obtain ⟨⟨t, l, r⟩, a⟩ := Proof.seen named.1 a.1 a.2; obtain ⟨⟨t', l', r'⟩, b⟩ := Proof.seen named.2 b.1 b.2
  have k := Cards.fixed t t' setup.kernel.bareKinds id apart frame (by rw [l, l']; exact ending)
  refine ⟨a.2.1.trans ((congrFun k.1.2.2.2.1 x).trans b.2.1.symm), ?_, fun g rows => ?_⟩
  · have := congrArg (Option.map (·.2)) (a.1.trans ((k.1.2.2.1 x).trans b.1.symm))
    simp only [Cards.logits, Option.map_map] at this; exact this
  obtain ⟨c, d⟩ := (k.2 g).2 <| by
    have := Proof.reach_eq rows; rw [r, r']; simp only [Bridge.reach] at this ⊢; rwa [l, l']
  refine ⟨funext₂ fun p o => propext ((Single.claim_iff (Proof.files setup) (Proof.facts setup).2.2.2 w.plain p o).trans (.trans (and_congr_right' (iff_of_eq (congrFun₂ (a.2.2.1.trans ((congrFun c x).trans b.2.2.1.symm)) p o)))
      (Single.claim_iff (Proof.files other) (Proof.facts other).2.2.2 v.plain p o).symm)), fun both e => ?_⟩
  rw [← Proof.right_eq, ← Proof.right_eq]
  exact (a.2.2.2 both.1).trans ((congrFun₂ d x _).trans (e ▸ (b.2.2.2 both.2).symm))

/-! ## The honest side -/

variable {setup} (provider : Provider setup) (root : Bond.Root) (guard : Bool) (plans : Scrolls) (accepted : (root.ahead setup.schedules setup.layout guard ()).isSome)
include accepted
omit provider in
/-- **A root binds**: the rows that are read under an honest commitment are the committed ones. It is the first stack of a bond and the second of a twin. -/
theorem rootsBind : let kernel := (root.on setup.schedules guard).guarded (root.meaning setup.schedules guard); let parts := Iop.Family.modes (T := kernel.kinds kernel.bareKinds id) kernel.strings kernel.spun
    ∃ first second, (Binds (fun rows coins => (parts.model.commit parts.randomString rows coins).underRule endRule) first soundnessError ∧
      Binds (fun rows coins => ((parts.safeguard.get rfl).commit parts.randomString rows coins).underRule endRule) second soundnessError) ∧
      Reads first (·.1) (root.on setup.schedules guard).model (root.on setup.schedules guard).model.shape ∧ Reads second (·.1) (root.on setup.schedules guard).guard (root.on setup.schedules guard).pair.bare := by
  intro S parts
  obtain ⟨k, calls, -⟩ := Bond.Root.vouched (Proof.owed setup) accepted; have yes : S.passes := k.passes
  refine ⟨_, _, ?_, reads _ _ S.bareKinds id⟩
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  have wide {q} : collisionError (q + S.calls) + 1 / 2 ^ 250 ≤ soundnessError q := le_trans (add_le_add le_add_self le_rfl) (Thin.one_wider (calls.trans (by norm_num)))
  refine ⟨fun t u v w x y z k => ?_, fun t u v w x y z k => ?_⟩
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.model) (S.model.decodes (Guarded.sides yes).1) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
end KL.Final
