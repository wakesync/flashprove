-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Seals
import Proofs.Masters.Circle
import Proofs.Masters.Prove
import Proofs.Masters.Under

/-! The page's test of the published equality proofs is the implementation's. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements Proofs.Prover HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted)
open KL.Final (Footing JoinedBy)
open Top (tapeOf)
open VerifiableInference (RandomizedOracleAlgorithm)

theorem each_step {h : Hash} : ∀ {n} {α : Fin n → Type} (f : ∀ i, VerifiableInference.DeterministicOracleAlgorithm (α i)),
    (RandomizedOracleAlgorithm.each fun i => (f i).asExperimentStep).run h = PMF.pure fun i => (f i).evaluate h
  | 0, _, _ => congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, _, f => by
    simp only [RandomizedOracleAlgorithm.each, run_bind', Src.run_step, PMF.pure_bind, each_step fun i => f i.succ]
    exact congrArg PMF.pure (funext (Fin.cases rfl fun _ => rfl))

/-- The page's equality proof, from a setup's published files and the implementation's files of a master and of a tie. -/
def equalityProof (text : List Token × List Token) (own : ProofStrings) (root : Star.Posted) (made : List Bytes) : EqualityProof :=
  ⟨text.1, text.2, ⟨own.weights, ⟨root.2.1, root.2.2, none, {}⟩, root.1, made.getD 0 [], made.getD 1 []⟩, [made.getD 2 []]⟩

open MasterSound
variable {files : ParsedVerifierDescription} (E : SameWeightsVerifierDescription files)
abbrev kernelAt (x : DomainSeparators) : KL.Guarded p128 := KL.Spun.named ((papers E).guarded (meaning E)) ⟨x.proofLabel, x.proofLabel', x.label, x.label', fun _ => x.batchLabel 0⟩
def framesAt (x : DomainSeparators) (s : Bool) : Bytes := bif s then x.commitIndexLabels.elim (papers E).guard.indexFrame (·.2) else x.commitIndexLabels.elim (papers E).model.indexFrame (·.1)

set_option maxRecDepth 20000 in
/-- The check under any separators is the implementation's. -/
theorem check_under (x h U proof) {Z : Type} {takes : Z → _} {keys : Z → _} {z : Z} {π : ProofStrings} (second first p o e) : let S := kernelAt E x
    (∀ h, FlashProve.Compiler.Check.at h (takes z) = (FlashProve.Compiler.Check.at h (S.takeOnce (framesAt E x) false π.weights.key.src)).bind fun _ => FlashProve.Compiler.Check.at h (S.takeOnce (framesAt E x) true π.safeguard.key.src)) →
    keys z = (S.onceKey false π.weights.key.src, S.onceKey true π.safeguard.key.src) → (¬S.hasIndex false → π.weights.key = {}) ∧ (¬S.hasIndex true → π.safeguard.key = {}) →
    ((E.iop.under x).checkEquality () second first ⟨p, o, π, e⟩).evaluate h =
      (KL.Bond.passes ((KL.Paths.bitCheckOnce (S.relinked U proof ()) takes keys).underRule FlashProve.Compiler.endRule) (first, second) (p, o, (π.src, z), e)).evaluate h := by
  intro S one two suit
  have yes : S.passes := KL.Pair.passes_named _ _ (passes E)
  have form : S.FormedOnce := KL.Spun.formedOnceNamed _ (formed E _)
  have w := Iop.side_model yes rfl form (frames := framesAt E x) (F := Iop.reformed E.parameters.weights x.label x.proofLabel (x.commitIndexLabels.map (·.1))) (c := fun _ => True) (by
    rw [weights_eq E (meaning E), Iop.reformed_eq, framesAt]; cases x.commitIndexLabels <;> rfl)
  have s := Iop.side_safe yes rfl form (frames := framesAt E x) (F := Iop.reformed E.parameters.safeguard x.label' x.proofLabel' (x.commitIndexLabels.map (·.2))) (c := fun _ => True) (by
    rw [safeguard_eq E (meaning E), Iop.reformed_eq, framesAt]; cases x.commitIndexLabels <;> rfl)
  have a := w.enc; have b := s.enc; have a' := w.index_eq; have b' := s.index_eq
  rw [Iop.reformed_encoding] at a b a' b'
  have online : (E.iop.under x).BatchMatches () { (modes E (meaning E)).batch () with configuration := x.batchLabel 0 } Iop.outcomeOf :=
    { batchMatches E (meaning E) with noIndex := rfl, configuration := by show _ = x.batchLabel 0 ++ ([] ++ []) ++ []; simp }
  have all := HolographicProtocol.checkEquality_eq (P := E.iop.under x) (h := h) a b online one two second first p o e
  have k : π.Suit (E.iop.under x) := And.intro (fun n => suit.1 fun k => by cases n.symm.trans (a'.trans (if_pos k))) fun n => suit.2 fun k => by cases n.symm.trans (b'.trans (if_pos k))
  rw [decide_eq_true k, Bool.true_and] at all
  exact byKernel% all

/-- What passes under the tag and seal of the honest index passes on the page under its key. -/
theorem check_filed (l κ h text c) (f : SrcFiles) (root made) {own : ProofStrings} :
    let U := files.rooms.setup 0; let b := Framing.setSeal files l; let stamp := KL.Final.stampsOf ((U.outerUnder b).make.evaluate (ruledHash h))
    own = ⟨⟨f.weights, f.names, none, Iop.Side.keyOf U.kernel false (stamp false)⟩, ⟨f.safeguardWeights, f.safeguardNames, none, Iop.Side.keyOf U.kernel true (stamp true)⟩, f.safeguardCommitment, f.batch, f.client⟩ →
    let y := FlashProve.Compiler.Star.filed false c f root made
    (KL.Final.bondCheck U E.contents false b ⟨κ.1, κ.2.1, κ.2.2⟩ (y.1, y.2.1.safeguardCommitment) ((text.1, text.2, (y.2.1, none, none), [y.2.2]), stamp false)).evaluate h = true →
    ((E.iop.under (l.withReference κ)).checkEquality () root.1 c (equalityProof text own root made)).evaluate h = true := by
  rintro U b stamp rfl y yes
  let g := false
  let x := l.withReference κ; let S := kernelAt E x; let key := Iop.Side.keyOf U.kernel g (stamp g)
  have alike : S.hasIndex g = U.kernel.hasIndex g := rfl
  have bare : ¬S.hasIndex (!g) := E.formed.2
  have same (has : S.hasIndex g) : key.src = stamp g := by
    replace has : KL.Guarded.hasIndex (U.kernel.named (U.names b)) g := has
    have taken := (((KL.Spun.formedOnceNamed (U.names b) (files.formedOnce 0).2.1).1 g has).honest ((U.sealed b).onceFrame g) (ruledHash h)).2.1
    rw [← KL.Guarded.made_eq has] at taken
    simp only [KL.System.unsealsOnce, FlashProve.Compiler.Check.at_bind, FlashProve.Compiler.Check.at_guard, FlashProve.Compiler.Check.at_liftM, Option.bind_some, Proofs.Compiler.ite_bind,
      Option.ite_none_right_eq_some] at taken
    rw [show key = .of (stamp g) from if_pos has]
    exact Prod.ext (IndexKey.tag_of taken.2.2.1.1) (IndexKey.srcSeal_of ..)
  have take : S.takeOnce (framesAt E x) g key.src = S.takeOnce (framesAt E x) g (stamp g) ∧ S.onceKey g key.src = S.onceKey g (stamp g) := by
    by_cases has : S.hasIndex g; · rw [same has]; exact ⟨rfl, rfl⟩
    simp only [KL.Guarded.takeOnce, KL.Guarded.onceKey, if_neg has, and_self]
  have none z : S.takeOnce (framesAt E x) (!g) z = pure () ∧ S.onceKey (!g) z = none := ⟨if_neg bare, if_neg bare⟩
  have empty (no : ¬S.hasIndex g) : key = {} := if_neg (alike ▸ no)
  refine (check_under E x h U.kernel.bareKinds id (takes := S.takeOnce (framesAt E x) g) (keys := S.keysAt g) (z := stamp g) _ _ _ _ _ (fun h' => ?_) ?_ ?_).trans ?_
  · exact ((congrArg₂ (fun a b => (FlashProve.Compiler.Check.at h' a).bind fun _ => FlashProve.Compiler.Check.at h' b) take.1 (none _).1).trans (by cases FlashProve.Compiler.Check.at _ _ <;> rfl)).symm
  · exact Prod.ext take.2.symm (none _).2.symm
  · exact ⟨empty, fun _ => rfl⟩
  · exact yes

end Proofs.Masters
