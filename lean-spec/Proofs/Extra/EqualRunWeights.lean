-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualBridge

/-! The commit verifier for the weights is the same in both protocols. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound

theorem format_same {T U : KL.Klv.Papers} (half : T.model = U.model) (kinds : KL.Bridge.drawnKinds T.kinds (KL.Bridge.movesOf U.model) = KL.Bridge.drawnKinds U.kinds (KL.Bridge.movesOf U.model)) :
    formatOf T false = formatOf U false := by
  funext c
  unfold formatOf
  rw [show halfOf T false = halfOf U false from half]
  dsimp only
  congr 1
  funext linking second
  congr 1
  refine Proofs.Setup.scheduleOf_congr fun _ _ _ _ => Proofs.Setup.matricesFor_congr kinds (List.mem_map_of_mem ?_)
  change _ ∈ _ :: (halfOf U false).ties.2.toList ++ (halfOf U false).links.elim [] _
  cases linking <;> cases second <;> cases (halfOf U false).links <;> simp [Option.getD] <;> split <;> simp [*]

theorem verify_same (T : KL.Klv.Papers) (c c' a b i) (s s' : DeterministicAlgorithm (List Bytes)) (h key cm π) :
    let enc c : Encoding (formatOf T false c).Secret := let S := (formatOf T false c).encoding
      { S with label := a, proofLabel := b, index := S.index.map fun I => { I with label := Option.getD i I.label } }
    ((enc c).verify false false s key cm π).evaluate h = ((enc c').verify false false s' key cm π).evaluate h := by
  intro enc
  simp only [Encoding.verify, decides_eq, Check.at_bind, Check.at_liftM, Check.at_monadLift, Option.bind_some]
  rfl

theorem Reads.weights {d e V E} (k : Reads d e V E) : E.parameters.weights = formatOf (V.contents 0).schedules false fun _ => True :=
  congrFun (format_same (T := E.joint.schedules) (U := (V.contents 0).schedules) rfl (of_decide_eq_true (Bool.and_eq_true_iff.1 k.taken.choose_spec.2.2.2).2).2.2.1) _

theorem same_verifier (pp : Params) (h key cm π) : ((oldSameWeightsArgument pp).model.verify key cm π).evaluate h =
    ((oldArgument pp.toSeparatedParameters).model.verify key cm π).evaluate h := by
  obtain ⟨V, E, k, -⟩ := reads pp
  have a (I : KeyedIOP _) (e : I = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators)) (J : KeyedIOP _) (e' : J = Core.interp pp.description V pp.separators) :
      (I.iop.weights.verify false false I.iop.drawString key cm π).evaluate h = (J.iop.weights.verify false false J.iop.drawString key cm π).evaluate h := by
    subst e e'
    have u (F : CommitmentFormat) (w : F = formatOf (V.contents 0).schedules false fun _ => True) (s) :
        (Encoding.verify { F.encoding with label := pp.separators.label, proofLabel := pp.separators.proofLabel, index := F.encoding.index.map fun I => { I with label := Option.getD (pp.separators.commitIndexLabels.map (·.1)) I.label } } false false s key cm π).evaluate h =
        ((V.iopWith pp.separators).weights.verify false false (V.iopWith pp.separators).drawString key cm π).evaluate h := by
      subst w; exact verify_same ..
    exact u _ k.weights _
  exact a _ k.comparison _ (k.chose.interpret _)

end Proofs.Extra.Equal
