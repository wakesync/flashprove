-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Prover.Related

/-! The page's leaks determine the implementation's. -/

noncomputable section
open scoped Classical
namespace Proofs.Prover
open Statements
open VerifiableInference (Carrier Labels)

/-- A request is given the class of its score, as in the implementation. -/
def classes {Mode : Type} : Carrier Mode (Option ℕ) :=
  { write := fun _ score => KL.withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }
    Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }

def srcMembers (members : List (ClientRequest × Bool)) : List (VerifiableInference.ClientRequest × Bool) :=
  members.map fun m => (srcRequest m.1, m.2)

/-- What the implementation's service tells before scoring. -/
def tellsOf {Mode : Type} (relation : Mode → List Token → List Token → Prop)
    (reports : Mode → List VerifiableInference.ClientRequest → List ℕ) (batch : VerifiableInference.Batch Mode) :
    PMF ((List Bool × List ℕ) × List ℕ) :=
  let corrupted := batch.members.zipIdx.filter (·.1.2)
  PMF.pure ((corrupted.map fun member => decide (relation batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)),
    reports batch.mode (batch.members.map (·.1)))

variable {P : HolographicProtocol} (H : HonestProvers P) (w : P.Weights)

def scoring {Mode : Type} : Labels Mode (Option ℕ) :=
  { toCarrier := classes, label := fun _ r => H.score w ⟨r.prompt, r.output, r.nonce⟩, takes := fun _ _ _ => trivial }

/-- The requests that the implementation's prover is given. -/
def classed (requests : List ClientRequest) : List VerifiableInference.ClientRequest :=
  requests.map fun r => ⟨r.nonce, (H.score w r).getD 0 :: r.prompt, r.output⟩

theorem texts_classed (requests) : ((classed H w requests).map fun q => (q.prompt, q.output)) = H.scored w requests :=
  List.map_map ..

theorem tag_eq {Mode : Type} (m : Mode) (requests : List ClientRequest) :
    (requests.map srcRequest).map ((scoring H w).tag m) = classed H w requests := List.map_map ..

/-- Requests without their nonces, which the provers aren't given. -/
def nonceless (requests : List ClientRequest) : List ClientRequest := requests.map fun r => { r with nonce := 0 }

theorem unscored (requests) : ((H.scored w requests).map fun t => (⟨t.1.tail, t.2, 0⟩ : ClientRequest)) = nonceless requests :=
  List.map_map ..

variable (P) in
/-- Class 20, which is tried last, takes whatever class 0 takes. -/
def Widest : Prop := ∀ prompt output, P.ValidOutput w (0 :: prompt) output → P.ValidOutput w (20 :: prompt) output

theorem valid_iff_scored (widest : Widest P w) (r : ClientRequest) :
    P.ValidOutput w ((H.score w r).getD 0 :: r.prompt) r.output ↔ (H.score w r).isSome := by
  cases e : H.score w r with
  | some c => simpa using List.find?_some e
  | none => simpa using mt (widest _ _) (by simpa using List.find?_eq_none.1 e 20 (by simp))

theorem told_fst {Mode : Type} (b : Batch Mode) : (H.told w b).map (·.1) = b.corrupted.map (H.score w) := by
  unfold HonestProvers.told Batch.corrupted
  conv_rhs => rw [← List.zipIdx_map_fst 0 b.members]
  simp only [List.filter_map, List.map_map, Function.comp_def]

theorem labels_eq {A Mode : Type} (b : Batch A) (m : Mode) :
    (VerifiableInference.Batch.corrupted ⟨m, srcMembers b.members⟩).map ((scoring H w).label m) = (H.told w b).map (·.1) := by
  simp only [told_fst, VerifiableInference.Batch.corrupted, Batch.corrupted, srcMembers, List.filter_map, List.map_map]; rfl

theorem tells_eq {A Mode : Type} {relation reports} (widest : Widest P w) (b : Batch A) (m : Mode)
    (same : ∀ text ∈ H.scored w (b.members.map (·.1)), relation m text.1 text.2 ↔ P.ValidOutput w text.1 text.2) :
    tellsOf relation reports ((scoring H w).batch ⟨m, srcMembers b.members⟩) =
      PMF.pure (((H.told w b).map (·.1.isSome), (H.told w b).map (·.2)), reports m (classed H w (b.members.map (·.1)))) := by
  simp only [tellsOf, Labels.batch, srcMembers, HonestProvers.told, classed, List.zipIdx_map, List.filter_map, List.map_map]
  refine congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun a mem => Bool.eq_iff_iff.2 ?_)
  have mem := List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter mem)
  exact decide_eq_true_iff.trans ((same _ (List.mem_map_of_mem (List.mem_map_of_mem mem))).trans (valid_iff_scored H w widest a.1.1))

end Proofs.Prover
