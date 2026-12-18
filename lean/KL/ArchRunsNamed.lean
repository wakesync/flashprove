-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsNamed.lean: the runs of a scheme of KL/ArchNotion on a family of inputs, for the games of KL/ArchRuns.
Limits. Those of KL/ArchRuns. The family is any; the theorems ask that its inputs are admitted. Parts share if the block function gives them one value, and the more it reads, the less is said. -/
import KL.ArchRunsCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
variable {lam : ℕ} {C : Claims} {I D B : Type}
namespace Named
variable (X : Named lam C) (inputs : I → C.Spec × C.Par)
/-- The public parameters of input i. -/
abbrev derived (i : I) : C.PublicParameters := X.derive (inputs i).1 (inputs i).2
abbrev Parts : Type := Σ i, Part (C.blocks (X.derived inputs i))
variable (name : ∀ i, (X.argument (X.derived inputs i)).Commitment → D)
/-- The runs on these inputs, without links and with them, for any relation that says which parts share. -/
def runsBy (Shares : X.Parts inputs → X.Parts inputs → Prop) : Runs lam I D := let pp := X.derived inputs
  ⟨fun i => C.blocks (pp i), fun i => C.Key (pp i), fun i => C.Request (pp i), fun i => C.Shown (pp i), fun i => C.Data (pp i), fun i => C.relation (pp i), fun i => X.argument (pp i), fun i => X.extractor (pp i), name, Shares⟩
def linkedRunsBy (Shares : X.Parts inputs → X.Parts inputs → Prop) : Runs lam I D := let pp := X.derived inputs
  ⟨fun i => C.blocks (pp i), fun i => C.Key (pp i), fun i => Option (C.Request (pp i)), fun i => Option (C.Shown (pp i)), fun i => C.Data (pp i), fun i => (C.relation (pp i)).withLinks,
    fun i => (X.links (pp i)).argument (X.group (pp i)), fun i => X.extractor (pp i), name, Shares⟩
variable (block : ∀ spec par, Part (C.blocks (X.derive spec par)) → B)
/-- The same block and the same parameters of the commitment. -/
def SameBlock (a b : X.Parts inputs) : Prop := block _ _ a.2 = block _ _ b.2
end Named

/-! ## Sides -/

/-- Other names for prover and verifier keys leave the side as it is. -/
theorem side_congr {blocks} {Key Key' Request Request' : Type} {Data : Part blocks → Type} {A : Argument lam Key Data Request} {ProverKey VerifierKey Proof State : Type} {index named commitModel commitBlock prove verify}
    (keys : A.Keys → (∀ part, A.CommitKey part) × (Key' → ProverKey × VerifierKey)) (same : index = A.index.bind fun k => .pure (k.map keys)) (first : ∀ k, (keys k).1 = k.1) (E : Extractor A) (part) :
    Argument.side ({ A with ProverKey, VerifierKey, Proof, State, index, named, commitModel, commitBlock, prove, verify } : Argument lam Key' Data Request') E part = A.side E part := by
  have e : (fun f => {ck | ∃ k, some k ∈ (index.run f).support ∧ k.1 part = ck}) = (A.side E part).keys := funext fun f => Set.ext fun ck => by
    rw [same, run_bind]
    refine ⟨fun ⟨k, m, e⟩ => ?_, fun ⟨k, m, e⟩ => ⟨keys k, (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_pure_iff ..).2 rfl⟩, first k ▸ e⟩⟩
    obtain ⟨_ | x, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m <;> cases (PMF.mem_support_pure_iff ..).1 b
    exact ⟨x, a, first x ▸ e⟩
  have k (S T : Oracle lam → Set (A.CommitKey part)) (e : S = T) : let at' (S : Oracle lam → Set (A.CommitKey part)) : Side lam :=
      ⟨Data part, A.CommitKey part, A.Commitment, A.CommitProof, S, fun f ck cm data => ∃ coins, true ∈ ((A.opens part ck cm data coins).run f).support, fun f ck cm π => (A.verifyCommit part (A.name part ck) cm π).run f, fun _ ck => E part ck⟩
    at' S = at' T := by rw [e]
  exact k _ _ e
/-- So do links. -/
theorem Links.side_eq {blocks} {Key Request Group : Type} {Data : Part blocks → Type} {A : Argument lam Key Data Request} (L : Links A Group) (group : Key → Group) (E : Extractor A) (part) : (L.argument group).side E part = A.side E part :=
  side_congr (fun keys => (keys.1, fun key => (((keys.1, group key), (keys.2 key).1), group key, (keys.2 key).2))) rfl (fun _ => rfl) E part
end CommitAndProve.Architecture
