-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondOnce.lean: the check of a bond or twin where the plan's one-time file opens an index. -/
import KL.CardsBond
import KL.PathsOuterSystem
noncomputable section
namespace KL
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped Classical
namespace Paths
variable {W S V Z : Type} (P : LinkedProtocol W S V) (take : Z → Check Unit) (keys : Z → Option (Once P.Name) × Option (Once P.Name))
/-- The check of a stamp, of the one-time files under its keys, of the links and of the batch. -/
def batchOnce (cs : Commitment × Commitment) (files : ProofFiles × LinkFiles) (stamp : Z) : Check (Bytes × P.Outcome) := do
  take stamp
  let q ← resolve P.toProtocol P.links (keys stamp) cs files.1 files.2
  P.checkBatch cs q.1 q.2
/-- As compileBitCheckLinked, with a stamp beside the files. -/
def bitCheckOnce : BitCheck where
  ClientFiles := (ProofFiles × LinkFiles) × Z
  Shared := (ProofFiles × LinkFiles) × Z
  Evidence := List Bytes
  Reading := V
  shared x := (({ x.1.1 with client := [] }, x.1.2), x.2)
  slot x := number ((x.1.1.client.drop 1).take 4)
  check cs prompt output x := do pure ((← (batchOnce P take keys cs x.1 x.2 >>= asClient P.toProtocol false prompt output x.1.1.client).run).isSome ∧ x.1.1.safeguardCommitment = cs.2)
  read cs x evidence := do let verdicts ← (batchOnce P take keys cs x.1 x.2 >>= asBitsRead P.toProtocol evidence).run; pure fun slot => verdicts.bind (·.lookup slot)
/-- The protocol with these one-time proofs. -/
abbrev heldBy (P : Protocol W S V) (D : Bool → Option (Direct P.Name)) : Protocol W S V := { P with model := Direct.part (D false) P.model, safeguard := P.safeguard.map (Direct.part (D true)) }
variable {P take keys} {h : Hash}
/-- **The bridge**: first files that pass where the words are held pass, pasted, under the honest keys. -/
theorem batchOnce_passes {D stamp cs files r part} {word : Bool → _} {tree : Bool → _} (has : P.safeguard = some part) (taken : Check.at h (take stamp) = some ()) (zero : files.weights.head? = some 0 ∧ files.safeguardWeights.head? = some 0) :
    let s := (drawString P.randomString).evaluate h; let u := ((keys stamp).1.elim (pure files.weights) fun K => K.paste P.model s cs.1 files.weights (word false) (tree false)).evaluate h
    let v := ((keys stamp).2.elim (pure files.safeguardWeights) fun K => K.paste part s cs.2 files.safeguardWeights (word true) (tree true)).evaluate h
    Once.Honest P.model h s (keys stamp).1 (D false) (word false) (tree false) → Once.Honest part h s (keys stamp).2 (D true) (word true) (tree true) →
    Check.at h ((heldBy P.toProtocol D).checkBatch cs files (none, none)) = some r →
    Check.at h (batchOnce P take keys cs ({ files with weights := u, safeguardWeights := v }, none, none) stamp) = some r := by
  intro s u v a b yes
  simp only [Protocol.checkBatch, has, Option.map_some, Check.at_bind, Check.at_liftM, Option.bind_some] at yes
  obtain ⟨i, hi, yes⟩ := Option.bind_eq_some_iff.1 yes; obtain ⟨j, hj, yes⟩ := Option.bind_eq_some_iff.1 yes
  obtain ⟨y, k₁, k₂⟩ := Once.resolve_passes (link := P.links.model) (linkFile := none) (file := files.weights) (u := (files.weights, none)) a (by simp [Committed.resolve, zero.1]) hi
  obtain ⟨z, k₃, k₄⟩ := Once.resolve_passes (link := P.links.safeguard) (linkFile := none) (file := files.safeguardWeights) (u := (files.safeguardWeights, none)) b (by simp [Committed.resolve, zero.2]) hj
  simp only [batchOnce, resolve, Protocol.checkBatch, has, Check.at_bind, Check.at_liftM, Option.bind_some, taken, Check.at_pure]
  exact Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨y, k₁, Option.bind_eq_some_iff.2 ⟨z, k₃, rfl⟩⟩, Option.bind_eq_some_iff.2 ⟨i, k₂, Option.bind_eq_some_iff.2 ⟨j, k₄, yes⟩⟩⟩
end Paths
namespace Bond
variable (R : Root) (T : Papers) (Y : Setup) (guard : Bool) (U : ServiceTypes) (proof : U.Package → ProofFiles)
/-- The proof system of a bond or twin. -/
abbrev Root.system : Guarded p128 := (R.on T guard).guarded (R.meaning T guard)
abbrev Root.linked := let B := R.system T guard; (B.strings.at (T := B.kinds U proof) ()).laidOutWithLinks (Iop.FamilyLayout.at (T := B.kinds U proof) B.strings B.spun ())
/-- The plan's stack is read under the key of a stamp (tag and seal of its index), the root as in Root.bitCheck. -/
def Root.bitCheckOnce : BitCheck := (gateBitCheck (R.ahead T Y guard ()).isSome (Paths.bitCheckOnce (R.linked T guard U proof) ((R.system T guard).takeOnce (fun _ => (bif guard then T.guard else T.model).indexFrame) guard)
  fun stamp => let key := (R.system T guard).onceKey guard stamp; bif guard then (none, key) else (key, none))).underRule endRule
def Root.checkOnce (root own : Commitment) (x : Given × Tag × Bytes) : Test := passes (R.bitCheckOnce T Y guard U proof) (order guard (root, own)) (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)
end Bond
/-- **The check** of a plan's ID against the one that was told, as Rooted.check. -/
def Cards.Rooted.checkOnce (T : Papers) (Y : Bridge.Setup) (o : Option Bond.Root) (guard : Bool) (U : ServiceTypes) (proof : U.Package → ProofFiles) :
    Commitment → Commitment → Bond.Given × Tag × Bytes → Bond.Test := o.elim (fun a b _ => Bond.itself a b ()) (·.checkOnce T Y guard U proof)
end KL
