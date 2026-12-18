-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsOuter.lean: the verifier that also checks the one-time files under keys. A proof's bytes pack the seals of the batch's index and of the one-time programs'. -/
import KL.PathsOnceCut
import KL.PathsRecast
noncomputable section
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {Mode Tag W S V R : Type}
/-- The verifier under a key for batches, and what it holds for the one-time files. -/
structure Outer (modes : Modes (Mode × Tag) W S V) where
  inner : Sealing modes
  /-- The seal of the batch's index among the packed seals. -/
  own : Mode → Bytes → Bytes
  /-- The keys of the model's and the safeguard's one-time programs, if they have an index. -/
  once : Mode → Bytes → Option (Once modes.Name) × Option (Once modes.Name)
  /-- The check of their seals and tags. -/
  take : Mode → Bytes → Check Unit
  /-- Their honest indexers, and how the seals are packed. -/
  make : DeterministicOracleAlgorithm (Bool → Indexed Tag)
  pack : Mode → Bytes → (Bool → Indexed Tag) → Bytes
  /-- The keys that these indexes give, and the rounds of the verifier that holds their words. -/
  keys : (Bool → Indexed Tag) → Option (Once modes.Name) × Option (Once modes.Name)
  direct : (Bool → Indexed Tag) → Bool → Option (Direct modes.Name)
/-- The protocols with these one-time proofs and links. Commitments and batches stay. -/
abbrev held {M : Type} (modes : Modes M W S V) (D : Bool → Option (Direct modes.Name)) : Modes M W S V :=
  { modes with model := Direct.part (D false) modes.model, safeguard := modes.safeguard.map (Direct.part (D true)), modelLink := Direct.links (D false) modes.modelLink, safeguardLink := Direct.links (D true) modes.safeguardLink }
variable {modes : Modes (Mode × Tag) W S V}
def Sealing.held (X : Sealing modes) (D : Bool → Option (Direct modes.Name)) : Sealing (held modes D) := ⟨fun m sealed => let K := X.key m sealed; ⟨K.name, K.shape, K.root, K.rounds⟩, X.take, X.make⟩
namespace Outer
variable (Y : Outer modes)
abbrev Proof : Type := Y.inner.Proof
/-- The checks of all seals, of the one-time files under their keys, and of the links. -/
def front (cs : Commitment × Commitment) (proof : Y.Proof) : Check (ProofFiles × KeptDigests) := do
  Y.inner.take proof.1 (Y.own proof.1.1 proof.2.1)
  Y.take proof.1.1 proof.2.1
  resolve (modes.at proof.1) (modes.linked proof.1).links (Y.once proof.1.1 proof.2.1) cs proof.2.2.1 proof.2.2.2
/-- Then that of the batch. -/
def batch (cs : Commitment × Commitment) (proof : Y.Proof) : Check (Bytes × (modes.at proof.1).Outcome) := do
  let q ← Y.front cs proof
  (Y.inner.key proof.1 (Y.own proof.1.1 proof.2.1)).batch cs q.1 q.2
/-- **The client's check.** -/
def check (textOnly : Bool) (c : Commitment) (prompt output : List Token) (proof : Y.Proof) : Check Unit :=
  Y.batch (c, proof.2.2.1.safeguardCommitment) proof >>= asClient _ textOnly prompt output proof.2.2.1.client
/-- **The bit check's**, who opens all slots or some. -/
def read (cs : Commitment × Commitment) (proof : Y.Proof) (evidence : List Bytes) : Check (List (ℕ × V)) := Y.batch cs proof >>= asBitsRead _ evidence
def readSome (cs : Commitment × Commitment) (proof : Y.Proof) (evidence : List Bytes) : Check (List (ℕ × V)) :=
  Y.batch cs proof >>= fun b => guard (evidence.length ≤ (modes.at proof.1).slots) >>= fun _ => evidence.mapM ((modes.at proof.1).slotRead b)
def system (nextToken : W → List Token → Option Token) (sample : RandomizedOracleAlgorithm modes.model.Randomness)
    (prove : W → modes.model.Randomness → List Token → List Token → RandomizedOracleAlgorithm Y.Proof) : ArgumentSystem :=
  { Y.inner.system nextToken sample prove with verify := fun c prompt output (proof : Y.Proof) => do pure (← (Y.check false c prompt output proof).run).isSome }
def bitCheck (textOnly : Bool) : BitCheck :=
  { Y.inner.bitCheck textOnly with
    check := fun cs prompt output (proof : Y.Proof) => do pure ((← (Y.check textOnly cs.1 prompt output proof).run).isSome ∧ proof.2.2.1.safeguardCommitment = cs.2)
    read := fun cs (shared : Y.Proof) (evidence : List Bytes) => do let verdicts ← (Y.read cs shared evidence).run; pure fun slot => (verdicts.bind (·.lookup slot)).map (shared.1.1, ·) }
def bitCheckSome (textOnly : Bool) : BitCheck :=
  { Y.bitCheck textOnly with read := fun cs (shared : Y.Proof) (evidence : List Bytes) => do let verdicts ← (Y.readSome cs shared evidence).run; pure fun slot => (verdicts.bind (·.lookup slot)).map (shared.1.1, ·) }
/-- **What the prover adds** to the one-time files: the openings of their indexes. It reads public things alone. -/
def paste (made : Bool → Indexed Tag) (cs : Commitment × Commitment) (files : Bytes × Bytes) : DeterministicOracleAlgorithm (Bytes × Bytes) := do
  let K := Y.keys made
  let string ← drawString modes.randomString
  let a ← K.1.elim (pure files.1) fun K => K.paste modes.model string cs.1 files.1 (made false).word (made false).tree
  let b ← (K.2.bind fun K => modes.safeguard.map (K, ·)).elim (pure files.2) fun K => K.1.paste K.2 string cs.2 files.2 (made true).word (made true).tree
  pure (a, b)
/-- Packed with a seal that is taken, the seals are taken; and each key fits its word and these direct rounds. -/
structure Honest (h : Hash) (made : Bool → Indexed Tag) : Prop where
  own : ∀ mode sealed, Check.at h (Y.inner.take mode sealed) = some () → let packed := Y.pack mode.1 sealed made; Y.own mode.1 packed = sealed ∧ Y.once mode.1 packed = Y.keys made ∧ Check.at h (Y.take mode.1 packed) = some ()
  model : Once.Honest modes.model h ((drawString modes.randomString).evaluate h) (Y.keys made).1 (Y.direct made false) (made false).word (made false).tree
  safeguard : ∀ part ∈ modes.safeguard, Once.Honest part h ((drawString modes.randomString).evaluate h) (Y.keys made).2 (Y.direct made true) (made true).word (made true).tree
variable (relation : Mode → List Token → List Token → Prop) (right : Mode → List Token → List Token → V → Prop) (slots : Mode → ℕ) (hash : Hash)
/-- As Sealing.Passes, AllPass, Serves and ServesAlone. -/
def Passes (c : Commitment) (first : ProofFiles) (shown : Shown (sealedProofs Mode Tag R)) (bitCheck : ProofFiles × List Bytes × List R) : Prop :=
  let shared := shown.2.1.2.1; let proof := Y.inner.proofOf first shown.1 shown.2.1.1
  bitCheck.1 = shared ∧ shared.client = [] ∧ shared.safeguardCommitment = first.safeguardCommitment ∧ ∃ verdicts : ℕ → V,
    Check.at hash (Y.read (c, first.safeguardCommitment) (proof shared) bitCheck.2.1) = some ((List.range (slots shown.1)).map fun i => (i, verdicts i)) ∧
    ∀ request slot own, (request, slot, own) ∈ shown.2.2 → if relation shown.1 request.prompt request.output then
      (slot < slots shown.1 ∧ RightReport bitCheck.2.2 slot (right shown.1 request.prompt request.output)) ∧ right shown.1 request.prompt request.output (verdicts slot) ∧ ∃ client ∈ own, number ((client.drop 1).take 4) = slot ∧
        Check.at hash (Y.check false c request.prompt request.output (proof { shared with client })) = some ()
    else own = none
def AllPass (first : ProofFiles) (view : ServiceView (sealedProofs Mode Tag R)) : Prop := ∀ i shown, view.batches[i]? = some shown →
  ∃ bitCheck, Y.Passes relation right slots hash view.commitment first shown bitCheck ∧ ∀ part, (i, (), part) ∈ view.parts → part = some bitCheck
def Serves (budget : LinkBudget) (Opens : Commitment → Commitment → Prop) (view : ServiceView ((sealedProofs Mode Tag R).withLinks (List ProofFiles))) : Prop :=
  ∃ first ∈ view.published.head?, Opens view.commitment first.safeguardCommitment ∧ view.ServedWithin budget ∧
    (∀ turn mode file own more, view.batches[turn]? = some (some mode, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
    Y.AllPass relation right slots hash first view.withoutLinks
def ServesAlone (Opens : Commitment → Commitment → Prop) (view : ServiceView (sealedProofs Mode Tag R)) : Prop :=
  ∃ first ∈ view.published.head?, Opens view.commitment first.safeguardCommitment ∧ (∀ shown ∈ view.batches, OnFiles view.published shown.2.1.2.1) ∧ Y.AllPass relation right slots hash first view
variable {Y} {h : Hash} {made cs} {m : Mode × Tag} {sealed files links}
/-- **The bridge**: what passes where the one-time words are held passes, pasted, with the packed seals. -/
theorem paste_passes (honest : Y.Honest h made) {r} (yes : Check.at h ((Y.inner.held (Y.direct made)).batch cs (m, sealed, files, links)) = some r) :
    let own := (Y.paste made cs (files.weights, files.safeguardWeights)).evaluate h
    Check.at h (Y.batch cs (m, Y.pack m.1 sealed made, { files with weights := own.1, safeguardWeights := own.2 }, links)) = some r := by
  simp only [Sealing.batch, Sealing.front, Check.at_bind, Option.bind_eq_some_iff] at yes
  obtain ⟨q, ⟨_, taken, res⟩, yes⟩ := yes
  obtain ⟨a, b, c⟩ := honest.own m sealed taken
  rw [Key.batch, at_map] at yes; obtain ⟨x, yes', rfl⟩ := Option.map_eq_some_iff.1 yes; clear yes
  obtain ⟨f, o, free, rest, -, -, fr, l, e₁, e₂, ⟨y, -⟩, -⟩ := by_does ⟨yes', rfl⟩; clear yes'
  simp only [Protocol.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Check.at_pure, Option.some.injEq] at res
  obtain ⟨u, hu, v, hv, rfl⟩ := res
  simp only [Paths.front, Check.at_bind, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Check.at_pure, Option.some.injEq] at fr
  obtain ⟨i, hi, j, hj, rfl⟩ := fr
  obtain ⟨u', k₁, k₂⟩ := Once.resolve_passes honest.model hu hi
  intro own
  have two : ∃ v', Check.at h (match (modes.at m).safeguard with | some part => Once.resolve part (modes.linked m).links.safeguard (Y.keys made).2 ((drawString modes.randomString).evaluate h) cs.2 own.2 links.2 | none => pure (own.2, none)) = some v' ∧
      Check.at h (match (modes.at m).safeguard with | some part => part.check ((drawString modes.randomString).evaluate h) cs.2 v'.1 files.safeguardNames v'.2 | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) }) = some j := by
    have s := honest.safeguard
    simp only [own, paste, evaluate_bind, evaluate_pure]
    revert hv hj s; simp only [Modes.at]
    cases modes.safeguard with
    | none => exact fun _ hj _ => ⟨_, rfl, hj⟩
    | some part => intro hv hj s; have := Once.resolve_passes (s _ rfl) hv hj; cases e : (Y.keys made).2 <;> simpa only [e, Option.bind_none, Option.bind_some, Option.map_some, Option.elim, evaluate_pure] using this
  obtain ⟨v', k₃, k₄⟩ := two
  have one : own.1 = ((Y.keys made).1.elim (pure files.weights) fun K => K.paste modes.model ((drawString modes.randomString).evaluate h) cs.1 files.weights (made false).word (made false).tree).evaluate h := by
    simp only [own, paste, evaluate_bind, evaluate_pure]
  have fr : Check.at h (Paths.front (modes.at m) cs { files with weights := u'.1, safeguardWeights := v'.1 } (u'.2, v'.2)) = some ((drawString modes.randomString).evaluate h, i, j) := by
    simp only [Paths.front, Check.at_bind, Check.at_liftM, Option.bind_some]; erw [k₂, Option.bind_some]; exact Option.bind_eq_some_iff.2 ⟨j, by revert k₄; simp only [Modes.at]; cases modes.safeguard <;> exact id, rfl⟩
  have k := by_at (go := fun s o d d' t roots => ((Y.inner.key m sealed).rounds s o d d').run t (roots ++ [((Y.inner.key m sealed).name, (Y.inner.key m sealed).shape, (Y.inner.key m sealed).root)])) fr l y
  simp only [batch, front, resolve, Check.at_bind, a, b, c, Check.at_liftM, Option.bind_some, show Check.at h (Y.inner.take m sealed) = some () from taken]
  rw [← e₁, ← show files.batch = _ from e₂] at k
  exact Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨u', one ▸ k₁, Option.bind_eq_some_iff.2 ⟨v', by revert k₃; simp only [Modes.at, Modes.linked]; generalize own.2 = z; cases modes.safeguard <;> exact id, rfl⟩⟩, (at_map ..).trans (congrArg (Option.map Prod.snd) k)⟩
end Outer
end KL.Paths
