-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopLinks.lean: the provers of links of an interactive oracle proof, completeness with links, and their form in a layout.
Limits: no statement on what a link hides.
-/
import Face.IopLayoutProver

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop
open VerifiableInference Compiler

variable {Name Secret Weights Safeguard Verdict : Type}

/-- Fresh copies and the prover of the link for them. -/
structure LinkProver (Name : Type) where
  copy : List Bytes → ℕ → ℕ → Bytes
  attempt : List Bytes → (second : Bool) → (point : Bytes) → Prover Name (Bytes × (ℕ → Bytes))

/-- The link in the place of the offline proof, if so asked. -/
def Scheme.via (scheme : Scheme Name Secret) (asked : Bool) : Scheme Name Secret := { scheme with offline := scheme.proof asked }

def Scheme.Prover.via {scheme : Scheme Name Secret} (prover : scheme.Prover) (later : Option (LinkProver Name)) : (scheme.via later.isSome).Prover :=
  ⟨prover.secret, prover.randomness, later.elim prover.copy (·.copy), later.elim prover.attempt (·.attempt)⟩

def viaIfAny (later : Option (LinkProver Name)) : (old : Option (Scheme Name Secret)) → (∀ scheme, old = some scheme → scheme.Prover) →
    ∀ scheme, old.map (·.via later.isSome) = some scheme → scheme.Prover
  | some old, provers, _, rfl => (provers old rfl).via later

variable (iop : Protocol Weights Safeguard Verdict) (committers : iop.Committers)
  (later : Option (LinkProver iop.Name) × Option (LinkProver iop.Name)) (prover : iop.Prover)

abbrev Protocol.after : Protocol Weights Safeguard Verdict :=
  { iop with model := iop.model.via later.1.isSome, safeguard := iop.safeguard.map (·.via later.2.isSome) }

/-- The prover of a link in a layout, with a table of salts of its own. -/
def LinkProver.laidOut (link : LinkProver Name) (copy : TreeShape) (layout : SchemeLayout Name) (salts : Salts) : Compiler.LinkProver Name where
  copy string number := copy.salted (fun place => ([], link.copy string number place)) (salts ⟨1, number, ·⟩)
  attempts string _ point := Attempts.salted (fun second => ([1, second.toUInt8],
    .answer [layout.sealName] [0] false ((link.attempt string second point).dress (layout.proof true second) 0 0 0 true))) salts

variable {iop} in
def laidOutLinks (layout : ProtocolLayout iop.Name) (salts : Salts × Salts) : LinkProvers iop.Name :=
  (later.1.map (·.laidOut (iop.model.dress layout.model).copy.2 layout.model salts.1),
    later.2.map fun link => link.laidOut (iop.safeguard.elim (iop.model.dress layout.model).copy.2 (·.dress layout.safeguard |>.copy.2)) layout.safeguard salts.2)

end FlashProve.Iop
