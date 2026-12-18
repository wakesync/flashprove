-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedTurns

/-! Provers with a state whose instances are turns, or show a request or bits of an earlier turn. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Joint

/-- A turn, a slot, a request with its score or none, and the bits. -/
abbrev Showing : Type := ℕ × ℕ × Option (ClientRequest × ℕ) × ℕ
/-- All openings and packages of a turn. -/
abbrev Logged : Type := Option (ProofStrings × List Bytes) × (ℕ → Option ProofStrings)
/-- The strings of the turn, the client's string and the opening. -/
def lookUp (log : List Logged) (y : Showing) : Option (ProofStrings × Bytes × Bytes) :=
  log[y.1]?.bind fun z => z.1.map fun e => (e.1, y.2.2.1.elim [] fun _ => (z.2 y.2.1).elim [] (·.slotString), e.2[y.2.1]?.getD [])

structure Calls (Mode A K X Pf : Type) where
  key : Commitment → A → K
  call : X → Mode ⊕ Showing
  turn : X → Option (IndexKey × Bytes ⊕ ProofStrings) → Option ProofStrings → Pf
  shown : X → Option (ProofStrings × Bytes × Bytes) → Pf

variable {Mode A Keys K X Pf : Type} (F : Calls Mode A K X Pf) (requests : X → List ClientRequest)
def Calls.turns (earlier : List X) : List (Mode × List ClientRequest) := earlier.filterMap fun y => (F.call y).getLeft?.map (·, requests y)

/-- At a hash function and keys, the service acts as the prover. -/
def Calls.Acts (Z : StatefulProver Keys K X Pf) (S : Service (turnFace Mode A)) (x : Z.Secrets) (keys : Keys) (h : Hash) : Prop :=
  ∃ All : List X → List Logged → S.State → Z.State → Prop, Coupled (fun a b => F.key a.1 a.2.1 = b.1 ∧ All [] [] a.2.2 b.2) (S.start.run h) ((Z.start keys x).run h) ∧
    ∀ earlier log y u s t, log.length = (F.turns requests earlier).length → Z.Admits x earlier y u → All earlier log s t →
      (∀ m, F.call y = .inl m → Coupled (fun a b => ∃ e, S.ask a.2.2 log.length () = .done (e, a.2.2) ∧ (e.isSome ↔ ∃ f, a.1 = some (.inl f)) ∧ b.1 = F.turn y a.1 (e.map (·.1)) ∧ All (earlier ++ [y]) (log ++ [(e, a.2.1)]) a.2.2 b.2)
        ((S.batch s m (requests y)).run h) ((Z.prove keys t y u).run h)) ∧
      ∀ z, F.call y = .inr z → ∃ t', (Z.prove keys t y u).run h = PMF.pure (F.shown y (lookUp log z), t') ∧ All (earlier ++ [y]) log s t'

/-- Up to t admitted turns; what is shown is true of its turn. -/
def Calls.Fair (score : Mode → ClientRequest → Option ℕ) (admits : Mode → List ClientRequest → Prop) (slots : Mode → Option ℕ) (bits : Mode → List ClientRequest → List ℕ) (t : ℕ) (earlier : List X) (y : X) : Prop :=
  (F.call y).elim (fun m => (F.turns requests earlier).length < t ∧ admits m (requests y)) fun z => ∃ b ∈ (F.turns requests earlier)[z.1]?, admits b.1 b.2 ∧ (slots b.1).isSome ∧ (bits b.1 b.2)[z.2.1]? = some z.2.2.2 ∧
    ∀ r ∈ z.2.2.1, b.2[z.2.1]? = some r.1 ∧ score b.1 r.1 = some r.2

end Proofs.Core.Shared
