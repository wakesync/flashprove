-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/ShutL.lean: the shut inputs of the one-time proofs by life, and how the hidden entries of the maker ahead are tied to them. Definitions only.
-/
import Hide.Twin2.LinkRender
import Hide.Twin2.HitsShownL
import Hide.Twin2.HitsL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (secrets : Secrets) (string : List Bytes) (keys : List HeldKey) (S : Finset At) (N : ℕ)

def setupShut (a : AheadL) (r : T.Randomness) : Set BitString :=
  proofShut (protocol honest.first) a.1.1 (saltBoth honest keys a.2.1 (setupHolds honest secrets string (coinsAt honest a.1.1) r)).1 S N

def linkShut (a : AheadL) (x : T.Randomness × (ℕ → later.Fresh)) (n : ℕ) : Set BitString :=
  let d := linkData honest later secrets string keys (a.1.1, x.1, a.2.1) n (x.2 n, a.1.2 n, a.2.2 n)
  proofShut (later.after honest.first) d.1 d.2.1 S N

def shutAt (life : ℕ) (y : AheadL × T.Randomness × (ℕ → later.Fresh)) : Set BitString :=
  if life = 0 then setupShut honest secrets string keys S N y.1 y.2.1 else linkShut honest later secrets string keys S N y.1 y.2 life

/-- Labels and salts were drawn, and a hidden input is a row or a shut input of a proof. -/
def HiddenTied (Row : KeptS later × (ℕ → LinkDrawS later) → BitString → Prop) (g : (KeptS later × (ℕ → LinkDrawS later)) × Entries) : Prop :=
  (originA later g.1).1 ∈ (aheadLawL links S keys).support ∧ ∀ y ∈ inputs g.2, Row g.1 y ∨ ∃ life ≤ links, y ∈ shutAt honest later secrets string keys S N life (originA later g.1)

end FlashProve.Compiler.Twin2
