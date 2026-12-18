-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Prover/Sumcheck modulo the prime of a late claim. -/
import Prover.Modular.Polynomials
noncomputable section
namespace Readable.Direct.Mod.Mind
open KL Finset Function Sumcheck
variable [Setting] (g : Degrees) (ss : List Summand.V) (masks : Option SecretV)

/-- The polynomial that is summed: the summands that aren't masked, and the products of secrets under their pads. -/
def summed (m : Mind) (h : Hid) (ρ : ℕ → F) : F := m.summand h ρ + paddedAt g ss (maskAt masks (m.meanings h)) (m.factors · · h) ρ
/-- Keeps coin number i: eps, and then those of the rounds. -/
def hear (i : ℕ) (x : CoinV) (m : Mind) : Mind := m.set "next" 1 fun h => update (m.get "next" 1 h) [i] (x.val 0)
def eps (m : Mind) (h : Hid) : F := if masks.isSome then m.get "next" 1 h [0] else 1
/-- The first a coordinates. -/
def _root_.Readable.Direct.Mod.Sumcheck.upToRound (a : ℕ) (ρ : ℕ → F) (b : ℕ) : F := if b < a then ρ b else 0
def mu (m : Mind) : Mind := m.say fun h _ => shareOf g (maskAt masks (m.meanings h)) 0 0 0
/-- Entry i of round a at the coins ρ: a coefficient of eps x the partial sum plus the masks' share, or a further element. -/
def entry (m : Mind) (h : Hid) (eps : F) (ρ : ℕ → F) (a i : ℕ) : F := if i < g.at' a then
    eps * coefsOf (g.at' a) (fun x => part g.rounds (m.summed g ss masks h) (a + 1) (update ρ a x)) (exponent i) +
      shareOf g (maskAt masks (m.meanings h)) (a + 1) (exponent i) ρ
  else m.further a (i - g.at' a) h ρ
def round (a : ℕ) (m : Mind) : Mind := m.say fun h l => m.entry g ss masks h (m.eps masks h) (upToRound a (m.get "next" 1 h [· + 1])) a (l.headD 0)
/-- The masked operands at the point, in their order, each with its pad. -/
def padded (m : Mind) (h : Hid) (ρ : ℕ → F) (u : ℕ) : F := (∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
    ∑ i ∈ range ss[n]!.unknown.length, if u = padsOf.V (ss.take n) + i then m.factors n i h ρ else 0) +
  (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * maskAt masks (m.meanings h) (g.masks + u)
def maskedValues (r : List CoinV) (m : Mind) : Mind := m.say fun h l => m.padded g ss masks h (pointOf r) (l.headD 0)
/-- Products of arrays, each extended in its axes. -/
def products (m : Mind) : Mind := { m with
  summand h ρ := ∑ n ∈ range ss.length with ¬ Summand.masked.V (ss[n]!), ss[n]!.product ρ g.rounds (ss[n]!.operand ρ (m.operand n · h))
  factors n i h ρ := ss[n]!.operand ρ (m.operand n · h) i }

variable {ω : World}
@[denM] theorem den_hear {a : ℕ × Coin} {b} : den ω a b → den ω (hint "coin" a) (V.ghost (hear b.1 b.2)) := fun _ => den_hint
@[denM] theorem den_mu {a : Degrees × Option Secret} {b} : den ω a b → den ω (hint "mu" a) (V.ghost (mu b.1 b.2)) := fun _ => den_hint
@[denM] theorem den_round {a : Degrees × List Summand × Option Secret × ℕ} {b} : den ω a b →
    den ω (hint "round" a) (V.ghost (round b.1 b.2.1 b.2.2.1 b.2.2.2)) := fun _ => den_hint
@[denM] theorem den_maskedValues {a : Degrees × List Summand × Option Secret × List Coin} {b} : den ω a b →
    den ω (hint "masked values" a) (V.ghost (maskedValues b.1 b.2.1 b.2.2.1 b.2.2.2)) := fun _ => den_hint
@[denM] theorem den_products {a : Degrees × List Summand × List (List (List ℕ × Arr))} {b} : den ω a b →
    den ω (hint "products" a) (V.ghost (products b.1 b.2.1)) := fun _ => den_hint
end Readable.Direct.Mod.Mind
