-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BitsLaterFits
import Proofs.Late.Upgrade

/-! Simulators that can open slot by slot. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Late
open FlashProve.Compiler.Later (Good Fits)
open FlashProve.Compiler.Bits (Sealed)

section
variable {J : VerifiableInference.Interface} {A B C N D X : Type}

abbrev Slots (S : VerifiableInference.ServiceSimulator J A B) (ask : J.Ask) (piece : J.Part → ℕ → Option X) (bit : B → ℕ → C) :=
  Sealed S ask piece (fun _ => none) (fun _ => True) (fun _ => []) bit (2 ^ 24)

def unseat {S : VerifiableInference.ServiceSimulator J A B} {ask} {piece : J.Part → ℕ → Option X} {seat ok served} {bit : B → ℕ → C}
    (k : Sealed S ask piece seat ok served bit (2 ^ 24)) : Slots S ask piece bit := { k with seats := fun _ _ _ _ _ _ _ _ => nofun }

/-- It can make packages later and open slot by slot, in any order. -/
def OpensBits (S : VerifiableInference.ServiceSimulator J A B) (join : J.Mode → N → List D → A) (ask : J.Ask) (piece : J.Part → ℕ → Option X) (bit : B → ℕ → C) : Prop :=
  ∃ (O : VerifiableInference.Opening S N D) (g : Good O join) (k : Slots S ask piece bit), Fits g.Ahead k.opens

variable {S : VerifiableInference.ServiceSimulator J A B} {join : J.Mode → N → List D → A} {ask} {piece : J.Part → ℕ → Option X} {bit : B → ℕ → C}
theorem OpensBits.intro {O : VerifiableInference.Opening S N D} (g : Good O join) {seat ok served} (k : Sealed S ask piece seat ok served bit (2 ^ 24)) (f : Fits g.Ahead k.opens) :
    OpensBits S join ask piece bit := ⟨O, g, unseat k, f⟩
theorem OpensBits.slots (h : OpensBits S join ask piece bit) : Nonempty (Slots S ask piece bit) := let ⟨_, _, k, _⟩ := h; ⟨k⟩
end

variable {I : Interface} {A C M : Type}

abbrev PageSlots (S : ServiceSimulator I A (List ℕ)) (what : I.Ask := by exact ()) (listed : I.Answer → List Bytes := by exact (·.2)) : Prop :=
  Nonempty (Slots (srcSim S) what (fun a s => (listed a)[s]?) fun (b : List ℕ) s => b[s]?)

abbrev PageOpensBits (S : ServiceSimulator I A (List ℕ)) (tell : I.Mode → List C → A) (what : I.Ask := by exact ()) (listed : I.Answer → List Bytes := by exact (·.2)) : Prop :=
  OpensBits (srcSim S) (fun m (_ : Unit) c => tell m c) what (fun a s => (listed a)[s]?) fun (b : List ℕ) s => b[s]?

/-- The usual leak: scores and positions. -/
abbrev UsualBits (S : ServiceSimulator I (List (Option ℕ × ℕ)) (List ℕ)) (what : I.Ask := by exact ()) (listed : I.Answer → List Bytes := by exact (·.2)) : Prop :=
  PageOpensBits S (fun _ (c : List (Option ℕ)) => c.zipIdx) what listed

/-- The leak tells the positions of the corrupted requests. -/
def Places {B : Type} (leak : Batch M → PMF (A × B)) (admits : M → List ClientRequest → Prop) (pos : A → List ℕ) : Prop :=
  ∀ b : Batch M, admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ ∀ told ∈ (leak b).support, pos told.1 = (marks b).map (·.2)

theorem places_of_splits {B : Type} {leak : Batch M → PMF (A × B)} {admits} {tell : M → List (C × ℕ) → A} {dec} (h : Splits leak admits tell dec) :
    Places leak admits fun a => (dec a).map (·.2) := fun b a => by
  obtain ⟨own, aud, h⟩ := h
  obtain ⟨u, v, w⟩ := h b a
  refine ⟨u, fun told m => ?_⟩
  rw [v] at m; cases (PMF.mem_support_pure_iff ..).1 m
  simp only [w, List.map_map]; rfl

def price (queries batches : ℕ) : ℝ≥0∞ := (queries + batches * (2 ^ 24 + 2 ^ 24) : ℕ) * ((batches * (2 ^ 24 + 2 ^ 24) : ℕ) * (1 / 256 ^ 32))

theorem price_le {q k t : ℕ} (a : q ≤ 2 ^ 64) (b : k ≤ t) (c : k ≤ 2 ^ 39) : price q k ≤ bitsError t := by
  unfold price bitsError
  calc _ ≤ ((2 ^ 65 : ℕ) * ((t * 2 ^ 25 : ℕ) * (1 / 256 ^ 32)) : ℝ≥0∞) := by gcongr <;> omega
    _ = _ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; push_cast; ring

end Proofs.Bits
