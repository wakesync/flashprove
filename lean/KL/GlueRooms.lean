-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueRooms.lean: lemmas under KL/FinalOwnRooms. The simulator of any staff on the same plans serves. -/
import KL.GlueTroupe
import KL.FinalRoomsKeys
namespace KL
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
namespace Troupe
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} {w b n : ℕ} {g ε : ℝ≥0∞} {W t v} {x blank : C.Secrets} {admits : C.Mode → List ClientRequest → Prop}
theorem duo_steady (r : C.Steady w b n g ε) (r₀ : (C.taking W t v).Steady w b n g ε) : (C.duo x W t v blank).Steady w b n g ε := fun | true => r | false => r₀
theorem duo_linked {L K} (r : (C.atLink L K).Steady w b n g ε) (r₀ : ((C.taking W t v).atLink L K).Steady w b n g ε) : ((C.duo x W t v blank).atLink L K).Steady w b n g ε := fun | true => r | false => r₀
theorem duo_met (met : ∀ m l, admits m l → C.Met x m l) (idle : ∀ m, (C.taking W t v).Met blank m []) : (C.duo x W t v blank).Met admits := by
  rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [met m l a, idle m]
end Troupe
end KL
