-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Vectors of coins, for both judges. -/
import Chain.Net
import Floats.CloseHonest
import Floats.Close
namespace Readable.Direct.Vault
variable [Setting]
theorem batches_sound {γ₀ w₀ opens} : @Batches _ _ strictWalk (sound γ₀ w₀ opens) := fun {_ w n r R} _ ⟨⟨γ, h⟩, z⟩ =>
  wp_fromP (wp_batch (fun _ : Unit => w.2.s.worth γ.μ + (w.2.o.worth γ.μ + γ.rider w (r γ₀.θ γ₀.μ) + 0)) (fun _ i => R i γ₀.θ γ₀.μ)
    fun k u v _ luck => have g := (Gains.refl h.2.1.low.o.state.1).to_at u v
      ⟨.next (G := ∀ i < n, R i γ₀.θ γ₀.μ = 0) h (by simpa only [add_zero, sound] using h.2.1.stepP g (g.toKeeps _) (fun _ _ => rfl) fun x => luck (fun _ => by
        rw [State.worth_at] at x; linear_combination x) ()) And.intro, z⟩)
theorem batches_honest {A : Aim} {a y} : @Batches _ A.judge A.walk (honest A a y) := @batches_free _ A.judge A.walk _ id
end Readable.Direct.Vault
