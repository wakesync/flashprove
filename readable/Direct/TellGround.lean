-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Telling, on the ground for soundness. -/
import Direct.Tell
import Direct.RunStage
namespace Readable.Direct
variable [Setting] {γ₀ : Ghost} {w₀ : All} {G : Prop} {a : Tensor.V} {v : Axis} {A : Axes} {x : SecretV}
theorem Ground.told (b : Proper (v :: A)) (linear : x.Linear) (fixed : w₀.2.s.Fixed x.key) :
    @TellsOn _ strictWalk (Ground γ₀ w₀ G) (fun y => Ground γ₀ w₀ (G ∧ SentAs a v A y γ₀.θ (x.at γ₀.μ))) a (v :: A) x := fun w r _ h =>
  h.step fun γ l f => wp_fromP (wp_mono (wp_tellUnder f.low.o.state.1 linear b γ₀.θ γ.μ (w.2.o.worth γ.μ + γ.rider w (r γ₀.θ)))
    fun _ _ ⟨_, k, ⟨_, g⟩, e⟩ => ⟨k, _, by
      simpa only [add_zero] using f.stepP (a := 0) g (g.toKeeps _) (fun _ _ => rfl) (by simpa only [add_zero, l.low.keeps.at fixed] using e)⟩)
theorem Inside.tell {d₀ d w} (h : Inside γ₀ w₀ d₀ G d w) (fixed : w₀.2.s.Fixed x.key) (p : x.Picks) (good : a.Good) (b : Proper (v :: A)) :
    @Goes strictWalk _ (tell.V a (v :: A) x) d w fun y => Inside γ₀ w₀ d₀ (G ∧ SentAs a v A y γ₀.θ (x.at γ₀.μ)) := by
  letI := strictWalk
  exact (goes_tell (lucky := False) (fun _ => Ground.floor nofun) good (Ground.told b p.linear fixed) (fun _ => h.stands.2 _) h.stands.1).mono
    fun _ _ _ q => h.next q.1.near q.2
end Readable.Direct
