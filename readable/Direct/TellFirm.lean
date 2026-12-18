-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Telling, on the honest ground. -/
import Direct.TellHonest
import Direct.HonestGround
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
variable [Setting] {aim : Aim} {a₀ : Spot'} {light : Prop} {y : Owing} {w : All × Ledger} {r : Rider} {d : Descent.V}
  {a : Tensor.V} {v : Axis} {A : Axes} {x : SecretV} {cells : List ℕ → Cell}
theorem Firm.tellUnder {K} (h : Firm a₀ light y K w r) (b : Proper (v :: A)) (c : v.size = cardCount) (linear : x.Linear) (t : Taken w.1.2.o w.1.2.s w.2 x cells)
    (shape : x.shape = sizes (v :: A)) : aim.walk.go (fromP (tellUnder.V a (v :: A) x)) w fun q w' => CoinsOn a (v :: A) q.2 ∧
      Firm a₀ False y K w' (fun θ => r θ + weighedBy q.2 (v :: A) (a.onAxes (v :: A) θ)) ∧
      ∀ g, w'.2.path g → SentAs a v A q.1 (a₀.L.tables g) (g.tape ∘ cells) := h.heavy.onO fun ν p base => by
  letI := aim.judge; obtain ⟨_, _, fine⟩ := base.sure.shape
  refine hp_lift (hp_mono (hp_tellUnder fine.state.1 linear b c base.sure.calm t.masks shape (base.tables.map a.val)) ?_)
  rintro q s L ⟨-, k, spent, some, keeps, words, own, δ, g, said⟩
  obtain ⟨u, af, fr⟩ := sure_taken base.sure spent some keeps words own fun _ m => ⟨x, cells, t, m⟩
  obtain ⟨u', af', fr', -⟩ := sure_gains u g
  refine ⟨u', after_trans af af', frame_trans af af' fr fr', nofun, _, fun z D μ m _ _ o => (holds_gains (u.fine z D μ m.1).1 g).2 ?_,
    fun f => ⟨k, f, fun z m η i => p.tables ▸ ((said z m).1 η i).trans (congrArg _ (t.masks.2 _ _ (shape ▸ (inBox_map k.1.1 i).in)))⟩⟩
  have := (said z m.1.path).2 μ (by rw [SecretV.at, t.allows (af.allows z D μ m.1).1]; rfl)
  rw [← p.tables]; convert o using 1; rw [← p.tables]; unfold Ledger.tables; linear_combination this
/-- **Honest.** Floor and commitments serve from any later origin. -/
theorem goes_tell_firm (Φ : ∀ a', @Floor _ aim.walk (Firm a' False y) False) (h : a.Good) (b : Proper (v :: A)) (c : v.size = cardCount) (linear : x.Linear)
    (takes : ∀ a', a₀.Past a' False → @Taking _ aim.walk (Firm a' False y) d)
    (t : Taken w.1.2.o w.1.2.s w.2 x cells) (shape : x.shape = sizes (v :: A)) (s : @StandsOn _ aim.walk (Firm a₀ light y) d w r) :
    @Goes aim.walk _ (tell.V a (v :: A) x) d w fun sent d' w' => d.Like d' ∧ @StandsOn _ aim.walk (Firm a₀ False y) d' w' r ∧
      ∀ g, w'.2.path g → SentAs a v A sent (a₀.L.tables g) (g.tape ∘ cells) := by
  letI := aim.walk
  refine goes_tell_at (lucky := False) (r := r) h (Walk.mono (Firm.tellUnder s.2.2 b c linear t shape) fun q w' ⟨k, f, said⟩ => ?_)
  obtain ⟨ν, p, f⟩ := f.here
  refine ⟨k, _, Φ _, ⟨s.1, takes _ p, same_rider (f False) fun _ => add_right_comm ..⟩, ?_⟩
  rintro _ w'' ⟨_, _, _, _, rfl⟩ u
  exact ⟨⟨_, _, _, _, rfl⟩, ⟨u.1, { takes _ .refl with }, .back p u.2.2⟩, fun g m => said g (u.2.2.choose_spec.1.after.le.path m)⟩
end Readable.Direct
