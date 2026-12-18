-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key grants of the index's errors, for any number of rows. -/
import Direct.Starts
noncomputable section
namespace Readable
open KL Direct
variable {G : Ground prime} {σ : Leaves F} {ρ : Coins F} {x : ℕ × KL.Code}
theorem near_pinned {pt : ℕ → F} {E z rows C} (exact : C.exact) (h : Public.Near pt E z rows C) : pinnedF pt 0 E z rows C := fun r hr ans w a b => by
  have a : rowF pt w E 0 z r C := CodesKit.row_iff.2 ((CodesKit.row_iff.1 a).imp_left fun k j u => by rw [← k j u, b j u]; simp [pastF])
  simpa only [h.2] using h.1 r hr _ _ _ a (value_row exact hr a)
theorem near_granted (h : ∀ f ∈ (keyFacts x).take 3, f.Says G σ ρ) : Public.Near G.pt (σ indexErrors) (σ indexZ) x.1 x.2 := by
  have v : σ indexNought = valueF G.pt (σ indexErrors) (σ indexNought) (σ indexZ) x.1 x.2 := h _ (.tail _ (.head _))
  have nil : σ indexNought = 0 := funext fun l => by
    by_cases m : In l [x.2.len - 1, x.1 - 1]; swap; · rw [v]; exact if_neg m
    obtain ⟨a, u, r, k, rfl⟩ := In.two m
    simpa [envAt] using RulesKit.holds_zero.1 ((h _ (.tail _ (.tail _ (.head _))) σ 0 0 (fun _ _ => rfl) nofun ⟨nofun, nofun⟩).1 _ (.head _))
      (envAt [⟨x.2.len - 1, 0⟩, ⟨x.1 - 1, 1⟩] [a, r]) (ok_envAt (In.pair u k))
  exact ⟨h _ (.head _), by rw [nil] at v; exact v.symm⟩
/-- Further rows have no errors. -/
theorem near_all {E z} (ok : x.2.exact ∧ x.2.skip = 0 ∧ 0 < x.1) (cut : clip [x.2.n - 1, x.1 - 1] E = E) (h : Public.Near G.pt E z x.1 x.2)
    {rows} (pos : rows ≠ 0) : Public.Near G.pt E z rows x.2 := by
  have zero := Public.near_zero G.distinct ok.1 z rows
  have far {r w ans} (u : ¬r < x.1) (a : rowF G.pt w E ans z r x.2) : rowF G.pt w 0 ans z r x.2 :=
    CodesKit.row_iff.2 ((CodesKit.row_iff.1 a).imp_right (.imp fun _ => .imp_right fun k i b c => by
      rw [← k i b c, ← cut]; exact (if_neg fun m => by obtain _ | ⟨-, _ | ⟨_, -⟩⟩ := m; omega).symm))
  exact Public.near_of_pinned ok.1 ok.2.1 (Nat.pos_of_ne_zero pos)
    (fun r hr ans w w' a b => (em _).elim (h.1 r · ans w w' a b) fun u => zero.1 r hr ans w w' (far u a) (far u b))
    fun r hr ans w a => (em _).elim (near_pinned ok.1 h r · ans w a) fun u => near_pinned ok.1 zero r hr ans w (far u a)
theorem Key.once_near [S : Setting] {K : Key} {N A X g} {P : Program}
    (b : let T := (K.thin N A).pair.side g; P.Begun X (T.cfg false) (T.start false) G) (apart : indexErrors ∉ (K.side g).commit.shapes.map (·.1))
    (m : x ∈ (K.side g).commit.near) (ok : x.2.exact ∧ x.2.skip = 0 ∧ 0 < x.1) {rows} (pos : rows ≠ 0) :
    Public.Near S.ground.pt (S.start indexErrors) (S.start indexZ) rows x.2 := by
  obtain ⟨_, _, -, t⟩ := b.standing
  have near : ((K.thin N A).pair.side g).near false = some x := Option.filter_eq_some_iff.2 ⟨by cases g <;> exact m, ok.1⟩
  rw [b.ground]
  refine near_all (G := G) ok (t.clipped (indexErrors, _) ?_ (by cases g <;> exact apart) (by cases g <;> nofun))
    (near_granted fun f u => t.facts f (List.mem_append_right _ (.tail _ ?_))) pos
  · simp [Programs.start, Programs.lent, near]
  · show f ∈ Programs.granted _; rw [Programs.granted, near]; exact u
end Readable
