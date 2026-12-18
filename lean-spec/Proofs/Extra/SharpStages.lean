-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.SharpGames
import Proofs.Goals.ExtraSharper

/-! Digests that are announced one at a time. -/

noncomputable section
open scoped ENNReal Classical
open Statements Proofs.Games Proofs.Steps Proofs.Core.At Proofs.Extra.Sharp

theorem Proved.digestsInStages : delta% Statements.Goal.digestsInStages := by
  intro R Parameters Found A i small digest E δ ε stable model constraints Answer check Wrong rarely n₀ n₁ picker
  let late {pp} (c : (A pp).Commitment × (A pp).Commitment × Answer pp) : ((A pp).Commitment × (A pp).Commitment) × Bounded 0 (Answer pp) := ((c.1, c.2.1), ⟨pure c.2.2, trivial⟩)
  let other : ParameterAdversary (A · |>.Keys) (fun pp => ((A pp).Commitment × (A pp).Commitment) × Bounded 0 (Answer pp)) n₀ n₁ :=
    ⟨(fun x => ⟨x.1, fun keys => ⟨late <$> (x.2 keys).1, (queryBound_map ..).2 (x.2 keys).2⟩⟩) <$> picker.1, (queryBound_map ..).2 picker.2⟩
  let c : RandomizedAlgorithm (Option (Σ pp, (A pp).Keys × (A pp).Commitment × (A pp).Commitment × Answer pp)) := picker.1 >>= fun x => (A x.1).index.toRandomized >>= fun o =>
    o.elim (pure none) fun keys => (x.2 keys).1 >>= fun y => pure (some ⟨x.1, keys, y⟩)
  have e : (picker.run fun pp => (A pp).index) = c.withTrace := congrArg _ (bind_congr fun ⟨_, _⟩ => bind_congr fun | none => rfl | some _ => rfl)
  have e' : (other.run fun pp => (A pp).index) = (Option.map (fun x => ⟨x.1, x.2.1, late x.2.2⟩) <$> c).withTrace := by
    refine congrArg RandomizedAlgorithm.withTrace ?_
    simp only [other, c, bind_map_left, map_bind]
    refine bind_congr fun ⟨_, _⟩ => bind_congr fun | none => rfl | some _ => ?_
    simp only [Option.elim_some, map_bind]; rfl
  have bound : c.QueryBound (n₀ + (i + (n₁ + 0))) := bound_bind picker.2 fun x => bound_bind (small _) fun
    | none => trivial | some keys => bound_bind (x.2 keys).2 fun _ => trivial
  refine le_trans (prob_le_add fun h => ?_) (add_le_add (rarely n₀ n₁ 0 other) (stable _ ((fun _ => ()) <$> c) ((queryBound_map ..).2 (add_assoc n₀ i n₁ ▸ bound))))
  rw [e, e']
  simp only [RandomizedAlgorithm.run_bind, logged_map, PMF.bind_map]
  refine bind_le_add _ fun ⟨o, Q₁⟩ => ?_
  obtain _ | ⟨pp, keys, C, C', a⟩ := o
  · exact le_trans (le_of_eq ((PMF.toOuterMeasure_pure_apply False _).trans (if_neg id))) bot_le
  simp only [late, Function.comp, Option.map_some, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  by_cases wrong : Wrong pp (model pp (E (digest pp C) Q₁)) (constraints pp (E (digest pp C') Q₁)) a
  · exact le_add_right (if_pos ⟨won.1, wrong⟩).ge
  refine le_add_left (if_pos (by_contra fun k => won.2 ⟨_, _, fun Q a => congrArg _ (by_contra fun e => k ⟨_, _, a.1, a.2, e⟩),
    fun Q a => congrArg _ (by_contra fun e => k ⟨_, _, a.1, a.2, e⟩), wrong⟩)).ge
