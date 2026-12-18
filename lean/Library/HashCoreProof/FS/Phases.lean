-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Phases.lean: two lemmas on runs, for the games of soundness and binding.
-/
import HashCoreProof.FS.Main
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory
namespace HashCore.Game
variable {α β γ : Type} {h : Hash}

theorem run_congr {k k' : α → Alg β} (e : ∀ v, (k v).run h = (k' v).run h) :
    ∀ a : Alg α, (a.bind k).run h = (a.bind k').run h
  | .done _ => e _
  | .query _ n => run_congr e (n _)
  | .sample _ n => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, run_congr e]

theorem reach_suffix {r ys} : ∀ {a : Alg α} {xs}, Reach h a xs r ys → xs <:+ ys
  | .done _, _, e => e.2 ▸ List.suffix_refl _
  | .query _ k, _, e => (List.suffix_cons _ _).trans (reach_suffix (a := k _) e)
  | .sample _ k, _, ⟨i, e⟩ => reach_suffix (a := k i) e

end HashCore.Game
