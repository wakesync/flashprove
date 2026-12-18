-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootGame.lean: several sites under one root, in one game; a root that is opened in public; names under a root. For any bit checks. -/
import KL.FinalOwnOnce
import KL.FinalPolicy
import KL.SetsMove
import KL.NamedSpec
noncomputable section
namespace KL.Final
open KL.Bond KL.ByName FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit
open scoped ENNReal Classical
variable {n : ℕ} {F E R P : Type}

/-! ## The games -/

/-- Each proof names a site, and is checked and read under this site's two commitments. -/
@[reducible] def atSites (A : Fin n → BitCheck) (evidence : ∀ site, E → (A site).Evidence) : BitCheck (Fin n → Ids) where
  ClientFiles := Σ site, (A site).ClientFiles
  Shared := Σ site, (A site).Shared
  Evidence := E
  Reading := Σ site, (A site).Reading
  shared files := ⟨files.1, (A files.1).shared files.2⟩
  slot files := (A files.1).slot files.2
  check ids prompt output files := (A files.1).check (ids.2 files.1) prompt output files.2
  read ids files given := ((A files.1).read (ids.2 files.1) files.2 (evidence _ given)).bind fun readings => .done fun slot => (readings slot).map (⟨files.1, ·⟩)
/-- The root, and the commitment to each site's safeguard. -/
abbrev ToldFirst (n : ℕ) : Type := Commitment × (Fin n → Commitment)
/-- The sites whose twins pass. -/
def twinsPassed (hold : Fin n → Commitment → Commitment → F → Test) (root : Commitment) (named : Fin n → Commitment × F) : DeterministicOracleAlgorithm (List (Fin n × Bool)) :=
  (List.finRange n).mapM fun site => (hold site root (named site).1 (named site).2).bind fun passes => .done (site, passes)

namespace Proof
variable {r : Reader R} {ε' δ : ℕ → ℝ≥0∞}
theorem stable_of {S G : Type} {e : Reader S} {g : Commitment → QueryLog → G} (k : Stable r e δ) (same : ∀ c l l', e c l = e c l' → g c l = g c l') : Stable r (fun c l => some (g c l)) δ := fun _ _ told a b m n ha hb => by
  refine le_trans (MeasureTheory.lintegral_mono fun _ => ?_) (k _ _ told a b m n ha hb)
  exact (PMF.toOuterMeasure _).mono fun _ k y => k ⟨y.1, congrArg some (same _ _ _ y.2)⟩
theorem ties {W G : Type} {hold : Commitment → Commitment → F → Test} {e : Reader W} {Same} (g : Commitment → QueryLog → G) (j : Holds hold r e Same ε') :
    Ties (fun roots own => hold roots.1 own.1) r (fun c l => some (g c l)) e (fun _ _ => some ()) (fun x _ w _ => Same x w) ε' := fun q a ha => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (j q (a.bind fun x => .done ((x.1.1, x.2.1.1), x.2.2)) (qb_bind (n := 0) ha fun _ => trivial))
  simp only [log_map, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact Bond.ep_bind_le fun z => ep_pure_le fun ⟨ok, no⟩ => ⟨ok, fun all => no fun w m _ _ => let ⟨x, a, b⟩ := all w m; ⟨x, a, _, rfl, b⟩⟩
theorem passes {hold : Fin n → Commitment → Commitment → F → Test} {root named h i} (m : (i, true) ∈ (twinsPassed hold root named).evaluate h) : (hold i root (named i).1 (named i).2).evaluate h = true := by
  simp only [twinsPassed, evaluate_mapM, through_evaluate_bind] at m
  obtain ⟨j, -, e⟩ := List.mem_map.1 m; obtain rfl : j = i := congrArg Prod.fst e; exact congrArg Prod.snd e
variable {A : BitCheck (Fin n → Ids)} {variants} {opens : Commitment → P → Test} {hold : Fin n → Commitment → Commitment → F → Test} {ε : ℕ → ℕ → ℝ≥0∞}
/-- A verifier that tests more of the request. -/
theorem gated {A : ArgumentSystem} {e claim} {ε : ℕ → ℝ≥0∞} (test : List Token → List Token → Bool) (k : SoundForWith A e claim ε) :
    SoundForWith { A with verify c p o π := if test p o then A.verify c p o π else .done false } e (fun w p o => test p o ∧ claim w p o) ε := fun m n St a ha b hb => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (k m n St a ha b hb)
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine Bond.ep_bind_le fun x => Bond.ep_bind_le fun y => ep_pure_le fun ⟨yes, no⟩ => ?_
  by_cases t : test y.1 y.2.1 = true
  · exact ⟨by simpa only [if_pos t] using yes, fun ⟨w, u, v⟩ => no ⟨w, u, t, v⟩⟩
  · simp only [if_neg t] at yes; cases yes
end Proof
end KL.Final
