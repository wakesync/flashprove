-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BareFamily.lean: card 18 where each proof names its mode and may bring links. -/
import KL.BareSides
import KL.CardsBare
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
def idleFamily {Mode Name Proof : Type} (L : Iop.FamilyLayout Mode Name Proof) : Iop.FamilyLayout Mode Name Proof :=
  { L with model := idleScheme L.model, safeguard := idleScheme L.safeguard, batch := fun m => { L.batch m with online := fun o => idle ((L.batch m).online o) } }
/-- The largest sum of each kind of file, with no work credited. -/
def Pair.bareCharge (S : Pair) : FileKind → ℚ≥0 := let most (f : Bool → ℚ≥0) := max (f false) (f true); fun
  | .sample => S.sample | .offline => most (S.bareOnce false false · |>.sum) | .link => most (S.bareOnce false true · |>.sum) | .safeguardOffline => most (S.bareOnce true false · |>.sum)
  | .safeguardLink => most (S.bareOnce true true · |>.sum) | .online => most fun c => ((S.dues c).map (·.2)).sum
theorem Pair.le_bareCharge (S : Pair) (b) : up ((S.dues b).map (·.2)).sum ≤ up (S.bareCharge .online) := by
  simp only [bareCharge]; cases b; exacts [up_mono (le_max_left _ _), up_mono (le_max_right _ _)]
theorem Pair.bareCharge_le {S : Pair} {round total more} (b : S.Unworked round total) (l : ∀ a b, S.sample + (S.bareOnce false true a).sum + (S.sample + (S.bareOnce true true b).sum) ≤ more) (links) :
    checkCharge (up <| S.bareCharge ·) links ≤ up (total + more) := by
  have top (f : Bool → ℚ≥0) : ∃ a, max (f false) (f true) = f a := (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨u, hu⟩ := top (S.bareOnce false false · |>.sum); obtain ⟨v, hv⟩ := top (S.bareOnce true false · |>.sum); obtain ⟨w, hw⟩ := top fun c => ((S.dues c).map (·.2)).sum
  obtain ⟨x, hx⟩ := top (S.bareOnce false true · |>.sum); obtain ⟨y, hy⟩ := top (S.bareOnce true true · |>.sum)
  refine le_trans ?_ (up_mono (add_le_add (b.2 u v w) (l x y)))
  simp only [checkCharge, bareCharge, hu, hv, hw, hx, hy, up_add]
  gcongr <;> split <;> simp
namespace Guarded
variable {p : ℕ} [Big p] {S : Guarded p} {round total round' total' : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : S.Vouched round total) (apart : Injective S.describe) (mode : S.Mode) (b : S.Unworked round' total')
include c apart mode b
theorem Vouched.allBare : Iop.Family.Regular (T := S.kinds T proof) S.strings (idleFamily S.spun) S.allOdds (up round') (up strung) (up <| S.bareCharge ·) 1 := by
  have r := c.allRegular T proof apart mode
  have m (l o) : (idleScheme S.model.schemeLayout).credit S.chances.model l o = (S.bareOnce false l (Iop.isSecond o)).map up := credit_idle ..
  have m' (l o) : (idleScheme S.guardLayout).credit S.chances.safeguard l o = (S.bareOnce true l (Iop.isSecond o)).map up := credit_idle ..
  have m'' (o) : (idle (S.batchLayout (Iop.isSecond o))).credit (S.chances.online o) = ((S.dues (Iop.isSecond o)).map (·.2)).map up := credit_idle ..
  refine ⟨r.pieces, ?_, ?_, fun m => ?_, r.string, ⟨le_rfl, up_mono b.1.1⟩, fun o => ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩, ?_, r.words, r.label, r.labels, r.apart⟩
  · exact (c.regularBare T proof mode b).model
  · exact (c.regularBare T proof mode b).safeguard
  · exact (c.regularBare T proof m b).online
  · exact ((congrArg List.sum (m false o)).trans (up_sum _)).trans_le (le_most (fun b => (S.bareOnce false false b).sum) _)
  · exact ((congrArg List.sum (m true o)).trans (up_sum _)).trans_le (le_most (fun b => (S.bareOnce false true b).sum) _)
  · exact ((congrArg List.sum (m' false o)).trans (up_sum _)).trans_le (le_most (fun b => (S.bareOnce true false b).sum) _)
  · exact ((congrArg List.sum (m' true o)).trans (up_sum _)).trans_le (le_most (fun b => (S.bareOnce true true b).sum) _)
  · exact ((congrArg List.sum (m'' o)).trans (up_sum _)).trans_le (S.toPair.le_bareCharge _)
  · exact ⟨fun _ => [16 * volume S.maskShape], fun _ => le_rfl, fun _ _ => ⟨16 * volume S.maskShape, fun _ _ _ _ => Iop.Proof.enforces_all (Name := ℕ) (fun _ => rfl) _ _ _, fun _ _ _ _ _ => List.mem_cons_self⟩⟩
end Guarded
end KL
