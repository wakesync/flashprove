-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsSaysAll.lean: card 13 with links, shared slots, many proofs and G = 0. -/
import KL.CardsSays
import KL.CardsThinPacked
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends Cards Cards.Thin FlashProve VerifiableInference MeasureTheory
theorem one_imp {A e c c' ε} (s : SoundForWith A e c ε) (k : ∀ w p o, c w p o → c' w p o) : SoundForWith A e c' ε := fun a b d f g i j => by
  refine le_trans (lintegral_mono fun _ => ?_) (s a b d f g i j); exact measure_mono fun _ x => ⟨x.1, fun ⟨w, u, v⟩ => x.2 ⟨w, u, k _ _ _ v⟩⟩
theorem many_imp {A e c c' vs ε} (s : SoundAdaptiveAtEachWith A e c vs ε) (k : ∀ w p o, c w p o → c' w p o) : SoundAdaptiveAtEachWith A e c' vs ε := fun a b n d f g i j => by
  refine le_trans (lintegral_mono fun _ => ?_) (s a b n d f g i j); exact measure_mono fun _ ⟨p, o, m, x⟩ => ⟨p, o, m, fun ⟨w, u, v⟩ => x ⟨w, u, k _ _ _ v⟩⟩
section
variable {N W G : Type} {A : BitCheck N} {e : _ → _ → Option W} {e' : _ → _ → Option G} {c c' : W → G → List Token → List Token → A.Reading → Prop}
theorem read_imp {ε} (s : VerdictsSound A e e' c ε) (k : ∀ w g p o r, c w g p o r → c' w g p o r) : VerdictsSound A e e' c' ε := fun a b d f g i j => by
  refine le_trans (lintegral_mono fun _ => ?_) (s a b d f g i j); exact measure_mono fun _ ⟨x, r, m, n⟩ => ⟨x, r, m, fun ⟨w, u, s, v, y⟩ => n ⟨w, u, s, v, k _ _ _ _ _ y⟩⟩
theorem reads_imp {vs ε} (s : VerdictsSoundAdaptiveAtEach A vs e e' c ε) (k : ∀ w g p o r, c w g p o r → c' w g p o r) : VerdictsSoundAdaptiveAtEach A vs e e' c' ε := fun a b n d f g i j => by
  refine le_trans (lintegral_mono fun _ => ?_) (s a b n d f g i j); exact measure_mono fun _ ⟨_, _, _, _, _, _, _, x, y, r, m, n⟩ => ⟨_, _, _, _, _, _, _, x, y, r, m, fun ⟨w, u, s, v, z⟩ => n ⟨w, u, s, v, k _ _ _ _ _ z⟩⟩
end
variable (T : Papers) (L : Setup) (whole : String)
/-- An admitted program gives the score, and the verdict on a request that fits the rows. -/
def Gave (w : List ℕ → ZMod HashCore.F128.p128) (prompt reply : List Token) : Prop := Holds T L whole w fun Scores _ _ => Scores (request prompt reply)
def Judged (w s : List ℕ → ZMod HashCore.F128.p128) (prompt reply : List Token) (verdict : ℕ) : Prop :=
  Holds T L whole w fun _ m E => Short E (request prompt reply) → Told (guards E) m (guardNumbers E (L.at .guard w s)) (request prompt reply) verdict
end KL.Says
