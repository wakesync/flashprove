-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The programs on descriptions of closed keys. -/
import Top.Decides
namespace Readable
open Statements
variable {r : Room} {files : ℕ → ByteArray} {key : Except String Key}

/-- **The Lean verifier decides as the room's key**, on a valid description that the room describes. -/
theorem verifierDecidesAsTheRoom (pp : SeparatedParameters flashProveChecker flashProveTranslator) (i)
    (yes : r.describes files key (pp.description.raw i).texts) : ∃ K, key = .ok K ∧ ∃ index x y,
      let d := K.decides (r.labels files K) index x y
      pp.published.translated.answerWithSlots i = d ∧ ∀ build log, runVerifierWithSlots pp.description build log i = d := by
  unfold Room.describes at yes; split at yes <;> try cases yes
  simp only [Room.agrees, Bool.and_eq_true] at yes
  exact ⟨_, rfl, @Key.decided _ _ _ (_) pp _ ‹_› yes.1.2 yes.2⟩

/-- **The same for the twin.** -/
theorem verifierComparesAsTheRoom
    (pp : SameWeightsParameters (L := flashProveSameWeightsChecker) flashProveTranslator flashProveSameWeightsTranslator)
    (yes : r.twinDescribes files key (pp.description.raw 0).texts pp.sameWeights.raw.texts) :
    ∃ R ∈ r.root, ∃ K J, (key = .ok K ∧ r.twin R K = .ok J ∧ [J.batch, J.weights.commit, J.safeguard.commit].all r.lists) ∧
      ∃ x, ∀ log C request π opening, let M := π.safeguardCommitment
        runSameWeightsVerifier pp.description pp.sameWeights log M C π request opening =
          if J.compares (r.twinLabels files R K J) C M { request with bits := 0 }
            { π with weights.key := x, safeguard.key := {} } opening
          then if pp.compared = none then 0 else 2 else 1 := by
  unfold Room.twinDescribes at yes; split at yes <;> try cases yes
  simp only [Room.twinAgrees, Option.any_eq_true, Bool.and_eq_true] at yes
  obtain ⟨J, t, ⟨⟨-, lists, plain⟩, named⟩, ok⟩ := yes
  obtain ⟨x, e⟩ := letI := r.mode; Key.compared pp ‹_› ‹_› plain named ok
  exact ⟨_, ‹_›, _, J, ⟨rfl, Top.ok_of t, lists⟩, x, fun _ _ _ _ _ =>
    ((Proved.sameWeightsExecutableIsTheVerifier pp).1 _ _ _ _ _ _ rfl).trans (congrArg (if · = true then _ else _) (e ..))⟩
end Readable
