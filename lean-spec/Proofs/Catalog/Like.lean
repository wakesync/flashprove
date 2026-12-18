-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Catalog.Among
import Proofs.Earlier.BatchNames
import Proofs.Games.Soundness
import Proofs.Judges.Reduce

/-! A game of the page is hard if a game of the implementation is, whose replies give the page's. -/

noncomputable section
open scoped ENNReal
namespace Proofs.Among
open Statements Proofs.Games
open VerifiableInference (DeterministicOracleAlgorithm)
variable {G : Game} {Sent Seen : Type}

theorem pure_le {α β : Type} {a : α} {b : β} {s : Set α} {t : Set β} (le : a ∈ s → b ∈ t) : (PMF.pure a).toOuterMeasure s ≤ (PMF.pure b).toOuterMeasure t := by
  classical
  simp only [PMF.toOuterMeasure_pure_apply]; split
  exacts [(if_pos (le ‹_›)).ge, bot_le]

/-- The implementation's answers give the game's replies, and a win of the game is one of the implementation's. -/
def Like (G : Game) (answer : G.Commitments → Sent → DeterministicOracleAlgorithm Seen) (Lost : G.Commitments → Trace → List (Sent × Seen) → Prop) : Prop :=
  ∃ (f : G.Message → Sent) (g : G.Message → Seen → G.Reply), (∀ h c x, (G.replyTo c x).evaluate h = g x ((answer c (f x)).evaluate h)) ∧
    ∀ h c log (l : List G.Message), G.Wins c log (l.map fun x => (x, (G.replyTo c x).evaluate h)) →
      Lost c log (l.map fun x => (f x, (answer c (f x)).evaluate h))

variable {answer : G.Commitments → Sent → DeterministicOracleAlgorithm Seen}

theorem Like.src {Lost ε} (like : Like G answer Lost) (src : SrcHard answer Lost ε) : G.Hard ε := by
  obtain ⟨f, g, same, le⟩ := like
  intro n n' k State committer adversary bc ba
  refine le_trans (prob_le_src fun h => ?_) (src n n' k State committer.toSrc (by simpa) (fun s => toParty (translate f g (adversary s))) fun s => (bound_toParty ..).2 (bound_translate _ _ (ba s)))
  simp only [src_bind_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc, run_party]
  refine outer_bind_le _ fun a => ?_
  rw [play_translate h (f := f) (reply := fun x => (G.replyTo a.1.1 x).evaluate h) (reply' := fun m => (answer a.1.1 m).evaluate h) (same h _)]
  simp only [PMF.bind_map]
  exact outer_bind_le _ fun l => pure_le fun won => (congrArg (Lost a.1.1 a.2) List.map_map).mpr (le h _ _ l won)

theorem Like.hard {Bad : G.Commitments → Trace → Sent → Seen → Prop} {ε} (like : Like G answer fun c log l => ∃ y ∈ l, Bad c log y.1 y.2)
    (rare : RareMany (fun h c x => (answer c x).evaluate h) (fun h c log x => Bad c log x ((answer c x).evaluate h)) ε) : G.Hard ε := by
  obtain ⟨f, g, same, le⟩ := like
  intro n n' k State committer adversary bc ba
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (rare.mono (reply := fun h c x => (G.replyTo c x).evaluate h)
    (bad := fun h c log x => Bad c log (f x) ((answer c (f x)).evaluate h)) f g same (fun _ _ _ _ => id) n n' k State committer bc adversary ba)
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.bind_map]
  refine outer_bind_le _ fun a => outer_bind_le _ fun l => pure_le fun won => ?_
  obtain ⟨_, mem, bad⟩ := le h _ _ l won
  obtain ⟨x, sent, rfl⟩ := List.mem_map.1 mem
  exact ⟨x, sent, bad⟩

theorem hard_of_rare {bad ε} (rare : RareMany (fun h c x => (G.replyTo c x).evaluate h) bad ε)
    (le : ∀ h c log (l : List G.Message), G.Wins c log (l.map fun x => (x, (G.replyTo c x).evaluate h)) → ∃ x ∈ l, bad h c log x) : G.Hard ε := by
  intro n n' k State committer adversary bc ba
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (rare n n' k State committer bc adversary ba)
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.bind_map]
  exact outer_bind_le _ fun a => outer_bind_le _ fun l => pure_le (le h _ _ l)

theorem mem_marked {α : Type} {l : List (α × Bool)} {x} : x ∈ marked l ↔ (x, true) ∈ l := by simp [marked]

theorem rare_replies {S : VerifiableInference.ArgumentSystem} {e claim variants ε} (src : VerifiableInference.SoundAdaptiveAtEachWith S e claim variants ε) :
    let answer c (x : _ × _ × S.Proof) := VerifiableInference.checkEach (S.verify c · x.2.1 x.2.2) (variants x.1)
    RareMany (fun h c x => (answer c x).evaluate h) (fun h c log x => KL.Visit.Replies S e claim c log x ((answer c x).evaluate h)) ε := by
  refine (src_soundAdaptive_iff_rare.1 src).mono id (fun x l => (variants x.1).zip l) (fun h c x => ?_) ?_
  · exact (evaluate_checkEach ..).trans (List.map_prod_left_eq_zip)
  · rintro h c log x ⟨p, mem, no⟩
    rw [evaluate_checkEach] at mem
    obtain ⟨_, i, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, yes⟩ := Prod.mk.inj e
    exact ⟨_, i, yes, no⟩

theorem rare_readings {An W S : Type} {A : VerifiableInference.BitCheck An} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right variants ε}
    (src : VerifiableInference.VerdictsSoundAdaptiveAtEach A variants e e' right ε) :
    RareMany (fun h c x => (A.answer variants c x).evaluate h) (fun h c log x => KL.Visit.Readings A e e' right c log x ((A.answer variants c x).evaluate h)) ε := by
  have eq (h c x) : (A.answer variants c x).evaluate h = ((variants x.1).map fun p => (p, (A.check c p x.2.1 x.2.2.1).evaluate h),
      (A.read c (A.shared x.2.2.1) x.2.2.2).evaluate h) := by
    simp only [VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach]
  refine (src_verdictsAdaptive_iff_rare.1 src).mono id (fun _ => id) eq fun h c log x => ?_
  rw [eq]
  rintro ⟨p, mem, no⟩
  obtain ⟨_, i, e⟩ := List.mem_map.1 mem
  obtain ⟨rfl, yes⟩ := Prod.mk.inj e
  exact ⟨_, i, yes, no⟩

theorem run_log_map {α β : Type} (h : Hash) (f : α → β) (a : RandomizedAlgorithm α) :
    (f <$> a).withTrace.run h = (a.withTrace.run h).map fun x => (f x.1, x.2) := by
  rw [Judges.log_map, RandomizedAlgorithm.run_map]; rfl

theorem hard_comap {C : Type} {ε} (k : G.Hard ε) (φ : C → G.Commitments) : Game.Hard { G with Commitments := C, replyTo c := G.replyTo (φ c), Wins c := G.Wins (φ c) } ε :=
  fun n n' c State committer adversary bc ba => by
    refine le_of_eq_of_le ?_ (k n n' c State ((fun x => (φ x.1, x.2)) <$> committer) adversary ((queryBound_map ..).2 bc) ba)
    simp only [Prob, RandomizedAlgorithm.run_bind, run_log_map, PMF.bind_map, Function.comp_def]

/-- The implementation tells one more thing, which is nothing. -/
def told (G : Game) : Game := { G with Commitments := G.Commitments × Unit, replyTo c := G.replyTo c.1, Wins c := G.Wins c.1 }

theorem told_hard {ε} (k : (told G).Hard ε) : G.Hard ε := hard_comap k (·, ())

theorem prob_each {ρ : Type} {m} {a : RandomizedAlgorithm ρ} {F : ρ → Fin (m + 1) → Prop} {B}
    (each : ∀ i, Prob a {x | F x i} ≤ B) : Prob a {x | ∃ i, F x i} ≤ (m + 1) * B := by
  rw [← prob_toSrc]
  have cover (g : VerifiableInference.RandomizedOracleAlgorithm ρ) : VerifiableInference.Prob g {x | ∃ i, F x i} ≤ ∑ i, VerifiableInference.Prob g {x | F x i} := by
    unfold VerifiableInference.Prob; rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => FlashProve.Proof.measurable_run _ _]
    exact MeasureTheory.lintegral_mono fun h => ((PMF.toOuterMeasure _).mono fun x i => Set.mem_iUnion.2 i).trans (MeasureTheory.measure_iUnion_fintype_le ..)
  refine (cover _).trans ?_
  simp only [prob_toSrc]
  exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => each i).trans_eq (by simp)

theorem hard_union {m ε} {W : Fin (m + 1) → _} (each : ∀ j, Game.Hard { G with Wins := W j } ε) (le : ∀ c Q l, G.Wins c Q l → ∃ j, W j c Q l) :
    G.Hard fun n k => (m + 1) * ε n k := fun n n' k State committer adversary bc ba => by
  let a : RandomizedAlgorithm (G.Commitments × Trace × List (G.Message × G.Reply)) := do
    let ((C, state), Q) ← committer.withTrace
    pure (C, Q, ← (adversary state).run (G.replyTo C))
  refine le_trans ?_ (prob_each (a := a) (F := fun x j => W j x.1 x.2.1 x.2.2) fun j => le_trans ?_ (each j n n' k State committer adversary bc ba)) <;>
    refine MeasureTheory.lintegral_mono fun h => ?_ <;> simp only [a, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  exacts [outer_bind_le _ fun _ => outer_bind_le _ fun _ => pure_le (le _ _ _), outer_bind_le _ fun _ => outer_bind_le _ fun _ => pure_le id]

end Proofs.Among
