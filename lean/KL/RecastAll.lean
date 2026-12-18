-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RecastAll.lean: several services whose files are written anew, as one. No protocol is named. -/
import KL.Recast
import KL.StarServe
import ThirdParty.Mathlib.Each
noncomputable section
open scoped Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler
theorem DeterministicOracleAlgorithm.evaluate_each (h : Hash) : ∀ {n} {α : Fin n → Type} (f : ∀ i, DeterministicOracleAlgorithm (α i)), (each f).evaluate h = fun i => (f i).evaluate h
  | 0, _, _ => funext finZeroElim
  | _ + 1, _, f => (evaluate_bind ..).trans ((evaluate_bind ..).trans (funext fun i => by rw [evaluate_each h]; cases i using Fin.cases <;> rfl))
theorem DeterministicOracleAlgorithm.each_asks {c} : ∀ {n} {α : Fin n → Type} {f : ∀ i, DeterministicOracleAlgorithm (α i)}, (∀ i, (f i).asExperimentStep.QueryBound c) → (each f).asExperimentStep.QueryBound (n * c)
  | 0, _, _, _ => by rw [Nat.zero_mul]; trivial
  | n + 1, _, _, b => ManyProofsKit.qb_mono (by rw [Nat.succ_mul]; omega)
    (Ride.qb_bind (q := n * c) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (each_asks fun i => b i.succ)) _ _ (b 0))
theorem ServiceView.only_onRequests {n : ℕ} {I : Interface} {M : Fin n → Type} (change : (Σ i, M i) → ClientRequest → ClientRequest) (v : ServiceView (I.all M)) (i) :
    (v.only i).onRequests (fun m => change ⟨i, m⟩) = (v.onRequests change).only i := by
  simp only [only, onRequests, List.map_map, Function.comp_def, List.filterMap_map, List.map_filterMap, ServiceView.mk.injEq, true_and, and_true]
  refine List.filterMap_congr ?_
  rintro ⟨⟨j, m⟩, f⟩ -
  by_cases c : j = i
  · subst c; simp
  · simp [c]
namespace Recast
variable {n : ℕ} {I : Interface} {T M : Fin n → Type} {P F : Type} (R : ∀ i, Recast (I.moded (T i)) (M i) P F) (part : F → I.Part → I.Part)
/-- Each service has its own programs. Parts take their files alike. -/
def all : Recast (I.all T) (Σ i, M i) (Fin n → Commitment × P) F where
  Known := ∀ i, (R i).Known
  start _ p := .each fun i => (R i).start (p i).1 (p i).2
  shows p k i := ((p i).1, (R i).shows (p i).2 (k i))
  mode k m := ⟨m.1, (R m.1).mode (k _) m.2⟩
  back m := ⟨m.1, (R m.1).back m.2⟩
  back_mode _ _ := congrArg (Sigma.mk _) ((R _).back_mode ..)
  file k m := (R m.1).file (k _) m.2
  part := part
variable {R part}
theorem Asks.all {a b} (few : ∀ i, (R i).Asks a b) : (all R part).Asks (n * a) b := ⟨fun _ _ => DeterministicOracleAlgorithm.each_asks fun i => (few i).1 .., fun _ _ => (few _).2 _ _⟩
theorem only_view (same : ∀ i, (R i).part = part) (h : Hash) (u : ServiceView (I.all T)) (i) :
    ServiceView.only (I := I.as Unit P F) (M := M) ((all R part).view h u) i = (R i).view h (u.only i) := by
  have who : ((all R part).view h u).batches.map (·.1.1) = u.batches.map (·.1.1) := List.map_map
  have at' (l : List (Shown (I.all T))) : ∀ t, (l.map (·.1.1))[t]? = some i → ∃ m f, l[t]? = some (⟨i, m⟩, f) ∧
      (l.filterMap fun b => if e : b.1.1 = i then some ((e ▸ b.1.2 : T i), b.2) else none)[((l.map (·.1.1)).take t).count i]? = some (m, f) := by
    induction l with
    | nil => exact fun _ => nofun
    | cons y l ih =>
      obtain ⟨⟨j, m⟩, f⟩ := y
      rintro (_ | t) e
      · cases e; exact ⟨m, f, rfl, by simp⟩
      obtain ⟨m', f', a, b⟩ := ih t e
      refine ⟨m', f', a, ?_⟩
      by_cases c : j = i
      · subst c; simpa using b
      · simpa [c, List.count_cons_of_ne c] using b
  simp only [ServiceView.only, who]
  simp only [view, all, DeterministicOracleAlgorithm.evaluate_each, List.filterMap_map, List.map_filterMap, ServiceView.mk.injEq, true_and, and_true]
  refine ⟨List.filterMap_congr ?_, List.filterMap_congr fun e _ => ?_⟩
  · rintro ⟨⟨j, m⟩, f⟩ -
    by_cases c : j = i
    · subst c; simp [shown]
    · simp [shown, c]
  · by_cases c : (u.batches.map (·.1.1))[e.1]? = some i
    · obtain ⟨m, f, a, b⟩ := at' _ _ c
      simp only [Function.comp, c, if_true, Option.map_some, a, b, Option.bind_some, same]; rfl
    · simp only [Function.comp, c, if_false, Option.map_none]
end Recast
end VerifiableInference
