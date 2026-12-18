-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalEvery.lean: settings for long requests change nothing on the first chunk. -/
import KL.FinalMore
import KL.FinalLong
import KL.EveryEnds
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
namespace Proof
variable {S : Ten.Settings}
theorem ten_function {setup : Setup} (k : setup.layout.lineup.core = .ten S) (weights : setup.Weights) : ∃ B q, weights.function.map (fun P => (P.logits, P.sampler weights.tensors)) =
    [((Model.ofTen S).at B q).logits][setup.layout.branch weights.1]?.map fun f => (f, .plain S.dims.tokens (f weights.tensors)) := by
  have a := Lineup.core_members (three := setup.layout.laid.length == 3) (B := unshared setup.schedules setup.layout) (q := setup.schedules.terms.toManner) (U' := .ten S) k fun x => (x.2.2.1.1, x.2.1)
  refine ⟨unshared setup.schedules setup.layout, setup.schedules.terms.toManner, ?_⟩
  rw [Option.map_congr (g := (fun x : (Spec.Tensors → List ℕ → Row) × ℕ => (x.1, Sampler.plain x.2 (x.1 weights.tensors))) ∘ fun P => (P.logits, P.ends.vocabulary)) fun P m => congrArg (P.logits, ·) (oneRace weights m), ← Option.map_map, PublicFiles.Weights.function, ← List.getElem?_map]
  rw [show List.map _ setup.functions = _ from a]; cases setup.layout.branch weights.1 <;> rfl
end Proof
/-- **One function.** A setup whose settings also serve long requests, in short rooms or on all cards, and one without these further settings: on the same tensors and on the rows with the first warmth (at offset 1 all of the first chunk but its last) they have the same logits, tokens and valid outputs. -/
theorem firstChunkIsShort (setup other : Setup) (S : Ten.Settings) (long : setup.layout.lineup.core = .ten S) (short : other.layout.lineup = .ten { S with longer := none }) (even : S.even) (rows) (early : S.early (rows + 1))
    (weights : setup.Weights) (weights' : other.Weights) (sameBranch : setup.layout.branch weights.1 = other.layout.branch weights'.1) (same : weights.tensors = weights'.tensors) :
    (∀ tokens, tokens.length ≤ rows + 1 → weights.function.map (·.logits weights.tensors tokens) = weights'.function.map (·.logits weights'.tensors tokens)) ∧
    (∀ words, words.length ≤ 9 + (rows + 1) → setup.nextToken weights words = other.nextToken weights' words) ∧
    ∀ prompt output, (request prompt output).length ≤ rows + 2 → setup.WellFormed prompt output ∧ other.WellFormed prompt output → (setup.ValidOutput weights prompt output ↔ other.ValidOutput weights' prompt output) := by
  obtain ⟨B, q, a⟩ := Proof.ten_function long weights; obtain ⟨B', q', b⟩ := Proof.ten_function (S := { S with longer := none }) (by rw [short]; rfl) weights'
  have e (l : List ℕ) (few) := Model.flat_logits even early (B := B) (B' := B') (q := q) (q' := q') (w := weights'.tensors) (l := l) few
  unfold PublicFiles.nextToken PublicFiles.ValidOutput Player.sampled
  rw [sameBranch, same] at *
  generalize weights.function = P, weights'.function = P', other.layout.branch weights'.1 = n, ((Model.ofTen S).at B q).logits = f, ((Model.ofTen { S with longer := none }).at B' q').logits = f' at a b e ⊢
  obtain _ | n := n; swap
  · cases P <;> cases P' <;> simp_all
  replace a : P.map _ = some _ := a; replace b : P'.map _ = some _ := b
  obtain ⟨Q, e₁, a₁⟩ := Option.map_eq_some_iff.1 a; obtain ⟨Q', e₂, b₁⟩ := Option.map_eq_some_iff.1 b; cases e₁; cases e₂
  obtain ⟨a, a'⟩ := Prod.mk.inj a₁; obtain ⟨b, b'⟩ := Prod.mk.inj b₁
  simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', a, b, a', b']
  refine ⟨e, fun words few => by simp only [Sampler.plain]; rw [e _ (by simp [request]; omega)], fun p o few fit => and_congr (iff_of_true fit.1 fit.2) ?_⟩
  have g (t) (m : t ≤ rows) : (request p o).gaps (.plain S.dims.tokens (f weights'.tensors)) t = (request p o).gaps (.plain S.dims.tokens (f' weights'.tensors)) t := by
    simp only [Request.gaps, Sampler.plain]; rw [e _ (by simp; omega)]
  have j (t) (m : t ∈ (request p o).judged) := g t (by have := (Finset.mem_Ico.1 m).2; omega)
  unfold Request.ScoredBy; rw [Finset.sum_congr rfl fun t m => by rw [j t m], Finset.filter_congr fun t m => by rw [j t m], g _ (by omega)]
/-- The check of a setup on all cards gives the first premise. -/
theorem spreadEven (setup : Setup) {S P n} (e : setup.layout.lineup = .every S P n) : S.1.even := by
  have h := (Proof.whole setup (by rw [e]; rfl)).1; rw [e] at h
  obtain ⟨G, -, k⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2
  exact (of_decide_eq_true k).2.2.2.2
end KL.Final
