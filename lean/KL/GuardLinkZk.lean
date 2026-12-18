-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardLinkZk.lean: with a safeguard, the compiled files with links are zero knowledge. -/
import KL.GuardLink
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical

theorem writes_links {N : Type} {replace : Bytes → Held N → Held N} {trees leaves : ℕ} {a b : Held N} (two : 2 ≤ trees ∧ 2 ≤ leaves)
    (within : ∀ held ∈ [a, b], held.anchor.2.1.leaves ≤ leaves ∧ (∀ copy, (held.copy copy).2.1.leaves ≤ leaves) ∧ held.copies < trees ∧ ∃ shapes, FitTable shapes trees leaves ∧ (held.attempts false).2.Sends shapes)
    (resalts : Held.Resalts replace) (keeps : ∀ salt held, (replace salt held).anchor = held.anchor ∧ (replace salt held).sealed = held.sealed) (s i) :
    WritesSalt trees leaves 32 32 (fun s' => [a, b].zipIdx.map fun held => held.1.salted fun index => mergeBoth s s' (4 * held.2 + index.1, index.2)) fun salt list => list.modify i (replace salt) := by
  have ext {a b : Held N} (h1 : a.anchor = b.anchor) (h2 : a.sealed = b.sealed) (h3 : a.copy = b.copy) (h4 : a.copies = b.copies) (h5 : a.attempts = b.attempts) : a = b := by
    cases a; cases b; simp_all
  rcases writes_list two resalts (by simp) within i with ⟨group, g, tree, t, place, p, long, same⟩ | same
  · by_cases zero : group % 4 = 0
    · refine .inr fun s' salt => List.ext_getElem (by simp) fun j _ _ => ?_
      have e := same (mergeBoth s s') salt
      have rest (held : Held N) {u v : Salts} (same : ∀ n, 0 < n → n < 4 → ∀ r, u (n, r) = v (n, r)) :
          (held.salted u).copy = (held.salted v).copy ∧ (held.salted u).copies = (held.salted v).copies ∧ (held.salted u).attempts = (held.salted v).attempts :=
        ⟨by simp [Held.salted, same], rfl, funext fun second => by cases second <;> simp [Held.salted, Attempts.salted, same]⟩
      refine ext ?_ ?_ ?_ ?_ ?_
      · rw [List.getElem_modify]; split; exacts [(keeps _ _).1, rfl]
      · rw [List.getElem_modify]; split; exacts [(keeps _ _).2, rfl]
      all_goals simp only [← e, List.getElem_map]
      all_goals have far k n (_ : 0 < n) (_ : n < 4) r : update (mergeBoth s s') (group, tree, place) salt (4 * k + n, r) = mergeBoth s s' (4 * k + n, r) :=
        update_of_ne (ne_of_apply_ne Prod.fst (by dsimp only; omega)) _ _
      exacts [(rest _ (far _)).1, rfl, (rest _ (far _)).2.2]
    · refine .inl ⟨group, g, tree, t, place, p, long, fun s' salt => .trans ?_ (same _ salt)⟩
      have := mergeBoth_update s s' (group, tree, place) (s (group, tree, place)) salt
      rw [update_eq_self, if_neg zero] at this
      simp only [this]
  · exact .inr fun s' salt => same _ salt

namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode) (trees number : ℕ) {ε : ℝ≥0∞}
abbrev linkTypes : ServiceTypes := { S.dressedTypes H with Randomness := (S.Both H × Salts) × S.Both H × Salts }

/-- The answer in the seal, and the columns of the word, as the files of the setup show them. -/
def simulateLinks (coins : ℕ → Iop.SetupCoins) (known : List (Offline ℕ)) : PMF (List (Iop.Offline ℕ)) :=
  (S.atLink.model.simulateLink L.model.view H.size (coins 0) (System.answerIn known) (System.tableIn known)).bind fun a =>
    (S.atLink.safe.simulateLink L.guard.view H.guard.size (coins 1) (System.answerIn known.tail) (System.tableIn known.tail)).map (a ++ ·)
variable {S H W L} [S.Fed] (yes : S.passes) (small : 0 < S.slots) (plans : H.passes S.toPair) (links : L.passes S.toPair H) (one : S.Settled) (total : S.Meets H W)

variable (S H) in
/-- The error after so many turns and queries. -/
def linkError (ε : ℝ≥0∞) (budget : LinkBudget) (turns queries : ℕ) : ℝ≥0∞ :=
  hidingErrorWithLinks ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) 1 budget turns queries
end Guarded
end KL
