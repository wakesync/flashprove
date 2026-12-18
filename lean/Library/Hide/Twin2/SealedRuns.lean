-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedRuns.lean: how the two runs of Hide/Twin2/Sealed run the pieces of Hide/Twin2/SealedBatch: oracle algorithms, loops, commitments and openings at an index.
Generic lemmas.
-/
import Hide.Twin2.SealedBatch
import Hide.Twin2.Lazy

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {ι S α β γ : Type}

/-- One law after another, over a list. -/
def eachP (p : α → PMF β) : List α → PMF (List β)
  | [] => PMF.pure []
  | a :: l => (p a).bind fun b => (eachP p l).bind fun bs => PMF.pure (b :: bs)

theorem prog_eq (T : Ans) (x : BitString) (l : Digest) : G.prog T x l = Table.program T (x, l) := by
  funext y
  unfold G.prog Table.program
  by_cases h : T x = none
  · by_cases e : y = x
    · subst e; simp [h]
    · simp [h, e]
  · by_cases e : y = x
    · subst e
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h
      simp [hd]
    · simp [h, e]

section label
variable [Fintype S] [Nonempty S]

theorem idealF_emb : ∀ (a : ROA α) (T : Ans), idealF (G.emb a : G ι S α) T = tabled a T
  | .done _, _ => rfl
  | .query x k, T => by
    show (askL T x).bind _ = (Table.answer T x).bind _
    rw [AtStart.answer_eq]
    exact congrArg _ (funext fun z => idealF_emb (k z.1) z.2)
  | .sample b k, T => by
    show (unif _).bind _ = (PMF.uniformOfFintype _).bind _
    exact congrArg _ (funext fun d => idealF_emb (k d) T)

end label

theorem idealF_com (i : ι) (x : Salt → BitString) (T : Ans) : idealF (comAt (some i) x) T = (unif Digest).map (·, T) := by
  show (unif Digest).bind _ = _
  exact PMF.bind_pure_comp _ _

theorem idealF_opn (i : ι) (x : Salt → BitString) (l : Digest) (T : Ans) :
    idealF (opnAt (some i) x l) T = (unif Salt).map fun s => (s, add T [(x s, l)]) := by
  show (unif Salt).bind _ = _
  simp only [idealF, prog_eq]
  exact PMF.bind_pure_comp _ _

end FlashProve.Compiler.Twin2.Seals
