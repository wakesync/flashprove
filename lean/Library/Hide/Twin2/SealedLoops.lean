-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedLoops.lean: loops of programs with commitments under the run with labels, their draws gathered in one law of functions (Hide/Twin2/Salts.draws).
Generic.
-/
import Hide.Twin2.SealedRuns
import Hide.Twin2.Salts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {ι S α β γ : Type}

theorem map_update_off {δ : Type} {a : α} {l : List α} (off : a ∉ l) (σ : α → γ) (x : γ) (F : α → γ → δ) :
    (l.map fun b => F b (Function.update σ a x b)) = l.map fun b => F b (σ b) :=
  List.map_congr_left fun b hb => by rw [Function.update_of_ne (fun e : b = a => off (e ▸ hb))]

theorem flatMap_update_off {δ : Type} {a : α} {l : List α} (off : a ∉ l) (σ : α → γ) (x : γ) (F : α → γ → List δ) :
    (l.flatMap fun b => F b (Function.update σ a x b)) = l.flatMap fun b => F b (σ b) := by
  simp only [List.flatMap, map_update_off off σ x F]

/-- A loop of which some turns draw, open and add entries, and the others do nothing: one draw for each turn, made or not. -/
theorem idealF_each_draws [Fintype S] [Nonempty S] [Inhabited γ] {f : α → G ι S β} {q : PMF γ} {fits : α → Prop} {g : α → γ → β} {d : β} {e : α → γ → Entries} :
    ∀ (l : List α) (T : Ans), l.Nodup → (∀ a ∈ l, ∀ T, fits a → idealF (f a) T = q.map fun s => (g a s, add T (e a s))) →
      (∀ a ∈ l, ∀ T, ¬ fits a → idealF (f a) T = PMF.pure (d, T)) →
      idealF (eachG f l) T = (draws q l).map fun σ =>
        (l.map fun a => if fits a then g a (σ a) else d, add T (l.flatMap fun a => if fits a then e a (σ a) else []))
  | [], T, _, _, _ => by simp only [eachG, draws, idealF, PMF.pure_map]; rfl
  | a :: l, T, nd, yes, no => by
    have nd := List.nodup_cons.1 nd
    have ih := fun T => idealF_each_draws l T nd.2 (fun b hb => yes b (List.mem_cons_of_mem _ hb)) fun b hb => no b (List.mem_cons_of_mem _ hb)
    simp only [draws, PMF.map_bind, PMF.map_comp, Function.comp_def, List.map_cons, List.flatMap_cons, Function.update_self,
      map_update_off nd.1 _ _ (fun b s => if fits b then g b s else d), flatMap_update_off nd.1 _ _ (fun b s => if fits b then e b s else [])]
    by_cases h : fits a
    · simp only [eachG, idealF_bind, yes a List.mem_cons_self T h, ih, PMF.bind_map, Function.comp_def, idealF, add_append, h, if_true]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun σ => ?_)
      exact PMF.bind_pure_comp _ _
    · simp only [eachG, idealF_bind, no a List.mem_cons_self T h, ih, PMF.bind_map, Function.comp_def, idealF, h, if_false, PMF.pure_bind, List.nil_append]
      refine (PMF.bind_pure_comp _ _).symm.trans (congrArg _ (funext fun σ => ?_))
      exact (PMF.map_const _ _).symm

/-- A loop whose programs leave the table, at the members of the list. -/
theorem idealF_each_mem [Fintype S] [Nonempty S] {f : α → G ι S β} {p : α → PMF β} : ∀ (l : List α) (T : Ans), (∀ a ∈ l, ∀ T, idealF (f a) T = (p a).map (·, T)) →
    idealF (eachG f l) T = (eachP p l).map (·, T)
  | [], T, _ => by simp only [eachG, eachP, idealF, PMF.pure_map]
  | a :: l, T, h => by
    simp only [eachG, eachP, idealF_bind, h a List.mem_cons_self, idealF_each_mem l _ fun b hb => h b (List.mem_cons_of_mem _ hb), PMF.bind_map, PMF.map_bind,
      Function.comp_def, idealF, PMF.pure_map]

end FlashProve.Compiler.Twin2.Seals
