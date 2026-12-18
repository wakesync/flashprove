-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSlotHand.lean: the service hands each client the report of its own slot, in batches of any size, and there is no bit check. The simulator is told the reports at the slots of the corrupted clients that are served, and no others. -/
import KL.KeyedSlotHide
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference
variable {Report : Type}
/-- The slots of the corrupted clients that get a proof. -/
def servedSlots (told : Option (List Bool × List ℕ)) : List ℕ := told.elim [] fun told => ((told.1.zip told.2).filter (·.1)).map (·.2)
variable {T : ServiceTypes} {G V Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape) (table : VerifiableInference.Table) (budget : LinkBudget)
namespace OwnSlot
open Prob Later Star Function
theorem merged {α : Type} (p : PMF α) (d : α) : ∀ n (P : ℕ → Prop), let μ := (draws (List.replicate n p)).map fun a i => a.getD i d
    μ = μ.bind fun a => μ.map fun b i => if P i then a i else b i
  | 0, _ => by simp [draws, PMF.pure_map]
  | n + 1, P => by
    have ih := merged p d n fun i => P (i + 1)
    intro μ
    have e : μ = p.bind fun x => ((draws (List.replicate n p)).map fun a i => a.getD i d).map fun f i => Nat.rec x (fun i _ => f i) i := by
      simp only [μ, List.replicate_succ, draws, PMF.map_bind, PMF.map_comp]
      exact congrArg _ (funext fun x => congrArg (PMF.map · _) (funext₂ fun _ i => by cases i <;> rfl))
    dsimp only at ih; generalize PMF.map _ (draws _) = ν at e ih
    have cut (x y : α) (a b : ℕ → α) : (fun i => if P i then (Nat.rec x (fun i _ => a i) i : α) else Nat.rec y (fun i _ => b i) i) = fun i => Nat.rec (if P 0 then x else y) (fun i _ => if P (i + 1) then a i else b i) i :=
      funext fun i => by cases i <;> rfl
    rw [e]; conv_lhs => rw [ih]
    simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, cut]
    by_cases z : P 0 <;> simp only [z, if_true, if_false, PMF.bind_const]
    exact PMF.bind_comm ..
theorem seated {α : Type} {n r p} {s : Fin n} : ∀ {l : List ℕ} {R : List α} {P : List Bool}, l.Pairwise (· ≤ ·) → ((r, p), s) ∈ (R.zip P).zip (l.filterMap fun slot => if h : slot < n then some ⟨slot, h⟩ else none) → (p, s.1) ∈ P.zip l
  | [], _, _, _, m | _ :: _, [], _, _, m | _ :: _, _ :: _, [], _, m => by simp at m
  | x :: l, _ :: _, _ :: _, up, m => by
    by_cases c : x < n
    · rw [List.filterMap_cons_some (dif_pos c)] at m
      obtain ⟨⟩ | ⟨_, m⟩ := m; exacts [.head _, .tail _ (seated up.of_cons m)]
    · obtain ⟨y, a, e⟩ := List.mem_filterMap.1 (List.of_mem_zip m).2
      rw [dif_neg fun lt => c ((List.mem_cons.1 a).elim (· ▸ lt) fun a => (List.rel_of_pairwise_cons up a).trans_lt lt)] at e; cases e
end OwnSlot
end FlashProve.Compiler
