-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test of a listed list is a look-up. -/
import Run.Risen0
import Run.Risen1
import Run.Risen2
import Run.Risen3
namespace Readable.Kernel
open Lean Meta
theorem risen : ∀ l ∈ Lists.quick.all, Lists.Readable.rising.quick l := by_elab do
  let p ← Elab.Term.elabTerm (← `(fun l => Lists.Readable.rising.quick l = true)) none
  (← lists).foldrM (fun (a h : Expr) => do mkAppM ``Iff.mpr #[← mkAppOptM ``List.forall_mem_cons #[none, p, a, (← inferType h).bindingBody!.bindingDomain!.appFn!.appArg!],
    ← mkAppM ``And.intro #[mkConst (a.constName! ++ `ok), h]]) (← mkAppM ``List.forall_mem_nil #[p])
noncomputable def isListed (l : List FormPairs) : Bool := l ∈ Lists.quick.all
set_option Elab.async false in run_meta discard <| (Quick.copy (fun _ => false) `Lists ``isListed).run' {}
end Kernel
noncomputable def rising.quick (l : List FormPairs) : Bool := Bool.rec (Lists.Readable.rising.quick l) true (Lists.Readable.Kernel.isListed.quick l)
theorem rising.quick_eq : rising = rising.quick := by
  funext l; rw [quick, ← Lists.Readable.Kernel.isListed.quick_eq, Lists.Readable.rising.quick_eq]
  cases h : Kernel.isListed l; exacts [rfl, Kernel.risen l (of_decide_eq_true h)]
end Readable
