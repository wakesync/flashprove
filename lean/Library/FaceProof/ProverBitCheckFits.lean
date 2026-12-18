-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ProverBitCheckFits.lean: a lemma on lookup and mapM.
-/
import Face.Final.CompiledService
import FaceProof.FinalCards
import FaceProof.ProverGeneral

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section

namespace FlashProve.Final.Proof
open VerifiableInference HashCore HashCore.Sh

theorem lookup_of_mapM {α : Type} {n : ℕ} {read : ℕ → Option α} {good : ℕ → α → Prop} (all : ∀ slot < n, ∃ a ∈ read slot, good slot a)
    {slot : ℕ} (low : slot < n) :
    ∃ a ∈ ((List.range n).mapM fun slot => (read slot).map (slot, ·)).bind (·.lookup slot), good slot a := by
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < n) → ∃ pairs, (l.mapM fun slot => (read slot).map (slot, ·)) = some pairs ∧
      (slot ∈ l → pairs.lookup slot = read slot) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl, fun m => nomatch m⟩
    | cons i l ih =>
      intro below
      obtain ⟨pairs, e, found⟩ := ih fun j m => below j (List.mem_cons_of_mem _ m)
      obtain ⟨a, ea, -⟩ := all i (below i List.mem_cons_self)
      have ea : read i = some a := ea
      refine ⟨(i, a) :: pairs, by simp [List.mapM_cons, e, ea], fun m => ?_⟩
      by_cases same : slot = i
      · subst same; simp [ea]
      · have : (slot == i) = false := by simpa using same
        rw [List.lookup_cons, this]
        exact found ((List.mem_cons.1 m).resolve_left same)
  obtain ⟨pairs, e, found⟩ := key (List.range n) fun _ => List.mem_range.1
  rw [e, Option.bind_some, found (List.mem_range.2 low)]
  exact all slot low

end FlashProve.Final.Proof
