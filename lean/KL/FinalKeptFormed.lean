-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeptFormed.lean: kits that klv kept and sealed have the form that keys ask. -/
import KL.FinalKeyedSets
import KL.FinalIndexFixed
namespace KL.Final.Sets
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Kept sets)
include kept
theorem Kept.indexesApart (kit room kit' room') : IndexesApart ((sets kit).setup room) ((sets kit').setup room') := by
  obtain ⟨texts, -, apart⟩ := kept
  refine ⟨apart ⟨kit, room, List.mem_append_right _ (List.mem_append_left _ (by simp; exact .inr (.inr rfl)))⟩ ⟨kit', room', List.mem_append_right _ (List.mem_append_left _ (by simp; exact .inr (.inr rfl)))⟩, fun e => ?_⟩
  have each {l l' : List ByteArray} (k : ∀ a ∈ l, ∀ b ∈ l', hexDigest (L a) = hexDigest (L b) → L a = L b) (e : digests l = digests l') : l = l' := by
    simp only [digests, List.map_map, Function.comp_def, Task.spawn] at e
    induction l generalizing l' <;> cases l' <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq] at e ⊢
    rename_i a _ ih b _
    have back := Quick.Run.toByteArray_L
    exact ⟨(back a).symm.trans ((congrArg _ (k a (.head _) b (.head _) (by rw [hexDigest, hexDigest, back, back, e.1]))).trans (back b)), ih (fun x u y v => k x (.tail _ u) y (.tail _ v)) e.2⟩
  exact each (fun a u b v => apart ⟨kit, room, List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem u))⟩ ⟨kit', room', List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem v))⟩) e
/-- **Behind klv keep and klv seal on each room** the kits have the form that keys ask; no other collision is ruled out than in Kept. -/
theorem Kept.formed (sealed : ∀ kit room, ∃ build, ((sets kit).setup room).SealedAs build) : AllFormed sets := fun kit room =>
  ⟨(sealed kit room).choose_spec.formed.1, fun kit' room' e => frameFixesTheRows ⟨(sealed kit room).choose_spec, (sealed kit' room').choose_spec⟩ e (kept.indexesApart ..)⟩
end KL.Final.Sets
