-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceKitsMore
import Proofs.Goals.Judges
import Proofs.Iop.ForMany
import Proofs.Judges.Meaning
import Proofs.Judges.Protocol
import Proofs.Judges.Reduce

/-! A judge's soundness, and its program. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped ENNReal
namespace Proofs.Judges
open Statements
variable (J : Judge)

abbrev slotOf (files : ProofStrings) : ℕ := number ((files.slotString.drop 1).take 4)

def extractor (C : Commitment) (log : Trace) : Option J.iop.Weights := ((src J).extractor C log).map (weightsEquiv J).symm
def safeguardExtractor (C : Commitment) (log : Trace) : Option J.iop.Safeguard := ((src J).safeguardExtractor C log).map (safeguardEquiv J).symm

theorem bindingError_ge {calls} (few : calls ≤ 2 ^ 49) (q) : FlashProve.Compiler.collisionError (q + calls) + 1 / 2 ^ 250 ≤ fixedBindingError q := by
  unfold FlashProve.Compiler.collisionError fixedBindingError; dsimp only; gcongr

theorem commitsBind : BindsWith J.iop.commit (extractor J) fixedBindingError ∧
    BindsWith J.iop.commitSafeguard (safeguardExtractor J) fixedBindingError := by
  let S := (src J).kernel
  have calls : S.calls ≤ 2 ^ 48 := (KL.Says.Judging.checked J.accepted).2.1
  have wide (q) : FlashProve.Compiler.collisionError (q + S.calls) + 1 / 2 ^ 250 ≤ fixedBindingError q :=
    bindingError_ge (calls.trans (by norm_num)) q
  have yes : S.passes := passes J
  have a := Iop.system_binds (S := S.model) (KL.Guarded.sides yes).1 rfl (weights_eq J) (weightsEquiv J) (fun _ => rfl) (Iop.commit_calls S).1
  have b := Iop.safeguard_binds yes rfl (safeguard_eq J) (safeguardEquiv J) (fun _ => rfl) (Iop.commit_calls S).2
  exact ⟨Games.bindsWith_iff_rare.2 ((Games.bindsWith_iff_rare.1 a).weaken wide),
    Games.bindsWith_iff_rare.2 ((Games.bindsWith_iff_rare.1 b).weaken wide)⟩

/-- The implementation's games take one prompt and a function that gives its variants. Any 42 prompts are the variants of their code. -/
def variants (code : List Token) : List (List Token) := ((Encodable.decode (code.headD 0)).getD []).take 42
def codeOf (r : Submission) : List Token := [Encodable.encode r.prompts]
theorem variants_codeOf (r) : variants (codeOf r) = r.prompts := by simp [variants, codeOf, r.few]
theorem variants_few (code) : (variants code).length ≤ 42 := List.length_take_le ..

abbrev bytes (b : Bytes) : ByteArray := ⟨b.toArray⟩

theorem toList_eq (b : ByteArray) : b.toList = Quick.Run.L b := by
  have loop (i l) : ByteArray.toList.loop b i l = l.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop b i l with
    | case1 i l lt ih =>
      have e : b.get! i = b.data.toList[i]'lt := getElem!_pos b.data i lt
      rw [ih, List.drop_eq_getElem_cons (i := i) lt, e, List.reverse_cons, List.append_assoc]; rfl
    | case2 i l ge => rw [List.drop_of_length_le (not_lt.1 ge), List.append_nil]
  exact loop 0 []

end Proofs.Judges

open Statements Proofs Proofs.Judges
open scoped Classical

