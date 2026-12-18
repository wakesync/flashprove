-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClosedRun.lean: the verifier on programs that are given as a term, with a key that holds only the seals. -/
import KL.RequestRun
import KL.FinalOnceTaken
namespace KL
open Klv Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- **The program.** -/
def Entry.verifyClosed (K : Kept) (sealed : ByteArray) (log : Bool) (c c' : Commitment) (f : Shared) (layout : Option ByteArray) (later : Option ByteArray × Option ByteArray) : List Asked → List Veiled → Verdicts :=
  verifyKept log (((K.sealedAll (L sealed)).filter fun _ => sealsPass K sealed).map fun k => (k, k.heads log c c' f later (k.papers.lists.isEmpty ∧ later = (none, none)))) f.batch layout
namespace Final.OnRequests
attribute [local irreducible] blake Kept.heads Entry.sealsPass Once.Answer Answer in
theorem closed_answers {files : PublicFiles} {R k sealed tag} (ready : files.ahead () = some R) (s : (keptOf files.schedules R).sealedAll (L sealed) = some k) (yes : Entry.sealsPass (keptOf files.schedules R) sealed)
    (named : files.OnceTags (L sealed) tag) (lists : files.shared = !files.schedules.lists.isEmpty) (log c c' f places links asked veiled) :
    let said := Entry.verifyClosed (keptOf files.schedules R) sealed log c c' f places links asked veiled
    if files.shared = places.isSome then Answer files tag sealed (c, c') (places.getD .empty) f links asked veiled said else said = noToAll asked veiled := by
  have ⟨_, _, s₁, _, ⟨u, _⟩, su, ⟨v, _⟩, sv, e⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  have shut' {h h' : Half} {A B l x} (s : h.sealed A l x = some (h', B)) : ¬h'.open := fun o => by
    obtain ⟨a, b⟩ := of_decide_eq_true o; obtain ⟨_, _, _, rfl⟩ := half_shape s; obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    cases (congrArg Half.root (half_sealed (h := h) b s).2.2.2).symm.trans a
  have done : k.papers.open = false ∧ k.papers.allows = files.allows ∧ k.papers.lists = files.schedules.lists := by rw [e]; exact ⟨rfl, rfl, rfl⟩
  have done' : k.papers.openOnce = false := by rw [e]; exact decide_eq_false (not_or.2 ⟨shut' su, shut' sv⟩)
  have open' x : shutAll (some (k, x)) = some (k, x) := by simp [shutAll, shut, done.1, done']
  simp only [Entry.verifyClosed, s, Option.filter_some, yes, if_true, Option.map_some, verifyKept_eq, open', Option.any_some, done.2.1]
  refine Proof.either (c := (c, c')) (fun all evidence => ?_) ..
  split <;> rename_i g
  · exact @Once.Proof.sealed_answers _ _ _ _ ⟨false⟩ files ready s named yes lists log c c' f links f.batch places g all evidence
  unfold onSealed onOpened
  rw [Option.map_some, Option.filter_some, if_neg fun u => g (by revert u; rw [lists, done.2.2]; cases places <;> cases files.schedules.lists.isEmpty <;> simp)]; rfl
end Final.OnRequests
end KL
