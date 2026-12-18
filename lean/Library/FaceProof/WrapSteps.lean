-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/WrapSteps.lean: two helpers (rb, bind_of_map').
-/
import Face.Service
import Binds.PartsBridge

set_option autoImplicit false
noncomputable section

namespace FlashProve.Wrap
open VerifiableInference

theorem rb {α β : Type} (h : Hash) (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) :
    (a.bind f).run h = (a.run h).bind fun x => (f x).run h := HashCore.PartsBridge.run_bind h f a

theorem bind_of_map' {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → β} (e : p.map f = q) (G : β → PMF γ) :
    (p.bind fun x => G (f x)) = q.bind G := by
  rw [← e, PMF.bind_map]
  rfl

section steps
variable {I : Interface} (S : Service I) (h : Hash) (sch : ServiceView I → Option (Batch I.Mode))

def shownAt (b : Batch I.Mode) (file : I.BatchFile) (package : ℕ → I.Package) : Shown I :=
  (b.mode, file, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, package member.2))

end steps

end FlashProve.Wrap
