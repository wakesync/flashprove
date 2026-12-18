-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Plain/K/CReal.lean: an entry's table, from «if .. then some .. else none».
-/
import Plain.Quick.SumCore
import Theory.Hl1.HzDraw
import HashCoreProof.Block.RangeCore
import HashCoreProof.RS.Points
import HashCoreProof.Complete.CostScript
import HashCoreProof.Sh.Played
import HashCoreProof.Complete.Bytes
import HashCoreProof.Md.NoiseBound
import FaceProof.NoiseEq
import HashCoreProof.Fast.BinWord
import Theory.Cube2.CkVBox
import Counting.Dist.Cube
import Counting.Dist.Block
import Theory.Cube2.Chain
import Theory.Cube2.Block
import Theory.Cube2.Deal
import Theory.Cube2.Geo
import FaceProof.CompilerBase_0
import FaceProof.JoinedSound
import Face.CompilerComplete
import Face.Work
import FaceProof.CompilerTransfer
import Closeness.Hide.CloseB
import Binds.PartsBridge
import HashCoreProof.ZK.DeferS
import HashCoreProof.Front.WithBitChecksFacts
import VerifiableInference.HashModelCorrespondence
import FaceProof.Games
import Face.Final.Basics
import Face.Leak
import Mathlib.Data.Nat.Lattice
import HashCoreProof.Floor.Bounds
set_option autoImplicit false
namespace HashCore.N.K
open HashCore.Md
variable {x n : ℕ}
namespace Bat
variable {y : ℕ}
/-- An entry's table, from «if .. then some .. else none». -/
macro "ent" : tactic => `(tactic| (intro _ _ _ q; split at q <;> cases q; rfl))
end Bat
end HashCore.N.K
