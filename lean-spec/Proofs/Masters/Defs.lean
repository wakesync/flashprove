-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Masters.Ties
import Proofs.Masters.TiesBy
import Proofs.Plans.Tape
import Proofs.Prover.Leak
import Proofs.Writer.Run

/-! What a tie reads of a release. -/

noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements Proofs.Prover HashCore.F128
open FlashProve.Compiler (Star.Side)

/-- The implementation's reading of an equality verifier description. -/
def _root_.Statements.SameWeightsVerifierDescription.reading {V : ParsedVerifierDescription} (E : SameWeightsVerifierDescription V) : KL.Guarded p128 :=
  E.contents.spun (V.variant 0).schedules false (V.variant 0).meaning

/-- The size of the copy of a secret with these files. -/
def copySize (half : KL.Klv.Half) : FlashProve.Iop.Size := ⟨(half.longer.getD half.code).n, 16 * half.rows⟩

/-- What a batch reads of a release is the same for the page and for the implementation. -/
structure Lies (a : CommitOutput) (side : Star.Side) (half : KL.Klv.Half) : Prop where
  statement : side.statement = a.statement
  data : side.data.1 = a.sample
  tree : Proofs.Writer.SameTree (copySize half).symbols a.sent.2 side.tree
  shows : KL.Shows side (0, copySize half, a.sent.1)


/-- What a bond reads of a setup's first release. -/
def firstSide (S : KL.Spun p128) (H) (W : S.Witnesses) (x : S.Secrets) (r : S.Both H × Salts) (h : Hash) (g : Bool) : Star.Side :=
  (FlashProve.Compiler.Star.sideOf ((S.stack H ((S.workers H W S.bareKinds id id).committers x r.1) g
    ((FlashProve.Compiler.drawString S.index.pieces).evaluate h) (bif g then KL.upper r.2 else r.2)).evaluate h)).evaluate h

end Proofs.Masters
