-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Declarations run in the monad of the claim over the prime. -/
import Dyadic.World
noncomputable section
namespace Readable.Direct.Dy
abbrev V := Direct.V
variable [Setting]
@[reducible] def MonadSem.of (m) {m'} [Monad m] [Monad m'] [x : Direct.MonadSem m m'] : MonadSem m m' where
  sem α β _ := @Sem.of _ _ _ (@x.sem α β (Sem.out α))
  pure h := @x.pure _ _ (Sem.out _) _ _ _ h
  bind h g := @x.bind _ _ _ _ (Sem.out _) (Sem.out _) _ _ _ _ _ h g
instance : MonadSem P V := .of P
instance : MonadSem W V := .of W
end Readable.Direct.Dy
