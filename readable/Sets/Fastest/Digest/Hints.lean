-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Digest.Hints
import Sets.Fastest.Data
open Consts.Digest
set_option exponentiation.threshold 20000000
namespace Fastest.Digest
run_cmd Lean.Elab.Command.liftCoreM (hints "fastest" ``Fastest.contents 0 128)
noncomputable def fields := fieldsAt contents 0
def piece (i : ℕ) : Prop := Piece digits (fields.getD i default) (pieces.getD i default)
end Fastest.Digest
