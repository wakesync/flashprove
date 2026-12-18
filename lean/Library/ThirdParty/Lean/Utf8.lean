/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
/-
Adapted from Lean (https://github.com/leanprover/lean4), file src/lean/Init/Prelude.lean, version 4.33.1.
Licence: Apache-2.0, see ThirdParty/Lean/LICENSE.
Modified by Anthropic, December 2026 (renamed, on numbers).
-/
/- ThirdParty/Lean/Utf8.lean: the steps of UTF-8, in the form of String.utf8EncodeChar. -/
namespace StatementLanguage.Regex
def utf8 (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xc0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xe0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xf0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]
end StatementLanguage.Regex
