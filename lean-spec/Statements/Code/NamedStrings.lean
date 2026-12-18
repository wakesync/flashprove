-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Digests
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **The hash of named byte strings.** The _hash of named byte strings_ is the concrete hash (`concreteHash`) of the following bytes. Each name of a first list gives the byte $0$ if it has no string, and otherwise the byte $1$ and the concrete hash of its string. Each name of a second list that has a string gives its position, counted from $2$, as one byte, and the concrete hash of its string. Strings under other names aren't hashed, and no theorem says that the hash fixes what is parsed. -/
def hashOfStrings (texts : String → Option ByteArray) : ByteArray :=
  let names := ["batch", "batch.texts", "batch.ends", "batch.guard",
    "again", "again.texts", "laid", "glaid"] ++
    ["once", "once2", "gonce", "gonce2", "link", "link2", "glink",
      "glink2"].flatMap fun x => [x, x ++ ".tie"]
  let tapes := (List.range 24).map ("tape" ++ toString ·)
  let names' := "batch.index" :: tapes.take 8 ++
    ["once.bound", "gonce.bound"] ++ tapes.drop 8 ++
    ["batch.keyed", "once.keyed", "gonce.keyed"]
  List.toByteArray <| concreteHash <|
    (names.flatMap fun x =>
      (texts x).elim [0] (1 :: concreteHash ·.toList)) ++
    (names'.zipIdx 2).flatMap fun (x, i) =>
      (texts x).elim [] (i.toUInt8 :: concreteHash ·.toList)

end Statements
