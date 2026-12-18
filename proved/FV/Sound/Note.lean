-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Note.lean has the checksum of the Lean that the guarantee is proved against. -/
import FV.Lower.Note
import KL.Main
namespace FV.Note

theorem mark_eq : KL.Main.mark = pure mark := rfl

/-! What "klv keep" and "klv seal" run (KL/Main.lean) gives the guarantee's first two premises. -/
open KL.Entry
attribute [local irreducible] keep sealingAll noteOf farOf KL.Hash.blake
theorem named_keeps {pin texts proofs once batch text tokens build kept} (h : keepNamed pin texts proofs once batch text tokens build = some kept) :
    keep pin texts proofs once batch text tokens build = some kept := (Option.filter_eq_some_iff.1 h).1
theorem specified_keeps {pin texts proofs once batch text tokens build spec parameters kept}
    (h : keepSpecified pin texts proofs once batch text tokens build spec parameters = some kept) :
    keep pin texts proofs once batch (some text) tokens build = some kept := named_keeps (keepSpecified_eq h).2
theorem judge_keeps {pin texts proofs once batch text build data kept} (h : Judge.keepSpecified pin texts proofs once batch text build data = some kept) :
    Judge.keep pin texts proofs once batch text build = some kept := (Option.ite_none_right_eq_some.1 h).2
theorem sealing_takes {build digest kept seals out} (h : sealingAll build digest kept seals = some out) :
    sealingAll build (KL.Hash.blake false kept) kept seals = some out := Quick.Run.L_inj (sealingAll_some h).1 ▸ h
end FV.Note
