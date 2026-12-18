-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Executable
import Statements.Code.Judges
import Statements.JudgePrograms
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Reading a judge model's verifier description.** A judge model (`Judge`) is _read from_ named byte strings if the implementation's parser gives its verifier description, apart from the hints for the validity checks, and finds no fault on the way. Moreover, the hashes of its scripts are checked (`KL.Entry.hashed`), and it names no arrays for batch layouts (`parametersOf`). -/
def Judge.ReadFrom (J : Judge) (texts : String → Option ByteArray) :
    Prop :=
  let F := J.contents
  KL.Main.papers texts = .ok (F.schedules, true) ∧
    KL.Bridge.laidBy (KL.Main.laidOf texts) = F.layout ∧
    KL.Entry.hashed texts F.schedules ∧ F.schedules.lists = []

end Statements
