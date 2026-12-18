-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Further rules for lists. -/
import Modular.Transcript
noncomputable section
namespace Readable.Direct.Mod
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β']
@[denM] theorem den_throw' {name : String} : den ω (throw name : P α) V.fail := den_throw
@[denM] theorem den_throwThe {name : String} : den ω (throwThe String name : P α) V.fail := den_throw
abbrev V.stuck : V β := V.fail
end Readable.Direct.Mod
