-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Hiding/Scan. -/
import Direct.Twins.MenuSteps
import Protocol.Hiding.Scan
noncomputable section
namespace Readable.Direct
open Model Menu Hybrid
@[den] theorem den_wayIs [Setting] {ω α β} [Sem α β] {a n : ℕ} {x y : α} {u v : β} (h : den ω x u) (g : den ω y v) :
    den ω (dite (a = n) (Eq.ndrec_symm (motive := fun _ => α) x) fun _ => y) (if a = n then u else v) := by
  split
  · subst a; exact h
  · exact g
twin_page Protocol.Hiding.Scan
end Readable.Direct
