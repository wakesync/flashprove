-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Tried0
import Consts.Curves.Tried1
import Consts.Curves.Tried2
import Consts.Curves.Tried3
import Consts.Curves.Tried4
import Consts.Curves.Tried5
import Consts.Curves.Tried6
import Consts.Curves.Tried7
import Consts.Curves.Scan29
import Consts.Curves.Scan30
import Consts.Curves.Scan31
import Consts.Curves.Scan32
import Consts.Curves.Scan33
open KL KL.Ints
namespace Consts
noncomputable section
theorem memo {p : Prop} [Decidable p] {b : Bool} (h : p → b) : b = (decide p || b) := by by_cases p <;> simp_all
theorem tried_at (c : Cells) : c.tried = (List.range (2 ^ c.size)).all (triedAt c) ∧ (bare c).tried = c.tried ∧ (bare c).weights = c.weights := ⟨rfl, rfl, rfl⟩
attribute [local irreducible] Cells.tried Cells.weights Curve.scan List.all List.range List.range' triedAt exp18 weights18
theorem tried_18 : exp18.tried := by
  rw [(tried_at _).1, show 2 ^ exp18.size = 128 * 32 by kern]; refine all_parts fun j h => ?_
  interval_cases j; exacts [tried0, tried1, tried2, tried3, tried4, tried5, tried6, tried7, tried8, tried9, tried10, tried11, tried12, tried13, tried14, tried15, tried16, tried17, tried18, tried19, tried20, tried21, tried22, tried23, tried24, tried25, tried26, tried27, tried28, tried29, tried30, tried31]
noncomputable def tried (c : Cells) : Bool := bare c = exp18 || c.tried
@[swift] theorem tried_eq : @Cells.tried = @tried := funext fun c => memo fun h => by rw [← (tried_at c).2.1, h, tried_18]
noncomputable def weights (c : Cells) : List ℤ := if bare c = exp18 then weights18 else c.weights
@[swift] theorem weights_eq : @Cells.weights = @weights := funext fun c => by
  unfold weights; split; exacts [by rw [← (tried_at c).2.2, ‹bare c = _›, weights_18], rfl]
noncomputable def scanned : List (ℕ × ℤ × ℤ × Curve × Spans) := [(19, 0, 0, sigmoid29.1, [(sigmoid29.2, 0, 1024)]), (19, 1, 0, sigmoid29.1, [(sigmoid29.2, 0, 1024)]), (19, 0, 1, sigmoid29.1, [(sigmoid29.2, 0, 1024)]), (20, 0, 0, sigmoid30.1, [(sigmoid30.2, 0, 1024)]), (20, 1, 0, sigmoid30.1, [(sigmoid30.2, 0, 1024)]), (20, 0, 1, sigmoid30.1, [(sigmoid30.2, 0, 1024)]), (21, 0, 0, sigmoid31.1, [(sigmoid31.2, 0, 1024)]), (21, 1, 0, sigmoid31.1, [(sigmoid31.2, 0, 1024)]), (21, 0, 1, sigmoid31.1, [(sigmoid31.2, 0, 1024)]), (22, 0, 0, sigmoid32.1, [(sigmoid32.2, 0, 1024)]), (22, 1, 0, sigmoid32.1, [(sigmoid32.2, 0, 1024)]), (22, 0, 1, sigmoid32.1, [(sigmoid32.2, 0, 1024)]), (23, 0, 0, sigmoid33.1, [(sigmoid33.2, 0, 1024)]), (23, 1, 0, sigmoid33.1, [(sigmoid33.2, 0, 1024)]), (23, 0, 1, sigmoid33.1, [(sigmoid33.2, 0, 1024)])]
noncomputable def scan (c : Curve) (free : ℕ) (a b : ℤ) (l : Spans) : Bool := (free, a, b, c, l) ∈ scanned || c.scan free a b l
@[swift] theorem scan_eq : @Curve.scan = @scan := by
  funext c free a b l
  have : ∀ q ∈ scanned, q.2.2.2.1.scan q.1 q.2.1 q.2.2.1 q.2.2.2.2 := by
    simp only [scanned, List.forall_mem_cons]; exact ⟨scan29_00, scan29_10, scan29_01, scan30_00, scan30_10, scan30_01, scan31_00, scan31_10, scan31_01, scan32_00, scan32_10, scan32_01, scan33_00, scan33_10, scan33_01, nofun⟩
  exact memo (this (free, a, b, c, l))
end
end Consts
