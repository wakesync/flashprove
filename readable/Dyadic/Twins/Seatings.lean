-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of Protocol/Floats/Seatings. -/
import Dyadic.Twins.Sharing
import Protocol.Floats.Seatings
noncomputable section
namespace Readable.Direct
open Readable.Model Readable.Bfloat
variable [Setting] [M : Bfloat] {ω : World}
theorem den_layoutList {x} : den ω (layoutList x) (V.given [volume Readable.spans, M.spans] (x (.replicate M.spans 0))) := by
  intro ω le s st a s' k last result m run go
  ran [layoutList, listData] at run; generalize [volume Readable.spans, M.spans] = shape, x _ = u at *
  obtain ⟨laid, run⟩ := run; obtain ⟨q, p, r⟩ := m.laid _ (List.contains_iff_mem.1 laid)
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (Array.find?_isSome.2 ⟨q, p, beq_iff_eq.2 r⟩ : (s.data.find? (·.2 == (shape, u))).isSome)
  ran [e] at run; obtain ⟨rfl, rfl⟩ := run
  have p := Array.mem_of_find?_eq_some e; have r := beq_iff_eq.1 (Array.find?_some (p := fun q : ℕ × _ => q.2 == (shape, u)) e :)
  exact .listed ⟨r ▸ p, m.data _ p⟩ fun y => go _ (ω.le_and ..) _ _ (den_shown (m.data _ p).itself) (m.shows fun e => by simp [e.2.2.2] at p)
namespace Dy
@[denD] theorem den_layoutList {x} : den ω (layoutList x) (V.given [volume Readable.spans, M.spans] (x (.replicate M.spans 0))) :=
  den_turn _ Direct.den_layoutList fun _ _ _ => den_of
instance : Plain KL.Main.Given := {}
twinD layoutMap inLimbs
def Bfloat.asListed.V (L : Sharing.V) : Seating.V := { alone.V with
  byPosition := Sharing.byPosition.V L, foreign tiles tile keys := Sharing.foreign.V L tiles tile keys >>= Bfloat.inLimbs.V }
@[denD] theorem den_asListed : den ω asListed Bfloat.asListed.V := fun _ _ L K h => by
  obtain ⟨a, b, c, -, d, e, f, g, i, j, -, k⟩ := @alone.den _ _ _
  refine ⟨a, b, c, ?_, d, e, f, g, i, j, ?_, k⟩ <;> dsimp only [asListed, Bfloat.asListed.V, byPosition, Seating.foreign] <;> twinD
twinD seatings
end Dy
end Readable.Direct
