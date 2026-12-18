-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a stage with exact constraints and advice. -/
import Floats.Carried
import Floats.Join
import Floats.Hurry
import Floats.Close
import Floats.Test
import Floats.Hurry
import Prover.LateMasks
import Direct.Twins.RunStage
import Protocol.Floats.Stage
noncomputable section
namespace Readable.Direct
/-- No tables share places. -/
instance [Setting] : Sem Lodging Unit := ⟨fun _ a _ => a.bits = none ∧ a.houses = [], fun _ => id⟩
end Direct
open Direct
variable [Setting] {ω : World}
structure Floats.V where
  (carried : List Carried.V) (newest waiting gathered : List Page.V) (closed : List ℕ) (riders : List Ride) (lodging : Unit)
instance : Sem Floats Floats.V := ⟨fun ω u v => den ω (u.carried, u.newest, u.waiting, u.gathered, u.closed, u.riders, u.lodging)
  (v.carried, v.newest, v.waiting, v.gathered, v.closed, v.riders, v.lodging), Sem.mono⟩
@[den] theorem Floats.mk.den {a b c d e f g a' b' c' d' e' f' g'} :
    Sem.den ω a a' → Sem.den ω b b' → Sem.den ω c c' → Sem.den ω d d' → Sem.den ω e e' → Sem.den ω f f' → Sem.den ω g g' →
    Sem.den ω (Floats.mk a b c d e f g) ⟨a', b', c', d', e', f', g'⟩ := (⟨·, ·, ·, ·, ·, ·, ·⟩)
@[den] theorem Floats.carried.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.carried v.carried := (·.1)
@[den] theorem Floats.newest.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.newest v.newest := (·.2.1)
@[den] theorem Floats.waiting.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.waiting v.waiting := (·.2.2.1)
@[den] theorem Floats.gathered.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.gathered v.gathered := (·.2.2.2.1)
@[den] theorem Floats.closed.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.closed v.closed := (·.2.2.2.2.1)
@[den] theorem Floats.riders.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.riders v.riders := (·.2.2.2.2.2.1)
@[den] theorem Floats.lodging.den {u : Floats} {v} : Sem.den ω u v → Sem.den ω u.lodging v.lodging := (·.2.2.2.2.2.2)
structure Due.V where
  (closing laid held : List Table.V) (rules : List Tensor.V) (exact : List Dy.Tensor.V) (named : List Dy.Atom.V)
  (opens copies lasting : List ℕ) (stays : ℕ → Bool)
instance : Sem Due Due.V := ⟨fun ω u v => den ω (u.closing, u.laid, u.held, u.rules, u.exact, u.named, u.opens, u.copies,
    u.lasting, u.stays)
  (v.closing, v.laid, v.held, v.rules, v.exact, v.named, v.opens, v.copies, v.lasting, v.stays), Sem.mono⟩
@[den] theorem Due.mk.den {a b c d e f g h i j a' b' c' d' e' f' g' h' i' j'} :
    Sem.den ω a a' → Sem.den ω b b' → Sem.den ω c c' → Sem.den ω d d' → Sem.den ω e e' →
    Sem.den ω f f' → Sem.den ω g g' → Sem.den ω h h' → Sem.den ω i i' → Sem.den ω j j' →
    Sem.den ω (Due.mk a b c d e f g h i j) ⟨a', b', c', d', e', f', g', h', i', j'⟩ := (⟨·, ·, ·, ·, ·, ·, ·, ·, ·, ·⟩)
@[den] theorem Due.closing.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.closing v.closing := (·.1)
@[den] theorem Due.laid.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.laid v.laid := (·.2.1)
@[den] theorem Due.held.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.held v.held := (·.2.2.1)
@[den] theorem Due.rules.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.rules v.rules := (·.2.2.2.1)
@[den] theorem Due.exact.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.exact v.exact := (·.2.2.2.2.1)
@[den] theorem Due.named.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.named v.named := (·.2.2.2.2.2.1)
@[den] theorem Due.opens.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.opens v.opens := (·.2.2.2.2.2.2.1)
@[den] theorem Due.copies.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.copies v.copies := (·.2.2.2.2.2.2.2.1)
@[den] theorem Due.lasting.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.lasting v.lasting := (·.2.2.2.2.2.2.2.2.1)
@[den] theorem Due.stays.den {u : Due} {v} : Sem.den ω u v → Sem.den ω u.stays v.stays := (·.2.2.2.2.2.2.2.2.2)
namespace Direct
abbrev LV := StateT Floats.V FV
@[den] theorem den_orHoused {α β} [Sem α β] {x : S α} {y z} (h : den ω x y) : den ω (orHoused x z) (StateT.lift (StateT.lift
    y)) := fun ω le s t k => by
  have : orHoused x z s = (monadLift x : L α) s := by
    show (if s.lodging.bits.isNone then _ else _ : L α) s = _; rw [(Floats.lodging.den k).1]; rfl
  exact this ▸ den_monadLift (M' := L) h ω le s t k
@[den] theorem den_kept {a b} (h : den ω a b) : den ω (Lodging.kept a) [] := by rw [Lodging.kept, h.1]; exact .nil
@[den] theorem den_tenants {a b} (h : den ω a b) : den ω (Lodging.tenants a) [] := by rw [Lodging.tenants, h.2]; exact .nil
@[den] theorem den_unhoused {a b} {c : List Copy} {d} (h : den ω a b) (g : den ω c d) : den ω (Lodging.unhoused a c) d := by
  simpa [Lodging.unhoused, h.2] using g
twin maskTable Page.numbered gather beginAdvised endAdvised advisedRiders
end Readable.Direct
