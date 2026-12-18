-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- G's claim beside the claim over the prime. -/
import Third.Logic
import Direct.Twins.Table
noncomputable section
namespace Readable.Direct
open Chain
section
variable [Setting] {α β : Type} [Thd.Sem α β]
instance : Sem Parked Thd.Parked.V := Thd.Sem.out _
@[den] theorem den_parked {ω} : den ω (Parked.mk #[] {}) (0, 0) := ⟨⟨[], .nil, rfl⟩, fun _ => ⟨[], .nil, fun _ => rfl⟩⟩
instance Thd.semInG : Thd.Sem (InG α) β := ⟨fun ω a => Thd.den ω a.get, Thd.Sem.mono⟩
instance : Sem (InG α) β := Thd.Sem.out _
@[denT] theorem Thd.den_inG {ω} {a : InG α} {b} : Thd.den ω a b → Thd.den ω a.get b := id
end
twin_structure Third
namespace Thd
inherit_typeT Table
inheritT Table.id Table.J1 Table.A Table.J2
inherit_structureT Third
twinT Third.pool
variable [Setting] {α β : Type} {ω : World} {s : Direct.State} {G : Third.V}
abbrev GV := StateT Third.V V
def State.start (G : Third.V) (s : Direct.State) : State := { s with known := G.parked.1, terms := G.parked.2, work := G.work }
def State.back (t : State) (s : Direct.State) : Direct.State :=
  { s with count := t.count, unread := t.unread, opened := t.opened, pending := t.pending }
def State.park (t : State) (G : Third.V) : Third.V := { G with parked := (t.known, t.terms) }
def runG.V (v : GV β) (G : Third.V) : Direct.V (β × Third.V) := fun k s => v G (fun y t => k (y.1, t.park y.2) (t.back s)) (.start G s)
theorem den_runG [Sem α β] {x : Chain.G α} {v} (h : den ω x v) : Direct.den ω (runG x) (runG.V v) := by
  intro _ l₀ a G d ω le s st _ s' k last result means run go
  ran [runG, notLate, means.plain.1, Option.isNone_none] at run
  obtain ⟨⟨y, a'⟩, t, run, rfl, rfl⟩ := run
  have d := Direct.Sem.mono le d; have p := Third.parked.den d
  have := fun k m => h ω (l₀.trans le) a G d ω le_rfl _ (.start G st) _ _ k last result m run
  refine this _ ⟨?_, ⟨rfl, rfl⟩, Third.work.den d, p.1, p.2⟩
    fun ω' l b u e ⟨n, i⟩ => go _ l _ _ ⟨e.1, e.2.imp_right <| .imp_right <| .imp_right <| .imp_right <| .imp_right <| .imp_right fun _ =>
      ⟨⟨i.known, i.terms⟩, trivial⟩⟩ ?_
  · exact { means with
      parameters := by simp only [outer, ← means.parameters]
      plain := ⟨rfl, means.plain.2.1, means.plain.2.2.1, rfl, means.plain.2.2.2.2⟩, reached _ := rfl
      known := ⟨[], .nil, rfl⟩, terms _ := ⟨[], .nil, fun _ => rfl⟩ }
  · exact { n with
      parameters := by rw [← n.parameters, means.parameters]; rfl
      reached := means.reached, known := means.known.imp fun _ => .imp_left (Direct.Sem.mono l)
      terms k := (means.terms k).imp fun _ => .imp_left (Direct.Sem.mono l) }
theorem wp_runG [Judge] {v : GV β} {Q} (h : wp v (G, .start G s) fun b p => Q (b, p.2.park p.1) (p.2.back s)) : wp (runG.V v G) s Q :=
  fun g k a => h g (fun b p => k (b, p.2.park p.1) (p.2.back s)) fun _ _ => a _ _
/-- The claim over the prime is as it was. -/
theorem back_gains {t : State} (h : s.Fine) (e : t.pending = s.pending ∧ s.count ≤ t.count) : Direct.Gains s (t.back s) 0 := by
  rw [State.back, e.1]; exact (h.more e.2).to_at _ _
end Thd
end Readable.Direct
