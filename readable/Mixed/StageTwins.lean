-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a stage with exact constraints, advice and houses. -/
import Floats.ExactTwins
import Mixed.Twins.Fold
import Mixed.Twins.Query
noncomputable section
namespace Readable.Direct.Ho
variable [Setting] {ω : World}
/-- The state but for its lodging, and the lodging. -/
instance (priority := 2000) sem : Sem Floats (Floats.V × Lodging.V) := ⟨fun ω u v => den ω (u.carried, u.newest, u.waiting, u.gathered, u.closed, u.riders, u.lodging)
  (v.1.carried, v.1.newest, v.1.waiting, v.1.gathered, v.1.closed, v.1.riders, v.2), Sem.mono⟩
section
variable {a : Floats} {b : Floats.V × Lodging.V} (h : den ω a b)
include h
@[den] theorem den_carried : den ω a.carried b.1.carried := h.1
@[den] theorem den_newest : den ω a.newest b.1.newest := h.2.1
@[den] theorem den_waiting : den ω a.waiting b.1.waiting := h.2.2.1
@[den] theorem den_gathered : den ω a.gathered b.1.gathered := h.2.2.2.1
@[den] theorem den_closed : den ω a.closed b.1.closed := h.2.2.2.2.1
@[den] theorem den_riding : den ω a.riders b.1.riders := h.2.2.2.2.2.1
@[den] theorem den_lodging : den ω a.lodging b.2 := h.2.2.2.2.2.2
end
@[den] theorem den_mk {a a' b b' c c' d d' e e' f f' g g'} : den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' → den ω f f' → den ω g g' →
    den ω (Floats.mk a b c d e f g) (⟨a', b', c', d', e', f', ()⟩, g') := (⟨·, ·, ·, ·, ·, ·, ·⟩)
@[den] theorem den_kept : den ω Lodging.kept Lodging.kept.V := Lodging.kept.den
@[den] theorem den_tenants : den ω Lodging.tenants Lodging.tenants.V := Lodging.tenants.den
@[den] theorem den_unhoused : den ω Lodging.unhoused Lodging.unhoused.V := Lodging.unhoused.den
abbrev HV := StateT Lodging.V FV
abbrev LV := StateT (Floats.V × Lodging.V) FV
def lodging {β} (m : HV β) : LV β := fun p => m p.2 >>= fun y => pure (y.1, p.1, y.2)
instance : LiftSem H L := ⟨lodging, fun h _ le _ _ d => den_bind (h _ le _ _ (den_lodging d)) fun _ l _ _ e =>
  have d := Sem.mono l d; den_pure ⟨e.1, den_mk d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 e.2⟩⟩
/-- A step that leaves the lodging. -/
def beside {β} (m : Direct.LV β) : LV β := fun p => m p.1 >>= fun y => pure (y.1, y.2, p.2)
def either {β} (y : SV β) (v : HV β) : LV β := fun p => if p.2.bits.isNone then (StateT.lift (StateT.lift y) : LV β) p else lodging v p
@[den] theorem den_orHoused {α β} [Sem α β] {x : S α} {y z v} (h : den ω x y) (g : den ω z v) : den ω (orHoused x z) (either y v) := fun ω le s t k => by
  have e : s.lodging.bits = t.2.bits := den_eq (Lodging.bits.den (den_lodging k))
  show den ω ((if s.lodging.bits.isNone then _ else _ : L α) s) _
  rw [e, either]; split
  exacts [den_monadLift (M' := L) h ω le s t k, den_monadLift (M' := L) g ω le s t k]
def gather := delta% @Readable.gather
twin gather
@[den] theorem den_gather : den ω @Readable.gather gather.V := gather.den
def beginAdvised := delta% @Readable.beginAdvised
def endAdvised := delta% @Readable.endAdvised
twin beginAdvised endAdvised
@[den] theorem den_begin : den ω @Readable.beginAdvised beginAdvised.V := beginAdvised.den
@[den] theorem den_end : den ω @Readable.endAdvised endAdvised.V := endAdvised.den
def advisedRiders := delta% @Readable.advisedRiders
def exactPlain := delta% @exactStageWith (List OwnCheck)
twin advisedRiders exactPlain
@[den] theorem den_riders : den ω Readable.advisedRiders advisedRiders.V := advisedRiders.den
@[den] theorem den_exactStage : den ω (@exactStageWith (List OwnCheck)) exactPlain.V := exactPlain.den
theorem gather_eq (a b c) : gather.V a b c = beside (Readable.gather.V a b c) := by
  funext p; unfold gather.V Readable.gather.V beside; simp only [bind, StateT.bind, StateT.modifyGet, StateT.lift, pure_bind, bind_assoc]; rfl
section
variable [Judge] {β : Type} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {w : All} {G : Judge.Goal} {Q}
theorem hp_lodging {m : HV β} (h : wpg m (l, d, w) G fun b p => Q b ((s, p.1), p.2)) : wpg (lodging m) ((s, l), d, w) G Q :=
  hp_state.2 (hp_then (hp_state.1 h) fun _ _ _ q => hp_pure q)
theorem hp_beside {m : Direct.LV β} (h : wpg m (s, d, w) G fun b p => Q b ((p.1, l), p.2)) : wpg (beside m) ((s, l), d, w) G Q :=
  hp_state.2 (hp_then (hp_state.1 h) fun _ _ _ q => hp_pure q)
theorem hp_either {y : SV β} {v : HV β} (h : l.bits = none → wpg y w G fun b w' => Q b ((s, l), d, w'))
    (g : l.bits.isSome → wpg v (l, d, w) G fun b p => Q b ((s, p.1), p.2)) : wpg (either y v) ((s, l), d, w) G Q := by
  refine hp_state.2 ?_; unfold either; split <;> rename_i e
  exacts [hp_state.1 (hp_lift (hp_lift (h (Option.isNone_iff_eq_none.1 e)))), hp_state.1 (hp_lodging (g (by simpa [Option.isSome_iff_ne_none] using e)))]
end
section
variable [Judge] {β : Type} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {w : All} {Q}
theorem wp_lodging {m : HV β} (h : wp m (l, d, w) fun b p => Q b ((s, p.1), p.2)) : wp (lodging m) ((s, l), d, w) Q :=
  wp_state.2 (wp_then (wp_state.1 h) fun _ _ q => wp_pure q)
theorem wp_beside {m : Direct.LV β} (h : wp m (s, d, w) fun b p => Q b ((p.1, l), p.2)) : wp (beside m) ((s, l), d, w) Q :=
  wp_state.2 (wp_then (wp_state.1 h) fun _ _ q => wp_pure q)
theorem wp_either {y : SV β} {v : HV β} (h : l.bits = none → wp y w fun b w' => Q b ((s, l), d, w'))
    (g : l.bits.isSome → wp v (l, d, w) fun b p => Q b ((s, p.1), p.2)) : wp (either y v) ((s, l), d, w) Q := by
  refine wp_state.2 ?_; unfold either; split <;> rename_i e
  exacts [wp_state.1 (wp_lift (wp_lift (h (Option.isNone_iff_eq_none.1 e)))), wp_state.1 (wp_lodging (g (by simpa [Option.isSome_iff_ne_none] using e)))]
end
end Readable.Direct.Ho
