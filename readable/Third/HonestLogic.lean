-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover over G. -/
import Direct.HonestLogic
import Third.Bracket
import Prover.Third.Mind
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
namespace Thd
variable [Setting] {A : Aim} {s : State} {L₀ L L' : Ledger} {K K' : ℕ → Prop}
/-- The registers over G, a step on them, and the mask under a key. -/
def minds (L : Ledger) : Mind := L.mind.third
def thought (L : Ledger) (f : Mind → Mind) : Ledger := L.think fun m => { m with third := f m.third }
@[simp] theorem minds_thought (f) : minds (thought L f) = f (minds L) := rfl
def longMask (key : ℕ) (h : Hid) : F := h.pair key
theorem hp_ghost {f Q} (h : Q () s (thought L f)) : hp A (V.ghost f) s L Q := fun _ a => a _ _ _ h
theorem hp_think {f Q} (h : Q () s (L.think f)) : hp A (V.think f) s L Q := fun _ a => a _ _ _ h
theorem hp_runG {β s G Q} {v : GV β} (h : hp A v (G, .start G s) L fun b p => Q (b, p.2.park p.1) (p.2.back s)) : hp A (runG.V v G) s L Q :=
  fun k a => h (fun b p => k (b, p.2.park p.1) (p.2.back s)) fun _ _ => a _ _
theorem hp_spend_last {β} {m : V β} {Q} (h : hp A m s L fun b s' L' => ∃ K, Q b s' (L'.spend K)) : hp A m s L Q :=
  fun k a => h k fun _ _ _ ⟨_, q⟩ => Tree.Honest.unspend (a _ _ _ q)

/-- Steps over G, which have spent at most the keys K. -/
structure Follows (L₀ L : Ledger) (K : ℕ → Prop) : Prop where
  (le : L₀ ≤ L) (near : ∀ h h', L.Near h h' → L₀.Near h h') (going : ¬L.ended)
  mind : L.mind = { L₀.mind with third := minds L }
  (barred : ∀ c, L.barred c → L₀.barred c ∨ ∃ key w, longCell key w = c) (masks : ∀ c, L.masks c → L₀.masks c ∨ ∃ key w, longCell key w = c)
  (spent : ∀ k, L.own.spent k → L₀.own.spent k ∨ K k) (rest : L.words = L₀.words ∧ L.sealed = L₀.sealed)
  lates : ∀ c, L.masksLate c → L₀.masksLate c ∨ ∃ k w, K k ∧ longCell k w = c ∧
    ∀ h h', L.Near h h' → longMask k h = longMask k h' → h.tape c = h'.tape c
namespace Follows
theorem refl (h : ¬L.ended) : Follows L L K :=
  ⟨le_rfl, fun _ _ => id, h, rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl, ⟨rfl, rfl⟩, fun _ => .inl⟩
theorem mono (a : Follows L₀ L K) (h : ∀ k, K k → K' k) : Follows L₀ L K' :=
  { a with spent k m := (a.spent k m).imp_right (h k), lates c m := (a.lates c m).imp_right fun ⟨k, w, x, y⟩ => ⟨k, w, h k x, y⟩ }
theorem trans (a : Follows L₀ L K) (b : Follows L L' K) : Follows L₀ L' K :=
  ⟨a.le.trans b.le, fun _ _ x => a.near _ _ (b.near _ _ x), b.going, by rw [b.mind, a.mind], fun c m => (b.barred c m).elim (a.barred c) .inr,
    fun c m => (b.masks c m).elim (a.masks c) .inr, fun c m => (b.spent c m).elim (a.spent c) .inr, ⟨b.rest.1.trans a.rest.1, b.rest.2.trans a.rest.2⟩,
    fun c m => (b.lates c m).elim (fun m => (a.lates c m).imp_right fun ⟨k, w, x, y, z⟩ => ⟨k, w, x, y, fun _ _ u => z _ _ (b.near _ _ u)⟩) .inr⟩
theorem thought (h : ¬L.ended) (f) : Follows L (thought L f) K :=
  { refl (K := K) h with le := Ledger.le_think _, near _ _ x := { x with }, mind := rfl, lates _ := .inl }
theorem spend (h : ¬L.ended) : Follows L (L.spend K) K :=
  { refl (K := K) h with le := Ledger.le_spend _, near _ _ := (·.spend), spent _ := id, lates _ := .inl }
theorem plainly {α} {f : Hid → α} (a : Follows L₀ L K) (h : L₀.Plainly f) : L.Plainly f := fun _ _ x => h _ _ (a.near _ _ x)
theorem get (a : Follows L₀ L K) : L.mind.get = L₀.mind.get := by rw [a.mind]
/-- Once the masks follow from the view, messages over the prime may follow. -/
theorem calm (a : Follows L₀ L K) (h : L₀.Calm) (solved : ∀ k, K k → L.Plainly (longMask k)) : L.Calm :=
  h.lately a.le a.going a.rest.1 a.masks fun c m => (a.lates c m).elim (fun m => a.plainly (h.late c m))
    fun ⟨k, _, x, _, z⟩ _ _ u => z _ _ u (solved k x _ _ u)
end Follows
theorem calm_thought (h : L.Calm) (f) : (thought L f).Calm := h.think _
/-- x was sent for v under the mask of this key. -/
def Said (L : Ledger) (key : ℕ) (v : Hid → F) (x : F) : Prop :=
  (∀ h, L.good h → x = v h) ∧ ∀ h h', L.Near h h' → longMask key h = longMask key h' ∨ True ∧ v h = v h'
theorem Said.mono {key v x} (h : Said L key v x) (a : Follows L L' K) : Said L' key v x :=
  ⟨fun _ g => h.1 _ (a.le.good _ g), fun _ _ u => h.2 _ _ (a.near _ _ u)⟩
theorem hp_late {n keys} (going : ¬L.ended) (free : L.Unspent n keys) : hp A (V.send [n] false .masked) s L fun y s' L' =>
    y.shape = [n] ∧ s' = s.at none s.opened ∧ Follows L L' (∃ i < n, keys i = ·) ∧ minds L' = minds L ∧
      ∀ i < n, Said L' (keys i) ((minds L).next · [i]) (y [i]) := fun _ a =>
  honest_ite fun _ => honest_third going free fun id new x => a _ _ _ ⟨rfl, rfl,
    ⟨(Ledger.le_maskLate ..).trans (Ledger.le_said ..), fun _ _ u => (u.mono (Ledger.le_said ..)).maskLate free new, going, (Follows.refl (K := ⊥) going).mind,
      fun _ => .imp_right fun ⟨_, _, e⟩ => ⟨_, _, e⟩, fun _ m => (Ledger.masks_mask (L := L) m).imp_right fun ⟨_, _, e⟩ => ⟨_, _, e⟩, fun _ => _root_.id, ⟨rfl, rfl⟩,
      fun _ m => (Ledger.masksLate_maskLate (L := L) m).imp_right fun ⟨i, lt, w, hw, e⟩ => ⟨_, w, ⟨i, lt, rfl⟩, e, fun _ _ u z =>
        e ▸ u.long (update_self ..) lt (Hid.pair_eq z) (fun _ => rfl) w hw⟩⟩, rfl, fun i lt => ⟨fun _ g => Ledger.said_pairs g.1 lt,
      fun _ _ u => .inr ⟨trivial, (Ledger.said_pairs u.left lt).symm.trans (Ledger.said_pairs u.right lt)⟩⟩⟩
/-- Registers that last: all but those of the next message and of operands. -/
def Mind.Keeps (m m' : Mind) : Prop := ∀ name, name ≠ "next" → name ≠ "operand" → m'.get name = m.get name
/-- All registers but those of the next message. -/
def Mind.quiet (m : Mind) : Mind := { m with get := update m.get "next" 0 }
theorem Mind.quiet_set (m : Mind) (n v) : (m.set "next" n v).quiet = m.quiet := by simp [quiet, set]
theorem Mind.keeps_of {m m' : Mind} (e : m'.quiet = m.quiet) {name} (ne : name ≠ "next") : m'.get name = m.get name := by
  simpa [quiet, update_of_ne ne] using congrArg (·.get name) e
theorem Mind.meanings_of {m m' : Mind} (e : m'.quiet = m.quiet) : m'.meanings = m.meanings := by
  unfold meanings secret; rw [keeps_of e (by decide)]
/-- Structural steps. -/
macro "hp_stepT" : tactic => `(tactic| repeat (with_reducible_and_instances first
  | refine hp_bind ?_ | refine hp_map ?_ | refine hp_pure ?_ | refine hp_lift ?_ | refine hp_get ?_ | refine hp_set ?_
  | refine hp_modifyGet ?_ | refine hp_run ?_ | refine hp_run' ?_ | refine hp_ghost ?_ | refine hp_think ?_ | dsimp only [LiftSem.lift, id]
  | exact hp_wp wp_fail | refine hp_wp (wp_define fun _ _ _ => ?_) | refine hp_wp (wp_require fun _ => ?_) | refine hp_wp (wp_choice fun _ => ?_)
  | refine hp_wp (wp_toss ?_) | refine hp_wp (wp_newWork ?_) | refine hp_wp (wp_work fun _ _ => ?_)))
macro "hp_useT " h:term : tactic => `(tactic| (hp_stepT; refine hp_mono $h ?_))
macro "hp_sureT " h:term : tactic => `(tactic| (hp_stepT; refine hp_of $h ?_))
end Thd
end Readable.Direct
