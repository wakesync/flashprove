-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The last messages and checks, one by one. -/
import Direct.HonestLastMath
import Direct.HonestLogic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Mind
variable [Setting] {A : Aim} {L : Ledger} {s : State} {w : Rows} {key : ℕ} {σ β : Type}
local notation "c" => Setting.parameters.cards

/-- v has the rows g + e M. -/
def ShowsRows (L : Ledger) (w : Rows) (e : ℕ → F) (v : Values) : Prop :=
  ∀ h, L.path h → ∀ card < c, ∀ f < 2, ∀ i < w.length, v [card, f, i] = shown e (w.value h) [card, f, i]
theorem ShowsRows.mono {L' e v} (a : ShowsRows L w e v) (le : L ≤ L') : ShowsRows L' w e v := fun h p => a h (le.path p)
theorem hp_shown {x : Oracle.V} {e : CoinV} (calm : L.Calm) (a : LastRows L w key) (rows : L.mind.rows x.word.id = w.value)
    (new : ∀ i, ¬L.barred (maskCell false key i)) :
    hp A (V.ghost (shownRows x e) >>= fun _ => V.send [c, 2, w.length] false .masked) s L fun v _ L' =>
      L.Spent L' (∃ i, · = maskCell false key i) ∧ L'.mind.rows = L.mind.rows ∧ L'.own = L.own ∧ ShowsRows L' w e v := by
  let _ := A.judge
  have le := L.le_think (shownRows x e)
  have next : (L.think (shownRows x e)).mind.next = fun h => shown e (w.value h) := by
    simp [Ledger.think, shownRows, Mind.say, Mind.set, Mind.next, rows]
  have free := (a.mono le).free new
  refine hp_bind (hp_ghost (hp_masked calm.going nofun (fun _ => nofun) free fun id y _ => ?_))
  rw [next]
  refine ⟨⟨le.trans ((Ledger.le_mask free).trans (Ledger.le_said ..)), (calm.think _).mask free fun h h' same eq =>
    (a.mono le).solve (e := e) h h' same fun l m => ?_, fun _ => Or.imp_right fun ⟨_, _, u⟩ => ⟨_, u.symm⟩⟩, ?_, rfl, fun h p card u f v i k => ?_⟩
  · simpa only [clip_in _ m] using congrFun eq l
  · funext; simp [Ledger.think, Ledger.said, Ledger.mask, shownRows, Mind.say, Mind.set, Mind.rows]
  · exact (congrFun p.2 _).symm.trans (clip_in _ (.cons (Nat.le_sub_one_of_lt u) (In.pair (Nat.le_sub_one_of_lt v) (Nat.le_sub_one_of_lt k))))
/-- No message follows. -/
structure Ledger.Ending (L L' : Ledger) : Prop where
  (le : L ≤ L') (closed : L'.Closed) (own : L'.own = L.own)
theorem Ledger.Ending.reveal {L'} (a : L.Ending L') (m y) : L.Ending { L'.said m y with ended := True } := have le := L'.le_said m y
  ⟨a.le.trans ⟨fun h h' u => le.same h h' { u with }, le.good, le.words, le.sealed, le.barred⟩, a.closed.reveal m y, a.own⟩
theorem hp_revealed {x : SealedV} {test : LeafV → ArrV} {rest : Unit → StateT σ V β} {o Q}
    (h : hp A (V.reveal x >>= fun y => V.check (test y)) s L fun _ s' L' => hp A (rest ()) (o, s') L' Q) :
    hp A (StateT.lift (V.reveal x) >>= fun y => StateT.lift (V.check (test y)) >>= rest) (o, s) L Q := let _ := A.judge; (hp_bind (hp_lift h) :)
theorem hp_lifts {α} {a : V α} {b : V β} {o : σ} {Q} (h : hp A (a >>= fun _ => b) s L fun v s' => Q v (o, s')) :
    hp A (StateT.lift a >>= fun _ => StateT.lift b) (o, s) L Q := let _ := A.judge; (hp_lift h :)
/-- The values of the rows from column k on, at m points, are sealed. -/
def SealedAt (L : Ledger) (w : Rows) (x : SealedV) (m k : ℕ) (z : ℕ → F) : Prop := x.shape = [m, w.rows] ∧ ∃ q ∈ L.sealed x.id,
  (∀ l, w.covers (l.getD 1 0) ∨ ¬In l (tops [m, w.rows]) → q.2 l) ∧ ∀ h, ∀ j < m, ∀ row < w.rows, q.1 h [j, row] = pastF (w.value h [·, row]) k w.length (z j)
theorem SealedAt.mono {L' x m k z} (a : SealedAt L w x m k z) (le : L ≤ L') : SealedAt L' w x m k z :=
  a.imp_right fun ⟨q, u, v⟩ => ⟨q, le.sealed _ _ u, v⟩
theorem hp_gap {L₀ : Ledger} {x : SealedV} {test : LeafV → ArrV} {m k z e v} {power : ℕ → ℕ → F} (ending : L₀.Ending L) (a : LastRows L₀ w key) (pos : 0 < m)
    (sealed : SealedAt L₀ w x m k z) (shows : ShowsRows L₀ w e v) (powers : ∀ j < m, ∀ i, power i j = z j ^ i)
    (is : ∀ y, (test y).shape = [y.shape[0]!, 2, c] ∧ ∀ j f card, test y [j, f, card] =
      ∑ i ∈ range (w.length - k), power (k + i) j * v [card, f, k + i] - y [j, c * (1 + f) + card] - e f * y [j, card]) :
    hp A (V.reveal x >>= fun y => V.check (test y)) s L fun _ s' L' => s' = s ∧ L₀.Ending L' := by
  obtain ⟨shape, q, hq, covers, value⟩ := sealed.mono ending.le
  obtain ⟨u, -, rows, cards, -⟩ := a.sizes
  have box (y : LeafV) (hy : y.shape = x.shape) : (test y).shape = [m, 2, c] := by rw [(is y).1, hy, shape]; rfl
  have inside {j f card} (_ : j < m) (_ : f < 2) (_ : card < c) : In [j, f, card] (tops [m, 2, c]) :=
    .cons (Nat.le_sub_one_of_lt ‹_›) (In.pair (Nat.le_sub_one_of_lt ‹_›) (Nat.le_sub_one_of_lt ‹_›))
  refine hp_reveal ending.closed hq (fun y y' hy hy' agree p p' => gap_unique u pos (fun l k => agree l (covers l k))
    (fun j a f b card d => (is y).2 .. ▸ p _ (box y hy ▸ inside a b d)) fun j a f b card d => (is y').2 .. ▸ p' _ (box y' hy' ▸ inside a b d))
    (fun h y good hy val l hl => ?_) fun y => ⟨rfl, ending.reveal ..⟩
  obtain ⟨j, hj, f, hf, card, hc, rfl⟩ := in_three (box y hy ▸ hl) pos two_pos cards
  have := uniform_row hc hf
  rw [(is y).2, val, value h j hj _ (by omega), value h j hj _ (by omega)]
  simp only [powers j hj]
  exact gap_zero (shows h (ending.le.path good.1) card hc f hf)
end Readable.Direct
