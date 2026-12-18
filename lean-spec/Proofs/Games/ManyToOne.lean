-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Games.RareMany

/-! The games for many proofs give those for one proof, at `k = 1`. -/

noncomputable section
open scoped ENNReal
open Statements
namespace Proofs.Games
variable {C Out M R : Type} {ε : ℕ → ℕ → ℝ≥0∞}

def sendOnce (f : Out → M) : RandomizedAlgorithm Out → AdaptiveAdversary M R
  | .done o => .send (f o) fun _ => .stop
  | .query i k => .query i fun x => sendOnce f (k x)
  | .sample n k => .sample n fun x => sendOnce f (k x)

theorem bound_sendOnce (f : Out → M) (a : RandomizedAlgorithm Out) : ∀ {n}, a.QueryBound n → (sendOnce (R := R) f a).Bound n 1 := by
  induction a with
  | done o => exact fun _ => ⟨Nat.one_pos, fun _ => trivial⟩
  | query i k ih =>
    rintro (_ | n) b
    exacts [b.elim, ⟨n.succ_pos, fun x => ih x (b x)⟩]
  | sample m k ih =>
    intro n b
    rw [RandomizedAlgorithm.QueryBound] at b
    exact fun x => ih x (b x)

theorem play_sendOnce (h : Hash) (reply : M → R) (f : Out → M) (a) : play h reply (sendOnce f a) = (a.run h).map fun o => [f o] := by
  induction a with
  | done o => simp only [sendOnce, play, RandomizedAlgorithm.run, PMF.pure_map]
  | query i k ih => simp only [sendOnce, play, RandomizedAlgorithm.run, ih]
  | sample m k ih => simp only [sendOnce, play, RandomizedAlgorithm.run, ih, PMF.map_bind]

theorem RareMany.atOne {reply : Hash → C → M → R} {bad} {bad' : Hash → C → Trace → Out → Prop} (rare : RareMany reply bad ε) (f : Out → M)
    (le : ∀ h c log o, bad' h c log o → bad h c log (f o)) : Rare bad' (ε · 1) := by
  refine Rare.mono (bad' := fun h c log o => bad h c log (f o)) (fun n n' State committer few adversary bound => ?_) id le
  simpa only [play_sendOnce, PMF.bind_map, Function.comp_def, List.mem_singleton, exists_eq_left] using
    rare n n' 1 State committer few (fun s => sendOnce f (adversary s)) fun s => bound_sendOnce f _ (bound s)

variable {P : HolographicProtocol}

theorem soundWith_of_many {E} (s : SoundForManyWith P E ε) : SoundWith P E (ε · 1) :=
  soundWith_iff_rare.2 <| (soundForManyWith_iff_rare.1 s).atOne (fun o => (⟨[o.1], by simp, o.2.1⟩, o.2.2))
    fun _ _ _ o ⟨yes, bad⟩ => ⟨o.1, List.mem_filter.2 ⟨.head _, yes⟩, bad⟩

end Proofs.Games
