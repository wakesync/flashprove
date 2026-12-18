-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Sites
import Proofs.Keys.Top

/-! Bounds on the hash queries of sites. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Sites
open Statements Proofs.Keys
attribute [local irreducible] drawSalts withWorkFallback

theorem bound_inOrder {q} : ∀ {n} {α : Fin n → Type} {f : ∀ i, RandomizedAlgorithm (α i)}, (∀ i, (f i).QueryBound q) → (inOrder f).QueryBound (n * q)
  | 0, _, _, _ => bound_pure _ _
  | n + 1, _, f, k => bound_mono (bound_bind (k 0) fun _ => bound_before (bound_inOrder fun i => k i.succ) fun _ => bound_pure _ _) (by rw [Nat.succ_mul]; omega)

theorem bound_drawShared (N) : (drawShared N).QueryBound 0 :=
  bound_before (a := RandomTape.sample 1 N) (fun _ => trivial) fun _ => bound_before (bound_salts _) fun _ => bound_pure _ _

theorem bound_draw (J : CoServices) : J.draw.QueryBound 0 := bound_inOrder (q := 0) fun _ => bound_drawShared _

theorem bound_startWith {P : HolographicProtocol} {H : HonestProvers P} {links} (c : Cheap H links) (secrets f) :
    (H.startWith secrets f).QueryBound (2 ^ 50) := by
  unfold HonestProvers.startWith
  exact bound_after c.tape fun _ => bound_after (bound_salts _) fun _ =>
    bound_before (bound_mono (c.release _ _ none _ _ nofun) (by norm_num)) fun _ => bound_pure _ _

theorem asks_together {ι : Type} [DecidableEq ι] {P : ι → HolographicProtocol} {Z : ∀ i, Service (P i).interface.withRenewals} {start a a' b}
    (first : RandomizedAlgorithm.QueryBound start a) (each : ∀ i, Asks (Z i) a' b) : Asks (Service.together Z start) a b := by
  refine ⟨?_, fun ⟨_, _⟩ ⟨i, m⟩ r => ?_, fun ⟨_, _⟩ _ _ => ?_⟩ <;> dsimp only [Service.together]
  · exact bound_before first fun _ => bound_pure _ _
  · exact bound_before ((each i).batch _ _ _) fun _ => bound_pure _ _
  · split
    exacts [bound_pure _ _, bound_before ((each _).bitCheck _ _ _) fun _ => bound_pure _ _]

theorem cheap (J : CoServices) (secrets c i) : Cheap (J.provers secrets c i) (KL.Klv.honestLinks ((J.member i).verifierDescription.contents 0).schedules ((J.member i).proverDescription.contents 0)) :=
  cheap_tables _ (.inr (J.member i).proverDescription.accepted) _ _

theorem count_le {J : CoServices} (fit : J.Fit) : J.count ≤ 2 ^ 16 :=
  le_trans (le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum Finset.univ _ 1 fun _ _ => Nat.succ_pos _)) fit.1

theorem price_sites (t : StepCount) {a b r} (le : a ≤ 2 ^ 71 := by norm_num) (le' : b ≤ 2 ^ 56 := by norm_num) (le'' : r ≤ 32 * (t.1 + 64) := by omega) :
    priceOf (2 ^ 64 + t * (b + 2) + a + 2) r ≤ t / 2 ^ 162 := by
  let : Lifetime := ⟨t.1, t.2.1, t.2.2⟩
  simp only [priceOf]; grw [le, le', le'']
  change (((_ + Lifetime.turns * _ + _ + _ + 32 * (Lifetime.turns + 64)) * (32 * (Lifetime.turns + 64)) + 65 : ℕ) : ENNReal) / _ ≤
    Lifetime.turns / _
  over_turns

theorem key_le (b : Bool) (e : ENNReal) : (if b then e else 0) ≤ e := by split <;> simp

/-- Sums of errors that are linear in the number of turns. -/
macro "errors" t:term : tactic => `(tactic| (
  grw [key_le]
  have : (2 : ℝ) ^ 22 ≤ ($t).1 := by exact_mod_cast ($t).2.1
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  linarith))

end Proofs.Sites
