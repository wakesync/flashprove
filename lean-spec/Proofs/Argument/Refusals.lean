-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Steps.hidesWorlds

/-! A verifier can answer the requests that are refused by itself. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Argument
open Statements Proofs.Wrapper
variable {Key X W Pf State : Type} (E : InstanceView Key X Pf → Option (X × W)) (refuse : X → Option Pf)

def skipping : InstanceVerifier X Pf → ℕ → InstanceView Key X Pf → InstanceVerifier X Pf
  | .stop, _, _ | .requestProof _, 0, _ => .stop
  | .query q n, k, u => .query q fun a => skipping (n a) k { u with trace := u.trace ++ [(q, a)] }
  | .sample m n, k, u => .sample m fun a => skipping (n a) k { u with randomDraws := u.randomDraws ++ [a.val] }
  | .requestProof n, k + 1, u => match E u with
    | none => .stop
    | some x => match refuse x.1 with
      | some π => skipping (n x.1 π) k { u with proofs := u.proofs ++ [(x.1, π)] }
      | none => .requestProof fun y π => skipping (n y π) k { u with proofs := u.proofs ++ [(y, π)] }

def replay : InstanceVerifier X Pf → ℕ → List (X × Pf) → Trace → List ℕ → InstanceView Key X Pf → InstanceView Key X Pf
  | .stop, _, _, _, _, u | .requestProof _, 0, _, _, _, u | .query .., _, _, [], _, u | .sample .., _, _, _, [], u => u
  | .query _ n, k, b, x :: l, d, u => replay (n x.2) k b l d { u with trace := u.trace ++ [x] }
  | .sample m n, k, b, l, x :: d, u => replay (n (.ofNat _ x)) k b l d { u with randomDraws := u.randomDraws ++ [(Fin.ofNat (m + 1) x).val] }
  | .requestProof n, k + 1, b, l, d, u => match E u with
    | none => u
    | some x => match refuse x.1, b with
      | some π, b => replay (n x.1 π) k b l d { u with proofs := u.proofs ++ [(x.1, π)] }
      | none, [] => u
      | none, y :: b => replay (n y.1 y.2) k b l d { u with proofs := u.proofs ++ [y] }

theorem bound_skipping (V : InstanceVerifier X Pf) : ∀ k u n, V.QueryBound n → (skipping E refuse V k u).QueryBound n := by
  induction V with
  | stop => intros; trivial
  | query q next ih => exact fun _ _ _ b => ⟨b.1, fun a => ih a _ _ _ (b.2 a)⟩
  | sample q next ih => exact fun _ _ _ b a => ih a _ _ _ (b a)
  | requestProof next ih =>
    rintro (_ | k) u n b; · trivial
    rw [skipping]; split; · trivial
    split
    exacts [ih _ _ _ _ _ (b ..), fun _ _ => ih _ _ _ _ _ (b ..)]

theorem replay_log (V : InstanceVerifier X Pf) : ∀ k b l d u, (replay E refuse V k b l d u).trace ⊆ u.trace ++ l := by
  induction V with
  | stop => exact fun _ _ _ _ _ => List.subset_append_left ..
  | query q n ih =>
    rintro k b (_ | ⟨x, l⟩) d u; · exact List.subset_append_left ..
    simpa only [replay, List.append_assoc, List.singleton_append] using ih x.2 k b l d { u with trace := u.trace ++ [x] }
  | sample m n ih =>
    rintro k b l (_ | ⟨x, d⟩) u <;> rw [replay]
    exacts [List.subset_append_left .., ih _ _ _ _ _ _]
  | requestProof n ih =>
    rintro (_ | k) b l d u <;> rw [replay]; · exact List.subset_append_left ..
    split; · exact List.subset_append_left ..
    split
    exacts [ih _ _ _ _ _ _ _, List.subset_append_left .., ih _ _ _ _ _ _ _]

variable (σ : InstanceView Key X Pf → InstanceView Key X Pf)
def unrefused (v : InstanceView Key X Pf) : Option (X × W) := (E (σ v)).filter (refuse ·.1 = none)

theorem steps_skipping {answer : State → BitString → PMF (Digest × State)} {prove : State → X → W → PMF (Pf × State)}
    (idle : ∀ s x u π, refuse x = some π → prove s x u = PMF.pure (π, s)) (V : InstanceVerifier X Pf) : ∀ k k' u v s, k ≤ k' →
    (∀ b l d, σ ⟨v.key, v.proofs ++ b, v.trace ++ l, v.randomDraws ++ d⟩ = replay E refuse V k b l d u) →
    ((skipping E refuse V k u).steps (fun _ => PMF.uniformOfFintype _) answer prove (unrefused E refuse σ) k' v s).map σ =
      V.steps (fun _ => PMF.uniformOfFintype _) answer prove E k u s := by
  have now {V k u} {v : InstanceView Key X Pf} (t : ∀ b l d, σ ⟨v.key, v.proofs ++ b, v.trace ++ l, v.randomDraws ++ d⟩ = replay E refuse V k b l d u) :
      σ v = replay E refuse V k [] [] [] u := by simpa using t [] [] []
  induction V with
  | stop => intro k k' u v s _ t; exact (PMF.pure_map ..).trans (congrArg _ (now t))
  | query q n ih =>
    intro k k' u v s le t
    simp only [skipping, InstanceVerifier.steps, bind_is, PMF.map_bind]
    exact congrArg _ (funext fun a => ih _ _ _ _ _ _ le fun b l d => by simpa [replay] using t b ((q, a.1) :: l) d)
  | sample m n ih =>
    intro k k' u v s le t
    simp only [skipping, InstanceVerifier.steps, bind_is, PMF.map_bind]
    exact congrArg _ (funext fun a => ih _ _ _ _ _ _ le fun b l d => by simpa [replay] using t b l (a.val :: d))
  | requestProof n ih =>
    rintro (_ | k) k' u v s le t
    · exact (PMF.pure_map ..).trans (congrArg _ (now t))
    have here := now t
    simp only [replay] at t here
    simp only [skipping, InstanceVerifier.steps]
    rcases e : E u with _ | ⟨x, w⟩ <;> simp only [e] at t here ⊢
    · exact (PMF.pure_map ..).trans (congrArg _ here)
    rcases r : refuse x with _ | π <;> simp only [r] at t here ⊢
    · obtain _ | k' := k'; · omega
      have : unrefused E refuse σ v = some (x, w) := by simp [unrefused, here, e, r]
      simp only [InstanceVerifier.steps, this, bind_is, PMF.map_bind]
      exact congrArg _ (funext fun a => ih _ _ _ _ _ _ _ (by omega) fun b l d => by simpa using t ((x, a.1) :: b) l d)
    · simp only [idle _ _ _ _ r, bind_is, PMF.pure_bind]
      exact ih _ _ _ _ _ _ _ (by omega) t

end Proofs.Argument
