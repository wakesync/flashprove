-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Deployments
import Statements.Running
import Proofs.Core.HidesPick
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
import Proofs.Published.Coins

/-! Releases with public coins are possible releases, and cost few queries. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Extra.Public
open Statements Proofs.Published Proofs.Keys
local notation "RA" => RandomizedAlgorithm
variable {α β : Type}

theorem mem_run (coins : PublishedRandomness) (A : RA α) (h) : ∀ x ∈ ((coins.run A).run h).support, x ∈ (A.run h).support := fun x m => by
  simp only [PublishedRandomness.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, rfl⟩ := m; exact mem_coins _ _ _

theorem mem_then {a a' : RA α} {f f' : α → RA β} {h} (u : ∀ x ∈ (a'.run h).support, x ∈ (a.run h).support) (v : ∀ x, ∀ y ∈ ((f' x).run h).support, y ∈ ((f x).run h).support) :
    ∀ y ∈ ((a' >>= f').run h).support, y ∈ ((a >>= f).run h).support := by
  simp only [RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff]
  exact fun y ⟨x, m, k⟩ => ⟨x, u x m, v x y k⟩

theorem bound_then {f f' : α → RA β} {c} (k : ∀ x n, (f x).QueryBound n → (f' x).QueryBound (n + c)) : ∀ (a : RA α) n, (a >>= f).QueryBound n → (a >>= f').QueryBound (n + c)
  | .done _, _, b => k _ _ b
  | .query _ next, n + 1, b => by rw [Nat.add_right_comm]; exact fun d => bound_then k (next d) n (b d)
  | .sample _ next, n, b => bound_iff.2 fun d => bound_iff.1 (bound_then k (next d) n (bound_iff.2 (bound_iff.1 b d)))

theorem bound_with {f : α → RA β} : ∀ (a : RA α) n c, (a >>= f).QueryBound n → ((a.withCoins c).toRandomized >>= f).QueryBound n
  | .done _, _, _, b => b
  | .query _ next, n + 1, c, b => fun d => bound_with (next d) n c (b d)
  | .sample _ next, n, _, b => bound_with (next _) n _ (bound_iff.2 (bound_iff.1 b _))

theorem bound_run (coins : PublishedRandomness) {a : RA α} {f : α → RA β} {n} (b : (a >>= f).QueryBound n) : (coins.run a >>= f).QueryBound (n + 2 ^ 45) := by
  have free : ∀ u < 128, u ≠ 44 → u.toUInt8 ≠ 44 ∧ (u + 128).toUInt8 ≠ 44 := by decide
  have := coins.few
  rw [PublishedRandomness.run, bind_assoc]
  exact bound_mono (bound_bind (Costs.mapM (fun _ => costs_tagged _ (free _ coins.free.1 fun e => coins.free.2 (by simp [e]))) _).bound fun _ => bound_with _ _ _ b) (by omega)

theorem mem_steps {K X W Pf S : Type} {h answer} {prove prove' : S → X → W → RA (Pf × S)} {E : InstanceView K X Pf → Option (X × W)}
    (k : ∀ s x u, ∀ y ∈ ((prove' s x u).run h).support, y ∈ ((prove s x u).run h).support) (V : InstanceVerifier X Pf) :
    ∀ n v s, ∀ y ∈ ((V.steps (.sample · .done) answer prove' E n v s).run h).support, y ∈ ((V.steps (.sample · .done) answer prove E n v s).run h).support := by
  induction V with
  | stop => intro n v s; simp only [InstanceVerifier.steps]; exact fun _ => id
  | query q next ih | sample b next ih => intro n v s; simp only [InstanceVerifier.steps]; exact mem_then (fun _ => id) fun _ => ih _ _ _ _
  | requestProof next ih =>
    rintro (_ | n) v s <;> simp only [InstanceVerifier.steps]
    · exact fun _ => id
    rcases E v with _ | ⟨x, u⟩
    exacts [fun _ => id, mem_then (k _ _ _) fun _ => ih _ _ _ _ _]

variable (z : KeyedSystem) (H : z.Provers) (secrets : Set z.Secrets) (Fits : ∀ i, (z.iop i).Provability) (coins : Fin z.references → PublishedRandomness)

theorem outcomes (h keys x) : (z.prover H secrets Fits fun j => (coins j).run).possibleRuns h keys x ⊆ (z.prover H secrets Fits).possibleRuns h keys x := by
  rintro _ ⟨n, k, session, rfl, view, m, rfl⟩
  refine ⟨n, k, { session with }, rfl, view, mem_then (fun _ => id) (fun _ => mem_steps ?_ _ _ _ _) _ m, rfl⟩
  rintro ⟨x, a, b, c, d⟩ (_ | _ | e) u
  iterate 2 exact fun _ => id
  refine mem_then (fun _ => id) fun _ => mem_then ?_ fun _ _ => id
  dsimp only
  cases d (z.referenceOf e); exacts [mem_run _ _ _, fun _ => id]

theorem bounds (a b) (k : (z.prover H secrets Fits).QueryBound a b) : (z.prover H secrets Fits fun j => (coins j).run).QueryBound a (b + 2 ^ 45) := by
  refine ⟨k.1, fun keys ⟨x, s, f, c, d⟩ t u => ?_⟩
  have := k.2 keys (x, s, f, c, d) t u
  obtain _ | _ | e := t
  iterate 2 exact bound_mono this (Nat.le_add_right ..)
  refine bound_then (fun _ n => ?_) _ _ this
  dsimp only
  cases d (z.referenceOf e); exacts [bound_run _, (bound_mono · (Nat.le_add_right ..))]

end Proofs.Extra.Public
