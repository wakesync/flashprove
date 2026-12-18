-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Counts
import Proofs.Keys.Keyed
import Proofs.Keys.Restore

/-! For any protocol: what holds of the honest services holds when one of them is drawn, with keys
and with restores. The price of keys is due only if there is a key schedule. -/

noncomputable section
open scoped ENNReal Classical
open Statements
namespace Proofs.Keys
attribute [local irreducible] drawSalts withWorkFallback
variable {I : Interface} {A B : Type} {n : ℕ}

theorem Asks.drawn {Z : Fin (n + 1) → Service I} {a b} (each : ∀ i, Asks (Z i) a b) : Asks (Service.drawn none Z) a b :=
  ⟨bound_sample.2 fun i => bound_before (each i).start fun _ => bound_pure _ _,
    fun ⟨i, s⟩ m r => bound_before ((each i).batch s m r) fun _ => bound_pure _ _,
    fun ⟨i, s⟩ j a => bound_before ((each i).bitCheck s j a) fun _ => bound_pure _ _⟩

theorem Paths.map {α β : Type} {P : List BitString → Prop} {a : RandomizedAlgorithm α} (h : Paths a fun l _ => P l)
    {f : α → RandomizedAlgorithm β} (k : ∀ x, ∃ y, f x = pure y) : Paths (a >>= f) fun l _ => P l :=
  h.bind fun l x p => by obtain ⟨y, e⟩ := k x; rw [e]; exact (congrArg P l.append_nil).mpr p

theorem AsksAt.drawn {Z : Fin (n + 1) → Service I} {a b} (each : ∀ i, AsksAt (Z i) a b) : AsksAt (Service.drawn none Z) a b :=
  ⟨fun i => (each i).start.map fun _ => ⟨_, rfl⟩, fun ⟨i, s⟩ m r => ((each i).batch s m r).map fun _ => ⟨_, rfl⟩,
    fun ⟨i, s⟩ j a => bound_before ((each i).bitCheck s j a) fun _ => bound_pure _ _⟩

theorem AsksAt.restores {Z : Service I} {a b} (few : AsksAt Z a b) : AsksAt Z.withRestores a b := by
  refine ⟨few.start.map fun _ => ⟨_, rfl⟩, fun ⟨_, _⟩ ⟨_, _⟩ _ => (few.batch _ _ _).map fun _ => ⟨_, rfl⟩, fun ⟨⟨_, _⟩, _⟩ _ _ => ?_⟩
  dsimp only [Service.withRestores]
  split
  exacts [bound_before (few.bitCheck _ _ _) fun _ => bound_pure _ _, bound_pure _ _]

theorem Asks.renewals {Z : Service I} {a b renew} (few : Asks Z a b) (h : ∀ s, RandomizedAlgorithm.QueryBound (renew s) b) (budget) :
    Asks (Z.withRenewals renew budget) a b := by
  refine ⟨bound_before few.start fun _ => bound_pure _ _, fun ⟨_, _⟩ m _ => ?_, fun ⟨_, _⟩ _ _ => ?_⟩ <;> dsimp only [Service.withRenewals]
  · split
    · cases m
      exacts [bound_before (h _) fun _ => bound_pure _ _, bound_before (few.batch _ _ _) fun _ => bound_pure _ _]
    · exact bound_pure _ _
  · split
    exacts [bound_pure _ _, bound_before (few.bitCheck _ _ _) fun _ => bound_pure _ _]

theorem keys_holds {Z : Fin (n + 1) → Service I} {limits property} (each : ∀ i, HoldsInEveryRun (Z i) limits property) :
    ∀ keys, HoldsInEveryRun (Service.drawn keys Z) limits property
  | none => drawn_holds each
  | some K => keyed_holds K (drawn_holds each)

theorem keys_hides {Z : Fin (n + 1) → Service I} {S : Fin (n + 1) → ServiceSimulator I A B} {leak} {limits : Limits I.Mode} {e p a b}
    (each : ∀ i, ZeroKnowledgeBy (S i) (Z i) leak limits e) (few : ∀ i, Asks (Z i) a b)
    {q m} (le : price (q + m * (b + 2) + a + 2) m ≤ p) (queries : limits.queries = q) (batches : limits.batches = m) :
    ∀ keys, ZeroKnowledgeBy (drawnSimulator S) (Service.drawn keys Z) leak limits (e + if keys.isSome then p else 0)
  | none => hides_mono (drawn_hides each) le_self_add
  | some K => hides_mono (keyed_hides K (.drawn few) (drawn_hides each)) (add_le_add le_rfl (by rwa [queries, batches]))

theorem price_renewals (t : StepCount) {a} (le : a ≤ 2 ^ 51) : price (2 ^ 64 + t * (5 * 2 ^ 53 + 2) + a + 2) t ≤ keyError t := by
  letI : Lifetime := ⟨t.1, t.2.1, t.2.2⟩
  show price (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 53 + 2) + a + 2) Lifetime.turns ≤ keyError Lifetime.turns
  simp only [price, keyError]; grw [le]; over_turns

/-- The price of keys for the batches of one copy. -/
theorem copy_hides {Z : Fin (n + 1) → Service I} {S : Fin (n + 1) → ServiceSimulator I A B} {leak} {limits : Limits I.Mode} {e}
    (each : ∀ i, ZeroKnowledgeBy (S i) (Z i) leak limits e) (few : ∀ i, AsksAt (Z i) (2 ^ 48 + 2 ^ 40) (13 * 2 ^ 50))
    (queries : limits.queries ≤ 2 ^ 64) (batches : limits.batches ≤ 2 ^ 15) (keys) :
    ZeroKnowledgeBy (drawnSimulator S) (Service.drawn keys Z) leak limits (e + keys.elim 0 fun K =>
      if ∀ history d d', (K.newKeys history d d').length ≤ 1 then 1 / 2 ^ 171 else 1 / 2 ^ 165) := by
  obtain _ | K := keys
  · exact hides_mono (drawn_hides each) le_self_add
  have small (r c d) (e : d + c = 256) (h : (14 * 2 ^ 65 + r) * r + 65 ≤ 2 ^ d) :
      priceOf (limits.queries + limits.batches * (13 * 2 ^ 50 + 2) + (2 ^ 48 + 2 ^ 40) + 2) r ≤ 1 / 2 ^ c :=
    priceOf_le c d e (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) h)
  rw [Option.elim_some]
  split_ifs with one
  · exact hides_mono (keyed_hides_at K (first := 2) (later := 2) (R := 2 ^ 16 + 2) (.drawn few)
      (fun h a b => by have := one h a b; split <;> omega) (by omega) (drawn_hides each)) (add_le_add le_rfl (small _ 171 85 rfl (by norm_num)))
  · exact hides_mono (keyed_hides_at K (first := 1024) (later := 16) (R := 2 ^ 20) (.drawn few)
      (fun _ _ _ => by split <;> omega) (by omega) (drawn_hides each)) (add_le_add le_rfl (small _ 165 91 rfl (by norm_num)))

variable {P : HolographicProtocol}

theorem Cheap.start {H : HonestProvers P} {links} (c : Cheap H links) (secrets) : Few (H.service secrets).start (2 ^ 48 + 2 ^ 40) := by
  dsimp only [HonestProvers.service]
  exact .after c.tape fun _ => .after (bound_salts _) fun _ => (c.releaseCosts _ _ none _ _ nofun).1.bind (n := 0) fun _ _ => .pure trivial

theorem Cheap.turn {H : HonestProvers P} {links} (c : Cheap H links) (secrets s p r) : Few ((H.service secrets).batch s p r) (13 * 2 ^ 50)
    fun x => ((ServiceState.openings x.2.2).getLast?.elim [] (·.2)).length = P.maxBatchSize p := by
  dsimp only [HonestProvers.service]
  exact .after (c.batchTape _) fun _ => .after (bound_salts _) fun _ =>
    (c.indexer.bind fun _ _ => (c.batchCosts ..).1.bind fun _ _ => (costs_tagged 9).1.bind (n := 0) fun _ _ => .pure (by simp)).mono (by norm_num) fun _ => id

theorem Cheap.service {H : HonestProvers P} {links} (c : Cheap H links) (secrets) : AsksAt (H.service secrets) (2 ^ 48 + 2 ^ 40) (13 * 2 ^ 50) :=
  ⟨(c.start secrets).1.mono fun _ _ k => k.2.1, fun s p r => (c.turn secrets s p r).1.mono fun _ _ k => k.2.1, fun _ _ _ => bound_pure _ _⟩

theorem Cheap.renewing {H : HonestProvers P} {links} (c : Cheap H links) (l : links) (budget secrets) :
    Asks (H.renewingService budget secrets) (2 ^ 50) (5 * 2 ^ 53) := by
  have sealed (s p r) : Few ((H.serviceWithEnvelopes secrets).batch s p r) (13 * 2 ^ 50 + (2 ^ 48 + 0)) := by
    dsimp only [HonestProvers.serviceWithEnvelopes]
    refine (c.turn secrets s p r).bind fun x len => Few.bind (Q := fun _ => True) (Costs.out ?_) fun _ _ => .pure trivial
    refine (Costs.mapM (n := 1) (Q := fun _ => True) (fun _ => ?_) _).any ((one_mul _).trans_le (len.trans_le (c.slots p)))
    exact (costs_tagged 24).step le_rfl fun _ _ _ _ => .pure trivial
  have few : Asks (H.serviceWithEnvelopes secrets) (2 ^ 50) (5 * 2 ^ 53) :=
    ⟨bound_mono (c.start secrets).bound (by norm_num), fun s p r => bound_mono (sealed s p r).bound (by norm_num), fun _ _ _ => bound_pure _ _⟩
  unfold HonestProvers.renewingService
  refine few.renewals (fun _ => ?_) _
  exact bound_after c.linkTape fun _ => bound_after (bound_salts _) fun _ =>
    bound_before (bound_mono (c.release _ _ _ _ _ fun _ => l) (by norm_num)) fun _ => bound_pure _ _

/-- What clients are promised and told depends only on the lists of classes. -/
theorem same_classes {H H' : HonestProvers P} (e : H.scoresToTry = H'.scoresToTry) :
    H.ServesClients = H'.ServesClients ∧ H.ServesOpenings = H'.ServesOpenings ∧ H.ServesTurns = H'.ServesTurns ∧
      H.ServesRestored = H'.ServesRestored ∧ H.leakWithBits = H'.leakWithBits ∧ H.renewingLeak = H'.renewingLeak := by
  cases H; cases H'; cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (H : Fin (n + 1) → HonestProvers P) (ends : ∀ i, (H i).scoresToTry = (H 0).scoresToTry)
include ends

/-- With renewals, for any admitted turns. -/
theorem renewing_keys {links : Fin (n + 1) → Prop} (cheap : ∀ i, Cheap (H i) (links i)) (linked : ∀ i, links i) {budget e secrets admits} (t : StepCount)
    {S : Fin (n + 1) → ServiceSimulator _ _ _}
    (each : ∀ i, let limits := { (H i).renewingLimits t with admits }
      HoldsInEveryRun ((H i).renewingService budget secrets) limits ((H i).ServesTurns budget secrets) ∧
      ZeroKnowledgeBy (S i) ((H i).renewingService budget secrets) ((H i).renewingLeak secrets) limits e) (keys) :
    let Z := Service.drawn keys fun i => (H i).renewingService budget secrets
    let limits := { (H 0).renewingLimits t with admits }
    HoldsInEveryRun Z limits ((H 0).ServesTurns budget secrets) ∧
      ZeroKnowledgeBy (drawnSimulator S) Z ((H 0).renewingLeak secrets) limits (e + if keys.isSome then keyError t else 0) := by
  refine ⟨keys_holds (fun i => ?_) keys, keys_hides (fun i => ?_) (fun i => (cheap i).renewing (linked i) _ _) (price_renewals t (by norm_num)) rfl rfl keys⟩
  · rw [← (same_classes (ends i)).2.2.1]; exact (each i).1
  · rw [← (same_classes (ends i)).2.2.2.2.2]; exact (each i).2

omit ends in
theorem service_logs (H : HonestProvers P) (secrets) : Logs (H.service secrets) fun (s : H.State) l => { s with openings := l } := by
  refine ⟨fun h => ?_, fun h (s : H.State) m r => ⟨(((H.service secrets).batch { s with openings := [] } m r).run h).map
    fun x => (x.1, x.2.1, (ServiceState.openings x.2.2).headD (.empty, [])), fun l => ?_⟩,
    fun _ => some, fun _ _ _ _ => by rw [Option.bind_fun_some]; rfl⟩ <;>
    dsimp only [HonestProvers.service] <;>
    simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map, List.nil_append, List.headD_cons]

variable (runs : ∀ i, (H i).onlineRunsPerCopy = (H 0).onlineRunsPerCopy) {links : Fin (n + 1) → Prop} (cheap : ∀ i, Cheap (H i) (links i))
  {e : ℝ≥0∞} {secrets : P.Secrets} {S : Fin (n + 1) → ServiceSimulator P.interface (List (Option ℕ × ℕ)) (List ℕ)}
  (each : ∀ i, HoldsInEveryRun ((H i).service secrets) (H i).limits ((H i).ServesClients secrets) ∧
    HoldsInEveryRun ((H i).service secrets) (H i).limits ((H i).ServesOpenings secrets) ∧
    ZeroKnowledgeBy (S i) ((H i).service secrets) ((H i).leakWithBits secrets) (H i).limits e)
include runs each

theorem as_first (i) : HoldsInEveryRun ((H i).service secrets) (H 0).limits ((H 0).ServesClients secrets) ∧
    HoldsInEveryRun ((H i).service secrets) (H 0).limits ((H 0).ServesOpenings secrets) ∧
    ZeroKnowledgeBy (S i) ((H i).service secrets) ((H 0).leakWithBits secrets) (H 0).limits e := by
  have limits : (H i).limits = (H 0).limits := by simp only [HonestProvers.limits, finalReplyCount, runs i]
  obtain ⟨a, b, -, -, c, -⟩ := same_classes (ends i)
  rw [← a, ← b, ← c, ← limits]; exact each i

include cheap

/-- Without renewals. -/
theorem plain_keys (keys) : let Z := Service.drawn keys fun i => (H i).service secrets
    HoldsInEveryRun Z (H 0).limits ((H 0).ServesClients secrets) ∧ HoldsInEveryRun Z (H 0).limits ((H 0).ServesOpenings secrets) ∧
      ZeroKnowledgeBy (drawnSimulator S) Z ((H 0).leakWithBits secrets) (H 0).limits (e + if keys.isSome then 1 / 2 ^ 165 else 0) := by
  have k := as_first H ends runs each
  refine ⟨keys_holds (k · |>.1) keys, keys_holds (k · |>.2.1) keys, hides_mono
    (copy_hides (k · |>.2.2) (fun i => (cheap i).service _) le_rfl (min_le_right ..) keys) (add_le_add le_rfl ?_)⟩
  obtain _ | K := keys
  · exact le_rfl
  rw [Option.elim_some, Option.isSome_some, if_pos rfl]
  split_ifs
  exacts [ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by norm_num)) _, le_rfl]

end Proofs.Keys
