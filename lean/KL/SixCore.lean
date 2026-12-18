-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SixCore.lean: a service read as an argument of the definition that has the secrets as its index. The committer starts the service and makes all links ahead; the prover serves one batch and keeps nothing. After KL/WholeBridge. Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part. -/
import KL.WholeSealed
import KL.GlueIndex
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open CommitAndProve Function FlashProve FlashProve.Compiler Ride Star WithLinks
open RandomizedOracleAlgorithm (each)
variable {J : Interface} {n : ℕ} {Ix X W IVK Pf Now Later : Type}
/-- How an instance is served: in which kit and on which copy, in which batch and at which place of it, and how key and proof are read off. -/
structure Counter (J : Interface) (n : ℕ) (X W IVK Pf : Type) where
  kit : X → Fin n
  copy : X → ℕ
  links : Fin n → ℕ
  link : Fin n → J.Mode
  mode : X → J.Mode
  request : X → ClientRequest
  members : X → W → List (ClientRequest × Bool)
  place : X → W → ℕ
  key : Commitment × J.Published → IVK
  proof : Commitment × J.Published → X → J.BatchFile → Option J.Package → Pf
/-- The states before the first link and after each. -/
def Service.chain (t : Service J) (link : J.Mode) : ℕ → t.State → RandomizedOracleAlgorithm (List t.State)
  | 0, σ => .done [σ]
  | k + 1, σ => (t.batch σ link []).bind fun y => (chain t link k y.2.2).bind fun l => .done (σ :: l)
namespace Counter
variable (D : Counter J n X W IVK Pf)
/-- **The argument.** A copy beyond the last link counts as the first. -/
def argument (t : Service J) (V : IVK → X → Pf → OracleAlgorithm 256 Bool) : Argument 256 Ix X W IVK ((Commitment × J.Published) × t.State × (Fin n → List t.State)) Pf where
  C _ := (t.start.bind fun y => (each fun k => t.chain (D.link k) (D.links k) y.2.2).bind fun stages => .done (D.key (y.1, y.2.1), (y.1, y.2.1), y.2.2, stages)).toCommitAndProve
  P key x w := ((t.batch ((key.2.2 (D.kit x)).getD (D.copy x) key.2.1) (D.mode x) ((D.members x w).map (·.1))).bind fun y => .done (D.proof key.1 x y.1 (some (y.2.1 (D.place x w))))).toCommitAndProve
  V := V
/-- **The simulator**: that of the service. It makes a link when an instance names a later copy, and what it is told follows from the instance. -/
def simulator (sim : ServiceSimulator J Now Later) (atLink : Now) (atBatch : X → Now) : CommitAndProve.Simulator 256 Unit IVK X Pf where
  St := (Commitment × J.Published) × (Fin n → ℕ) × sim.State
  init _ proofs := (sim.start (proofs + ∑ k, D.links k)).map fun started => (D.key (started.1, started.2.1), (started.1, started.2.1), 0, started.2.2)
  answer s input := (sim.query s.2.2 input).map fun out => (out.1, s.1, s.2.1, out.2)
  prove s x := (if s.2.1 (D.kit x) < D.copy x then (sim.batch s.2.2 (D.link (D.kit x)) [] atLink).map (·.2.2) else PMF.pure s.2.2).bind fun state =>
    (sim.batch state (D.mode x) [D.request x] (atBatch x)).map fun made => (D.proof s.1 x made.1 (some (made.2.1 0)), s.1, update s.2.1 (D.kit x) (D.copy x), made.2.2)
end Counter

/-! ## A service without memory -/

abbrev bump (j : Fin n → ℕ) (k : Fin n) : Fin n → ℕ := update j k (j k + 1)
section
variable {S M O : Type} (step : S → M → List ClientRequest → PMF (O × S)) (who : M → Fin n) (renews : M → Bool) (budget : Fin n → LinkBudget)
/-- "Like k j b σ τ": for kit k both states have made the same j links, and σ has served b batches since. -/
structure Acts (Like : Fin n → ℕ → ℕ → S → S → Prop) : Prop where
  same : ∀ {k j b σ τ} m l, Like k j b σ τ → who m = k → b < (budget k).batches → renews m = false → (step σ m l).map (·.1) = (step τ m l).map (·.1) ∧ ∀ y ∈ (step σ m l).support, Like k j (b + 1) y.2 τ
  other : ∀ {k j b σ τ} m l, Like k j b σ τ → who m ≠ k → ∀ y ∈ (step σ m l).support, Like k j b y.2 τ
  renew : ∀ {k j b σ τ} m, Like k j b σ τ → who m = k → j < (budget k).links → renews m = true → ∃ (F : Type) (μ : PMF F) (f g : F → O × S),
    step σ m [] = μ.map f ∧ step τ m [] = μ.map g ∧ ∀ a ∈ μ.support, Like k (j + 1) 0 (f a).2 (g a).2
def Memoryless (first : S → Prop) : Prop := ∃ Like, Acts step who renews budget Like ∧ ∀ σ, first σ → ∀ k, Like k 0 0 σ σ
end
/-- What a batch shows depends on the links of its kit alone. -/
def Service.Calm (t : Service J) (who : J.Mode → Fin n) (renews : J.Mode → Bool) (budget : Fin n → LinkBudget) : Prop :=
  ∀ h, Memoryless (fun σ m l => ((t.batch σ m l).run h).map fun y => ((y.1, y.2.1), y.2.2)) who renews budget fun σ => ∃ y ∈ (t.start.run h).support, y.2.2 = σ

/-! ## Proofs -/

structure Party (X W Pf : Type) where
  St : Type
  answer : St → RandomOracleDomain → PMF (CommitAndProve.Digest 256 × St)
  prove : St → X → W → PMF (Pf × St)
def Party.loop (S : Party X W Pf) (Z : ViewEnv 256 IVK X W Pf) : AdvVerifier 256 X Pf → ℕ → CommitAndProve.View 256 IVK X Pf → S.St → PMF (CommitAndProve.View 256 IVK X Pf)
  | .halt, _, v, _ | .request _, 0, v, _ => PMF.pure v
  | .query q k, n, v, s => (S.answer s q).bind fun out => loop S Z (k out.1) n { v with trace := v.trace ++ [(q, out.1)] } out.2
  | .sample m k, n, v, s => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => loop S Z (k r) n { v with coins := v.coins ++ [r.val] } s
  | .request k, n + 1, v, s => (Z v).elim (PMF.pure v) fun x => (S.prove s x.1 x.2).bind fun out => loop S Z (k x.1 out.1) n { v with sessions := v.sessions ++ [(x.1, out.1)] } out.2
variable {Z : ViewEnv 256 IVK X W Pf}
abbrev Party.ideal {PP} (S : CommitAndProve.Simulator 256 PP IVK X Pf) : Party X W Pf := ⟨S.St, S.answer, fun s x _ => S.prove s x⟩
abbrev Party.real {K} (A : Argument 256 Ix X W IVK K Pf) (h : Hash) : Party X W Pf := ⟨K, fun key q => PMF.pure (h q, key), fun key x w => ((A.P key x w).run h).map (·, key)⟩
theorem Party.ideal_eq {PP} (S : CommitAndProve.Simulator 256 PP IVK X Pf) : ∀ (V : AdvVerifier 256 X Pf) n v s, idealLoop S Z V n v s = (ideal S).loop Z V n v s
  | .halt, _, _, _ | .request _, 0, _, _ => by rw [idealLoop, loop]
  | .query q k, n, v, s => by rw [idealLoop, loop]; exact congrArg _ (funext fun _ => ideal_eq S ..)
  | .sample m k, n, v, s => by rw [idealLoop, loop]; exact congrArg _ (funext fun _ => ideal_eq S ..)
  | .request k, n + 1, v, s => by
    rw [idealLoop, loop]; rcases Z v with _ | ⟨x, w⟩; · rfl
    exact congrArg (PMF.bind _) (funext fun _ => ideal_eq S ..)
theorem Party.real_eq {K} (A : Argument 256 Ix X W IVK K Pf) (h key) : ∀ (V : AdvVerifier 256 X Pf) n v, (realLoop A Z key V n v).run h = (real A h).loop Z V n v key
  | .halt, _, _ | .request _, 0, _ => by rw [realLoop, loop]; rfl
  | .query q k, n, v => by rw [realLoop, loop]; exact .symm ((PMF.pure_bind ..).trans (real_eq A h key _ n _).symm)
  | .sample m k, n, v => by rw [realLoop, loop]; exact congrArg _ (funext fun r => real_eq A h key _ n _)
  | .request k, n + 1, v => by
    rw [realLoop, loop]; rcases Z v with _ | ⟨x, w⟩; · rfl
    exact (CommitAndProve.run_bind ..).trans (.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun π => (real_eq A h key _ n _).symm))))
section
open Posting
variable {Out : Type} (log : Out → QueryLog)
def Logs : Tree J Out → QueryLog → Prop
  | .stop o, l => log o = l
  | .query x k, l => ∀ d, Logs (k d) (l ++ [(x, d)])
  | .sample _ k, l => ∀ d, Logs (k d) l
  | .nextBatch o _ k, l => log o = l ∧ ∀ d, Logs (k d) l
  | .askPart _ _ k, l => ∀ d, Logs (k d) l
theorem logged {root} (U : World PMF J) : ∀ (t : Tree J Out) (n : ℕ) (u : ServiceView J) (σ : U.State), InStep root u t → Logs log t u.queryLog →
    ∀ v ∈ (U.steps (scheduler root) t.erase n u σ).support, log (Posting.back root v) = v.queryLog
  | .stop _, _, u, _, a, b, v, m | .nextBatch .., 0, u, _, a, ⟨b, _⟩, v, m => by
    obtain rfl : v = u := (PMF.mem_support_pure_iff ..).1 m
    simp only [Posting.back, a [] [] [] [], Tree.replay]; exact b
  | .query _ k, _, _, _, a, b, v, m => let ⟨y, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; logged U (k y.1) _ _ _ (a.query _) (b _) v m
  | .sample _ k, _, _, _, a, b, v, m => let ⟨y, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; logged U (k y) _ _ _ (a.sample _) (b _) v m
  | .askPart _ _ k, _, _, _, a, b, v, m => let ⟨y, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; logged U (k y.1) _ _ _ (a.part _) (b _) v m
  | .nextBatch _ c k, n + 1, u, _, a, b, v, m => by
    have e : scheduler root u = some c := by simp only [scheduler, a [] [] [] [], Tree.replay]
    simp only [Tree.erase, World.steps, e] at m
    obtain ⟨y, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact logged U (k y.1) _ _ _ (a.batch _) (b.2 _) v m
end
namespace Counter
variable (D : Counter J n X W IVK Pf)
abbrev batch (x : X) (w : W) : Batch J.Mode := ⟨D.mode x, D.members x w⟩
abbrev read (pub : Commitment × J.Published) (x : X) (s : Shown J) : Pf := D.proof pub x s.2.1 (s.2.2.head?.map (·.2))
def tree (Z : ViewEnv 256 IVK X W Pf) (pub : Commitment × J.Published) : AdvVerifier 256 X Pf → ℕ → CommitAndProve.View 256 IVK X Pf → (Fin n → ℕ) → Posting.Tree J (CommitAndProve.View 256 IVK X Pf)
  | .halt, _, v, _ | .request _, 0, v, _ => .stop v
  | .query q k, n, v, j => .query q fun d => tree Z pub (k d) n { v with trace := v.trace ++ [(q, d)] } j
  | .sample m k, n, v, j => .sample m fun d => tree Z pub (k d) n { v with coins := v.coins ++ [d.val] } j
  | .request k, n + 1, v, j => (Z v).elim (.stop v) fun x =>
    if j (D.kit x.1) < D.copy x.1 then .nextBatch v ⟨D.link (D.kit x.1), []⟩ fun _ => .nextBatch v (D.batch x.1 x.2) fun s =>
      tree Z pub (k x.1 (D.read pub x.1 s)) n { v with sessions := v.sessions ++ [(x.1, D.read pub x.1 s)] } (bump j (D.kit x.1))
    else .nextBatch v (D.batch x.1 x.2) fun s => tree Z pub (k x.1 (D.read pub x.1 s)) n { v with sessions := v.sessions ++ [(x.1, D.read pub x.1 s)] } j
theorem tree_ok {Q : Batch J.Mode → Prop} (fits : ∀ v x w, Z v = some (x, w) → Q (D.batch x w) ∧ (0 < D.copy x → Q ⟨D.link (D.kit x), []⟩)) (pub) : ∀ (V : AdvVerifier 256 X Pf) n v j (q q' p s : ℕ), V.QueryBound q → q ≤ q' →
    let t := D.tree Z pub V n v j; t.Batches Q ∧ t.erase.Bounded q' p s ∧ Logs (·.trace) t v.trace
  | .halt, _, _, _, _, _, _, _, _, _ | .request _, 0, _, _, _, _, _, _, _, _ => ⟨trivial, trivial, rfl⟩
  | .query .., _, _, _, 0, _, _, _, h, _ => h.elim
  | .query x k, n, v, j, q + 1, q', p, s, h, le => have g d := tree_ok fits pub (k d) n { v with trace := v.trace ++ [(x, d)] } j q (q' - 1) p s (h d) (by omega)
    ⟨fun d => (g d).1, ⟨by omega, fun d => (g d).2.1⟩, fun d => (g d).2.2⟩
  | .sample _ k, n, v, j, q, q', p, s, h, le => have g d := tree_ok fits pub (k d) n { v with coins := v.coins ++ [d.val] } j q q' p s (by cases q <;> exact h d) le
    ⟨fun d => (g d).1, fun d => (g d).2.1, fun d => (g d).2.2⟩
  | .request k, n + 1, v, j, q, q', p, s, h, le => by
    have g x π j s := tree_ok fits pub (k x π) n { v with sessions := v.sessions ++ [(x, π)] } j q q' p s (by cases q <;> exact h ..) le
    rw [tree]; rcases e : Z v with _ | ⟨x, w⟩; · exact ⟨trivial, trivial, rfl⟩
    obtain ⟨a, b⟩ := fits _ _ _ e
    simp only [Option.elim]; split
    · exact ⟨⟨b (by omega), fun _ => ⟨a, fun _ => (g _ _ _ 0).1⟩⟩, fun _ _ => (g ..).2.1, rfl, fun _ => ⟨rfl, fun _ => (g _ _ _ 0).2.2⟩⟩
    · exact ⟨⟨a, fun _ => (g _ _ _ 0).1⟩, fun _ => (g ..).2.1, rfl, fun _ => (g _ _ _ 0).2.2⟩
variable (budget : Fin n → LinkBudget) (N : ℕ) (pub : Commitment × J.Published)
structure Stands (l : List (X × Pf)) (j b : Fin n → ℕ) (m left : ℕ) : Prop where
  last : ∀ k, ((l.filter (D.kit ·.1 = k)).getLast?.map (D.copy ·.1)).getD 0 = j k
  count : ∀ k, b k ≤ (l.filter (D.kit ·.1 = k)).countP (D.copy ·.1 = j k)
  length : l.length + m = N
  left : m + Desk.spare budget j ≤ left
variable (ok : X → W → Prop) (U : World PMF J) (S : Party X W Pf)
structure Follows (Holds : U.State → PMF S.St → (Fin n → ℕ) → (Fin n → ℕ) → Prop) : Prop where
  draw : ∀ m, U.draw m = PMF.uniformOfFintype _
  answers : ∀ σ ν j b q, Holds σ ν j b → ∃ next : _ → PMF S.St, ν.bind (S.answer · q) = (U.query σ q).bind (fun out => (next out).map (out.1, ·)) ∧ ∀ out ∈ (U.query σ q).support, Holds out.2 (next out) j b
  links : ∀ σ ν j b x w, Holds σ ν j b → D.copy x = j (D.kit x) + 1 → D.copy x ≤ (budget (D.kit x)).links → ok x w → ∃ (F : Type) (μ : PMF F) (f : F → _) (next : F → PMF S.St), U.batch σ ⟨D.link (D.kit x), []⟩ = μ.map f ∧
    ν.bind (S.prove · x w) = μ.bind (fun a => (next a).bind (S.prove · x w)) ∧ ∀ a ∈ μ.support, Holds (f a).2 (next a) (bump j (D.kit x)) (update b (D.kit x) 0)
  proves : ∀ σ ν j b x w, Holds σ ν j b → D.copy x = j (D.kit x) → b (D.kit x) < (budget (D.kit x)).batches → ok x w → ∃ next : _ → PMF S.St,
    ν.bind (S.prove · x w) = (U.batch σ (D.batch x w)).bind (fun out => (next out).map (D.read pub x out.1, ·)) ∧ ∀ out ∈ (U.batch σ (D.batch x w)).support, Holds out.2 (next out) j (bump b (D.kit x))
variable {D budget N pub ok U S}
theorem steps (valid : ∀ v x w, Z v = some (x, w) → ok x w) (keeps : ∀ v x w, v.sessions.length < N → Z v = some (x, w) → InTurns D.kit D.copy budget v.sessions x) {Holds} (F : D.Follows budget pub ok U S Holds) :
    ∀ (V : AdvVerifier 256 X Pf) (m left : ℕ) (v σ ν j b), Holds σ ν j b → D.Stands budget N v.sessions j b m left → (D.tree Z pub V m v j).out U left σ = ν.bind (S.loop Z V m v)
  | .halt, _, _, _, _, _, _, _, _, _ | .request _, 0, _, _, _, _, _, _, _, _ => (PMF.bind_const ..).symm
  | .query q k, m, left, v, σ, ν, j, b, holds, at' => by
    obtain ⟨next, law, each⟩ := F.answers σ ν j b q holds
    rw [show S.loop Z (.query q k) m v = fun s => _ from funext fun s => by rw [Party.loop], ← PMF.bind_bind, law, PMF.bind_bind]
    refine bind_on fun out mem => ?_
    rw [PMF.bind_map]; exact steps valid keeps F (k out.1) m left _ out.2 _ j b (each out mem) at'
  | .sample _ k, m, left, v, σ, ν, j, b, holds, at' => by
    rw [show S.loop Z (.sample _ k) m v = fun s => _ from funext fun s => by rw [Party.loop], PMF.bind_comm, ← F.draw]
    exact congrArg (PMF.bind _) (funext fun r => steps valid keeps F (k r) m left { v with coins := v.coins ++ [r.val] } σ ν j b holds at')
  | .request k, m + 1, left, v, σ, ν, j, b, holds, at' => by
    obtain ⟨left, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by have := at'.left; omega⟩
    rw [show S.loop Z (.request k) (m + 1) v = fun s => _ from funext fun s => by rw [Party.loop], tree]
    rcases chosen : Z v with _ | ⟨x, w⟩; · exact (PMF.bind_const ..).symm
    obtain ⟨order, few, quota⟩ := keeps _ _ _ (by have := at'.length; omega) chosen
    have cl : (fun y : X × Pf => @decide (D.kit y.1 = D.kit x) (Classical.propDecidable _)) = fun y => decide (D.kit y.1 = D.kit x) := funext fun _ => by congr
    rw [cl] at order quota
    have serve (left σ ν j' b') (holds : Holds σ ν j' b') (now : D.copy x = j' (D.kit x)) (other : ∀ i ≠ D.kit x, j' i = j i ∧ b' i = b i)
        (le : b' (D.kit x) ≤ (v.sessions.filter (D.kit ·.1 = D.kit x)).countP (D.copy ·.1 = D.copy x)) (room : m + Desk.spare budget j' ≤ left) :
        (Posting.Tree.nextBatch v (D.batch x w) fun s => D.tree Z pub (k x (D.read pub x s)) m { v with sessions := v.sessions ++ [(x, D.read pub x s)] } j').out U (left + 1) σ =
          (ν.bind (S.prove · x w)).bind fun out => S.loop Z (k x out.1) m { v with sessions := v.sessions ++ [(x, out.1)] } out.2 := by
      obtain ⟨ν', law, each⟩ := F.proves σ ν j' b' x w holds now (le.trans_lt quota) (valid _ _ _ chosen)
      rw [law, PMF.bind_bind]
      refine bind_on fun out mem => ?_
      rw [PMF.bind_map]
      refine steps valid keeps F _ m left _ out.2 _ j' _ (each out mem) ⟨fun i => ?_, fun i => ?_, by have := at'.length; simp; omega, room⟩ <;> by_cases e : D.kit x = i
      · subst e; simp [now]
      · simpa [e, (other i (Ne.symm e)).1] using at'.last i
      · subst e; simpa [← now] using le
      · simpa [e, other i (Ne.symm e), update_of_ne (Ne.symm e)] using at'.count i
    simp only [Option.elim]; rw [← PMF.bind_bind]
    rcases order with e | e <;> rw [at'.last] at e
    · rw [if_neg (by omega)]; exact serve left σ ν j b holds e (fun _ _ => ⟨rfl, rfl⟩) (e ▸ at'.count _) (by have := at'.left; omega)
    obtain ⟨_, μ, f, next, a, law, each⟩ := F.links σ ν j b x w holds e few (valid _ _ _ chosen)
    have more : Desk.spare budget (bump j (D.kit x)) + 1 = Desk.spare budget j := by convert Desk.spare_bump budget (j := j) (k := D.kit x) (by omega); unfold bump Desk.bump; congr; exact Subsingleton.elim ..
    obtain ⟨left, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by have := at'.left; omega⟩
    rw [if_pos (by omega), law, PMF.bind_bind, Posting.Tree.out, a]
    refine (PMF.bind_map ..).trans (bind_on fun c mem => ?_)
    exact serve left (f c).2 _ _ _ (each c mem) (by rw [bump, update_self, e]) (fun i n => ⟨update_of_ne n .., update_of_ne n ..⟩) (by rw [update_self]; exact Nat.zero_le _) (by have := at'.left; omega)
variable (D) in
/-- The instance's client is the one member that shows its package. -/
def Seated (x : X) (w : W) : Prop := (D.members x w).zipIdx.filter (·.1.2) = [((D.request x, true), D.place x w)]
theorem Seated.corrupted {x w} (k : D.Seated x w) : (D.batch x w).corrupted = [D.request x] := by
  have e (l : List (ClientRequest × Bool)) (i) : l.filter (·.2) = ((l.zipIdx i).filter (·.1.2)).map (·.1) := by
    induction l generalizing i with
    | nil => rfl
    | cons a l ih => simp only [List.zipIdx_cons, List.filter_cons, ih (i + 1)]; split <;> rfl
  rw [Batch.corrupted, e _ 0, k]; rfl
theorem ideal {sim : ServiceSimulator J Now Later} {leak count atLink atBatch} (told : ∀ x w, ok x w → D.Seated x w ∧ (∃ l, leak (D.batch x w) = PMF.pure (atBatch x, l)) ∧ (0 < D.copy x → ∃ l, leak ⟨D.link (D.kit x), []⟩ = PMF.pure (atLink, l))) :
    D.Follows budget pub ok (sim.world leak count) (.ideal (D.simulator sim atLink atBatch)) fun σ ν j _ => ν = PMF.pure (pub, j, σ.1) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · rintro σ _ j b q rfl
    refine ⟨fun out => PMF.pure (pub, j, out.2.1), ?_, fun _ _ => rfl⟩
    simp only [simulator, ServiceSimulator.world, PMF.pure_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]; rfl
  · rintro σ _ j b x w rfl e - yes
    obtain ⟨l, a⟩ := (told x w yes).2.2 (by omega)
    refine ⟨_, sim.batch σ.1 (D.link (D.kit x)) [] atLink, fun y => ((D.link (D.kit x), y.1, []), y.2.2, σ.2 ++ [l]), fun y => PMF.pure (pub, bump j (D.kit x), y.2.2), ?_, ?_, fun _ _ => rfl⟩
    · simp only [ServiceSimulator.world, a, bind, pure, PMF.pure_bind]; rfl
    · simp only [simulator, PMF.pure_bind, e, Nat.lt_succ_self, if_true, bump, update_self, update_idem, lt_self_iff_false, if_false, PMF.bind_map, Function.comp_def]
  · rintro σ _ j b x w rfl e - yes
    obtain ⟨seated, ⟨l, a⟩, -⟩ := told x w yes
    have law : (sim.world leak count).batch σ (D.batch x w) = (sim.batch σ.1 (D.mode x) [D.request x] (atBatch x)).map fun y => ((D.mode x, y.1, [(D.request x, y.2.1 0)]), y.2.2, σ.2 ++ [l]) := by
      simp only [ServiceSimulator.world, a, bind, pure, PMF.pure_bind, seated.corrupted]; rfl
    refine ⟨fun out => PMF.pure (pub, j, out.2.1), ?_, fun out mem => rfl⟩
    simp only [law, simulator, PMF.pure_bind, e, update_eq_self, lt_self_iff_false, if_false, PMF.pure_map]; exact .symm ((PMF.bind_map ..).trans rfl)
theorem chain_head {t : Service J} {link h k σ l} (m : l ∈ ((t.chain link k σ).run h).support) : l[0]? = some σ := by
  cases k
  · cases (PMF.mem_support_pure_iff ..).1 m; rfl
  · obtain ⟨_, -, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m; rfl
variable {t : Service J} {who : J.Mode → Fin n} {renews : J.Mode → Bool}
theorem real {h Like first V} (acts : Acts (fun σ m l => ((t.batch σ m l).run h).map fun y => ((y.1, y.2.1), y.2.2)) who renews budget Like) (links : ∀ k, D.links k = (budget k).links)
    (roles : ∀ x w, ok x w → D.Seated x w ∧ (who (D.mode x) = D.kit x ∧ renews (D.mode x) = false) ∧ (0 < D.copy x → who (D.link (D.kit x)) = D.kit x ∧ renews (D.link (D.kit x)) = true)) :
    D.Follows budget pub ok (t.world.at h) (.real (D.argument (Ix := Ix) t V) h) fun σ ν j b => ∃ (made : Fin n → List t.State) (now : Fin n → t.State),
      ν = ((each fun k => (t.chain (D.link k) (D.links k - j k) (now k)).bind fun rest => .done (made k ++ rest)).run h).map (pub, first, ·) ∧ ∀ k, (made k).length = j k ∧ Like k (j k) (b k) σ (now k) := by
  have turn σ b : (t.world.at h).batch σ b = (((t.batch σ b.mode (b.members.map (·.1))).run h).map fun y => ((y.1, y.2.1), y.2.2)).map fun y =>
      ((b.mode, y.1.1, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.1.2 member.2)), y.2) := (run_map ..).trans (.symm (by exact PMF.map_comp ..))
  refine ⟨fun _ => PMF.bind_pure _, fun σ ν c b q k => ⟨fun _ => ν, .symm ((PMF.pure_bind ..).trans rfl), fun out u => ?_⟩, ?_, ?_⟩
  · cases (PMF.mem_support_pure_iff ..).1 u; exact k
  · rintro σ _ c b x w ⟨made, now, rfl, k⟩ e few yes
    obtain ⟨u, v⟩ := (roles x w yes).2.2 (by omega)
    generalize D.kit x = j at e few u v ⊢
    obtain ⟨F, μ, f, g, a, a', each'⟩ := acts.renew (D.link j) (k j).2 u (by omega) v
    let G (made : Fin n → List t.State) (now : Fin n → t.State) (c : Fin n → ℕ) k := (t.chain (D.link k) (D.links k - c k) (now k)).bind fun rest => .done (made k ++ rest)
    refine ⟨F, μ, fun z => ((D.link j, (f z).1.1, []), (f z).2), fun z => ((each (G (update made j (made j ++ [now j])) (update now j (g z).2) (bump c j))).run h).map (pub, first, ·), ?_, ?_, fun z m => ⟨_, _, rfl, fun l => ?_⟩⟩
    · rw [turn]; exact (congrArg _ a).trans (PMF.map_comp ..)
    · rw [← PMF.bind_bind]; congr 1
      refine Eq.trans (congrArg (PMF.map _) ?_) (PMF.map_bind ..)
      rw [each_first (g := G made now c) j fun _ _ => rfl, funext fun z => each_first (f := G (update made j (made j ++ [now j])) (update now j (g z).2) (bump c j)) (g := G made now c) j fun l n => by simp only [G, bump, ne_eq, n, not_false_eq_true, update_of_ne], ← PMF.bind_bind]
      congr 1
      have s : ((t.batch (now j) (D.link j) []).run h).map (·.2.2) = μ.map fun z => (g z).2 := by have := congrArg (PMF.map Prod.snd) a'; simp only [PMF.map_comp] at this; exact this
      simp only [G, update_self, show D.links j - c j = D.links j - (c j + 1) + 1 by rw [links]; omega, Service.chain, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, List.append_assoc, List.singleton_append]
      have := congrArg (PMF.bind · fun σ => ((t.chain (D.link j) (D.links j - (c j + 1)) σ).run h).bind fun a => PMF.pure (made j ++ now j :: a)) s
      simp only [PMF.bind_map] at this; exact this
    · by_cases n : l = j; swap
      · simp only [bump, ne_eq, n, not_false_eq_true, update_of_ne]
        exact ⟨(k l).1, acts.other _ [] (k l).2 (u.symm ▸ Ne.symm n) _ (a ▸ (PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩)⟩
      subst n; simp only [update_self]
      exact ⟨by simpa using (k l).1, each' z m⟩
  rintro σ _ c b x w ⟨made, now, rfl, k⟩ e lt yes
  obtain ⟨seated, ⟨u, v⟩, -⟩ := roles x w yes
  obtain ⟨same, stays⟩ := acts.same (D.mode x) ((D.members x w).map (·.1)) (k _).2 u lt v
  rw [turn]
  refine ⟨fun _ => _, ?_, fun out m => ⟨made, now, rfl, fun l => ?_⟩⟩
  · refine .symm ((PMF.bind_map ..).trans ((PMF.bind_comm ..).trans (bind_on fun key m => .symm ?_)))
    obtain ⟨stages, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m; obtain ⟨rest, r, a⟩ := mem_map_run (mem_each m' (D.kit x))
    have here : (stages (D.kit x)).getD (D.copy x) first = now (D.kit x) := by
      rw [a, e, ← (k _).1, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self, chain_head r]; rfl
    let out (y : J.BatchFile × (ℕ → J.Package)) := (D.proof pub x y.1 (some (y.2 (D.place x w))), pub, first, stages)
    have := congrArg (PMF.map out) same
    simp only [PMF.map_comp] at this
    simp only [argument, RandomizedOracleAlgorithm.run_toCommitAndProve, run_map, here, PMF.map_comp, show (D.members x w).zipIdx.filter _ = _ from seated]
    exact this.symm.trans (.symm ((PMF.bind_map ..).trans rfl))
  obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  by_cases n : l = D.kit x
  · subst n; exact ⟨(k _).1, by rw [bump, update_self]; exact stays y m'⟩
  · exact ⟨(k _).1, by rw [bump, update_of_ne n]; exact acts.other _ _ (k l).2 (u.symm ▸ Ne.symm n) y m'⟩
section
variable {R : IndexedRelation Ix X W Unit} {i : Ix} (keeps : ∀ v x w, v.sessions.length < N → Z v = some (x, w) → InTurns D.kit D.copy budget v.sessions x)
  {sim : ServiceSimulator J Now Later} {leak : Batch J.Mode → PMF (Now × Later)} {limits : Limits J.Mode} {atLink : Now} {atBatch : X → Now} {q : ℕ} {U : IVK → AdvVerifier 256 X Pf} (few : ∀ c, (U c).QueryBound q) (links : ∀ k, D.links k = (budget k).links)
  (within : N + ∑ k, D.links k ≤ limits.batches ∧ q ≤ limits.queries) (admits : ∀ v x w, Z v = some (x, w) → limits.admits (D.mode x) ((D.members x w).map (·.1)) ∧ (0 < D.copy x → limits.admits (D.link (D.kit x)) []))
  (told : ∀ x w, (∃ v, Z v = some (x, w)) → D.Seated x w ∧ (∃ l, leak (D.batch x w) = PMF.pure (atBatch x, l)) ∧ (0 < D.copy x → ∃ l, leak ⟨D.link (D.kit x), []⟩ = PMF.pure (atLink, l)))
abbrev root (D : Counter J n X W IVK Pf) (N : ℕ) (Z : ViewEnv 256 IVK X W Pf) (U : IVK → AdvVerifier 256 X Pf) (c : Commitment) (pub : J.Published) := D.tree Z (c, pub) (U (D.key (c, pub))) N ⟨D.key (c, pub), [], [], []⟩ 0
include few within admits in
theorem root_ok (c pub) : let t := D.root N Z U c pub; t.Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ t.erase.Bounded limits.queries limits.parts 0 ∧ Logs (·.trace) t [] :=
  D.tree_ok (Z := Z) (Q := fun b => limits.admits b.mode (b.members.map (·.1))) admits (c, pub) _ N ⟨D.key (c, pub), [], [], []⟩ 0 q _ limits.parts 0 (few _) within.2
def run : Run J limits := ⟨Posting.scheduler (D.root N Z U), fun c p => (D.root N Z U c p).erase, N + ∑ k, D.links k,
  fun _ b m => Posting.Tree.replay_batch _ (root_ok few within admits ..).1 _ _ _ _ b m, fun _ _ => (root_ok few within admits ..).2.1, within.1⟩
include links in
theorem first : D.Stands budget N [] 0 0 N (N + ∑ k, D.links k) := ⟨fun _ => rfl, fun _ => Nat.zero_le _, Nat.zero_add _, by simp only [Desk.spare, links]; rfl⟩
include keeps links told
theorem ideal_eq : let r := run few within admits; ((sim.world leak r.batchCount).experiment r.scheduler r.adversary r.batchCount).map (Posting.back (D.root N Z U)) = idealExp R (D.simulator sim atLink atBatch) U Z i N := by
  refine (Extending.experiment_back (sim.world leak (N + ∑ k, D.links k)) (D.root N Z U) _).trans ((PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_map ..).symm))
  exact (steps (ok := fun x w => ∃ v, Z v = some (x, w)) (fun v _ _ e => ⟨v, e⟩) keeps (ideal told) _ N _ _ (y.2.2, []) _ 0 0 rfl (first links)).trans ((PMF.pure_bind ..).trans (Party.ideal_eq ..).symm)
include few within admits
/-- The simulator's answers agree if those of the service's simulator do. -/
theorem consistent (agrees : sim.AnswersConsistently leak limits) : prob (idealExp R (D.simulator sim atLink atBatch) U Z i N) {v | ¬ v.trace.Consistent} = 0 := by
  rw [← ideal_eq keeps few links within admits told]
  refine (eventProbability_map _ _ _).trans ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun v m bad => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 (agrees (run few within admits))) m ?_))
  obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have := logged (·.trace) _ _ _ _ _ (fun _ _ _ _ => rfl) (root_ok few within admits ..).2.2 v m
  exact fun c => bad (by rw [← this] at c; exact c)
/-- **Zero knowledge of a service without memory is privacy of the argument**, for N sessions in order and quota, at N turns and one for each link. -/
theorem near {V ζ} (calm : t.Calm who renews budget) (hides : ZeroKnowledgeBy sim t leak limits ζ)
    (roles : ∀ x, (who (D.mode x) = D.kit x ∧ renews (D.mode x) = false) ∧ (0 < D.copy x → who (D.link (D.kit x)) = D.kit x ∧ renews (D.link (D.kit x)) = true)) :
    SD (fun T => Pr (realExp (D.argument t V) U Z i N) fun _ => T) (fun T => prob (idealExp R (D.simulator sim atLink atBatch) U Z i N) T) ≤ ζ := by
  let r := run few within admits
  have real (h) : ((t.world.experiment r.scheduler r.adversary r.batchCount).mapResult (Posting.back (D.root N Z U))).run h = (realExp (D.argument t V) U Z i N).run h := by
    rw [RandomizedOracleAlgorithm.run_mapResult, World.experiment_at]
    refine (Extending.experiment_back (t.world.at h) (D.root N Z U) _).trans ?_
    show (t.start.run h).bind _ = (((D.argument t V).C i).bind _).run h
    simp only [CommitAndProve.run_bind, argument, RandomizedOracleAlgorithm.run_toCommitAndProve, Ride.run_bind h _ t.start, PMF.bind_bind, run_map]
    refine bind_on fun y mem => ?_
    obtain ⟨Like, acts, begins⟩ := calm h
    refine (steps (ok := fun x w => ∃ v, Z v = some (x, w)) (fun v _ _ e => ⟨v, e⟩) keeps (real (Ix := Ix) (V := V) (first := y.2.2) acts links fun x w y => ⟨(told x w y).1, roles x⟩) _ N _ _ y.2.2 _ 0 0
      ⟨fun _ => [], fun _ => y.2.2, rfl, fun k => ⟨rfl, begins _ ⟨y, mem, rfl⟩ k⟩⟩ (first links)).trans ?_
    rw [each_map (g := fun k => (t.chain (D.link k) (D.links k - (0 : Fin n → ℕ) k) y.2.2).bind fun rest => .done ([] ++ rest)) (f := fun k => t.chain (D.link k) (D.links k) y.2.2) (fun _ => id) fun j => run_map .., PMF.map_comp, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun key => (Party.real_eq ..).symm)
  have real' : Prob ((t.world.experiment r.scheduler r.adversary r.batchCount).mapResult (Posting.back (D.root N Z U))) = fun T => Pr (realExp (D.argument t V) U Z i N) fun _ => T := by
    funext T
    rw [Prob_eq_Pr]
    simp only [Pr, PrCoins, RandomizedOracleAlgorithm.run_toCommitAndProve, real]
  have := (statisticalDistance_images_le _ _ (Posting.back (D.root N Z U))).trans (hides r).1
  rwa [real', ideal_eq keeps few links within admits told] at this
end
def asking : ℕ → Adversary J
  | 0 => .stop
  | k + 1 => .nextBatch fun _ => asking k
theorem asking_ok (q p) : ∀ k s, (asking (J := J) k).Bounded q p s
  | 0, _ => trivial
  | k + 1, _ => fun _ => asking_ok q p k _
theorem walks {h link b c} : ∀ (j k σ l τ y) (v : ServiceView J), l ∈ ((t.chain link k σ).run h).support → l[j]? = some τ → y ∈ ((t.world.batch τ b).run h).support → v.batches.length + j = c →
    ∃ shown : List (Shown J), (shown.length = j ∧ ∀ s ∈ shown, s.1 = link ∧ s.2.2 = []) ∧ ({ v with batches := v.batches ++ shown ++ [y.1] } : ServiceView J) ∈
      ((t.world.steps (fun v => some (if v.batches.length < c then ⟨link, []⟩ else b)) (asking (j + 1)) (j + 1) v σ).run h).support
  | 0, _, _, _, _, y, v, m, e, u, s => by
    cases (chain_head m).symm.trans e
    refine ⟨[], ⟨rfl, nofun⟩, ?_⟩
    simp only [asking, World.steps, if_neg (show ¬v.batches.length < c by omega), bind, Ride.run_bind, List.append_nil]
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, u, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | j + 1, 0, _, _, _, _, _, m, e, _, _ => by cases (PMF.mem_support_pure_iff ..).1 m; cases e
  | j + 1, k + 1, σ, _, τ, y, v, m, e, u, s => by
    obtain ⟨z, a, m'⟩ := mem_bind m; obtain ⟨l, m'', rfl⟩ := mem_map_run m'
    obtain ⟨shown, ⟨p, q⟩, r⟩ := walks (c := c) j k _ l τ y { v with batches := v.batches ++ [(link, z.1, [])] } m'' e u (by rw [List.length_append, List.length_singleton]; omega)
    refine ⟨(link, z.1, []) :: shown, ⟨congrArg (· + 1) p, List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, q⟩⟩, ?_⟩
    rw [asking, World.steps]; simp only [if_pos (show v.batches.length < c by omega), bind, Ride.run_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨((link, z.1, []), z.2.2), ?_, by simpa only [List.append_assoc, List.singleton_append] using r⟩
    exact (run_map ..).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨z, a, rfl⟩
theorem chain_length {link h} : ∀ k σ, ∀ l ∈ ((t.chain link k σ).run h).support, l.length = k + 1
  | 0, _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | k + 1, _, _, m => by obtain ⟨_, -, m'⟩ := mem_bind m; obtain ⟨l, m'', rfl⟩ := mem_map_run m'; exact congrArg (· + 1) (chain_length k _ l m'')
/-- **Key and proof are read off a run of the service**: some links, and then the batch. -/
theorem ran {limits Q V} (k : HoldsInEveryRun t limits Q) {i : Ix} {x w h} (seated : D.Seated x w) (room : D.links (D.kit x) < limits.batches) (admits : limits.admits (D.mode x) ((D.members x w).map (·.1)))
    (admits' : 0 < D.links (D.kit x) → limits.admits (D.link (D.kit x)) []) : let A := D.argument t V
    ∀ key ∈ ((A.C i).run h).support, ∀ π ∈ ((A.P key.2 x w).run h).support, ∃ v file own, ∃ shown : List (Shown J), Q h v ∧ (shown.length ≤ D.links (D.kit x) ∧ ∀ s ∈ shown, s.1 = D.link (D.kit x) ∧ s.2.2 = []) ∧
      v.batches = shown ++ [(D.mode x, file, [(D.request x, own)])] ∧ key.1 = D.key (v.commitment, v.published) ∧ π = D.proof (v.commitment, v.published) x file (some own) := by
  intro A key u π made
  simp only [A, argument, RandomizedOracleAlgorithm.run_toCommitAndProve] at u made
  obtain ⟨y, a, u⟩ := mem_bind u; obtain ⟨stages, b, rfl⟩ := mem_map_run u; obtain ⟨z, c, rfl⟩ := mem_map_run made
  have b := mem_each b (D.kit x)
  obtain ⟨j, le, e⟩ : ∃ j ≤ D.links (D.kit x), (stages (D.kit x))[j]? = some ((stages (D.kit x)).getD (D.copy x) y.2.2) := by
    have := chain_length _ _ _ b
    by_cases g : D.copy x ≤ D.links (D.kit x)
    · exact ⟨_, g, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl⟩
    · exact ⟨0, Nat.zero_le _, by rw [List.getD_eq_getElem?_getD, chain_head b, List.getElem?_eq_none (by omega)]; rfl⟩
  obtain ⟨shown, ⟨p, q⟩, r⟩ := walks (b := D.batch x w) (c := j) j _ _ _ _ ((D.mode x, z.1, [(D.request x, z.2.1 (D.place x w))]), z.2.2) ⟨y.1, y.2.1, [], [], [], []⟩ b e
    ((run_map ..).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨z, c, by simp only [show (D.members x w).zipIdx.filter _ = _ from seated]; rfl⟩) (Nat.zero_add _)
  let run : Run J limits := ⟨fun v => some (if v.batches.length < j then ⟨D.link (D.kit x), []⟩ else D.batch x w), fun _ _ => asking (j + 1), j + 1, fun v b m => by
    cases m; split; exacts [admits' ((Nat.zero_lt_of_lt ‹_›).trans_le le), admits], fun _ _ => asking_ok .., by omega⟩
  exact ⟨_, _, _, shown, k run h _ ((Ride.run_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨y, a, r⟩), ⟨p ▸ le, q⟩, rfl, rfl, rfl⟩
end Counter
end VerifiableInference
