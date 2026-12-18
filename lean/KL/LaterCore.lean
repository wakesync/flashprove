-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterCore.lean: if all clients may collude at once, and the simulator can set each client's hash values late, clients may show their files later. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.LaterGame
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Posting
open Ride (expect_swap expect_le_one event_eq event_bind event_map' event_mono union_le bind_le_on event_none)
local notation "Batch" => VerifiableInference.Batch
variable {α β γ δ A B N C : Type} {I : Interface}
/-- The first law lies under the second along a relation. -/
def Over (a : PMF α) (b : PMF β) (R : α → β → Prop) : Prop := ∀ (F : α → ℝ≥0∞) (G : β → ℝ≥0∞), (∀ x y, R x y → F x ≤ G y) → expect a F ≤ expect b G
namespace Over
variable {a : PMF α} {b : PMF β} {R : α → β → Prop} {R' : γ → δ → Prop}
theorem bind {k : α → PMF γ} {k' : β → PMF δ} (s : Over a b R) (t : ∀ x y, R x y → Over (k x) (k' y) R') : Over (a.bind k) (b.bind k') R' := fun F G le => by
  rw [expect_bind, expect_bind]; exact s _ _ fun x y r => t x y r F G le
theorem pure {x y} (r : R x y) : Over (PMF.pure x) (PMF.pure y) R := fun F G le => by rw [expect_pure, expect_pure]; exact le _ _ r
theorem refl (a : PMF α) : Over a a Eq := fun F G le => expect_mono _ fun x => le x x rfl
theorem both {μ : PMF γ} {k : γ → PMF α} {k' : γ → PMF β} (t : ∀ ω, Over (k ω) (k' ω) R) : Over (μ.bind k) (μ.bind k') R := (refl μ).bind fun x _ e => e ▸ t x
theorem map {f : α → γ} {g : β → δ} (s : Over a b R) (t : ∀ x y, R x y → R' (f x) (g y)) : Over (a.map f) (b.map g) R' := s.bind fun x y r => pure (t x y r)
theorem mono {Q : α → β → Prop} (s : Over a b R) (t : ∀ x y, R x y → Q x y) : Over a b Q := fun F G le => s F G fun x y r => le x y (t x y r)
theorem of {a' b'} (s : Over a b R) (u : a' = a) (v : b' = b) : Over a' b' R := u ▸ v ▸ s
end Over
theorem more {μ : PMF α} {f g : α → ℝ≥0∞} {c} (le : ∀ a ∈ μ.support, f a ≤ g a + c) : expect μ f ≤ expect μ g + c := by
  rw [← expect_const μ c, ← expect_add]; exact expect_mono_support _ le
theorem miss {μ : PMF α} {f g : α → ℝ≥0∞} {c} {bad : Set α} (one : ∀ x, f x ≤ 1) (rare : eventProbability μ bad ≤ c) (le : ∀ x ∉ bad, f x ≤ g x) : expect μ f ≤ expect μ g + c := by
  refine le_trans ?_ (add_le_add_right rare _)
  rw [event_eq, ← expect_add]
  refine expect_mono _ fun x => ?_
  by_cases e : x ∈ bad
  exacts [(one x).trans (by simp [e]), (le x e).trans le_self_add]
/-- Independent draws. -/
def draws : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: l => p.bind fun x => (draws l).map (x :: ·)
theorem draws_append (l' : List (PMF α)) : ∀ l, draws (l ++ l') = (draws l).bind fun a => (draws l').map (a ++ ·)
  | [] => Eq.symm ((PMF.pure_bind ..).trans (PMF.map_id _))
  | p :: l => by simp only [List.cons_append, draws, draws_append l' l, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem draws_map (f : α → β) : ∀ l : List (PMF α), draws (l.map (·.map f)) = (draws l).map (List.map f)
  | [] => Eq.symm (PMF.pure_map ..)
  | p :: l => by simp only [List.map_cons, draws, draws_map f l, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem draws_pure : ∀ l : List α, draws (l.map PMF.pure) = PMF.pure l
  | [] => rfl
  | p :: l => by simp only [List.map_cons, draws, draws_pure l, PMF.pure_bind, PMF.pure_map]
theorem draws_zip (f : γ → PMF α) : ∀ l : List γ, draws (l.map fun x => (f x).map (x, ·)) = (draws (l.map f)).map l.zip
  | [] => Eq.symm (PMF.pure_map ..)
  | p :: l => by simp only [List.map_cons, draws, draws_zip f l, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, List.zip_cons_cons]
theorem draws_length : ∀ {l : List (PMF α)} {z}, z ∈ (draws l).support → z.length = l.length
  | [], _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | _ :: _, _, m => by
    obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact congrArg (· + 1) (draws_length v)
theorem draws_rare {E : Set α} {c} : ∀ l : List (PMF α), (∀ p ∈ l, eventProbability p E ≤ c) → eventProbability (draws l) {z | ∃ x ∈ z, x ∈ E} ≤ l.length * c
  | [], _ => event_none fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; simp
  | p :: l, k => by
    rw [draws, event_bind, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← expect_const p (_ * c)]
    refine miss (fun x => by rw [event_eq]; exact expect_le_one _ fun y => Set.indicator_le_self' (fun _ _ => zero_le_one) y) (k p (.head _)) fun x n => ?_
    rw [event_map']
    refine le_trans (event_mono _ fun z _ u => ?_) (draws_rare l fun q m => k q (.tail _ m))
    obtain ⟨y, m, e⟩ := u
    exact ⟨y, (List.mem_cons.1 m).resolve_left fun c => n (c ▸ e), e⟩
variable {S : ServiceSimulator I A B} (O : Opening S N C)
/-- At most two inputs, which can't be foretold. -/
def Rare {M : Type} (inputs : M → List BitString) (p : PMF M) : Prop := (∀ y, eventProbability p {z | y ∈ inputs z} ≤ 1 / 2 ^ 319) ∧ ∀ z ∈ p.support, (inputs z).length ≤ 2
theorem Rare.map {M M' : Type} {inputs : M' → List BitString} {f : M → M'} {p} (k : Rare (fun x => inputs (f x)) p) : Rare inputs (p.map f) :=
  ⟨fun y => (event_map' ..).trans_le (k.1 y), fun z m => let ⟨x, u, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ k.2 x u⟩
theorem Rare.pure {M : Type} {inputs : M → List BitString} {x} (k : inputs x = []) : Rare inputs (PMF.pure x) :=
  ⟨fun y => event_none fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; simp [k], fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; simp [k]⟩
/-- The draft with all packages. -/
def whole (τ : S.State) (m : I.Mode) (n : N) (x : List (ClientRequest × C)) := (O.draft τ m n).bind fun z => (draws (x.zipIdx.map fun u => z.2.1 u.2 u.1)).map (z, ·)
/-- "Ahead l σ τ": σ is τ with the values l set. "join" is what the simulator below is told if all collude. -/
structure Good (join : I.Mode → N → List C → A) where
  inputs : O.Mark → List BitString
  Ahead : List O.Mark → S.State → S.State → Prop
  start : ∀ σ, Ahead [] σ σ
  sealed : ∀ l σ τ, Ahead l σ τ → ∀ m ∈ l, ∀ y ∈ inputs m, HasUse [6, 23] y
  query : ∀ l σ τ y, Ahead l σ τ → (∀ m ∈ l, y ∉ inputs m) → Over (S.query σ y) (S.query τ y) fun a b => a.1 = b.1 ∧ Ahead l a.2 b.2
  part : ∀ l σ τ k a t, Ahead l σ τ → Over (S.part σ k a t) (S.part τ k a t) fun a b => a.1 = b.1 ∧ Ahead l a.2 b.2
  batch : ∀ l σ τ m n x, Ahead l σ τ → Over (S.batch σ m (x.map (·.1)) (join m n (x.map (·.2)))) (whole O τ m n x)
    fun a b => a.1 = b.1.1 ∧ (List.range x.length).map a.2.1 = b.2.map (·.1) ∧ Ahead (l ++ b.2.map (·.2)) a.2.2 b.1.2.2
  lay : ∀ l m l' σ τ, Ahead (l ++ m :: l') σ τ → (∀ m' ∈ l, ∀ y ∈ inputs m, y ∉ inputs m') → Ahead (l ++ l') σ (O.lay τ m)
  rare : ∀ τ m n, ∀ z ∈ (O.draft τ m n).support, ∀ i u, Rare (fun x => inputs x.2) (z.2.1 i u)

/-! ## An adversary that is shown files later is one with whom all collude -/
def everyone {M : Type} (b : Batch M) : Batch M := ⟨b.mode, b.members.map (·.1, true)⟩
abbrev Held (I : Interface) := List (List (ClientRequest × I.Package))
def look (held : Held I) (key : ℕ × ℕ) := held[key.1]?.bind (·[key.2]?)
variable (sched : ServiceView I.later → Option (Batch I.Mode))
def build : Adversary I.later → ℕ → ServiceView I.later → Held I → Posting.Tree I (ServiceView I.later)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, h => .query x fun d => build (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } h
  | .sample b next, n, v, h => .sample b fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } h
  | .nextBatch next, n + 1, v, h => (sched v).elim (.stop v) fun b => .nextBatch v (everyone b) fun y => let s : Shown I.later := (b.mode, y.2.1, b.corrupted.map (·, ()))
    build (next s) n { v with batches := v.batches ++ [s] } (h ++ [y.2.2])
  | .askPart i (.inl a) next, n, v, h => .askPart i a fun p => build (next (p.map .inl)) n { v with parts := v.parts ++ [(i, .inl a, p.map .inl)] } h
  | .askPart i (.inr j) next, n, v, h => build (next ((look h (i, j)).map .inr)) n { v with parts := v.parts ++ [(i, .inr j, (look h (i, j)).map .inr)] } h
variable {sched}
theorem build_ok {P : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, P (everyone b)) : ∀ (D : Adversary I.later) n v h q p s, D.Bounded q p s → (build sched D n v h).Batches P ∧ (build sched D n v h).erase.Bounded q p s
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, _, _, _, b => ⟨fun d => (build_ok fits (next d) _ _ _ _ _ _ (b.2 d)).1, b.1, fun d => (build_ok fits (next d) _ _ _ _ _ _ (b.2 d)).2⟩
  | .sample _ next, _, _, _, _, _, _, b => ⟨fun d => (build_ok fits (next d) _ _ _ _ _ _ (b d)).1, fun d => (build_ok fits (next d) _ _ _ _ _ _ (b d)).2⟩
  | .askPart _ (.inl _) next, _, _, _, _, _, _, b => ⟨fun d => (build_ok fits (next _) _ _ _ _ _ _ (b.2.2 _)).1, b.1, b.2.1, fun d => (build_ok fits (next _) _ _ _ _ _ _ (b.2.2 _)).2⟩
  | .askPart _ (.inr _) next, _, _, _, _, _, _, b => (build_ok fits (next _) _ _ _ _ _ _ (b.2.2 _)).imp_right (·.mono le_rfl (Nat.sub_le ..))
  | .nextBatch next, n + 1, v, _, _, _, _, b => by
    rw [build]
    cases e : sched v
    exacts [⟨trivial, trivial⟩, ⟨⟨fits _ _ e, fun d => (build_ok fits (next _) _ _ _ _ _ _ (b _)).1⟩, fun d => (build_ok fits (next _) _ _ _ _ _ _ (b _)).2⟩]
theorem everyone_members {M : Type} (b : Batch M) : (everyone b).members.map (·.1) = b.members.map (·.1) := List.map_map
theorem everyone_corrupted {M : Type} (b : Batch M) : (everyone b).corrupted = b.members.map (·.1) := by simp [everyone, VerifiableInference.Batch.corrupted, List.filter_map, Function.comp_def]
theorem build_real (s : Service I) : ∀ (D : Adversary I.later) n v h σ, (build sched D n v h).out s.world n σ = s.later.world.steps sched D n v (σ, h)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .query x next, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => build_real s (next d) ..)
  | .sample b next, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => build_real s (next d) ..)
  | .askPart _ (.inl _) next, _, _, _, _ => Eq.symm ((Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun d => (build_real s (next _) ..).symm)))
  | .askPart _ (.inr _) next, _, _, _, _ => build_real s (next _) ..
  | .nextBatch next, n + 1, v, h, σ => by
    rw [build, World.steps]
    cases sched v with
    | none => rfl
    | some b =>
      refine (Ride.assoc ..).trans (Eq.trans ?_ ((Ride.assoc ..).trans (Ride.assoc ..)).symm)
      rw [everyone_members]
      refine congrArg _ (funext fun y => (build_real s (next _) ..).trans ?_)
      have u : b.corrupted.map (·, ()) = (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, ()) := by rw [Ride.corrupted_eq b fun _ => ()]; simp
      have w : ((everyone b).members.zipIdx.filter (·.1.2)).map (fun member => (member.1.1, y.2.1 member.2)) = (b.members.map (·.1)).zipIdx.map fun request => (request.1, y.2.1 request.2) := by
        simp [everyone, List.zipIdx_map, List.filter_map, Function.comp_def]
      dsimp only; rw [u, w]; rfl
end FlashProve.Compiler.Later
