-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysVeil.lean: a party between adversary and world that renames inputs, asks the hash function at each turn and rewrites what is shown; names that are picked after a first step. After KL/StarShow and JointSwap. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.StarShow
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Prob Posting Extending Function Ride Star HashCore HashCore.ZK
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {I J : Interface} {α : Type}
structure Veil (I J : Interface) where
  State : Type
  start : Commitment → I.Published → RA (Commitment × J.Published × State)
  laid : State → VerifiableInference.Table
  name : State → BitString → BitString
  call : State → Batch J.Mode → Option (Batch I.Mode)
  batch : State → Batch J.Mode → Option (Shown I) → RA (Shown J × State)
  ask : State → ℕ → J.Ask → Option (ℕ × I.Ask)
  part : State → ℕ → J.Ask → Option I.Part → RA (Option J.Part × State)
namespace Veil
variable (w : Veil I J) (c : Star.Layer I)
def world (a : RA (Commitment × I.Published × c.State)) : World RA J where
  State := w.State × c.State
  start := a.bind fun s => ((w.start s.1 s.2.1).withValues (c.laid s.2.2)).bind fun y => .done (y.1, y.2.1, y.2.2, s.2.2)
  draw b := .sample b .done
  query σ y := Star.ask ((w.laid σ.1 y).or (c.laid σ.2 (w.name σ.1 y))) (w.name σ.1 y) σ
  batch σ b := let rest x s := ((w.batch σ.1 b x).withValues (c.laid s)).bind fun y => .done (y.1, y.2, s)
    (w.call σ.1 b).elim (rest none σ.2) fun b' => (c.batch σ.2 b').bind fun y => rest (some y.1) y.2
  part σ t x := let rest p s := ((w.part σ.1 t x p).withValues (c.laid s)).bind fun y => .done (y.1, y.2, s)
    (w.ask σ.1 t x).elim (rest none σ.2) fun u => (c.part σ.2 u.1 u.2).bind fun y => rest y.1 y.2
variable (sched : ServiceView J → Option (Batch J.Mode))
def tree : Adversary J → ℕ → ServiceView J → w.State → Posting.Tree I (ServiceView J)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, k, v, σ => lift (Star.ask (w.laid σ x) (w.name σ x) ()) fun d => tree (next d.1) k { v with queryLog := v.queryLog ++ [(x, d.1)] } σ
  | .sample b next, k, v, σ => .sample b fun d => tree (next d) k { v with randomSamples := v.randomSamples ++ [d.val] } σ
  | .nextBatch next, k + 1, v, σ => (sched v).elim (.stop v) fun b => let rest x := lift (w.batch σ b x) fun y => tree (next y.1) k { v with batches := v.batches ++ [y.1] } y.2
    (w.call σ b).elim (rest none) fun b' => .nextBatch v b' fun y => rest (some y)
  | .askPart t a next, k, v, σ => let rest p := lift (w.part σ t a p) fun y => tree (next y.1) k { v with parts := v.parts ++ [(t, a, y.1)] } y.2
    (w.ask σ t a).elim (rest none) fun u => .askPart u.1 u.2 rest
theorem tree_out (a b) : ∀ (D : Adversary J) k m v σ s, k ≤ m → (w.tree sched D k v σ).out (c.world a) m s = (w.world c b).steps sched D k v (σ, s)
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [tree]; rfl
  | .sample n next, k, m, _, _, _, le => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => tree_out a b (next i) k m _ _ _ le)
  | .query x next, k, m, v, σ, s, le => by
    rw [tree, lift_out]
    simp only [fun z v => tree_out a b (next z) k m v σ s le]
    show _ = (Star.ask ((w.laid σ x).or (c.laid s (w.name σ x))) (w.name σ x) _).bind _
    cases w.laid σ x; swap; · rfl
    simp only [Star.ask, Option.elim, RandomizedOracleAlgorithm.withValues, Option.none_or]
    cases c.laid s (w.name σ x) <;> rfl
  | .nextBatch next, k + 1, 0, _, _, _, le => absurd le (by omega)
  | .nextBatch next, k + 1, m + 1, v, σ, s, le => by
    rw [tree, World.steps]
    obtain _ | x := sched v; · rfl
    have rest y n s (le : k ≤ n) := (lift_out c a (fun y : Shown J × w.State => w.tree sched (next y.1) k { v with batches := v.batches ++ [y.1] } y.2) n s (w.batch σ x y)).trans
      (congrArg _ (funext fun y => tree_out a b (next y.1) k n _ y.2 s le))
    show Tree.out _ (Option.elim (w.call σ x) _ _) .. = RandomizedOracleAlgorithm.bind (Option.elim (w.call σ x) _ _) _
    cases w.call σ x
    · exact (rest none (m + 1) s (by omega)).trans (Eq.symm (Ride.assoc ..))
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (Ride.assoc ..).trans (rest _ m _ (by omega)).symm)))
  | .askPart t x next, k, m, v, σ, s, le => by
    rw [tree, World.steps]
    have rest y s := (lift_out c a (fun y : Option J.Part × w.State => w.tree sched (next y.1) k { v with parts := v.parts ++ [(t, x, y.1)] } y.2) m s (w.part σ t x y)).trans
      (congrArg _ (funext fun y => tree_out a b (next y.1) k m _ y.2 s le))
    show Tree.out _ (Option.elim (w.ask σ t x) _ _) .. = RandomizedOracleAlgorithm.bind (Option.elim (w.ask σ t x) _ _) _
    cases w.ask σ t x
    · exact (rest none s).trans (Eq.symm (Ride.assoc ..))
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (Ride.assoc ..).trans (rest ..).symm)))
/-- It calls every batch and asks for parts by the same number, or it never asks. -/
structure Turns (w : Veil I J) (asks : Bool) (cost : ℕ) (ok : Batch I.Mode → Prop) (ok' : Batch J.Mode → Prop) : Prop where
  batch : ∀ σ b x, (w.batch σ b x).QueryBound cost
  part : ∀ σ t a p, (w.part σ t a p).QueryBound 0
  call : ∀ σ b, ok' b → (asks → (w.call σ b).isSome) ∧ ∀ b' ∈ w.call σ b, ok b'
  ask : ∀ σ t a, ∀ u ∈ w.ask σ t a, asks ∧ u.1 = t
structure Fair (w : Veil I J) (asks : Bool) (cost : ℕ) (ok : Batch I.Mode → Prop) (ok' : Batch J.Mode → Prop) : Prop extends Turns w asks cost ok ok' where
  start : ∀ x y, (w.start x y).QueryBound cost
variable {w c sched} {asks cost ok ok'} (fair : w.Turns asks cost ok ok')
include fair
theorem tree_ok (fits : ∀ v, ∀ b ∈ sched v, ok' b) : ∀ (D : Adversary J) k v σ q p s s', D.Bounded q p s → (asks → s ≤ s') →
    (w.tree sched D k v σ).Batches ok ∧ (w.tree sched D k v σ).erase.Bounded (q + k * cost) p s'
  | .stop, _, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _, _ => by simp only [tree]; exact ⟨trivial, trivial⟩
  | .sample _ next, k, _, _, _, _, _, _, b, u => have ih d v σ := tree_ok fits (next d) k v σ _ _ _ _ (b d) u; ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, k, _, σ, q, _, _, _, b, u => have ih d v σ := tree_ok fits (next d) k v σ _ _ _ _ (b.2 d) u
    ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (fun _ => (ih ..).2) _ 1 (by cases w.laid σ x; exacts [fun _ => trivial, trivial])).mono (by have := b.1; omega) le_rfl⟩
  | .nextBatch next, k + 1, v, σ, q, p, s, s', b, u => by
    rw [tree]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    rename_i x
    have rest y s' (u : asks → s + 1 ≤ s') : let t := lift (w.batch σ x y) fun y => w.tree sched (next y.1) k { v with batches := v.batches ++ [y.1] } y.2; t.Batches ok ∧ t.erase.Bounded (q + (k + 1) * cost) p s' :=
      have ih d v σ := tree_ok fits (next d) k v σ _ _ _ _ (b d) u
      ⟨lift_batches (fun _ => (ih ..).1) _, (lift_bounded (fun _ => (ih ..).2) _ _ (fair.batch ..)).mono (by rw [Nat.succ_mul]; omega) le_rfl⟩
    have := fair.call σ x (fits v x e)
    simp only [Option.elim]
    revert this; cases w.call σ x
    exacts [fun z => rest _ _ fun y => absurd (z.1 y) nofun, fun z => ⟨⟨z.2 _ rfl, fun _ => (rest _ _ fun y => Nat.succ_le_succ (u y)).1⟩, fun _ => (rest _ _ fun y => Nat.succ_le_succ (u y)).2⟩]
  | .askPart t a next, k, v, σ, q, p, s, s', b, u => by
    have rest y : let t := lift (w.part σ t a y) fun y => w.tree sched (next y.1) k { v with parts := v.parts ++ [(t, a, y.1)] } y.2; t.Batches ok ∧ t.erase.Bounded (q + k * cost) (p - 1) s' :=
      have ih d v σ := tree_ok fits (next d) k v σ _ _ _ _ (b.2.2 d) u
      ⟨lift_batches (fun _ => (ih ..).1) _, lift_bounded (fun _ => (ih ..).2) _ _ (fair.part ..)⟩
    rw [tree]
    cases e : w.ask σ t a
    exacts [(rest _).imp_right (·.mono le_rfl (Nat.sub_le ..)), ⟨fun _ => (rest _).1, b.1, let z := fair.ask σ t a _ e; z.2 ▸ b.2.1.trans_le (u z.1), fun _ => (rest _).2⟩]
end Veil
/-- **Near worlds stay near.** -/
theorem Veil.nearFrom {w : Veil I J} {c c' : Star.Layer I} {a a' asks first cost b q p ε} {admits : I.Mode → List ClientRequest → Prop} {admits' : J.Mode → List ClientRequest → Prop}
    (fair : w.Turns asks cost (fun b => admits b.mode (b.members.map (·.1))) fun b => admits' b.mode (b.members.map (·.1))) (start : ∀ x y, (w.start x y).QueryBound first) (near : (c.world a).Near (c'.world a') ⟨admits, b, q + (first + b * cost), p⟩ ε) :
    Below (w.world c a) (w.world c' a') ⟨admits', b, q, p⟩ ε := fun run E => by
  let root x y := lift (w.start x y) fun r => w.tree run.scheduler (run.adversary r.1 r.2.1) run.batchCount { commitment := r.1, published := r.2.1 } r.2.2
  have out (c : Star.Layer I) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) run.batchCount s.2.2) = (w.world c a).experiment run.scheduler run.adversary run.batchCount :=
    (congrArg _ (funext fun s => Eq.symm ((Ride.assoc ..).trans ((lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a a _ _ _ _ _ _ le_rfl))).symm))).trans (Ride.assoc ..).symm
  rw [← out, ← out]
  refine tree_near near root run.few (fun x y => ?_) E
  have u r z v σ := Veil.tree_ok fair run.fits _ run.batchCount v σ _ _ _ 0 (run.bounded r z) fun _ => le_rfl
  exact ⟨lift_batches (fun _ => (u ..).1) _, (lift_bounded (fun _ => (u ..).2) _ _ (start ..)).mono (by have := Nat.mul_le_mul_right cost run.few; dsimp only at this ⊢; omega) le_rfl⟩
theorem Veil.near {w : Veil I J} {c c' : Star.Layer I} {a a' asks cost b q p ε} {admits : I.Mode → List ClientRequest → Prop} {admits' : J.Mode → List ClientRequest → Prop}
    (fair : w.Fair asks cost (fun b => admits b.mode (b.members.map (·.1))) fun b => admits' b.mode (b.members.map (·.1))) (near : (c.world a).Near (c'.world a') ⟨admits, b, q + (b + 1) * cost, p⟩ ε) :
    Below (w.world c a) (w.world c' a') ⟨admits', b, q, p⟩ ε := nearFrom fair.toTurns fair.start (by rwa [Nat.succ_mul, Nat.add_comm _ cost] at near)

/-! ## Names that are picked after a first step -/
/-- The program with other inputs. -/
def through (π : BitString → BitString) : RA α → RA α
  | .done a => .done a
  | .sample n k => .sample n fun i => through π (k i)
  | .query y k => .query (π y) fun d => through π (k d)
theorem through_run (π h) : ∀ a : RA α, (through π a).run h = a.run fun y => h (π y)
  | .done _ => rfl
  | .sample _ k => congrArg (PMF.bind _) (funext fun i => through_run π h (k i))
  | .query _ k => through_run π h (k _)
theorem through_asks (π) : ∀ {a : RA α} {q}, a.QueryBound q → (through π a).QueryBound q
  | .done _, _, _ => trivial
  | .query _ _, 0, b => b.elim
  | .query _ k, _ + 1, b => fun d => through_asks π (b d)
  | .sample _ k, q, b => by rw [through]; rw [RandomizedOracleAlgorithm.QueryBound] at b ⊢; exact fun i => through_asks π (b i)
theorem through_law {π} (one : Injective π) : ∀ (a : RA α) (T : Ans), lrun (through π a) T = lrun a fun y => T (π y)
  | .done _, _ => rfl
  | .sample _ k, T => congrArg (PMF.bind _) (funext fun i => through_law one (k i) T)
  | .query y k, T => by
    simp only [through, lrun, askL, fun d => through_law one (k d)]
    cases T (π y); swap; · simp only [PMF.pure_bind]
    simp only [PMF.bind_map]
    refine congrArg _ (funext fun d => congrArg (lrun (k d)) (funext fun z => ?_))
    by_cases c : z = y; exacts [by simp [c], by simp [c, one.ne c]]
/-- The names move within a set of inputs and fix all others. -/
structure Renames (F : BitString → Prop) (ι : BitString → BitString) : Prop where
  one : Injective ι
  off : ∀ y, ¬F y → ι y = y
  keeps : ∀ y, F y → F (ι y)
theorem picked_law {X : Type} {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) (a : RA α) : ∀ (d : RA X) (T : Ans), (∀ h : Hash, (∀ y z, T y = some z → h y = z) → Avoids h (¬F ·) d) → (∀ y, F y → T y = none) →
    lrun (d.bind fun v => through (ι v) a) T = lrun (d.bind fun _ => a) T
  | .done v, T, _, n => (through_law (k v).one a T).trans (congrArg _ (funext fun y => by
      by_cases f : F y; exacts [by rw [n _ ((k v).keeps y f), n y f], by rw [(k v).off y f]]))
  | .sample _ next, T, u, n => congrArg (PMF.bind _) (funext fun i => picked_law k a (next i) T (fun h e => u h e i) n)
  | .query y next, T, u, n => by
    have off : ¬F y := (u (fun y => (T y).getD default) fun _ _ e => by rw [e]; rfl).1
    simp only [RandomizedOracleAlgorithm.bind, lrun, askL]
    cases t : T y; swap; · simp only [PMF.pure_bind]; exact picked_law k a (next _) T (fun h e => e _ _ t ▸ (u h e).2) n
    simp only [PMF.bind_map]
    refine congrArg _ (funext fun d => picked_law k a (next d) _ (fun h e => ?_) fun z f => by simp [show z ≠ y from fun e => off (e ▸ f), n z f])
    exact e y d (update_self ..) ▸ (u h fun x z m => e x z ((update_of_ne (by rintro rfl; cases t.symm.trans m) ..).trans m)).2
/-- **A program that asks under such names has the law that it has without.** -/
theorem picked {X : Type} {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) {d : RA X} (blind : ∀ h, Avoids h (¬F ·) d) (a : RA α) {b : RA α}
    (same : ∀ h, b.run h = (d.run h).bind fun v => a.run fun y => h (ι v y)) : VerifiableInference.Prob b = VerifiableInference.Prob a := funext fun E => by
  have one {x y : RA α} (e : ∀ h, x.run h = y.run h) : VerifiableInference.Prob x E = VerifiableInference.Prob y E := MeasureTheory.lintegral_congr fun h => by rw [e]
  refine (one (y := d.bind fun v => through (ι v) a) fun h => by rw [same, Ride.run_bind]; simp only [through_run]).trans (Eq.trans ?_ (one (x := d.bind fun _ => a) fun h => by rw [Ride.run_bind, PMF.bind_const]))
  rw [prob_eq_lrun, prob_eq_lrun, picked_law k a d _ (fun h _ => blind h) fun _ _ => rfl]
/-- A step of one world is that of another at the state's picture. -/
def Mirrors {A S S' : Type} (ψ : S' → S) (Inv : S' → Prop) (a : PMF (A × S')) (b : PMF (A × S)) : Prop := a.map (Prod.map id ψ) = b ∧ ∀ r ∈ a.support, Inv r.2
theorem Mirrors.bind {A S S' B : Type} {ψ : S' → S} {Inv} {a : PMF (A × S')} {b} (m : Mirrors ψ Inv a b) {f : _ → PMF B} {g} (k : ∀ r, Inv r.2 → f r = g (r.1, ψ r.2)) : a.bind f = b.bind g := by
  rw [← m.1, PMF.bind_map]; exact bind_on fun r u => k r (m.2 r u)
theorem mirrored_steps {W W' : World PMF J} {ψ : W'.State → W.State} {Inv} {ok : Batch J.Mode → Prop} (draw : ∀ b, W'.draw b = W.draw b) (query : ∀ s y, Inv s → Mirrors ψ Inv (W'.query s y) (W.query (ψ s) y))
    (batch : ∀ s b, ok b → Inv s → Mirrors ψ Inv (W'.batch s b) (W.batch (ψ s) b)) (part : ∀ s t x, Inv s → Mirrors ψ Inv (W'.part s t x) (W.part (ψ s) t x)) {sched} (fits : ∀ v, ∀ b ∈ sched v, ok b) :
    ∀ (D : Adversary J) n v s, Inv s → W'.steps sched D n v s = W.steps sched D n v (ψ s)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .query x next, _, _, _, u => (query _ x u).bind fun r u => mirrored_steps draw query batch part fits (next r.1) _ _ _ u
  | .sample _ next, _, _, _, u => by simp only [World.steps, draw]; exact congrArg (PMF.bind _) (funext fun i => mirrored_steps draw query batch part fits (next i) _ _ _ u)
  | .nextBatch next, n + 1, v, _, u => by
    simp only [World.steps]
    cases c : sched v; · rfl
    exact (batch _ _ (fits v _ c) u).bind fun r u => mirrored_steps draw query batch part fits (next r.1) _ _ _ u
  | .askPart t x next, _, _, _, u => (part _ t x u).bind fun r u => mirrored_steps draw query batch part fits (next r.1) _ _ _ u
/-- **A world that mirrors another under names that its start picks.** -/
theorem mirrored {W W' : World RA J} {X : Type} {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) {d : RA X} (blind : ∀ h, Avoids h (¬F ·) d) (ψ : W'.State → W.State) (Inv : Hash → X → W'.State → Prop)
    {limits : Limits J.Mode} (draw : ∀ b, W'.draw b = .sample b .done ∧ W.draw b = .sample b .done)
    (start : ∀ h, ∃ μ, W'.start.run h = (d.run h).bind μ ∧ ∀ v ∈ (d.run h).support, (μ v).map (fun s => (s.1, s.2.1, ψ s.2.2)) = W.start.run (fun y => h (ι v y)) ∧ ∀ s ∈ (μ v).support, Inv h v s.2.2)
    (steps : ∀ h v s, Inv h v s → let h' y := h (ι v y); (∀ y, Mirrors ψ (Inv h v) ((W'.query s y).run h) ((W.query (ψ s) y).run h')) ∧
      (∀ b, limits.admits b.mode (b.members.map (·.1)) → Mirrors ψ (Inv h v) ((W'.batch s b).run h) ((W.batch (ψ s) b).run h')) ∧ ∀ t x, Mirrors ψ (Inv h v) ((W'.part s t x).run h) ((W.part (ψ s) t x).run h')) :
    Below W W' limits 0 ∧ Below W' W limits 0 := by
  have (run : Run J limits) := picked k blind (W.experiment run.scheduler run.adversary run.batchCount) (b := W'.experiment run.scheduler run.adversary run.batchCount) fun h => by
    obtain ⟨μ, e, u⟩ := start h
    simp only [World.experiment_at]
    show (W'.start.run h).bind _ = (d.run h).bind fun v => (W.start.run _).bind _
    rw [e, PMF.bind_bind]
    refine bind_on fun v m => ?_
    rw [← (u v m).1, PMF.bind_map]
    refine bind_on fun s m' => ?_
    exact mirrored_steps (W := W.at _) (W' := W'.at h) (fun b => by simp only [World.at, draw]; rfl) (fun s y i => (steps h v s i).1 y) (fun s b o i => (steps h v s i).2.1 b o) (fun s t x i => (steps h v s i).2.2 t x) run.fits _ _ _ _ ((u v m).2 s m')
  exact ⟨fun run E => (congrFun (this run) E).ge.trans le_self_add, fun run E => (congrFun (this run) E).le.trans le_self_add⟩
/-- First states of batches, by their data. -/
def first (data : Compiler.Bytes) : BitString := chainInput zeros "batch" data
def First (y : BitString) : Prop := ∃ data, y = first data
theorem first_inj : Injective first := fun _ _ e => have fit : Ride.Fit "batch" := by simp [Ride.Fit]; decide
  (chainInput_inj length_zeros length_zeros fit fit e).2.2
/-- Data that end in a statement, 66 bytes and a statement: one statement moves to the first bytes, and D takes the last place. With the bit, the last one is kept. -/
def moved (keepLast : Bool) (D data : Compiler.Bytes) : Compiler.Bytes := let n := data.length - 258; let a := (data.drop n).take 96; let u := (data.drop (n + 96)).take 66; let g := data.drop (n + 162)
  if data.length < 258 then data else data.take n ++ (bif keepLast then a ++ g else g ++ a) ++ u ++ D
theorem moved_at (keepLast D) {c a u g : Compiler.Bytes} (x : a.length = 96) (y : u.length = 66) (z : g.length = 96) : moved keepLast D (c ++ a ++ u ++ g) = c ++ (bif keepLast then a ++ g else g ++ a) ++ u ++ D := by
  have n : (c ++ a ++ u ++ g).length - 258 = c.length := by simp [x, y, z]
  simp only [moved, n]; rw [if_neg (by simp [x, y, z])]
  simp [List.append_assoc, List.drop_append, x, y, List.drop_eq_nil_of_le]
theorem split {data : Compiler.Bytes} (long : ¬data.length < 258) : ∃ c a u g : Compiler.Bytes, data = c ++ a ++ u ++ g ∧ a.length = 96 ∧ u.length = 66 ∧ g.length = 96 := by
  let n := data.length - 258
  refine ⟨data.take n, (data.drop n).take 96, (data.drop (n + 96)).take 66, data.drop (n + 162), ?_, by simp; omega, by simp; omega, by simp; omega⟩
  have a : data.drop (n + 162) = (data.drop (n + 96)).drop 66 := by rw [List.drop_drop]
  have b : data.drop (n + 96) = (data.drop n).drop 96 := by rw [List.drop_drop]
  rw [List.append_assoc, List.append_assoc, a, List.take_append_drop, b, List.take_append_drop, List.take_append_drop]
theorem moved_inj (keepLast) {D : Compiler.Bytes} (long : D.length = 96) : Injective (moved keepLast D) := fun x y e => by
  by_cases a : x.length < 258 <;> by_cases b : y.length < 258
  · simpa [moved, a, b] using e
  · obtain ⟨_, _, _, _, rfl, u⟩ := split b; rw [moved_at _ _ u.1 u.2.1 u.2.2, moved, if_pos a] at e; have := congrArg List.length e; cases keepLast <;> simp [u, long] at this <;> omega
  · obtain ⟨_, _, _, _, rfl, u⟩ := split a; rw [moved_at _ _ u.1 u.2.1 u.2.2, moved, if_pos b] at e; have := congrArg List.length e; cases keepLast <;> simp [u, long] at this <;> omega
  · obtain ⟨_, _, _, _, rfl, u⟩ := split a; obtain ⟨_, _, _, _, rfl, v⟩ := split b
    rw [moved_at _ _ u.1 u.2.1 u.2.2, moved_at _ _ v.1 v.2.1 v.2.2] at e
    obtain ⟨e, p⟩ := List.append_inj' (List.append_cancel_right e) (u.2.1.trans v.2.1.symm)
    cases keepLast <;> obtain ⟨e, q⟩ := List.append_inj' e (by simp [u, v]) <;> obtain ⟨r, s⟩ := List.append_inj q (by simp [u, v]) <;> simp [*]
def renamed (keepLast : Bool) (D : Compiler.Bytes) (y : BitString) : BitString := if c : First y then first (moved keepLast D c.choose) else y
theorem renamed_first (keepLast D data) : renamed keepLast D (first data) = first (moved keepLast D data) := by
  have c : First (first data) := ⟨_, rfl⟩
  rw [renamed, dif_pos c, ← first_inj c.choose_spec]
theorem renames (keepLast) {D : Compiler.Bytes} (long : D.length = 96) : Renames First (renamed keepLast D) :=
  have keeps y (f : First y) : First (renamed keepLast D y) := let ⟨_, e⟩ := f; e ▸ ⟨_, renamed_first ..⟩
  ⟨fun x y e => by
    by_cases a : First x <;> by_cases b : First y
    · obtain ⟨_, rfl⟩ := a; obtain ⟨_, rfl⟩ := b; rw [renamed_first, renamed_first] at e; rw [moved_inj _ long (first_inj e)]
    · exact absurd (((e.trans (dif_neg b)) ▸ keeps x a :)) b
    · exact absurd (((e.symm.trans (dif_neg a)) ▸ keeps y b :)) a
    · exact (dif_neg a).symm.trans (e.trans (dif_neg b)), fun _ n => dif_neg n, keeps⟩
def named (keepLast : Bool) (D : Compiler.Bytes) : BitString → BitString := if D.length = 96 then renamed keepLast D else id
theorem names (keepLast D) : Renames First (named keepLast D) := by unfold named; split; exacts [renames _ ‹_›, ⟨fun _ _ => id, fun _ _ => rfl, fun _ => id⟩]
theorem lets {h} : Lets' h (¬First ·) ∧ Seals (¬First ·) := have fit : Ride.Fit "batch" := by simp [Ride.Fit]; decide
  have use u (lt : u < 128) (ne : u ≠ 2) x : ¬First (bitsOfBytes (tagged u x)) := fun ⟨_, k⟩ => ne (HashCore.Hide.Twin2.tagged_use lt (by norm_num) (bitsOfBytes_injective k)).1
  ⟨⟨fun b e ⟨_, k⟩ => HashCore.Hide.Twin2.tagged_even e (bitsOfBytes_injective k).symm, fun u m => use u (by revert u; decide) (by revert u; decide), fun _ label inner d ⟨_, k⟩ =>
    absurd ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels] <;> decide : ∀ a ∈ innerLabels, Ride.Fit a) _ inner) fit k).2.1 ▸ inner) (by decide),
    fun _ u m _ => use u (by revert u; decide) (by revert u; decide) _⟩, fun u m => use u (by revert u; decide) (by revert u; decide)⟩
end FlashProve.Compiler.Keys
