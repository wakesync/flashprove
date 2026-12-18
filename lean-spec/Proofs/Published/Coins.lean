-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.PublishedMasters
import Proofs.Earlier.Installations
import Proofs.MasterRuns.Asks
import Proofs.Masters.Circle
import Proofs.Published.Hall

/-! A release with public coins is a published root of the implementation. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Published
open Statements Proofs.Prover Proofs.Masters HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted)
open KL.Final (Footing JoinedBy Issue)
open Top (tapeOf)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts

theorem mem_coins {α : Type} (h : Hash) (a : RandomizedAlgorithm α) : ∀ c, (a.withCoins c).evaluate h ∈ (a.run h).support := by
  induction a with
  | done x => exact fun _ => (PMF.mem_support_pure_iff ..).2 rfl
  | query i n ih => exact ih _
  | sample b n ih => exact fun c => (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, ih _ _⟩

theorem quiet_coins {α : Type} {a : RandomizedAlgorithm α} (quiet : a.QueryBound 0) (h : Hash) : ∀ c, ∃ x ∈ (a.run h).support, ∃ c',
    ∀ {β : Type} (f : α → RandomizedAlgorithm β), (a >>= f).withCoins c = (f x).withCoins c' := by
  induction a with
  | done x => exact fun c => ⟨x, (PMF.mem_support_pure_iff ..).2 rfl, c, fun _ => rfl⟩
  | query i n ih => simp [RandomizedAlgorithm.QueryBound] at quiet
  | sample b n ih =>
    intro c
    obtain ⟨x, m, c', e⟩ := ih (.ofNat (b + 1) (c 0)) (quiet _) fun i => c (i + 1)
    exact ⟨x, (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, m⟩, c', e⟩

theorem bound_coins {α : Type} (a : RandomizedAlgorithm α) : ∀ n c, a.QueryBound n → (a.withCoins c).toRandomized.QueryBound n := by
  simp only [Keys.bound_iff]
  suffices ∀ P c, Keys.Paths a P → Keys.Paths (a.withCoins c).toRandomized P from fun _ => this _
  induction a with
  | done x => exact fun _ _ => id
  | query i n ih => exact fun _ _ k d => ih d _ _ (k d)
  | sample b n ih => exact fun _ _ k => ih _ _ _ (k _)

/-- The page's release and tape are the root's. -/
def Alike (half : KL.Klv.Half) {n m} (a : CommitOutput × RandomTape) (b : KL.Tape p128 n m × Star.Posted × Star.Side) : Prop :=
  a.2.array 1 [half.tail - 1, half.rows - 1] = KL.tapeLeaf b.1 1 [half.tail - 1, half.rows - 1] ∧ (b.2.1 = (a.1.commitment, a.1.proof, a.1.copy) ∧ a.1.key = {}) ∧ Lies a.1 b.2.2 half

theorem stock_at {Z Both : Type} {D : KL.Ridden p128 Z Both} {Shared certs tails ε moves asks} (f : D.Each Shared certs tails ε moves asks)
    {g} (front : D.front = g) {C : CommitmentFormat} {plan c} (ready : Plans.Ready C false plan [] D.A D.plans)
    {frame} (format : C = Before.formatOf D.A 0 c (fun _ => D.A.onceData) frame) (plain : D.A.near false = none) {half} (symbols : C.copySymbols = (copySize half).symbols) (rows : D.A.rows = half.rows) (tail : D.A.tail = half.tail)
    (light : ∀ second j, (D.layout.proof false second).work j ≤ 32) (z : Z) {secret : C.Secret} {M σ} (own : ∀ r c, M [c.1, r.1] = secret.1 r c)
    (root : M = (D.root z).1) (branch : (D.once z).branch (D.root z) = 0) (once : (D.once z).once (D.root z) = Function.update σ 5 (D.root z).1) (coins) :
    ∃ d : D.A.Drawn D.plans × Salts, FlashProve.Compiler.Salts.Full d.2 32 ∧ ∀ h, Alike half
      ((RandomizedAlgorithm.withCoins (do
        let ρ ← RandomTape.sample D.plans.slots D.plans.size
        let salts ← drawSalts 32
        let release ← withWorkFallback (C.encoding.commitOutput (!g) false [] secret
          (C.committer false plan (fun _ => M) (fun _ => Function.update σ 5 M) ρ) salts salts)
        pure (release, ρ)) coins).evaluate h)
      (d.1, ((D.stock z).release z d).evaluate (ruledHash h)) := by
  obtain ⟨_, f⟩ := f z
  subst root
  obtain ⟨ρ, mρ, coins, e⟩ := quiet_coins (a := RandomTape.sample D.plans.slots D.plans.size) (fun _ => trivial) default coins
  obtain ⟨salts, ms, coins, e'⟩ := quiet_coins (Keys.bound_salts 32) default coins
  rw [e, e']
  obtain ⟨⟨d, salts'⟩, -, ⟨⟩, near, full⟩ := (Writer.salted_near (R := fun a b => a = tapeOf b) (h := default) (h' := default) (tape' := FlashProve.Compiler.CodeToy.uniform (D.A.Drawn D.plans))
    (Coupled.of_map_left tapeOf (by rw [Plans.run_sample, Plans.run_uniform]) fun _ _ => rfl) le_rfl 32).left (a := (ρ, salts))
    ((PMF.mem_support_bind_iff ..).2 ⟨_, mρ, (PMF.mem_support_map_iff ..).2 ⟨_, ms, rfl⟩⟩)
  obtain rfl : salts' = salts := near_eq near
  refine ⟨(d, salts'), full, fun h => ?_⟩
  generalize value : DeterministicAlgorithm.evaluate h (RandomizedAlgorithm.withCoins _ coins) = v
  have mem := value ▸ mem_coins h _ coins
  simp only [RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_pure_iff] at mem
  rw [mem]
  have m : C.encoding.Matches (!g) ((D.A.renamed D.name).dress D.layout).salted := by
    have k := (Iop.system_matches ready.yes ready.shape.pt format plain).1
    simp only [KL.Ridden.name, KL.Ridden.layout, front]
    cases g <;> exact ⟨⟨k.frame, rfl, rfl, k.anchor, Prod.ext rfl (congrArg Prod.snd k.copy :), rfl, k.indexLength, rfl, rfl,
      k.sampleFrame, rfl, rfl, k.answerLength, rfl⟩, k.noIndex, k.configuration, k.rounds, k.avoids⟩
  let a : (D.A.renamed D.name).Prover := ⟨D.root z, D.A.tailOf D.plans d 0, fun _ _ => D.word z d, fun _ => D.A.attemptOnce D.plans (D.once z) false (D.root z) d⟩
  have same := (Writer.release_eq (linking := false) (FlashProve.Compiler.searchesFind_on h) m nofun light (trees := 2 ^ 26) (by norm_num) (a := a)
    (commits_at (ready.commits d (D.once z) (D.root z) (secret := secret) (M := fun _ => (D.root z).1)
      (tables := fun _ => Function.update σ 5 (D.root z).1) own rfl branch once (.inr rfl) (x := []) fun a => by simp [ready.index, plain] at a)) (next := fun _ _ => True)
    (KL.System.once_accepts f.side.1 f.side.2.1 f.side.2.2.1 (f.side.2.2.2.1 ()) D.name [] (D.root z) d fun _ _ => trivial)
    (.refl _ salts') (.refl _ salts')).1
  simp only [Alike, FlashProve.Compiler.Star.Stock.release, Src.evaluate_bind, Src.evaluate_pure]
  exact ⟨Top.array_eq _ _ _ (rows ▸ tail ▸ room ready), ⟨Prod.ext same.commitment (Prod.ext same.proof same.copy), key_empty m.noIndex⟩,
    lies_of symbols (ready.shape.rows.trans rows) (rows ▸ ready.rows_pos) full same⟩

variable {files : ParsedVerifierDescription} {plans : KL.Klv.Scrolls} {setup : KL.Final.Setup} {F : Footing setup}
  {x : files.iop.Secrets → setup.Weights × setup.Safeguard} {T : Statements.Tables files} (G : Grounded plans F T x) (E : SameWeightsProverDescription files plans) (l : DomainSeparators × Bytes × Bytes × Bytes)
  (matrix : E.sameWeights.reference.Secret) (σ' : Arrays Scalar)

set_option maxHeartbeats 1000000 in
theorem release_at {z y σ} (k : (G.tie E σ l.2).Matches z y) (same : y = arrayOf matrix) (fill : σ.1 = σ') (coins) : let t := G.tie E σ l.2
    ∃ d : t.free.A.Drawn t.free.plans × Salts, FlashProve.Compiler.Salts.Full d.2 32 ∧ ∀ h, Alike (E.sameWeights.contents.half false)
      (((E.release (l.1.withReference l.2) matrix σ').withCoins coins).evaluate h) (d.1, ((t.free.stock (t.secret k)).release (t.secret k) d).evaluate (ruledHash h)) := by
  subst fill
  obtain ⟨front, ready, ⟨_, format⟩, plain, ⟨a, b, c⟩, light, once, u, v⟩ := rooted G E σ l.2
  rw [release_eq, u, v]
  exact stock_at (G.tie E σ l.2).each front ready format plain a b c light _ (secret := ⟨matrix, trivial⟩) (Setup.arrayOf_apply matrix)
    (same.symm.trans ((G.tie E σ l.2).rootFacts (setup' := setup) k).2.1.symm) (once _).1 (once _).2 coins

variable (coins : PublishedRandomness)
def hashes := coins.inputs.mapM fun input => Statements.hash (tagged coins.tag input)
def releaseWith : RandomizedAlgorithm (CommitOutput × RandomTape) := do ((E.release (l.1.withReference l.2) matrix σ').withCoins (coins.read (← withWorkFallback (hashes coins)))).toRandomized

theorem run_releaseWith (h) : (releaseWith E l matrix σ' coins).run h =
    PMF.pure (((E.release (l.1.withReference l.2) matrix σ').withCoins (coins.read ((hashes coins).evaluate (ruledHash h)))).evaluate h) := by
  simp only [releaseWith, RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, DeterministicAlgorithm.run_toRandomized]

theorem bound_releaseWith : (releaseWith E l matrix σ' coins).QueryBound (2 ^ 51) := by
  have free : ∀ u < 128, u ≠ 44 → u.toUInt8 ≠ 44 ∧ (u + 128).toUInt8 ≠ 44 := by decide
  have := coins.few
  exact Keys.bound_mono (Keys.bound_bind (Keys.Costs.mapM (fun _ => Keys.costs_tagged _ (free _ coins.free.1 fun e => coins.free.2 (by simp [e]))) _).bound
    fun _ => bound_coins _ _ _ (MasterRuns.bound_release _ _)) (by omega)

/-- This root is the master matrix, released with these coins. -/
structure Issues (u : Issue) : Prop where
  told : u.tie.told = (E.sameWeights.contents.half false, KL.Bridge.drawnKinds E.sameWeights.joint.schedules.kinds (KL.Bridge.movesOf (E.sameWeights.contents.half false)), l.2.1, l.2.2.1)
  rows : u.rows = arrayOf matrix
  alike : ∀ h, Coupled (Alike (E.sameWeights.contents.half false)) ((releaseWith E l matrix σ' coins).run h) (u.root.run (ruledHash h))

theorem src_mapM {α β : Type} (h : Hash) (f : α → VerifiableInference.DeterministicOracleAlgorithm β) (l : List α) : (l.mapM f).evaluate h = l.map fun x => (f x).evaluate h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Src.evaluate_bind, Src.evaluate_pure, ih, List.map_cons]

theorem issue_exists {t : JoinedBy F false} {σ} (e : t = G.tie E σ l.2) {z y} (k : t.Matches z y) (same : y = arrayOf matrix) (fill : σ.1 = σ') : ∃ u, Issues E l matrix σ' coins u := by
  subst e
  choose d full alike using release_at G E l matrix σ' k same fill
  refine ⟨⟨_, F, _, z, y, k, _, (KL.Final.Ring.drawings (β := Unit)).2.1 coins.tag coins.inputs (.done ()) (fun a _ => d (coins.read a)) coins.free.1
    (fun m => coins.free.2 (by simp at m ⊢; omega)) coins.few trivial fun _ _ => full _, fun h => ?_⟩, told_eq G E, same, fun h => ?_⟩
  · exact (FlashProve.Compiler.Star.Avoids.step (FlashProve.Compiler.Ride.only_mapM fun x _ => FlashProve.Compiler.Ride.only_hash (FlashProve.Compiler.Ahead.no_use coins.free.1
      fun u m => List.mem_singleton.1 m ▸ ⟨by decide, fun e => coins.free.2 (by simp [← e])⟩))).bind fun _ _ => trivial
  rw [run_releaseWith]
  simp only [Issue.root, FlashProve.Compiler.Star.Stock.from, run_bind', Src.run_step, run_done, PMF.pure_bind, src_mapM, hashes, DeterministicAlgorithm.evaluate_mapM]
  exact Coupled.pure (alike _ h)

end Proofs.Published
