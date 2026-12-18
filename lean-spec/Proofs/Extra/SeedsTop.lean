-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftTree
import Proofs.Extra.SeedsNear
import Proofs.Goals.ExtraRunning

/-! Provers with secret keys. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Seeds
open Statements Proofs.Core.At Proofs.Extra.Lift Proofs.Keys
variable {Keys K X W Pf State : Type}

def treeOf (env : InstanceView K X Pf → Option (X × W)) : InstanceVerifier X Pf → ℕ → InstanceView K X Pf → Tree X W Pf (InstanceView K X Pf)
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query x next, r, v => .query x fun a => treeOf env (next a) r { v with trace := v.trace ++ [(x, a)] }
  | .sample b next, r, v => .sample b fun a => treeOf env (next a) r { v with randomDraws := v.randomDraws ++ [a.val] }
  | .requestProof next, r + 1, v => (env v).elim (.stop v) fun y => .prove y.1 y.2 fun π => treeOf env (next y.1 π) r { v with proofs := v.proofs ++ [(y.1, π)] }

theorem treeOf_seen (answer make) (env : InstanceView K X Pf → Option (X × W)) (V : InstanceVerifier X Pf) : ∀ r v (w : InstanceView K X Pf) (s : State),
    V.steps uniform answer make env r v s = ((treeOf env V r v).seen answer make w s).map (·.1) := by
  induction V with
  | stop => intro r v w s; simp only [InstanceVerifier.steps, treeOf, Tree.seen, PMF.pure_map]; rfl
  | query _ _ ih => intro r v w s; simp only [InstanceVerifier.steps, treeOf, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | sample _ _ ih => intro r v w s; simp only [InstanceVerifier.steps, treeOf, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v w s <;> simp only [InstanceVerifier.steps, treeOf]; · exact Eq.symm (PMF.pure_map ..)
    rcases env v with _ | ⟨y, u⟩; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, bind, Tree.seen, PMF.map_bind]
    exact congrArg _ (funext fun _ => ih ..)

theorem treeOf_fine {Ok : List X → X → W → Prop} {env : InstanceView K X Pf → Option (X × W)} (fair : ∀ v x u, env v = some (x, u) → Ok (v.proofs.map (·.1)) x u)
    (V : InstanceVerifier X Pf) : ∀ n r k v, V.QueryBound n → r ≤ k → (treeOf env V r v).Fine Ok n k (v.proofs.map (·.1)) := by
  induction V with
  | stop => exact fun _ _ _ _ _ _ => by rw [treeOf]; trivial
  | query _ _ ih => exact fun n r k v a b => by rw [treeOf]; exact ⟨a.1, fun d => ih d _ _ _ _ (a.2 d) b⟩
  | sample _ _ ih => exact fun n r k v a b => by rw [treeOf]; exact fun d => ih d _ _ _ _ (a d) b
  | requestProof _ ih =>
    rintro n (_ | r) k v a b <;> rw [treeOf]; · trivial
    rcases e : env v with _ | ⟨x, u⟩; · trivial
    exact ⟨by omega, fair _ _ _ e, fun π => by simpa using ih x π n r (k - 1) { v with proofs := v.proofs ++ [(x, π)] } (a x π) (by omega)⟩

/-- A prover with a further secret that it doesn't read. -/
def more (Z : StatefulProver Keys K X Pf) (A : Type) : StatefulProver Keys K X Pf :=
  { Z with Secrets := Z.Secrets × A, start keys x := Z.start keys x.1, Admits x := Z.Admits x.1 }

section
variable {P : Type} {Keys K X Pf : P → Type} {index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))}
  {Z : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} {S : ∀ pp, StatefulSimulator (Keys pp) (K pp) (X pp) (Pf pp)} {N : P → ℕ} {ζ : ℕ → ℕ → ℝ≥0∞}

theorem more_hides (A : P → Type) (zk : StatefulProver.ZeroKnowledge index Z S N ζ) : StatefulProver.ZeroKnowledge index (fun pp => more (Z pp) (A pp)) S N ζ :=
  hides_ofPlays id zk id (fun _ => 0) (fun _ _ => le_rfl) fun pp n k s keys =>
    ⟨⟨s.secrets.1, fun c => treeOf s.environment (s.verifier c) s.proofs { key := c }, fun c => treeOf_fine s.fair _ _ _ _ { key := c } (s.bounded c) s.few⟩, fun h _ =>
      ⟨by rw [Lift.run_real, Play.real, PMF.map_bind]; exact congrArg _ (funext fun _ => treeOf_seen ..),
       by rw [run_ideal, Play.ideal, PMF.map_bind]; exact congrArg _ (funext fun _ => treeOf_seen ..)⟩⟩

/-- The results may hold any choice from which the session comes. -/
theorem carried (zk : StatefulProver.ZeroKnowledge index Z S N ζ) {C : P → Type} {n₀ n₁ n₂ k} (picker : ParameterAdversary Keys C n₀ n₁) (f : ∀ pp, C pp → (Z pp).Session n₂ (min k (N pp))) :
    statisticalDistance (α := Option (Σ pp, Keys pp × C pp × InstanceView (K pp) (X pp) (Pf pp)))
      (Prob (picker.run index >>= fun y => y.1.elim (pure none) fun x => (f _ x.2.2).real x.2.1 >>= fun v => pure (some ⟨x.1, x.2.1, x.2.2, v⟩)))
      (Prob (picker.run index >>= fun y => y.1.elim (pure none) fun x => ideal (S x.1) (f _ x.2.2) x.2.1 >>= fun v => pure (some ⟨x.1, x.2.1, x.2.2, v⟩))) ≤ ζ (n₀ + n₁ + n₂) k := by
  obtain ⟨picker', e⟩ := Core.Alike.mapped (index := index) (C' := fun pp => (more (Z pp) (C pp)).Session n₂ (min k (N pp))) picker fun pp c =>
    let s := f pp c; ⟨(s.secrets, c), s.proofs, s.few, s.verifier, s.bounded, s.environment, s.fair⟩
  have near := hides_iff.1 (more_hides C zk) n₀ n₁ n₂ k picker'
  dsimp only at near
  refine iSup_le fun E => le_of_eq_of_le ?_ (iSup_le_iff.1 near ((Option.map fun x => ⟨x.1, x.2.1, x.2.2.1.secrets.2, x.2.2.2⟩) ⁻¹' E))
  have both {a b c d : ℝ≥0∞} (u : a = c) (v : b = d) : max (a - b) (b - a) = max (c - d) (d - c) := by rw [u, v]
  refine both (MeasureTheory.lintegral_congr fun h => ?_) (MeasureTheory.lintegral_congr fun h => ?_) <;>
    refine Eq.trans (congrArg (PMF.toOuterMeasure · E) ?_) (PMF.toOuterMeasure_map_apply ..) <;> rw [e]
  all_goals
    rw [← RandomizedAlgorithm.run_map, bind_assoc, map_bind]
    refine congrArg _ (bind_congr fun | (none, _) => rfl | (some ⟨_, _, _⟩, _) => ?_)
    rw [pure_bind]
    exact Eq.trans (by rfl) (map_bind (m := RandomizedAlgorithm) ..).symm
end

theorem bound_logged {α} : ∀ (a : RandomizedAlgorithm α) n, a.QueryBound n → a.withTrace.QueryBound n
  | .done _, _, _ => bound_pure ..
  | .query _ k, n + 1, b => fun d => bound_before (bound_logged (k d) n (b d)) fun _ => bound_pure ..
  | .sample _ k, n, b => bound_sample.2 fun d => bound_logged (k d) n (bound_sample.1 b d)

end Proofs.Extra.Seeds
open Statements Proofs.Core.At Proofs.Extra.Seeds

theorem Proved.secretSeedsPreserveGuarantees : delta% Statements.Goal.secretSeedsPreserveGuarantees := by
  intro P Keys K X Pf Z F idle Z'
  refine ⟨?_, fun index S N ζ a b c T zk few => hides_iff.2 fun n₀ n₁ n₂ k picker => ?_⟩
  · rintro pp h keys x T _ ⟨n, k, s, e, w, m, rfl⟩
    exact ⟨n, k, bare s, congrArg Prod.fst e, w, support_real keys s m, rfl⟩
  refine Proofs.Keys.distance_trans ?_ (carried zk picker fun _ => bare)
  have short : (picker.run index).QueryBound (n₀ + (c + (n₁ + 0))) := bound_logged _ _ <| bound_bind picker.2 fun x => bound_bind (few _).2.2 fun
    | none => trivial | some keys => bound_bind (x.2 keys).2 fun _ => trivial
  have room : k ≤ (min ↑k T).toNat ∨ T ≤ (min ↑k T).toNat := by
    obtain l | l := le_total ↑k T
    · exact .inl (by rw [min_eq_left l]; rfl)
    · exact .inr (by rw [min_eq_right l, ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top k) l)])
  generalize (min ↑k T).toNat = m at room
  have facts (x : Σ pp, Keys pp × (Z' pp).Session n₂ (min k (N pp))) := session_facts (R := 1024 + 16 * m) (Q := n₀ + n₁ + n₂ + c + (a + 2) + m * (b + 2))
    (α := Option (Σ pp, Keys pp × (Z' pp).Session n₂ (min k (N pp)) × InstanceView (K pp) (X pp) (Pf pp))) x.2.1 (fun v => some ⟨x.1, x.2.1, x.2.2, v⟩) x.2.2 (few _).1 (few _).2.1 (room.imp_left (min_le_left ..).trans)
  refine near (F := F) (t := Proofs.Keys.tagPlain (fun y => y.1.elim (.done none) fun x => tagSession x.2.1 (fun v => some ⟨x.1, x.2.1, x.2.2, v⟩) x.2.2) (picker.run index))
    ((ok_plain (q := n₂ + (a + 2) + m * (b + 2)) ?_ _ _ short).mono le_rfl le_rfl (by omega)) (fun h => ?_) fun h plain => ?_
  · rintro ⟨_ | x, _⟩; · exact ok_done _ _ _ _ _
    exact (facts x).1
  · rw [Proofs.Keys.forget_plain, RandomizedAlgorithm.run_bind]
    exact congrArg _ (funext fun | (none, _) => rfl | (some x, _) => ((facts x).2.1 h).trans (RandomizedAlgorithm.run_map ..).symm)
  · rw [real_plain, RandomizedAlgorithm.run_bind]
    exact congrArg _ (funext fun | (none, _) => rfl | (some x, _) => ((facts x).2.2 h plain).trans (RandomizedAlgorithm.run_map ..).symm)
