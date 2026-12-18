-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Running
import Proofs.Extra.Guess
/-! One prover of a family, hidden from the verifier. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
open Proofs.Family Proofs.Core.At Proofs.Extra.Lift MeasureTheory Surface.AdaptiveAdversary
variable {K P X Y O ι State : Type} {index : DeterministicAlgorithm K}
theorem runs_cast {Z : Surface.StatefulProver K P X Y} {pr Ad} (e : Z = ⟨Z.Secrets, Z.Witness, Z.State, Z.start, pr, Ad⟩) {h k s x} :
    x ∈ Z.possibleRuns h k s ↔ x ∈ (⟨Z.Secrets, Z.Witness, Z.State, Z.start, pr, Ad⟩ : Surface.StatefulProver K P X Y).possibleRuns h k s := by
  obtain ⟨_, _, _, _, _, _⟩ := Z; cases e; rfl

/-- The adversary against one prover that tests the steps itself. -/
def narrowed {X' W W' Y' : Type} (Ok : List X' → X' → W' → Prop) (m : X' → W' → X × W) (r : X' → Y → Y') :
    Surface.AdaptiveAdversary (X' × W') Y' O → List X' → Surface.AdaptiveAdversary (X × W) Y (Option O)
  | .done o, _ => .done (some o)
  | .query i n, l => .query i fun a => narrowed Ok m r (n a) l
  | .sample b n, l => .sample b fun a => narrowed Ok m r (n a) l
  | .send x n, l => if Ok l x.1 x.2 then .send (m x.1 x.2) fun π => narrowed Ok m r (n (r x.1 π)) (l ++ [x.1]) else .done none
section
variable {X' W W' Y' : Type} {Ok' : List X' → X' → W' → Prop} {Ok : List X → X → W → Prop} {m : X' → W' → X × W} {r : X' → Y → Y'}
theorem narrowed_bound {A : Surface.AdaptiveAdversary (X' × W') Y' O} : ∀ {t k} l, A.Bound t k → (narrowed Ok' m r A l).Bound t k := by
  induction A with
  | done => exact fun _ _ => trivial
  | query _ _ ih => exact fun l b => ⟨b.1, fun a => ih a l (b.2 a)⟩
  | sample _ _ ih => exact fun l b a => ih a l (b a)
  | send x _ ih => intro t k l b; rw [narrowed]; split; exacts [⟨b.1, fun a => ih _ _ (b.2 _)⟩, trivial]
theorem run_narrowed (φ : X' → X) (e : ∀ x u, (m x u).1 = φ x) (ok : ∀ l x u, Ok' l x u → Ok (l.map φ) (m x u).1 (m x u).2) (h pr)
    (mk : State → X → W → RandomizedAlgorithm (Y × State)) (mk' : State → X' → W' → RandomizedAlgorithm (Y' × State))
    (c : ∀ s x u, (mk' s x u).run h = ((mk s (m x u).1 (m x u).2).run h).map fun y => (r x y.1, y.2)) (A : Surface.AdaptiveAdversary (X' × W') Y' O) :
    ∀ l s, (A.interact Ok' pr mk' l s).run h = (((narrowed Ok' m r A l).interact Ok pr mk (l.map φ) s).run h).map Option.join := by
  induction A with
  | done => intro l s; exact Eq.symm (PMF.pure_map ..)
  | query _ _ ih => intro l s; rw [narrowed, run_query, run_query]; exact ih ..
  | sample _ _ ih => intro l s; rw [narrowed, run_sample, run_sample, PMF.map_bind]; exact congrArg _ (funext fun a => ih ..)
  | send x _ ih =>
    intro l s; obtain ⟨x, u⟩ := x; rw [narrowed, run_send]; split
    · next y =>
      rw [← Prod.mk.eta (p := m x u), run_send, if_pos (ok _ _ _ y), c, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun a => (ih ..).trans ?_); rw [List.map_append, e]; rfl
    · exact Eq.symm (PMF.pure_map ..)
end

/-- A prover that runs Z on parts of its inputs is hidden by Z's simulator. -/
theorem narrowed_zk {X' Y' Sec W : Type} {Z : Surface.StatefulProver K P X Y} {S ζ} (zk : Z.IsZeroKnowledge index S ζ) (σ : Sec → Z.Secrets) (φ : X' → X) (ω : W → Z.Witness) (r : X' → Y → Y')
    (Ok : Sec → List X' → X' → W → Prop) (ok : ∀ s l x u, Ok s l x u → Z.Admits (σ s) (l.map φ) (φ x) (ω u)) {pv : K → Z.State → X' → W → RandomizedAlgorithm (Y' × Z.State)}
    (c : ∀ h k s x u, (pv k s x u).run h = ((Z.prove k s (φ x) (ω u)).run h).map fun y => (r x y.1, y.2))
    {t t' k} (A : Surface.MaliciousVerifier K Sec P (X' × W) Y' O t t' k) :
    let Z' : Surface.StatefulProver K P X' Y' := ⟨Sec, W, Z.State, fun k s => Z.start k (σ s), pv, Ok⟩
    statisticalDistance (Prob (Z'.realGame index A)) (Prob (idealGame Z' index ⟨S.State, S.start, S.programmed, fun s x => (fun y => (r x y.1, y.2)) <$> S.simulateProof s (φ x)⟩ A)) ≤ ζ t t' k := by
  intro Z'
  let A' : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y (Option O) t t' k :=
    ⟨Sec × A.State, fun keys => ⟨(A.firstStage keys).1 >>= fun c => pure (σ c.1, c), bound_bind (n := 0) (A.firstStage keys).2 fun _ => trivial⟩,
      fun s p => ⟨narrowed (Ok s.1) (fun x u => (φ x, ω u)) r (A.secondStage s.2 p).1 [], narrowed_bound _ (A.secondStage s.2 p).2⟩⟩
  refine le_trans (le_of_eq ?_) ((distance_map Option.join _ _).trans (zk_any zk A'))
  refine congrArg₂ statisticalDistance (prob_congr fun h => ?_) (prob_congr fun h => ?_) <;>
    simp only [RandomizedAlgorithm.run_map, run_realGame, run_idealGame, A', RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.map_bind] <;>
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  · exact run_narrowed (m := fun x u => (φ x, ω u)) φ (fun _ _ => rfl) (ok x.1) h _ _ _ (c h _) _ [] _
  · exact run_narrowed (m := fun x u => (φ x, ω u)) φ (fun _ _ => rfl) (ok x.1) h _ (fun own x _ => S.simulateProof own x) _ (fun _ _ _ => RandomizedAlgorithm.run_map ..) _ [] _

theorem alike (Z : ι → Surface.StatefulProver K P X Y) {S ζ} (zk : ∀ i, (Z i).IsZeroKnowledge index S ζ) : Surface.AreIndistinguishable Z index fun t t' k => 2 * ζ t t' k := by
  intro t t' k A game i j
  have one (i) := narrowed_zk (zk i) (· i) id (· i) (fun _ => id) (fun (s : ∀ j, (Z j).Secrets) l x (u : ∀ j, (Z j).Witness) => ∀ j, (Z j).Admits (s j) l x (u j))
    (fun s l x u a => by simpa using a i) (pv := fun k s x u => (Z i).prove k s x (u i)) (fun _ _ _ _ _ => (PMF.map_id _).symm) A
  exact Proofs.Core.Alike.triangle (one i) (one j)

theorem mean {α : Type} (p : PMF α) (I : Finset ι) (f : ι → α → PMF (Option ι)) (c : ℝ≥0∞) (le : ∀ a, ∑ i ∈ I, (f i a).toOuterMeasure {some i} ≤ c) :
    ∑ i ∈ I, (p.bind (f i)).toOuterMeasure {some i} ≤ c := by
  simp only [PMF.toOuterMeasure_bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (ENNReal.tsum_le_tsum (g := fun a => p a * c) fun a => ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  rw [← Finset.mul_sum]; exact mul_le_mul' le_rfl (le a)
/-- Against a simulator, at most m ^ k members of the family are guessed. -/
theorem guessed {W : Type} [Fintype ι] {m : ℕ} (pos : 0 < m) (h : Hash) (pr) (sim : State → X → RandomizedAlgorithm (Y × State)) (Ok : ι → List (ι → X) → (ι → X) → W → Prop)
    (few : ∀ i l x u, Ok i l x u → (Set.range x).ncard ≤ m) (A : Surface.AdaptiveAdversary ((ι → X) × W) (X × Y) ι) : ∀ {t k} (I : Finset ι) l s, A.Bound t k →
    ∑ i ∈ I, ((A.interact (Ok i) pr (fun s x _ => (fun y => ((x i, y.1), y.2)) <$> sim s (x i)) l s).run h).toOuterMeasure {some i} ≤ (m : ℝ≥0∞) ^ k := by
  induction A with
  | done o =>
    intro t k I l s _
    refine le_trans ?_ (one_le_pow₀ (by exact_mod_cast pos))
    simp only [interact, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Option.some.injEq, Finset.sum_ite_eq]
    split <;> simp
  | query _ _ ih => intro t k I l s b; simp only [run_query]; exact ih _ I l s (b.2 _)
  | sample _ _ ih => intro t k I l s b; simp only [run_sample]; exact mean _ _ _ _ fun a => ih a I l s (b a)
  | send x n ih =>
    intro t k I l s b; obtain ⟨x, u⟩ := x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    by_cases small : (Set.range x).ncard ≤ m; swap
    · refine (Finset.sum_eq_zero fun i _ => ?_).trans_le zero_le
      rw [run_send, if_neg fun o => small (few _ _ _ _ o)]; simp
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image x) (g := x) fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)]
    refine (Finset.sum_le_card_nsmul _ _ ((m : ℝ≥0∞) ^ k) fun y _ => ?_).trans ?_
    · refine le_trans (Finset.sum_le_sum fun i mem => ?_) (mean ((sim s y).run h) _ (fun i a => ((n (y, a.1)).interact (Ok i) pr (fun s x _ => (fun y => ((x i, y.1), y.2)) <$> sim s (x i)) (l ++ [x]) a.2).run h) _
        fun a => ih _ _ _ _ (b.2 _))
      obtain rfl := (Finset.mem_filter.1 mem).2
      rw [run_send]; split
      · rw [RandomizedAlgorithm.run_map, PMF.bind_map]; rfl
      · simp
    · rw [nsmul_eq_mul, pow_succ']
      refine mul_le_mul' (Nat.cast_le.2 (le_trans (le_of_eq ?_) small)) le_rfl
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem few {l} (Z : Fin (l + 1) → Surface.StatefulProver K P X Y) {S ζ} (zk : ∀ i, (Z i).IsZeroKnowledge index S ζ) {t t' k m} (pos : 0 < m)
    (A : Surface.MaliciousVerifier K (∀ i, (Z i).Secrets) P ((Fin (l + 1) → X) × ∀ i, (Z i).Witness) (X × Y) (Fin (l + 1)) t t' k) :
    (∑ i, Prob ((Surface.StatefulProver.hiddenAmong Z m i).realGame index A) {some i}) / (l + 1) ≤ m ^ k / (l + 1) + ζ t t' k := by
  have one (i) := narrowed_zk (zk i) (· i) (· i) (· i) (fun x y => (x i, y)) (Surface.StatefulProver.hiddenAmong Z m i).Admits
    (fun s l x u a => a.2) (pv := (Surface.StatefulProver.hiddenAmong Z m i).prove) (fun _ _ _ _ _ => RandomizedAlgorithm.run_bind ..) A
  let G (i : Fin (l + 1)) : RandomizedAlgorithm (Option (Fin (l + 1))) := Surface.afterIndexer index A.firstStage >>= fun a => S.start a.1 >>= fun b =>
    (A.secondStage a.2.2 b.1).1.interact ((Surface.StatefulProver.hiddenAmong Z m i).Admits a.2.1) S.programmed (fun s x _ => (fun y => ((x i, y.1), y.2)) <$> S.simulateProof s (x i)) [] b.2
  have two (i) : statisticalDistance (Prob ((Surface.StatefulProver.hiddenAmong Z m i).realGame index A)) (Prob (G i)) ≤ ζ t t' k := one i
  have near (i) : Prob ((Surface.StatefulProver.hiddenAmong Z m i).realGame index A) {some i} ≤ Prob (G i) {some i} + ζ t t' k :=
    tsub_le_iff_left.1 (max_le_iff.1 (iSup_le_iff.1 (two i) {some i})).1
  have small : ∑ i, Prob (G i) {some i} ≤ (m : ℝ≥0∞) ^ k := by
    refine (Proofs.Extra.Guess.sum_lintegral_le ..).trans ((lintegral_mono (g := fun _ => (m : ℝ≥0∞) ^ k) fun h => ?_).trans_eq (by simp))
    let F (a : (∀ i, (Z i).Secrets) × A.State) (i : Fin (l + 1)) (b : P × S.State) := ((A.secondStage a.2 b.1).1.interact ((Surface.StatefulProver.hiddenAmong Z m i).Admits a.1)
      S.programmed (fun s x _ => (fun y => ((x i, y.1), y.2)) <$> S.simulateProof s (x i)) [] b.2).run h
    have e (i) : (G i).run h = ((A.firstStage (index.evaluate h)).1.run h).bind fun a => ((S.start (index.evaluate h)).run h).bind (F a i) :=
      (run_first ..).trans (congrArg _ (funext fun _ => RandomizedAlgorithm.run_bind ..))
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by rw [e i]) ?_
    refine mean _ _ (fun i a => ((S.start (index.evaluate h)).run h).bind (F a i)) _ fun a => mean _ _ (F a) _ fun b => ?_
    exact guessed pos h S.programmed S.simulateProof (fun i => (Surface.StatefulProver.hiddenAmong Z m i).Admits a.1) (fun _ _ _ _ o => o.1) _ _ _ _ (A.secondStage a.2 b.1).2
  clear one two
  refine ENNReal.div_le_of_le_mul ((Finset.sum_le_sum fun i _ => near i).trans ?_)
  rw [Finset.sum_add_distrib, add_mul, ENNReal.div_mul_cancel (by simp) (by simp), Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm, Nat.cast_succ]
  exact add_le_add small le_rfl
end Statements.Bridge
