-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.WithBits

/-! The implementation's bound on guessing a secret from what leaks (KL/Guess), on the page's games. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Formats
open Statements Finset
variable {W α β A B : Type} {I : Interface}

theorem sum_bind_le {S : Finset W} {p : W → PMF α} {f : W → α → PMF β} {e : W → Set β} {c : ℝ≥0∞}
    (same : ∀ w ∈ S, ∀ u ∈ S, p w = p u) (le : ∀ a, ∑ w ∈ S, (f w a).toOuterMeasure (e w) ≤ c) :
    ∑ w ∈ S, (p w >>= f w).toOuterMeasure (e w) ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, m⟩; · simp
  rw [sum_congr rfl (g := fun w => ((p u).bind (f w)).toOuterMeasure (e w)) fun w k => by rw [same w k u m]; rfl]
  generalize p u = p
  simp only [PMF.toOuterMeasure_bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [← mul_sum]
  exact (ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (le a)).trans (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])

theorem guesses_steps (sim : ServiceSimulator I A B) (leak : W → Batch I.Mode → A × B) {V : ℕ} (pos : 1 ≤ V)
    (scheduler : ServiceView I → Option (Batch I.Mode))
    (few : ∀ view, ∀ b ∈ scheduler view, ∀ S : Finset W, (S.image (leak · b)).card ≤ V) (guess : ServiceView I → W) (N)
    (a : Adversary I) (S : Finset W) (n view) (state : sim.State × List B) :
    ∑ w ∈ S, ((sim.world (fun b => PMF.pure (leak w b)) N).steps scheduler a n view state).toOuterMeasure {v | guess v = w} ≤
      (V : ℝ≥0∞) ^ n := by
  have stop (S : Finset W) (n : ℕ) (view) : ∑ w ∈ S, (PMF.pure view).toOuterMeasure {v | guess v = w} ≤ (V : ℝ≥0∞) ^ n := by
    refine le_trans ?_ (one_le_pow₀ (by exact_mod_cast pos))
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, sum_ite_eq]; split <;> simp
  induction a generalizing S n view state with
  | stop => simp only [World.steps]; exact stop ..
  | query _ k ih | ask _ what k ih =>
    simp only [World.steps]; refine sum_bind_le (α := _ × sim.State × List B) ?_ fun x => ?_
    exacts [fun _ _ _ _ => rfl, by obtain ⟨a, s⟩ := x; dsimp only; exact ih a S n _ s]
  | sample b k ih =>
    simp only [World.steps]; refine sum_bind_le (α := Fin (b + 1)) ?_ fun x => ?_
    exacts [fun _ _ _ _ => rfl, ih x S n _ state]
  | nextBatch k ih =>
    cases n with
    | zero => simp only [World.steps]; exact stop ..
    | succ n =>
      simp only [World.steps]
      cases e : scheduler view with
      | none => exact stop ..
      | some b =>
        rw [← sum_fiberwise_of_maps_to (g := (leak · b)) fun _ => mem_image_of_mem _, pow_succ']
        refine (sum_le_card_nsmul _ _ ((V : ℝ≥0∞) ^ n) fun l _ => ?_).trans ?_
        · refine sum_bind_le (α := Shown I × sim.State × List B) (fun w m u m' => ?_) fun x => ?_
          swap; · obtain ⟨a, s⟩ := x; dsimp only; exact ih a _ n _ s
          simp only [ServiceSimulator.world, (mem_filter.1 m).2, (mem_filter.1 m').2]
        · rw [nsmul_eq_mul]; exact mul_le_mul' (by exact_mod_cast few view b e S) le_rfl

theorem guesses_le [Fintype W] {sim : ServiceSimulator I A B} (leak : W → Batch I.Mode → A × B) {V : ℕ} (pos : 1 ≤ V)
    (service : W → Service I) {limits error} (hides : ∀ w, ZeroKnowledgeBy sim (service w) (fun b => PMF.pure (leak w b)) limits error)
    (run : Run I limits) (few : ∀ view, ∀ b ∈ run.scheduler view, ∀ S : Finset W, (S.image (leak · b)).card ≤ V)
    (guess : ServiceView I → W) :
    ∑ w, Prob ((service w).world.experiment run.scheduler run.adversary run.batchCount) {v | guess v = w} ≤
      V ^ run.batchCount + Fintype.card W * error := by
  refine (sum_le_sum fun w _ => tsub_le_iff_left.1
    ((le_max_left _ _).trans (iSup_le_iff.1 (hides w run).1 {v | guess v = w}))).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
  simp only [World.experiment]
  refine add_le_add (sum_bind_le (α := Commitment × I.Published × sim.State × List B) ?_ fun x => ?_) le_rfl
  exacts [fun _ _ _ _ => rfl, by obtain ⟨c, p, s⟩ := x; dsimp only; exact guesses_steps sim leak pos _ few guess _ _ _ _ _ s]

/-- What the leak by slot tells with a batch. -/
def toldNow {P : HolographicProtocol} (H : HonestProvers P) (s : P.Secrets) (b : Batch P.BatchLayout) : List (Option ℕ × ℕ) × List (Option ℕ) :=
  (H.told s.1 b, (b.members.zipIdx.filter (·.1.2)).map fun x => if P.TakesIn b.mode x.1.1
    then ((List.range (P.maxBatchSize b.mode)).map (P.bitsAt b.mode s.1 s.2 (H.scored s.1 (b.members.map (·.1)))))[x.2]? else none)

/-- Scores take 43 values and bits few, so they tell little, for any service that leaks only them. -/
theorem scores_guess [Fintype W] {P : HolographicProtocol} (H : W → HonestProvers P) (secrets : W → P.Secrets) {sim limits error m} {Z : W → Service P.interface.withBits}
    (classes : ∀ w c x y, P.ValidOutput w (c :: x) y → c < 42) (small : ∀ w p texts slot, P.bitsAt p (secrets w).1 (secrets w).2 texts slot < m)
    (hides : ∀ w, ZeroKnowledgeBy sim (Z w) (fun b => PMF.pure (toldNow (H w) (secrets w) b, ())) limits error) (run : Run P.interface.withBits limits) {k}
    (few : ∀ view, ∀ b ∈ run.scheduler view, b.corrupted.length ≤ k) (guess : ServiceView P.interface.withBits → W) :
    ∑ w, Prob ((Z w).world.experiment run.scheduler run.adversary run.batchCount) {v | guess v = w} ≤
      (43 * (m + 1)) ^ (k * run.batchCount) + Fintype.card W * error := by
  refine (guesses_le (I := P.interface.withBits) (fun w b => (toldNow (H w) (secrets w) b, ())) (Nat.one_le_pow k (43 * (m + 1)) (by omega)) _ hides run
    (fun view b mem S => ?_) guess).trans (by rw [pow_mul]; simp)
  let l := b.members.zipIdx.filter (·.1.2)
  have len : l.length ≤ k := by
    refine le_trans (le_of_eq ?_) (few view b mem)
    conv_rhs => rw [Batch.corrupted, List.length_map, ← List.zipIdx_map_fst 0 b.members, List.filter_map, List.length_map]
    rfl
  let read {n} (x : Fin (n + 1)) : Option ℕ := if x.val < n then some x.val else none
  have reads {n} (y : Option ℕ) (h : ∀ c ∈ y, c < n) : ∃ x : Fin (n + 1), read x = y := by
    cases y; exacts [⟨.last n, if_neg (lt_irrefl _)⟩, ⟨⟨_, (h _ rfl).trans (Nat.lt_succ_self _)⟩, if_pos (h _ rfl)⟩]
  let own w (x : (ClientRequest × Bool) × ℕ) := if P.TakesIn b.mode x.1.1 then ((List.range (P.maxBatchSize b.mode)).map
    (P.bitsAt b.mode (secrets w).1 (secrets w).2 ((H w).scored (secrets w).1 (b.members.map (·.1)))))[x.2]? else none
  choose f hf using fun w r => reads ((H w).score (secrets w).1 r) fun c e => classes (secrets w).1 c r.prompt r.output (by simpa using List.find?_some e)
  choose g hg using fun w x => reads (n := m) (own w x) fun c e => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? (Option.ite_none_right_eq_some.1 e).2); exact small ..
  refine (card_le_card_of_surjOn (s := univ) (fun u : Fin l.length → Fin 43 × Fin (m + 1) =>
    ((List.ofFn fun i => (read (u i).1, l[i].2), List.ofFn fun i => read (u i).2), ())) fun x mx => ?_).trans ?_
  · obtain ⟨w, -, rfl⟩ := (@mem_image _ _ (_) ..).1 (mem_coe.1 mx)
    refine ⟨fun i => (f w l[i].1.1, g w l[i]), by simp, ?_⟩
    simp only [hf, hg]
    exact congrArg₂ (fun a b => ((a, b), ())) (List.ofFn_getElem_eq_map l fun x => ((H w).score (secrets w).1 x.1.1, x.2)) (List.ofFn_getElem_eq_map l (own w))
  · simpa using Nat.pow_le_pow_right (by omega : 0 < 43 * (m + 1)) len

end Proofs.Formats
