-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Alike
import Proofs.Extra.Seeds

/-! A session with secret keys is near the session without, after any first step. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
open VerifiableInference.Derived (Tg kept)
open Proofs.Keys (Mark Notes stepsOf tagPlain tagGrow Paths card_cons forget_plain priceOf near_of_ends unclean_le distance_le distance_trans bound_iff)
namespace Proofs.Extra.Seeds
variable {Mode α β γ : Type} {F : SeedFormat} {R Q : ℕ}

theorem ok_keys {K : SeedSchedule Mode} {t : ProverHistory Mode → Tg Mark α} {k q} (e : ∀ h, Ok F R Q (t h) h.numbers.length 1 k q) (h) :
    Ok F R Q (tagKeys K h t) h.numbers.length 0 (k + if h.steps.isEmpty then 1024 else 16) (q + 2) := by
  intro n c g x y z u v
  refine ok_grow (e _) _ n _ g x (le_trans ?_ y) ?_
  · rw [List.length_take]; split <;> omega
  · have := card_cons (K.hashed h none) c; have := card_cons (K.hashed h (some u)) (K.hashed h none :: c); omega

theorem ok_plain {t : β → Tg Mark α} {a p k q} (e : ∀ x, Ok F R Q (t x) a p k q) : ∀ (u : RandomizedAlgorithm β) m, u.QueryBound m → Ok F R Q (tagPlain t u) a p k (q + m)
  | .done x, _, _ => (e x).mono le_rfl le_rfl (Nat.le_add_right ..)
  | .query x u, m + 1, few => fun n c g i j l d => ok_plain e (u d) m (few d) n _ g i j (by have := card_cons x c; omega)
  | .sample _ u, m, few => fun n c g i j l d => ok_plain e (u d) m (Keys.bound_sample.1 few d) n c g i j l

theorem real_plain (hash) (k : β → Tg Mark α) (n W) (a : RandomizedAlgorithm β) : (((tagPlain k a).comp (derivation F) n).real (derivation F) W).run hash =
    (a.run hash).bind fun x => (((k x).comp (derivation F) n).real (derivation F) W).run hash := by
  induction a with
  | done x => exact Eq.symm (PMF.pure_bind ..)
  | query x n ih => exact ih _
  | sample N n ih => exact Eq.trans (congrArg (PMF.bind _) (funext ih)) (PMF.bind_bind ..).symm

theorem near {t : Tg Mark α} (ok : Ok F R Q t 0 0 R Q) {a b : RandomizedAlgorithm α} (plain : ∀ h, t.forget.run h = b.run h)
    (real : ∀ h, ruledHash h = h → ((t.comp (derivation F) []).real (derivation F) []).run h = a.run h) : statisticalDistance (Prob a) (Prob b) ≤ priceOf Q R := by
  have last := ok [] [] ⟨⟨trivial, nofun, .nil⟩, rfl, VerifiableInference.Derived.Room.start⟩ le_rfl (Nat.zero_add _).le (Nat.zero_add _).le
  have near := near_of_ends (derivation F) (ε := ((Q + R) * R : ℕ) / 2 ^ 256) (y := 1 / 2 ^ 256) t
    (last.comp fun n xs ⟨⟨_, g⟩, r, q⟩ => unclean_le (derivation F) rfl g.1.1 g.1.2.2 r q)
    ((last.last 0).mono fun n _ ⟨_, ⟨_, g⟩, _⟩ => le_self_add.trans g.2.2)
  have e : VerifiableInference.Prob t.forget = Prob b := by
    funext E; simp only [VerifiableInference.Prob, plain]; rfl
  rw [e] at near
  have rare : statisticalDistance (Prob a) (VerifiableInference.Prob ((t.comp (derivation F) []).real (derivation F) [])) ≤ 1 / 2 ^ 250 := by
    have same h (p : ruledHash h = h) := (real h p).trans (RandomizedAlgorithm.run_toSrc ..).symm
    simp only [distance_le, ← prob_toSrc]
    exact fun E => ⟨FlashProve.Compiler.endRule_rare.prob (fun h p => (same h p).symm) E, FlashProve.Compiler.endRule_rare.prob same E⟩
  refine (distance_trans rare near).trans_eq ?_
  have : (1 : ℝ≥0∞) / 2 ^ 250 = 2 ^ 6 / 2 ^ 256 := by
    rw [← ENNReal.mul_div_mul_left 1 _ (c := 2 ^ 6) (by simp) (by simp), mul_one, ← pow_add]
  rw [priceOf, this, ← ENNReal.add_div, ← ENNReal.add_div]
  congr 1; push_cast; ring

variable {Keys P X Pf : Type} {idle : Set X} (Z : StatefulProver Keys P X Pf) (K : SeedSchedule (X × Z.Witness)) (keys : Keys)
  (env : InstanceView P X Pf → Option (X × Z.Witness)) (out : InstanceView P X Pf → α)

variable (idle) in
def tagSteps : InstanceVerifier X Pf → ℕ → InstanceView P X Pf → Z.State → ProverHistory (X × Z.Witness) → Tg Mark α
  | .stop, _, v, _, _ => .done (out v)
  | .query x k, n, v, s, h => .query x fun d => tagSteps (k d) n { v with trace := v.trace ++ [(x, d)] } s h
  | .sample b k, n, v, s, h => .sample b fun d => tagSteps (k d) n { v with randomDraws := v.randomDraws ++ [d.val] } s h
  | .requestProof _, 0, v, _, _ => .done (out v)
  | .requestProof k, n + 1, v, s, h => (env v).elim (.done (out v)) fun y =>
    (if y.1 ∈ idle then fun t => t { h with steps := h.steps ++ [y] } else tagKeys K { h with steps := h.steps ++ [y] }) <|
      tagRun K (fun r h => tagSteps (k y.1 r.1) n { v with proofs := v.proofs ++ [(y.1, r.1)] } r.2 h) (Z.prove keys s y.1 y.2)

/-- The real steps with any prover. -/
abbrev steps {W S : Type} (prove : S → X → W → RandomizedAlgorithm (Pf × S)) (env : InstanceView P X Pf → Option (X × W)) (V : InstanceVerifier X Pf) (n v s) :=
  V.steps (m := RandomizedAlgorithm) (.sample · .done) (fun state input => .query input fun a => .done (a, state)) prove env n v s

section
variable {W S : Type} (prove : S → X → W → RandomizedAlgorithm (Pf × S)) (env : InstanceView P X Pf → Option (X × W)) (hash : Hash) (n : ℕ) (v : InstanceView P X Pf) (s : S)
theorem steps_stop : (steps prove env .stop n v s).run hash = .pure v := by simp only [steps, InstanceVerifier.steps]; rfl
theorem steps_query (x k) : (steps prove env (.query x k) n v s).run hash = (steps prove env (k (hash x)) n { v with trace := v.trace ++ [(x, hash x)] } s).run hash := by
  simp only [steps, InstanceVerifier.steps]; rfl
theorem steps_sample (b k) : (steps prove env (.sample b k) n v s).run hash =
    (PMF.uniformOfFintype _).bind fun d => (steps prove env (k d) n { v with randomDraws := v.randomDraws ++ [d.val] } s).run hash := by
  simp only [steps, InstanceVerifier.steps]; rfl
theorem steps_zero (k) : (steps prove env (.requestProof k) 0 v s).run hash = .pure v := by simp only [steps, InstanceVerifier.steps]; rfl
theorem steps_proof (k) : (steps prove env (.requestProof k) (n + 1) v s).run hash = (env v).elim (.pure v) fun y =>
    ((prove s y.1 y.2).run hash).bind fun r => (steps prove env (k y.1 r.1) n { v with proofs := v.proofs ++ [(y.1, r.1)] } r.2).run hash := by
  simp only [steps, InstanceVerifier.steps]
  rcases env v with _ | ⟨x, u⟩; · rfl
  exact RandomizedAlgorithm.run_bind ..
end

theorem forget_steps (hash) (V : InstanceVerifier X Pf) : ∀ n v s h,
    (tagSteps idle Z K keys env out V n v s h).forget.run hash = ((steps (Z.prove keys) env V n v s).run hash).map out := by
  induction V with
  | stop => intros; rw [tagSteps, steps_stop, PMF.pure_map]; rfl
  | query x k ih => intros; rw [tagSteps, steps_query]; exact ih ..
  | sample b k ih => intros; rw [tagSteps, steps_sample, PMF.map_bind]; exact congrArg (PMF.bind _) (funext fun d => ih d ..)
  | requestProof k ih =>
    rintro (_ | n) v s h
    · rw [tagSteps, steps_zero, PMF.pure_map]; rfl
    rw [tagSteps, steps_proof]
    cases env v with
    | none => exact (PMF.pure_map ..).symm
    | some b => rw [Option.elim_some, Option.elim_some, PMF.map_bind]; split <;> [skip; apply forget_keys] <;> apply forget_run <;> exact fun _ _ => ih _ _ _ _ _ _

theorem keyed_start (hash x) : ((Z.withSecretSeeds F idle).start keys (x, K)).run hash =
    (((F.addSeeds K *> F.run K (Z.start keys x)).run {}).run hash).map fun r => (r.1.1, K, r.1.2, r.2) := RandomizedAlgorithm.run_map ..

theorem keyed_prove (hash s t x) (u : Z.Witness) : ((Z.withSecretSeeds F idle).prove keys (K, s, t) x u).run hash =
    (((if x ∈ idle then F.run K (Z.prove keys s x u) else F.addSeeds K *> F.run K (Z.prove keys s x u)).run { t with steps := t.steps ++ [(x, u)] }).run hash).map fun r => (r.1.1, K, r.1.2, r.2) := RandomizedAlgorithm.run_map ..

theorem acts_steps {hash} (plain : ruledHash hash = hash) (V : InstanceVerifier X Pf) : ∀ n v s h,
    Acts F hash (tagSteps idle Z K keys env out V n v s h) h fun t => ((steps ((Z.withSecretSeeds F idle).prove keys) env V n v (K, s, t)).run hash).map out := by
  induction V with
  | stop => intros; simp only [tagSteps, steps_stop, PMF.pure_map]; exact fun _ _ _ _ _ => rfl
  | query x k ih => intro n v s h; simp only [tagSteps, steps_query]; exact ih _ n _ s h
  | sample b k ih =>
    intro n v s h; simp only [tagSteps, steps_sample, PMF.map_bind]
    exact fun t W m x y => congrArg (PMF.bind _) (funext fun d => ih d _ _ _ _ t W m x y)
  | requestProof k ih =>
    rintro (_ | n) v s h
    · simp only [tagSteps, steps_zero, PMF.pure_map]; exact fun _ _ _ _ _ => rfl
    refine Acts.congr ?_ fun t _ => congrArg (PMF.map out) (steps_proof ..).symm
    rw [tagSteps]
    cases env v with
    | none => exact fun _ _ _ _ _ => (PMF.pure_map ..).symm
    | some b =>
      rintro t W m rfl y
      beta_reduce
      rw [Option.elim_some, Option.elim_some, keyed_prove, PMF.bind_map, PMF.map_bind]
      split
      · refine acts_run plain ?_ _ _ { t with steps := _ } W m rfl ⟨y.1, y.2, y.3⟩
        exact fun _ _ => ih _ _ _ _ _ _
      refine acts_turn plain ?_ _ _ { t with steps := _ } W m rfl ⟨y.1, y.2, y.3⟩
      exact fun _ _ => ih _ _ _ _ _ _

theorem few_inputs {u : RandomizedAlgorithm β} {m} (few : u.QueryBound m) : Paths u fun l _ => l.toFinset.card ≤ m :=
  (bound_iff.1 few).mono fun l _ k => l.toFinset_card_le.trans k

variable {Z} in
theorem ok_steps {a b T x₀} (few : Z.QueryBound a b) (works : Z.WorksAtMost idle T) (fair : ∀ v x u, env v = some (x, u) → Z.Admits x₀ (v.proofs.map (·.1)) x u)
    (V : InstanceVerifier X Pf) : ∀ n (m : ℕ) v s h q, V.QueryBound q → (n ≤ m ∨ T ≤ ((v.proofs.map (·.1)).countP (· ∉ idle) + m : ℕ)) →
    Ok F R Q (tagSteps idle Z K keys env out V n v s h) h.numbers.length 1 (16 * m) (q + m * (b + 2)) := by
  induction V with
  | stop => intros; rw [tagSteps]; exact ok_done _ _ _ _ _
  | query x k ih =>
    intro n l v s h q bound room; rw [tagSteps]
    exact fun m c g w y z d => ih d _ l _ _ _ _ (bound.2 d) (by exact room) m _ g w y (by have := bound.1; have := card_cons x c; omega)
  | sample _ k ih =>
    intro n l v s h q bound room; rw [tagSteps]
    exact fun m c g x y z d => ih d _ l _ _ _ _ (bound d) (by exact room) m _ g x y z
  | requestProof k ih =>
    rintro (_ | n) m v s h q bound room <;> rw [tagSteps]
    · exact ok_done _ _ _ _ _
    rcases e : env v with _ | x
    · exact ok_done _ _ _ _ _
    rw [Option.elim_some]
    split <;> rename_i i
    · refine ok_run (q := q + m * (b + 2)) ?_ _ 0 { h with steps := h.steps ++ [x] } (few_inputs (works.1 _ _ _ i _))
      exact fun _ _ => ih _ _ _ _ _ _ _ _ (bound _ _) (room.imp Nat.le_of_succ_le fun r => r.trans (by simp [i]))
    have lt := works.2 _ _ _ i _ (fair _ _ _ e)
    obtain _ | m := m
    · exact absurd (room.resolve_left (by omega)) (not_le.2 lt)
    refine (ok_keys (k := 16 * m) (q := q + m * (b + 2) + b) (fun h => ?_) { h with steps := h.steps ++ [x] }).mono (Nat.zero_le _) ?_ ?_
    · refine ok_run ?_ _ _ h (few_inputs (few.2 ..))
      exact fun _ _ => ih _ _ _ _ _ _ _ _ (bound _ _) (room.imp Nat.le_of_succ_le_succ fun r => r.trans (Nat.cast_le.2 (by simp [i]; omega)))
    · rw [if_neg (by simp)]; rfl
    · rw [Nat.succ_mul]; omega

variable {Z} {n k : ℕ}
/-- The same session without secret keys. -/
def bare (s : (Z.withSecretSeeds F idle).Session n k) : Z.Session n k := ⟨s.secrets.1, s.proofs, s.few, s.verifier, s.bounded, s.environment, s.fair⟩

def tagSession (s : (Z.withSecretSeeds F idle).Session n k) : Tg Mark α := tagKeys s.secrets.2 {}
  (tagRun s.secrets.2 (fun r => tagSteps idle Z s.secrets.2 keys s.environment out (s.verifier r.1) s.proofs { key := r.1 } r.2) (Z.start keys s.secrets.1))

theorem run_real {Z : StatefulProver Keys P X Pf} (s : Z.Session n k) (h) : (s.real keys).run h =
    ((Z.start keys s.secrets).run h).bind fun r => (steps (Z.prove keys) s.environment (s.verifier r.1) s.proofs { key := r.1 } r.2).run h := RandomizedAlgorithm.run_bind ..

theorem session_facts (s : (Z.withSecretSeeds F idle).Session n k) {a b T} {m : ℕ} (few : Z.QueryBound a b) (works : Z.WorksAtMost idle T) (room : k ≤ m ∨ T ≤ m) : let t := tagSession keys out s
    Ok F R Q t 0 0 (1024 + 16 * m) (n + (a + 2) + m * (b + 2)) ∧ (∀ h, t.forget.run h = (((bare s).real keys).run h).map out) ∧
    ∀ h, ruledHash h = h → ((t.comp (derivation F) []).real (derivation F) []).run h = ((s.real keys).run h).map out := by
  refine ⟨(ok_keys (fun h => ok_run (fun _ _ => ok_steps _ _ _ _ few works s.fair _ _ m _ _ _ _ (s.bounded _) (room.imp s.few.trans fun r => r.trans (by simp))) _ _ h (few_inputs (few.1 _ _))) {}).mono le_rfl ?_ ?_, fun h => ?_, fun h plain => ?_⟩
  · change _ + 1024 ≤ _; omega
  · omega
  · rw [run_real, PMF.map_bind]; apply forget_keys; apply forget_run; exact fun _ _ => forget_steps ..
  · rw [run_real, show s.secrets = (s.secrets.1, s.secrets.2) from rfl, keyed_start, PMF.bind_map, PMF.map_bind]
    refine acts_turn plain ?_ _ _ {} [] [] rfl ⟨rfl, rfl, rfl⟩
    exact fun _ _ => acts_steps _ _ _ _ _ plain _ _ _ _ _

theorem support_run {K : SeedSchedule Mode} {hash} {u : RandomizedAlgorithm α} {s r} (m : r ∈ (((F.run K u).run s).run hash).support) :
    r.1 ∈ (u.run hash).support := by
  induction u generalizing s with
  | done x => cases (PMF.mem_support_pure_iff ..).1 m; exact (PMF.mem_support_pure_iff ..).2 rfl
  | query x _ ih => exact ih _ m
  | sample N _ ih =>
    simp only [SeedFormat.run, StateT.run_bind, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨_, -, _, -, _, -, _, -, m⟩ := m
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, ih _ m⟩

theorem support_turn {K : SeedSchedule Mode} {hash} {u : RandomizedAlgorithm α} {s r} (m : r ∈ (((F.addSeeds K *> F.run K u).run s).run hash).support) :
    r.1 ∈ (u.run hash).support := by
  simp only [seqRight_eq_bind, StateT.run_bind, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨⟨_, s⟩, -, m⟩ := m
  exact support_run m

theorem support_steps (hash) {w} (V : InstanceVerifier X Pf) : ∀ n v s t, w ∈ ((steps ((Z.withSecretSeeds F idle).prove keys) env V n v (K, s, t)).run hash).support →
    w ∈ ((steps (Z.prove keys) env V n v s).run hash).support := by
  induction V with
  | stop => intro _ _ _ _; rw [steps_stop, steps_stop]; exact id
  | query x k ih => intro _ _ _ _; rw [steps_query, steps_query]; exact ih _ _ _ _ _
  | sample b k ih =>
    intro _ _ _ _; simp only [steps_sample, PMF.mem_support_bind_iff]
    exact fun ⟨d, x, y⟩ => ⟨d, x, ih _ _ _ _ _ y⟩
  | requestProof k ih =>
    rintro (_ | n) v s t
    · rw [steps_zero, steps_zero]; exact id
    rw [steps_proof, steps_proof]
    cases env v with
    | none => exact id
    | some b =>
      rw [Option.elim_some, Option.elim_some, keyed_prove, PMF.bind_map]; simp only [PMF.mem_support_bind_iff]
      exact fun ⟨d, x, y⟩ => ⟨d.1, by split at x; exacts [support_run x, support_turn x], ih _ _ _ _ _ _ y⟩

theorem support_real (s : (Z.withSecretSeeds F idle).Session n k) {h w} (m : w ∈ ((s.real keys).run h).support) : w ∈ (((bare s).real keys).run h).support := by
  rw [run_real] at m ⊢
  rw [show s.secrets = (s.secrets.1, s.secrets.2) from rfl, keyed_start, PMF.bind_map] at m
  obtain ⟨d, x, y⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact (PMF.mem_support_bind_iff ..).2 ⟨d.1, support_turn x, support_steps _ _ _ h _ _ _ _ _ y⟩

end Proofs.Extra.Seeds
