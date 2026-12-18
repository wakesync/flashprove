-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Bridge

/-! The views of real runs are the lists of proofs that a prover can reach. -/

noncomputable section
open scoped Classical
namespace Proofs.Bridge
open Statements
variable {Keys K X Pf : Type} {Z : StatefulProver Keys K X Pf}

variable (Z) in
inductive Reach (x : Z.Secrets) (keys : Keys) (h : Hash) (key : K) : List (X × Pf) → Z.State → Prop
  | start {s} : (key, s) ∈ ((Z.start keys x).run h).support → Reach x keys h key [] s
  | step {l s y u π s'} : Reach x keys h key l s → Z.Admits x (l.map (·.1)) y u → (π, s') ∈ ((Z.prove keys s y u).run h).support → Reach x keys h key (l ++ [(y, π)]) s'

theorem reach_of_real {n k} (session : Z.Session n k) {keys h} : ∀ v ∈ ((session.real keys).run h).support, v.proofs.length ≤ k ∧ ∃ s, Reach Z session.secrets keys h v.key v.proofs s := by
  have steps (V : InstanceVerifier X Pf) : ∀ r (v : InstanceView K X Pf) s, v.proofs.length + r ≤ k → Reach Z session.secrets keys h v.key v.proofs s →
      ∀ w ∈ (V.steps (fun _ => PMF.uniformOfFintype _) (fun τ q => .pure (h q, τ)) (fun τ y w => (Z.prove keys τ y w).run h) session.environment r v s).support,
        w.proofs.length ≤ k ∧ ∃ s, Reach Z session.secrets keys h w.key w.proofs s := by
    have stop {r} {v w : InstanceView K X Pf} {s} (a : v.proofs.length + r ≤ k) (b : Reach Z session.secrets keys h v.key v.proofs s) (m : w ∈ (PMF.pure v).support) :
        w.proofs.length ≤ k ∧ ∃ s, Reach Z session.secrets keys h w.key w.proofs s := by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨le_self_add.trans a, _, b⟩
    induction V with
    | stop => intro r v s a b w m; simp only [InstanceVerifier.steps] at m; exact stop a b m
    | query q next ih => intro r v s a b w m; simp only [InstanceVerifier.steps, Wrapper.bind_is, PMF.pure_bind] at m; exact ih _ _ _ _ (by exact a) (by exact b) w m
    | sample c next ih =>
      intro r v s a b w m; simp only [InstanceVerifier.steps] at m
      obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih d _ _ _ (by exact a) (by exact b) w m
    | requestProof next ih =>
      rintro (_ | r) v s a b w m <;> simp only [InstanceVerifier.steps] at m; · exact stop a b m
      rcases e : session.environment v with _ | ⟨y, u⟩ <;> rw [e] at m; · exact stop a b m
      obtain ⟨z, c, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact ih _ _ _ { v with proofs := v.proofs ++ [(y, z.1)] } _ (by simp; omega) (b.step (session.fair _ _ _ e) c) w m
  intro v m
  rw [run_real] at m
  obtain ⟨z, c, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact steps _ _ { key := z.1 } _ (by simpa using session.few) (.start c) v m

def asking : ℕ → InstanceVerifier X Pf
  | 0 => .stop
  | n + 1 => .requestProof fun _ _ => asking n

theorem Reach.real {x keys h key l s} (r : Reach Z x keys h key l s) (n) {k} (few : l.length ≤ k) :
    ∃ session : Z.Session n k, session.secrets = x ∧ { key, proofs := l } ∈ ((session.real keys).run h).support := by
  let run (E : InstanceView K X Pf → Option (X × Z.Witness)) j v s := (asking j).steps (fun _ => PMF.uniformOfFintype _) (fun τ q => .pure (h q, τ)) (fun τ y w => (Z.prove keys τ y w).run h) E j v s
  have all : ∃ (c : ℕ → Option (X × Z.Witness)) (s₀ : Z.State), (key, s₀) ∈ ((Z.start keys x).run h).support ∧ ∀ E : InstanceView K X Pf → _,
      (∀ v, v.proofs.length < l.length → ∀ y ∈ c v.proofs.length, Z.Admits x (v.proofs.map (·.1)) y.1 y.2 → E v = some y) →
      ∀ j, ∀ w ∈ (run E j { key, proofs := l } s).support, w ∈ (run E (j + l.length) { key } s₀).support := by
    clear few
    induction r with
    | start m => exact ⟨fun _ => none, _, m, fun _ _ _ _ => id⟩
    | @step l s y u π s' _ ok m ih =>
      obtain ⟨c, s₀, first, ih⟩ := ih
      refine ⟨Function.update c l.length (some (y, u)), s₀, first, fun E e j w z => ?_⟩
      rw [List.length_append, List.length_singleton, ← add_assoc, add_right_comm]
      refine ih E (fun v lt a b => e v (by simp; omega) a (by rwa [Function.update_of_ne lt.ne])) _ w ?_
      simp only [run, asking, InstanceVerifier.steps, e { key, proofs := l } (by simp) (y, u) (by simp) ok]
      exact (PMF.mem_support_bind_iff ..).2 ⟨_, m, z⟩
  obtain ⟨c, s₀, first, all⟩ := all
  have quiet j : (asking j : InstanceVerifier X Pf).QueryBound n := by induction j with | zero => trivial | succ _ ih => exact fun _ _ => ih
  refine ⟨⟨x, l.length, few, fun _ => asking l.length, fun _ => quiet _, fun v => (c v.proofs.length).filter fun y => Z.Admits x (v.proofs.map (·.1)) y.1 y.2,
    fun v y u e => by simpa using (Option.filter_eq_some_iff.1 e).2⟩, rfl, ?_⟩
  rw [run_real]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, first, ?_⟩
  have := all (fun v => (c v.proofs.length).filter fun y => Z.Admits x (v.proofs.map (·.1)) y.1 y.2) (fun v _ y a b => Option.filter_eq_some_iff.2 ⟨a, by simpa using b⟩) 0 _ ((PMF.mem_support_pure_iff ..).2 rfl)
  rwa [Nat.zero_add] at this

end Proofs.Bridge
