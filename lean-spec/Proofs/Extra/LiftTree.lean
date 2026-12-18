-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HidesPick

/-! A verifier and its environment as one tree with any result. Zero knowledge and completeness hold for such trees. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At
variable {Keys K X W Pf Out State : Type}

inductive Tree (X W Pf Out : Type) : Type
  | stop (result : Out)
  | query (input : BitString) (next : Digest → Tree X W Pf Out)
  | sample (bound : ℕ) (next : Fin (bound + 1) → Tree X W Pf Out)
  | prove (x : X) (u : W) (next : Pf → Tree X W Pf Out)

abbrev uniform (bound : ℕ) : PMF (Fin (bound + 1)) := PMF.uniformOfFintype _
namespace Tree
/-- Few queries, few proofs, and only admitted ones. -/
def Fine (Admits : List X → X → W → Prop) : Tree X W Pf Out → (queries proofs : ℕ) → List X → Prop
  | stop _, _, _, _ => True
  | query _ next, n, k, l => 0 < n ∧ ∀ a, (next a).Fine Admits (n - 1) k l
  | sample _ next, n, k, l => ∀ a, (next a).Fine Admits n k l
  | prove x u next, n, k, l => 0 < k ∧ Admits l x u ∧ ∀ π, (next π).Fine Admits n (k - 1) (l ++ [x])
def erase : Tree X W Pf Out → InstanceVerifier X Pf
  | stop _ => .stop
  | query x next => .query x fun a => (next a).erase
  | sample b next => .sample b fun a => (next a).erase
  | prove _ _ next => .requestProof fun _ π => (next π).erase
def replay : Tree X W Pf Out → Trace → List ℕ → List (X × Pf) → Option (X × W)
  | query _ next, a :: q, d, p => (next a.2).replay q d p
  | sample b next, q, a :: d, p => (next (Fin.ofNat _ a)).replay q d p
  | prove x u _, _, _, [] => some (x, u)
  | prove x _ next, q, d, a :: p => if a.1 = x then (next a.2).replay q d p else none
  | _, _, _, _ => none
variable (answer : State → BitString → PMF (Digest × State)) (make : State → X → W → PMF (Pf × State))
/-- The result, with the view. -/
def seen : Tree X W Pf Out → InstanceView K X Pf → State → PMF (Out × InstanceView K X Pf)
  | stop o, v, _ => .pure (o, v)
  | query x next, v, s => (answer s x).bind fun a => (next a.1).seen { v with trace := v.trace ++ [(x, a.1)] } a.2
  | sample b next, v, s => (uniform b).bind fun a => (next a).seen { v with randomDraws := v.randomDraws ++ [a.val] } s
  | prove x u next, v, s => (make s x u).bind fun a => (next a.1).seen { v with proofs := v.proofs ++ [(x, a.1)] } a.2
/-- The number of draws is odd just if the result is in the set. -/
def pad (E : Set Out) : Tree X W Pf Out → ℕ → Tree X W Pf Unit
  | stop o, d => if o ∈ E ↔ Odd d then stop () else sample 0 fun _ => stop ()
  | query x next, d => query x fun a => (next a).pad E d
  | sample b next, d => sample b fun a => (next a).pad E (d + 1)
  | prove x u next, d => prove x u fun π => (next π).pad E d

variable {Admits : List X → X → W → Prop}
theorem Fine.pad {E : Set Out} {t : Tree X W Pf Out} : ∀ {n k l} d, t.Fine Admits n k l → (t.pad E d).Fine Admits n k l := by
  induction t with
  | stop => intro n k l d _; rw [Tree.pad]; split; exacts [trivial, fun _ => trivial]
  | query _ _ ih => exact fun d f => ⟨f.1, fun a => ih a _ (f.2 a)⟩
  | sample _ _ ih => exact fun d f a => ih a _ (f a)
  | prove _ _ _ ih => exact fun d f => ⟨f.1, f.2.1, fun a => ih a _ (f.2.2 a)⟩
theorem Fine.bound {t : Tree X W Pf Out} : ∀ {n k l}, t.Fine Admits n k l → t.erase.QueryBound n := by
  induction t with
  | stop => exact fun _ => trivial
  | query _ _ ih => exact fun f => ⟨f.1, fun a => ih a (f.2 a)⟩
  | sample _ _ ih => exact fun f a => ih a (f a)
  | prove _ _ _ ih => exact fun f _ a => ih a (f.2.2 a)
theorem Fine.fair {t : Tree X W Pf Out} {x u} : ∀ {n k l} q d p, t.Fine Admits n k l → t.replay q d p = some (x, u) → Admits (l ++ p.map (·.1)) x u := by
  induction t with
  | stop => intro n k l q d p _ e; simp [replay] at e
  | query _ _ ih => rintro n k l (_ | _) d p f e; exacts [by simp [replay] at e, ih _ _ _ _ (f.2 _) e]
  | sample _ _ ih => rintro n k l q (_ | _) p f e; exacts [by simp [replay] at e, ih _ _ _ _ (f _) (by simpa only [replay] using e)]
  | prove _ _ _ ih =>
    rintro n k l q d (_ | ⟨a, p⟩) f e <;> simp only [replay] at e
    · cases e; simpa using f.2.1
    split at e; swap; · cases e
    have := ih _ _ _ _ (f.2.2 _) e
    simp_all

theorem padded (E : Set Out) (t : Tree X W Pf Out) : ∀ (v : InstanceView K X Pf) s,
    ((t.pad E v.randomDraws.length).seen answer make v s).map (Odd ·.2.randomDraws.length) = (t.seen answer make v s).map (·.1 ∈ E) := by
  induction t with
  | stop o =>
    intro v s; rw [pad]; split <;> rename_i c <;> simp only [seen, PMF.map_bind, PMF.pure_map, List.length_append, List.length_singleton, PMF.bind_const]
    · rw [propext c]
    · congr 1; rw [Nat.odd_add_one]; exact propext (by tauto)
  | query x _ ih => intro v s; simp only [pad, seen, PMF.map_bind]; exact congrArg _ (funext fun a => ih a.1 { v with trace := v.trace ++ [(x, a.1)] } a.2)
  | sample _ _ ih => intro v s; simp only [pad, seen, PMF.map_bind]; exact congrArg _ (funext fun a => by simpa using ih a { v with randomDraws := v.randomDraws ++ [a.val] } s)
  | prove x _ _ ih => intro v s; simp only [pad, seen, PMF.map_bind]; exact congrArg _ (funext fun a => ih a.1 { v with proofs := v.proofs ++ [(x, a.1)] } a.2)

theorem steps_erase (root : K → Tree X W Pf Out) (t : Tree X W Pf Out) : ∀ {n k l} (v : InstanceView K X Pf) s, t.Fine Admits n k l →
    (∀ q d p, (root v.key).replay (v.trace ++ q) (v.randomDraws ++ d) (v.proofs ++ p) = t.replay q d p) →
    t.erase.steps uniform answer make (fun v => (root v.key).replay v.trace v.randomDraws v.proofs) k v s = (t.seen answer make v s).map (·.2) := by
  induction t with
  | stop => intro n k l v s _ _; simp only [erase, InstanceVerifier.steps, seen, PMF.pure_map]; rfl
  | query _ _ ih =>
    intro n k l v s f i; simp only [erase, InstanceVerifier.steps, seen, PMF.map_bind]
    exact congrArg _ (funext fun a => ih _ _ _ (f.2 _) fun q d p => by simpa only [List.append_assoc, List.singleton_append, replay] using i (_ :: q) d p)
  | sample _ _ ih =>
    intro n k l v s f i; simp only [erase, InstanceVerifier.steps, seen, PMF.map_bind]
    exact congrArg _ (funext fun a => ih _ _ _ (f _) fun q d p => by simpa only [List.append_assoc, List.singleton_append, replay, Fin.ofNat_val_eq_self] using i q (a :: d) p)
  | prove x u _ ih =>
    rintro n (_ | k) l v s f i; · cases f.1
    have e := i [] [] []
    simp only [List.append_nil, replay] at e
    simp only [erase, InstanceVerifier.steps, seen, PMF.map_bind, e]
    exact congrArg _ (funext fun a => ih _ _ _ (f.2.2 _) fun q d p => by simpa only [List.append_assoc, List.singleton_append, replay, if_true] using i q d ((x, a.1) :: p))
end Tree

/-- Secrets and a tree for each published value. -/
structure Play (Z : StatefulProver Keys K X Pf) (Out : Type) (n k : ℕ) where
  secrets : Z.Secrets
  root : K → Tree X Z.Witness Pf Out
  fine : ∀ c, (root c).Fine (Z.Admits secrets) n k []

abbrev plain (h : Hash) (s : State) (q : BitString) : PMF (Digest × State) := .pure (h q, s)
variable {Z : StatefulProver Keys K X Pf} {n k : ℕ}
theorem run_real (session : Z.Session n k) (keys h) : (session.real keys).run h = ((Z.start keys session.secrets).run h).bind fun y =>
    (session.verifier y.1).steps uniform (plain h) (fun s x u => (Z.prove keys s x u).run h) session.environment session.proofs { key := y.1 } y.2 := by
  rw [StatefulProver.Session.real, RandomizedAlgorithm.run_bind]
  exact congrArg _ (funext fun x => run_steps ..)
namespace Play
variable (play : Play Z Out n k) (S : StatefulSimulator Keys K X Pf) (keys : Keys) (h : Hash)
def session : Z.Session n k :=
  ⟨play.secrets, k, le_rfl, fun c => (play.root c).erase, fun c => (play.fine c).bound, fun v => (play.root v.key).replay v.trace v.randomDraws v.proofs, fun v _ _ => (play.fine v.key).fair _ _ _⟩
def real : PMF (Out × InstanceView K X Pf) := ((Z.start keys play.secrets).run h).bind fun y => (play.root y.1).seen (plain h) (fun s x u => (Z.prove keys s x u).run h) { key := y.1 } y.2
def ideal : PMF (Out × InstanceView K X Pf) := ((S.start keys).run h).bind fun y =>
  (play.root y.1).seen (fun s q => .pure ((S.programmed s q).getD (h q), s)) (fun s x _ => (S.simulateProof s x).run h) { key := y.1 } y.2
theorem real_eq : (play.session.real keys).run h = (play.real keys h).map (·.2) := by
  rw [run_real, real, PMF.map_bind]
  exact congrArg _ (funext fun y => Tree.steps_erase _ _ play.root _ _ _ (play.fine _) fun _ _ _ => rfl)
theorem ideal_eq : (Core.At.ideal S play.session keys).run h = (play.ideal S keys h).map (·.2) := by
  rw [run_ideal, ideal, PMF.map_bind]
  exact congrArg _ (funext fun y => Tree.steps_erase _ _ play.root _ _ _ (play.fine _) fun _ _ _ => rfl)
def pad (E : Set Out) : Play Z Unit n k := ⟨play.secrets, fun c => (play.root c).pad E 0, fun c => (play.fine c).pad 0⟩
theorem real_pad (E) : (((play.pad E).session.real keys).run h).map (Odd ·.randomDraws.length) = (play.real keys h).map (·.1 ∈ E) := by
  rw [real_eq, PMF.map_comp, real, real, PMF.map_bind, PMF.map_bind]
  exact congrArg _ (funext fun y => Tree.padded _ _ E _ { key := y.1 } _)
theorem ideal_pad (E) : ((Core.At.ideal S (play.pad E).session keys).run h).map (Odd ·.randomDraws.length) = (play.ideal S keys h).map (·.1 ∈ E) := by
  rw [ideal_eq, PMF.map_comp, ideal, ideal, PMF.map_bind, PMF.map_bind]
  exact congrArg _ (funext fun y => Tree.padded _ _ E _ { key := y.1 } _)
end Play

theorem run_logged {α : Type} (h : Hash) (a : RandomizedAlgorithm α) : (a.withTrace.run h).map (·.1) = a.run h := by
  induction a with
  | done => exact PMF.pure_map ..
  | query q _ ih =>
    rw [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, RandomizedAlgorithm.bind_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run, ← ih, PMF.map_bind]
    exact congrArg _ (funext fun _ => PMF.pure_map ..)
  | sample _ _ ih => simp only [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, PMF.map_bind, ih]

theorem run_picker {P β : Type} {Keys C : P → Type} {a b} (picker : ParameterAdversary Keys C a b) (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))) (h) (f : Option (Σ pp, Keys pp × C pp) → RandomizedAlgorithm β) :
    (picker.run index >>= fun y => f y.1).run h = (picker.1.run h).bind fun x => ((index x.1).evaluate h).elim ((f none).run h) fun keys => ((x.2 keys).1.run h).bind fun c => (f (some ⟨x.1, keys, c⟩)).run h := by
  rw [RandomizedAlgorithm.run_bind, ← Function.comp_def (fun y => (f y).run h), ← PMF.bind_map, ParameterAdversary.run, run_logged]
  simp only [RandomizedAlgorithm.run_bind, PMF.bind_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind]
  refine congrArg _ (funext fun x => ?_)
  cases (index x.1).evaluate h
  · exact PMF.pure_bind ..
  · simp only [RandomizedAlgorithm.run_bind, PMF.bind_bind, Option.elim]; exact congrArg _ (funext fun _ => PMF.pure_bind ..)

section
variable {P P' : Type} {Keys K X Pf : P → Type} {K' X' Pf' : P' → Type} {index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))}
  {Z : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} {S : ∀ pp, StatefulSimulator (Keys pp) (K pp) (X pp) (Pf pp)} {N : P → ℕ} {ζ ζ' : ℕ → ℕ → ℝ≥0∞}
  (f : P' → P) {Z' : ∀ pp, StatefulProver (Keys (f pp)) (K' pp) (X' pp) (Pf' pp)} {S' : ∀ pp, StatefulSimulator (Keys (f pp)) (K' pp) (X' pp) (Pf' pp)} {N' : P' → ℕ}

/-- **The step.** Each session above is a play below, in both experiments. -/
theorem hides_ofPlays (zk : StatefulProver.ZeroKnowledge index Z S N ζ) (κ : ℕ → ℕ) (extra : ℕ → ℕ) (le : ∀ n k, ζ (n + extra k) (κ k) ≤ ζ' n k)
    (each : ∀ pp n k (session : (Z' pp).Session n (min k (N' pp))) keys, ∃ play : Play (Z (f pp)) (InstanceView (K' pp) (X' pp) (Pf' pp)) (n + extra k) (min (κ k) (N (f pp))),
      ∀ h, (index (f pp)).evaluate h = some keys → (session.real keys).run h = (play.real keys h).map (·.1) ∧ (ideal (S' pp) session keys).run h = (play.ideal (S _) keys h).map (·.1)) :
    StatefulProver.ZeroKnowledge (fun pp => index (f pp)) Z' S' N' ζ' := by
  choose play each using each
  refine hides_iff.2 fun n₀ n₁ n₂ k picker => iSup_le fun E => le_trans ?_ (le _ k)
  let below : ParameterAdversary Keys (fun pp => (Z pp).Session (n₂ + extra k) (min (κ k) (N pp))) n₀ n₁ := ⟨picker.1 >>= fun x => pure ⟨f x.1, fun keys => ⟨(x.2 keys).1 >>= fun c =>
    pure ((play x.1 n₂ k c keys).pad {v | some ⟨x.1, keys, c, v⟩ ∈ E}).session, bound_bind (n := 0) (x.2 keys).2 fun _ => trivial⟩⟩, bound_bind (n := 0) picker.2 fun _ => trivial⟩
  have z := (le_iSup _ {y | y.elim (none ∈ E) (Odd ·.2.2.2.randomDraws.length)}).trans (hides_iff.1 zk n₀ n₁ _ (κ k) below)
  rw [← add_assoc] at z
  have event {α : Type} (p : PMF α) (E : Set α) : p.toOuterMeasure E = (p.map (· ∈ E)).toOuterMeasure {won | won} := by rw [PMF.toOuterMeasure_map_apply]; rfl
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) z <;>
    refine MeasureTheory.lintegral_congr fun h => (event ..).trans (.trans (congrArg (PMF.toOuterMeasure · _) ?_) (event ..).symm) <;>
    erw [run_picker picker _ h (Option.elim · _ _), run_picker below _ h (Option.elim · _ _)] <;>
    simp only [below, RandomizedAlgorithm.run_bind, PMF.bind_bind, PMF.map_bind, Option.elim_none, Option.elim_some, pure, RandomizedAlgorithm.run, PMF.pure_bind] <;>
    refine congrArg _ (funext fun x => ?_) <;> rcases e : (index (f x.1)).evaluate h with _ | keys <;>
    simp only [Option.elim_none, Option.elim_some, PMF.pure_map, PMF.map_bind, Set.mem_setOf_eq] <;> refine congrArg _ (funext fun c => ?_)
  · exact Eq.symm ((Play.real_pad ..).trans (by rw [(each _ _ _ c keys h e).1, PMF.bind_map]; rfl))
  · exact Eq.symm ((Play.ideal_pad ..).trans (by rw [(each _ _ _ c keys h e).2, PMF.bind_map]; rfl))
end

end Proofs.Extra.Lift
