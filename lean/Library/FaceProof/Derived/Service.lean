-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. FaceProof/Derived/Service.lean: the law on derived draws at any service: near views, the same possible views, and the count of draws.
-/
import FaceProof.Derived.Tagged

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Derived
open Prob HashCore.ZK
variable {A B C α β : Type}

/-- At most so many questions, and calls of each kind. -/
def Tg.Few : Tg (A ⊕ B) α → ℕ → ℕ → ℕ → Prop
  | .done _, _, _, _ => True
  | .query _ k, q, b, p | .own _ k, q, b, p => 0 < q ∧ ∀ d, (k d).Few (q - 1) b p
  | .sample _ k, q, b, p | .draw _ k, q, b, p => ∀ d, (k d).Few q b p
  | .mark (.inl _) k, q, b, p => 0 < b ∧ k.Few q (b - 1) p
  | .mark (.inr _) k, q, b, p => 0 < p ∧ k.Few q b (p - 1)

theorem few_after {k : β → Tg (A ⊕ B) α} {R : β → Prop} {q b p} (h : ∀ x, R x → ∀ m, q ≤ m → (k x).Few m b p) : ∀ (a : ROA β) n m, a.QueryBound n → a.Always R → q + n ≤ m → (Tg.after k a).Few m b p
  | .done _, _, _, _, r, le => h _ r _ (by omega)
  | .query _ s, n + 1, _, u, r, le => ⟨by omega, fun d => few_after h (s d) n _ (u d) (r d) (by omega)⟩
  | .sample _ s, n, _, u, r, le => fun d => few_after h (s d) n _ (by cases n <;> exact u d) (r d) le

theorem called_of {b} {after : List (SeedNote C β)} : ∀ {r n}, RecipeLeaves b after r n → after.filterMap (·.called) = n.filterMap (·.called)
  | .fresh, _, ⟨_, _, e⟩ => e ▸ rfl
  | .read l, n, ⟨v, _, e⟩ => e ▸ (read_facts b v l n).2.1
  | .root r, _, h | .inner _ r, _, h => (called_of (r := r) h :)
  | .ask _ r, _, ⟨d, h⟩ => (called_of (r := r d) h :)

theorem last_of_few (D : Derivation (A ⊕ B)) {Q X Y : ℕ} : ∀ (t : Tg (A ⊕ B) α) n c q b p, t.Few q b p → D.Writes n → c + q ≤ Q → (n.filterMap (·.called)).countP (·.isLeft) + b ≤ X → (n.filterMap (·.called)).countP (·.isRight) + p ≤ Y →
    t.Last D (fun n c => D.Writes n ∧ c ≤ Q ∧ (n.filterMap (·.called)).countP (·.isLeft) ≤ X ∧ (n.filterMap (·.called)).countP (·.isRight) ≤ Y) n c
  | .done _, _, _, _, _, _, _, w, x, y, z => ⟨w, by omega, by omega, by omega⟩
  | .query _ k, _, _, _, _, _, f, w, x, y, z => fun d => last_of_few D (k d) _ _ _ _ _ (f.2 d) w (by have := f.1; omega) y z
  | .own _ k, _, _, _, _, _, f, w, x, y, z => fun d => last_of_few D (k d) _ _ _ _ _ (f.2 d) (w.asked _ _) (by have := f.1; omega) y z
  | .sample _ k, _, _, _, _, _, f, w, x, y, z => fun d => last_of_few D (k d) _ _ _ _ _ (f d) w x y z
  | .draw _ k, _, _, _, _, _, f, w, x, y, z => fun v _ l => last_of_few D (k v) _ _ _ _ _ (f v) (w.drew _ l) x (called_of l ▸ y) (called_of l ▸ z)
  | .mark (.inl a) k, n, _, _, _, _, f, w, x, y, z => last_of_few D k _ _ _ _ _ f.2 (w.call _) x
      (by have := f.1; rw [List.filterMap_cons_some (b := .inl a) (by rfl), List.countP_cons_of_pos rfl]; omega) z
  | .mark (.inr a) k, n, _, _, _, _, f, w, x, y, z => last_of_few D k _ _ _ _ _ f.2 (w.call _) x y
      (by have := f.1; rw [List.filterMap_cons_some (b := .inr a) (by rfl), List.countP_cons_of_pos rfl]; omega)

variable {I : Interface} (S : Service I) (D : Derivation I.Call) (sch : ServiceView I → Option (Batch I.Mode))

def steps : Adversary I → ℕ → ServiceView I → S.State → Tg I.Call (ServiceView I)
  | .stop, _, u, _ => .done u
  | .query x k, n, u, σ => .query x fun d => steps (k d) n { u with queryLog := u.queryLog ++ [(x, d)] } σ
  | .sample b k, n, u, σ => .sample b fun d => steps (k d) n { u with randomSamples := u.randomSamples ++ [d.val] } σ
  | .nextBatch _, 0, u, _ => .done u
  | .nextBatch k, n + 1, u, σ => (sch u).elim (.done u) fun x => .mark (.inl (x.mode, x.members.map (·.1))) <| Tg.after (fun r =>
      let shown : Shown I := (x.mode, r.1, (x.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, r.2.1 m.2))
      steps (k shown) n { u with batches := u.batches ++ [shown] } r.2.2) (S.batch σ x.mode (x.members.map (·.1)))
  | .askPart i a k, n, u, σ => .mark (.inr (i, a)) <| Tg.after (fun r => steps (k r.1) n { u with parts := u.parts ++ [(i, a, r.1)] } r.2) (S.part σ i a)

theorem steps_forget (v : Adversary I) : ∀ n u σ, (steps S sch v n u σ).forget = S.world.steps sch v n u σ := by
  induction v with
  | «stop» => exact fun _ _ _ => rfl
  | query x k ih => exact fun n u σ => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => ih d ..)
  | «sample» x k ih => exact fun n u σ => congrArg (RandomizedOracleAlgorithm.sample x) (funext fun d => ih d ..)
  | askPart j x k ih => exact fun n u σ => (forget_after ..).trans (congrArg _ (funext fun r => ih ..))
  | nextBatch k ih =>
    rintro (_ | n) u σ
    · rfl
    rw [steps, World.steps]
    cases sch u
    exacts [rfl, (forget_after ..).trans (Eq.symm ((assoc ..).trans (congrArg _ (funext fun r => (ih ..).symm))))]

theorem steps_real (v : Adversary I) : ∀ n u σ W N, ((steps S sch v n u σ).comp D N).real D W = (S.derived D).world.steps sch v n u (σ, W, N) := by
  induction v with
  | «stop» => exact fun _ _ _ _ _ => rfl
  | query x k ih => exact fun n u σ W N => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => ih d ..)
  | «sample» x k ih => exact fun n u σ W N => congrArg (RandomizedOracleAlgorithm.sample x) (funext fun d => ih d ..)
  | askPart j x k ih => exact fun n u σ W N => (after_real ..).trans (Eq.symm ((assoc ..).trans (congrArg _ (funext fun r => (ih ..).symm))))
  | nextBatch k ih =>
    rintro (_ | n) u σ W N
    · rfl
    rw [steps, World.steps]
    cases sch u
    exacts [rfl, (after_real ..).trans (Eq.symm ((assoc ..).trans ((assoc ..).trans (congrArg _ (funext fun r => (ih ..).symm)))))]

theorem steps_few {a f : ℕ} {K : S.State → Prop} (each : ∀ σ, K σ → (∀ mode requests, let step := S.batch σ mode requests; step.QueryBound a ∧ step.Always (K ·.2.2)) ∧
      ∀ index ask, let step := S.part σ index ask; step.QueryBound f ∧ step.Always (K ·.2)) (v : Adversary I) :
    ∀ n u σ q p s, K σ → v.Bounded q p s → ∀ m, q + n * a + p * f ≤ m → (steps S sch v n u σ).Few m n p := by
  induction v with
  | «stop» => exact fun _ _ _ _ _ _ _ _ _ _ => trivial
  | query x k ih => exact fun n u σ q p s i b m le => have := b.1; ⟨by omega, fun d => ih d _ _ _ _ _ _ i (b.2 d) _ (by omega)⟩
  | «sample» x k ih => exact fun n u σ q p s i b m le d => ih d _ _ _ _ _ _ i (b d) _ le
  | askPart j x k ih =>
    intro n u σ q p s i b m le
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := b.1; omega⟩
    have c := (each σ i).2 j x
    exact ⟨b.1, few_after (q := q + n * a + p * f) (fun r i m le => ih r.1 _ _ _ _ _ _ i (b.2.2 _) m le) _ _ m c.1 c.2 (by rw [Nat.succ_mul] at le; omega)⟩
  | nextBatch k ih =>
    rintro (_ | n) u σ q p s i b m le
    · trivial
    rw [steps]
    cases sch u with
    | none => trivial
    | some x =>
      have c := (each σ i).1 x.mode (x.members.map (·.1))
      exact ⟨n.succ_pos, few_after (q := q + n * a + p * f) (fun r i m le => ih _ _ _ _ _ _ _ i (b _) m le) _ _ m c.1 c.2 (by rw [Nat.succ_mul] at le; omega)⟩

variable {limits : Limits I.Mode} (R : Run I limits)
def whole : Tg I.Call (ServiceView I) := Tg.after (fun r => steps S R.scheduler (R.adversary r.1 r.2.1) R.batchCount { commitment := r.1, published := r.2.1 } r.2.2) S.start

theorem whole_forget : (whole S R).forget = S.world.experiment R.scheduler R.adversary R.batchCount := (forget_after ..).trans (congrArg _ (funext fun _ => steps_forget ..))
theorem whole_real : ((whole S R).comp D []).real D [] = (S.derived D).world.experiment R.scheduler R.adversary R.batchCount :=
  (after_real ..).trans (Eq.symm ((assoc ..).trans (congrArg _ (funext fun _ => (steps_real ..).symm))))

variable {S D} in
theorem nearViews {s a f q : ℕ} {Apart y ε} (few : S.AsksAtMost s a f) (keeps : D.Keeps limits Apart q y)
    (price : ∀ ns (xs : List BitString), ParentsFirst ns → Apart ns → xs.length ≤ limits.allQueries s a f q → pr (law D ns) {z | ¬ Clean z.2 xs} ≤ ε) : NearViews (S.derived D) S limits (ε + y) := fun R => by
  rw [← whole_real, ← whole_forget S]
  obtain ⟨K, c, r, each⟩ := few
  have := Nat.mul_le_mul_right a R.few
  have w : (whole S R).Few (limits.queries + R.batchCount * a + limits.parts * f + s) R.batchCount limits.parts :=
    few_after (fun x i m le => steps_few S _ each _ _ _ _ _ _ _ i (R.bounded ..) m le) _ _ _ c r le_rfl
  refine near D _ ((last_of_few D _ [] 0 _ _ _ w .start (Nat.zero_add _).le ((Nat.zero_add _).trans_le R.few) (Nat.zero_add _).le).mono fun n c h => ?_)
  obtain ⟨k1, k2, k3, k4⟩ := keeps n h.1 h.2.2.1 h.2.2.2
  have := h.2.1
  exact ⟨fun xs e => price _ xs k1 k2 (by unfold Limits.allQueries; omega), k4⟩

theorem sameViews (hash : Hash) : (((S.derived D).world.experiment R.scheduler R.adversary R.batchCount).run hash).support ⊆ ((S.world.experiment R.scheduler R.adversary R.batchCount).run hash).support := by
  rw [← whole_real, ← whole_forget S]
  exact fun _ => within D hash _ _ _

end VerifiableInference.Derived
