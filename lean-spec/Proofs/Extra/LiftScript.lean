-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Copyright (c) 2026 Quang Dao; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedTree

/-! From a service whose simulator is a program to a prover with a state whose instances are batches or asks. -/

set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open VerifiableInference FlashProve FlashProve.Compiler Posting
open Statements (InstanceVerifier InstanceView StatefulProver StatefulSimulator)
open Proofs.Wrapper (Lift bind_is pure_is srcAtHash)
local notation "Batch" => VerifiableInference.Batch

/-- An instance plays a batch or none, and then asks. -/
structure Script (J : Interface) (K X Pf B : Type) where
  M : Type
  begin : Commitment → J.Published → K × M
  mode : X → Option J.Mode
  input : J.BatchFile → BitString
  note : M → X → J.BatchFile → Digest → M
  asks : X → List (ℕ × J.Ask × B)
  answer : M → X → List (Option J.Part) → Pf

variable {J : Interface} {Keys K X W Pf B B' Out St : Type}

theorem out_at (s : Service J) (h) : ∀ (t : Posting.Tree J Out) n σ, (t.out s.world n σ).run h = t.out (srcAtHash s h) n σ
  | .stop _, _, _ | .nextBatch .., 0, _ => rfl
  | .query _ k, _, _ => (out_at s h (k _) ..).trans (Eq.symm (PMF.pure_bind ..))
  | .sample _ k, _, _ => congrArg (PMF.bind _) (funext fun d => out_at s h (k d) ..)
  | .askPart _ _ k, _, _ => (Ride.run_bind ..).trans (congrArg (PMF.bind _) (funext fun d => out_at s h (k _) ..))
  | .nextBatch _ _ k, _ + 1, _ => (Ride.run_bind ..).trans (congrArg₂ PMF.bind (Ride.run_map ..) (funext fun d => out_at s h (k _) ..))

namespace Script
def asking : List (ℕ × J.Ask × B) → (List (Option J.Part) → Posting.Tree J Out) → Posting.Tree J Out
  | [], f => f []
  | a :: l, f => .askPart a.1 a.2.1 fun p => asking l fun y => f (p :: y)
def parts {m : Type → Type} [Monad m] (part : St → ℕ → J.Ask → B → m (Option J.Part × St)) : List (ℕ × J.Ask × B) → St → m (List (Option J.Part) × St)
  | [], σ => pure ([], σ)
  | a :: l, σ => part σ a.1 a.2.1 a.2.2 >>= fun p => parts part l p.2 >>= fun y => pure (p.1 :: y.1, y.2)
theorem asking_ok {Q q p s} : ∀ (l : List (ℕ × J.Ask × B)) (f : _ → Posting.Tree J Out), (∀ a ∈ l, a.1 < s) → (∀ y, (f y).Batches Q ∧ (f y).erase.Bounded q p s) → (asking l f).Batches Q ∧ (asking l f).erase.Bounded q (p + l.length) s
  | [], _, _, u => u _
  | _ :: l, _, v, u => ⟨fun _ => (asking_ok l _ (fun a m => v a (.tail _ m)) fun _ => u _).1, Nat.succ_pos _, v _ (.head _), fun _ => (asking_ok l _ (fun a m => v a (.tail _ m)) fun _ => u _).2⟩
theorem asking_out (U : World PMF J) (n) : ∀ (l : List (ℕ × J.Ask × B)) (f : _ → Posting.Tree J Out) σ, (asking l f).out U n σ = (parts (fun σ t a _ => U.part σ t a) l σ).bind fun y => (f y.1).out U n y.2
  | [], _, _ => Eq.symm (PMF.pure_bind ..)
  | _ :: l, _, _ => by simp only [asking, Tree.out, parts, bind_is, pure_is, PMF.bind_bind, PMF.pure_bind, asking_out U n l]
theorem run_parts (h) (part : St → ℕ → J.Ask → B → RandomizedOracleAlgorithm (Option J.Part × St)) : ∀ l σ, (parts part l σ).run h = parts (fun σ t a b => (part σ t a b).run h) l σ
  | [], _ => rfl
  | _ :: l, _ => (Ride.run_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => (Ride.run_bind ..).trans (congrArg (PMF.bind · _) (run_parts h part l _))))

variable (L : Script J K X Pf B) (members : X → List ClientRequest) (E : InstanceView K X Pf → Option (X × W))
def batchOf (x : X) (μ : J.Mode) : Batch J.Mode := ⟨μ, (members x).map (·, false)⟩
def batches (l : List X) : List (Batch J.Mode) := l.filterMap fun x => (L.mode x).map (batchOf members x)
def tree : InstanceVerifier X Pf → ℕ → InstanceView K X Pf → L.M → Posting.Tree J (InstanceView K X Pf)
  | .stop, _, v, _ | .requestProof _, 0, v, _ => .stop v
  | .query q next, k, v, m => .query q fun d => tree (next d) k { v with trace := v.trace ++ [(q, d)] } m
  | .sample b next, k, v, m => .sample b fun d => tree (next d) k { v with randomDraws := v.randomDraws ++ [d.val] } m
  | .requestProof next, k + 1, v, m => (E v).elim (.stop v) fun x =>
    let rest m := asking (L.asks x.1) fun l => tree (next x.1 (L.answer m x.1 l)) k (more v x.1 (L.answer m x.1 l)) m
    (L.mode x.1).elim (rest m) fun μ => .nextBatch v (batchOf members x.1 μ) fun s => .query (L.input s.2.1) fun d => rest (L.note m x.1 s.2.1 d)
def step {m : Type → Type} [Monad m] (batch : St → J.Mode → m (J.BatchFile × St)) (query : St → BitString → m (Digest × St)) (part : St → ℕ → J.Ask → B → m (Option J.Part × St)) (σ : L.M × St) (x : X) : m (Pf × L.M × St) :=
  let rest m σ := parts part (L.asks x) σ >>= fun y => pure (L.answer m x y.1, m, y.2)
  (L.mode x).elim (rest σ.1 σ.2) fun μ => batch σ.2 μ >>= fun s => query s.2 (L.input s.1) >>= fun d => rest (L.note σ.1 x s.1 d.1) d.2
abbrev stepIn (U : World PMF J) (σ : L.M × U.State) (x : X) := L.step (fun σ μ => (U.batch σ (batchOf members x μ)).map fun s => (s.1.2.1, s.2)) U.query (fun σ t a _ => U.part σ t a) σ x

variable {L members E}
theorem batches_none {x} (e : L.mode x = none) (l) : L.batches members (l ++ [x]) = L.batches members l := by simp [batches, e]
theorem batches_some {x μ} (e : L.mode x = some μ) (l) : L.batches members (l ++ [x]) = L.batches members l ++ [batchOf members x μ] := by simp [batches, e]

theorem tree_ok {Q : Batch J.Mode → Prop} {t c} (fits : ∀ v, ∀ x ∈ E v, let l := v.proofs.map (·.1); (∀ μ ∈ L.mode x.1, (L.batches members l).length < t ∧ Q (batchOf members x.1 μ)) ∧
      (L.asks x.1).length ≤ c ∧ ∀ a ∈ L.asks x.1, a.1 < (L.batches members (l ++ [x.1])).length) : ∀ (V : InstanceVerifier X Pf) k v m q n, V.QueryBound q → (L.batches members (v.proofs.map (·.1))).length + n = t →
    (L.tree members E V k v m).Batches Q ∧ (L.tree members E V k v m).erase.Bounded (q + n) (k * c) (L.batches members (v.proofs.map (·.1))).length
  | .stop, _, _, _, _, _, _, _ | .requestProof _, 0, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, _, _, b, e => ⟨fun d => (tree_ok fits (next d) _ _ _ _ _ (b.2 d) (by exact e)).1, b.1.trans_le le_self_add, fun d => (tree_ok fits (next d) _ _ _ _ _ (b.2 d) (by exact e)).2.mono (by have := b.1; omega) le_rfl⟩
  | .sample _ next, _, _, _, _, _, b, e => ⟨fun d => (tree_ok fits (next d) _ _ _ _ _ (b d) (by exact e)).1, fun d => (tree_ok fits (next d) _ _ _ _ _ (b d) (by exact e)).2⟩
  | .requestProof next, k + 1, v, m, q, n, b, e => by
    rw [tree]
    rcases u : E v with _ | x; · exact ⟨trivial, trivial⟩
    obtain ⟨a, few, early⟩ := fits v x u
    have rest m n (e : (L.batches members (v.proofs.map (·.1) ++ [x.1])).length + n = t) := (asking_ok (L.asks x.1) (fun l => L.tree members E (next x.1 (L.answer m x.1 l)) k (more v x.1 (L.answer m x.1 l)) m) early fun l => by
      simpa only [List.map_append, List.map_singleton] using tree_ok fits (next x.1 _) k (more v x.1 (L.answer m x.1 l)) m q n (b ..) (by simpa only [List.map_append, List.map_singleton] using e)).imp_right
        (·.mono (p' := (k + 1) * c) le_rfl (by rw [Nat.succ_mul]; omega))
    rcases w : L.mode x.1 with _ | μ <;> simp only [Option.elim, w]
    · rw [batches_none w] at rest; exact rest m n e
    obtain ⟨lt, ok⟩ := a μ w
    obtain _ | n := n; · omega
    rw [batches_some w, List.length_append] at rest
    exact ⟨⟨ok, fun _ _ => (rest _ n (by simp; omega)).1⟩, fun _ => ⟨Nat.succ_pos _, fun _ => (rest _ n (by simp; omega)).2⟩⟩

theorem out_lift (U : World PMF J) (draw : ∀ b, U.draw b = PMF.uniformOfFintype _) {ans : St → BitString → PMF (Digest × St)} {prove : St → X → W → PMF (Pf × St)} (R : List X → L.M × U.State → St → Prop) {t}
    (query : ∀ l a b q, R l a b → Lift (fun y z => y.1 = z.1 ∧ R l (a.1, y.2) z.2) (U.query a.2 q) (ans b q))
    (step : ∀ v x u a b, let l := v.proofs.map (·.1); E v = some (x, u) → R l a b → ((L.mode x).isSome → (L.batches members l).length < t) ∧ Lift (fun y z => y.1 = z.1 ∧ R (l ++ [x]) y.2 z.2) (L.stepIn members U a x) (prove b x u)) :
    ∀ (V : InstanceVerifier X Pf) k v m σ y n, (L.batches members (v.proofs.map (·.1))).length + n = t → R (v.proofs.map (·.1)) (m, σ) y →
      (L.tree members E V k v m).out U n σ = V.steps (fun _ => PMF.uniformOfFintype _) ans prove E k v y
  | .stop, _, _, _, _, _, _, _, _ | .requestProof _, 0, _, _, _, _, _, _, _ => by simp only [InstanceVerifier.steps]; rfl
  | .query x next, _, _, _, _, _, _, e, r => by
    simp only [InstanceVerifier.steps]
    refine query _ _ _ x r _ _ _ ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟩, r'⟩; exact out_lift U draw R query step (next _) _ _ _ _ _ _ (by exact e) (by exact r')
  | .sample _ next, _, _, _, _, _, _, e, r => by
    simp only [InstanceVerifier.steps, tree, Tree.out, draw]; exact congrArg (PMF.bind _) (funext fun d => out_lift U draw R query step (next _) _ _ _ _ _ _ (by exact e) (by exact r))
  | .requestProof next, k + 1, v, m, σ, y, n, e, r => by
    rw [tree, InstanceVerifier.steps]
    rcases u : E v with _ | ⟨x, w⟩; · rfl
    obtain ⟨lt, lift⟩ := step v x w _ y u r
    have go n' (e : (L.batches members (v.proofs.map (·.1) ++ [x])).length + n' = t) := lift _ (fun a => (L.tree members E (next x a.1) k (more v x a.1) a.2.1).out U n' a.2.2)
      (fun b => (next x b.1).steps (fun _ => PMF.uniformOfFintype _) ans prove E k (more v x b.1) b.2) (by
        rintro ⟨π, m, σ⟩ ⟨_, y⟩ ⟨⟨⟩, r'⟩
        exact out_lift U draw R query step (next ..) _ _ _ _ _ _ (by simpa only [List.map_append, List.map_singleton] using e) (by simpa only [List.map_append, List.map_singleton] using r'))
    rcases c : L.mode x with _ | μ
    · refine .trans ?_ (go n (by rw [batches_none c]; exact e))
      simp only [stepIn, Script.step, c, Option.elim, asking_out, bind_is, pure_is, PMF.bind_bind, PMF.pure_bind]
    obtain _ | n := n; · have := lt (by rw [c]; rfl); omega
    refine .trans ?_ (go n (by rw [batches_some c]; simp; omega))
    simp only [stepIn, Script.step, c, Option.elim, Tree.out, asking_out, bind_is, pure_is, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]

variable (L) (P : Star.Program J Unit B)
variable (Keys) in
def simulator : StatefulSimulator Keys K X Pf where
  State := L.M × P.State
  start _ := .ofSrc (P.start.bind fun x => .done ((L.begin x.1 x.2.1).1, (L.begin x.1 x.2.1).2, x.2.2))
  programmed σ := P.laid σ.2
  simulateProof σ x := .ofSrc (L.step (fun σ μ => (P.batch σ μ [] ()).bind fun s => .done (s.1, s.2.2)) (fun σ y => Star.ask (P.laid σ y) y σ) P.part σ x)

/-- At a hash function, the program acts as the simulator, if it is told what fits. -/
structure Mimics (h : Hash) (U : ServiceSimulator J Unit B') (Fit : J.Ask → B' → B → Prop) (f : P.State → U.State) : Prop where
  start : ∀ n, U.start n = (P.start.run h).map fun x => (x.1, x.2.1, f x.2.2)
  query : ∀ σ y, U.query (f σ) y = .pure ((P.laid σ y).getD (h y), f σ)
  batch : ∀ σ μ l, U.batch (f σ) μ l () = ((P.batch σ μ [] ()).run h).map fun x => (x.1, x.2.1, f x.2.2)
  part : ∀ σ t a b' b, Fit a b' b → U.part (f σ) t a b' = ((P.part σ t a b).run h).map (Prod.map id f)

variable {P} in
theorem Mimics.parts {h} {U : ServiceSimulator J Unit B'} {Fit f} (k : Mimics P h U Fit f) {leak n} (kept : List B') : ∀ l σ, (∀ a ∈ l, ∃ b ∈ kept[a.1]?, Fit a.2.1 b a.2.2) →
    parts (fun σ t a _ => (U.world leak n).part σ t a) l (f σ, kept) = (parts (fun σ t a b => (P.part σ t a b).run h) l σ).map fun y => (y.1, f y.2, kept)
  | [], _, _ => Eq.symm (PMF.pure_map ..)
  | a :: l, σ, u => by
    obtain ⟨b, e, fit⟩ := u a (.head _)
    simp only [Script.parts, bind_is, pure_is]
    erw [Later.part_some e, k.part _ _ _ _ _ fit, PMF.bind_map, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun p => ?_)
    erw [Function.comp, Function.comp, Mimics.parts k kept l p.2 fun a m => u a (.tail _ m), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => Eq.symm (PMF.pure_map ..))

variable {Z : StatefulProver Keys K X Pf} (members)
/-- At this hash function the prover plays the script against the service. -/
def Plays (s : Service J) (x : Z.Secrets) (keys : Keys) (h : Hash) : Prop := ∃ R : List X → L.M × s.State → Z.State → Prop,
  Lift (fun a b => (L.begin a.1 a.2.1).1 = b.1 ∧ R [] ((L.begin a.1 a.2.1).2, a.2.2) b.2) (s.start.run h) ((Z.start keys x).run h) ∧
  ∀ l y u σ τ, Z.Admits x l y u → R l σ τ → Lift (fun a b => a.1 = b.1 ∧ R (l ++ [y]) a.2 b.2) (L.stepIn members (srcAtHash s h) σ y) ((Z.prove keys τ y u).run h)

theorem hides {n k} (session : Z.Session n k) (keys : Keys) {T} {s : Service J} {U : Hash → ServiceSimulator J Unit B'} {told : Batch J.Mode → B'} {admits t c ε Fit}
    (zk : Near T s.world U (fun b => PMF.pure ((), told b)) ⟨admits, t, n + t, k * c⟩ ε) (mimics : ∀ h, ∃ f, Mimics P h (U h) Fit f)
    (fits : ∀ l y u, Z.Admits session.secrets l y u → (∀ μ ∈ L.mode y, (L.batches members l).length < t ∧ admits μ (members y)) ∧
      (L.asks y).length ≤ c ∧ ∀ a ∈ L.asks y, ∃ b ∈ (L.batches members (l ++ [y]))[a.1]?, Fit a.2.1 (told b) a.2.2)
    (plays : ∀ f, L.Plays members s session.secrets keys (HashCore.ZK.ovr T f)) :
    Under T (session.real keys).run (ideal (L.simulator Keys P) session keys).run ε := by
  obtain ⟨x, j, few, verifier, bound, E, fair⟩ := session
  let v₀ (c p) : InstanceView K X Pf := { key := (L.begin c p).1 }
  have a := zk.viaTree (fun c p => L.tree members E (verifier (L.begin c p).1) j (v₀ c p) (L.begin c p).2) le_rfl fun c p =>
    (tree_ok (t := t) (fun v y e => have u := fits _ _ _ (fair v y.1 y.2 e); ⟨fun μ m => (u.1 μ m).imp_right fun z => by simpa [batchOf, Function.comp_def] using z, u.2.1,
      fun a m => let ⟨_, w, _⟩ := u.2.2 a m; (List.getElem?_eq_some_iff.1 w).1⟩) _ j (v₀ c p) _ _ t (bound _) (Nat.zero_add _)).imp_right (·.mono le_rfl (Nat.mul_le_mul_right _ few))
  have room v y u (e : E v = some (y, u)) (m : (L.mode y).isSome) := let ⟨μ, m⟩ := Option.isSome_iff_exists.1 m; ((fits _ _ _ (fair v y u e)).1 μ m).1
  intro V
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (PMF.toOuterMeasure · V) ?_)) ((a V).trans_eq (congrArg (mean T · + ε) (funext fun h => congrArg (PMF.toOuterMeasure · V) ?_)))
  · obtain ⟨R, start, step⟩ := plays f
    generalize HashCore.ZK.ovr _ f = h at start step ⊢
    refine (Statements.RandomizedAlgorithm.run_bind ..).trans (Eq.symm ((Ride.run_bind ..).trans (start _ _ _ ?_)))
    rintro a ⟨_, τ⟩ ⟨rfl, r⟩
    refine (out_at ..).trans (Eq.trans ?_ (Eq.symm (run_steps ..)))
    exact out_lift (srcAtHash s h) (fun _ => rfl) R (fun l a b q r _ f g e => (PMF.pure_bind ..).trans ((e _ (_, b) ⟨rfl, r⟩).trans (PMF.pure_bind ..).symm))
      (fun v y u a b e r => ⟨room v y u e, step _ y u a b (fair v y u e) r⟩) _ _ (v₀ _ _) _ _ _ _ (Nat.zero_add _) r
  obtain ⟨f, m⟩ := mimics h
  refine Eq.trans ?_ (run_ideal ..).symm
  refine (PMF.bind_map ..).trans ((congrArg (PMF.bind · _) (m.start _)).trans ((PMF.bind_map ..).trans (Eq.symm ((congrArg (PMF.bind · _) ((Plan.run_ofSrc ..).trans (Ride.run_map ..))).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => Eq.symm ?_)))))))
  refine out_lift ((U h).world _ t) (fun _ => rfl) (fun l a (b : L.M × P.State) => a = (b.1, f b.2, (L.batches members l).map told)) ?_ ?_ _ _ _ _ _ _ _ (Nat.zero_add _) rfl
  · rintro l _ b q rfl _ F G e
    exact (PMF.bind_map ..).trans ((congrArg (PMF.bind · _) (m.query ..)).trans ((PMF.pure_bind ..).trans ((e _ _ ⟨rfl, rfl⟩).trans (PMF.pure_bind ..).symm)))
  rintro v y u _ b l e rfl
  refine ⟨room v y u e, fun _ F G next => ?_⟩
  have ask σ := m.parts (leak := fun b => PMF.pure ((), told b)) (n := t) ((L.batches members (l ++ [y])).map told) (L.asks y) σ fun a z => let ⟨b, w, fit⟩ := (fits _ _ _ (fair v y u e)).2.2 a z; ⟨_, by rw [List.getElem?_map]; exact Option.mem_map_of_mem _ w, fit⟩
  simp only [simulator, Plan.run_ofSrc, stepIn, Script.step]
  rcases c : L.mode y with _ | μ
  · rw [batches_none c] at ask next
    simp only [Option.elim, bind, pure, Ride.run_bind, run_parts, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    erw [ask, PMF.bind_map]
    exact congrArg _ (funext fun _ => next _ _ ⟨rfl, rfl⟩)
  rw [batches_some c, List.map_append] at ask next
  simp only [Option.elim, bind, pure, Ride.run_bind, run_parts, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Star.run_ask, PMF.bind_map]
  erw [Later.batch_eq rfl, m.batch, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun s => (PMF.bind_bind ..).trans ((PMF.bind_map ..).trans ((congrArg (PMF.bind · _) (m.query ..)).trans ((PMF.pure_bind ..).trans ((PMF.bind_bind ..).trans ?_)))))
  erw [ask, PMF.bind_map]
  exact congrArg _ (funext fun _ => (PMF.pure_bind ..).trans (next _ _ ⟨rfl, rfl⟩))
end Script

end Proofs.Core.At
