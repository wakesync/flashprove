-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Copyright (c) 2026 Quang Dao; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftLayer

/-! A layer in which one step is a list of steps below. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Pair.Steps
open Statements Proofs.Core.At Proofs.Extra.Lift
variable {Keys Keys' K X W Pf K' X' Pf' W' State Out : Type}

/-- What reads no secret: the published value, the steps below, and the answer. -/
structure Macro (K X Pf K' X' Pf' : Type) where
  begin : K → K'
  pass : X' → List X
  answer : K → X' → List Pf → Pf'

def runAll (below : State → X → PMF (Pf × State)) : List X → State → PMF (List Pf × State)
  | [], s => .pure ([], s)
  | x :: l, s => (below s x).bind fun a => (runAll below l a.2).map fun b => (a.1 :: b.1, b.2)
def simulateAll (S : StatefulSimulator Keys K X Pf) : List X → S.State → RandomizedAlgorithm (List Pf × S.State)
  | [], s => pure ([], s)
  | x :: l, s => S.simulateProof s x >>= fun a => simulateAll S l a.2 >>= fun b => pure (a.1 :: b.1, b.2)
theorem run_simulateAll (S : StatefulSimulator Keys K X Pf) (h) : ∀ l s, (simulateAll S l s).run h = runAll (fun s x => (S.simulateProof s x).run h) l s
  | [], _ => rfl
  | x :: l, s => by simp only [simulateAll, runAll, RandomizedAlgorithm.run_bind, run_simulateAll S h l]; rfl
def proveAll (w : X → W) : List X → (List Pf → Tree X W Pf Out) → Tree X W Pf Out
  | [], k => k []
  | x :: l, k => .prove x (w x) fun π => proveAll w l fun πs => k (π :: πs)
theorem seen_proveAll (w : X → W) (answer) (below : State → X → W → PMF (Pf × State)) {β} (f : List Pf → State → PMF β) (g : Out → β) : ∀ l (k : List Pf → Tree X W Pf Out) (v : InstanceView K X Pf) s,
    (∀ πs (v' : InstanceView K X Pf) s, v'.key = v.key → ((k πs).seen answer below v' s).map (g ·.1) = f πs s) →
    ((proveAll w l k).seen answer below v s).map (g ·.1) = (runAll (fun s x => below s x (w x)) l s).bind fun a => f a.1 a.2 := by
  intro l; induction l generalizing f with
  | nil => intro k v s e; simp only [proveAll, runAll, PMF.pure_bind]; exact e _ _ _ rfl
  | cons x l ih =>
    intro k v s e
    simp only [proveAll, runAll, Tree.seen, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
    exact congrArg _ (funext fun a => ih (fun πs => f (a.1 :: πs)) _ _ _ fun πs v' s u => e _ _ _ u)
/-- The steps are admitted one after the other. -/
def Chain (Ok : List X → X → W → Prop) (w : X → W) : List X → List X → Prop
  | _, [] => True
  | l, x :: xs => Ok l x (w x) ∧ Chain Ok w (l ++ [x]) xs
theorem fine_proveAll {Ok : List X → X → W → Prop} {w : X → W} {n} : ∀ xs (k : List Pf → Tree X W Pf Out) j l, Chain Ok w l xs → xs.length ≤ j → (∀ πs, (k πs).Fine Ok n (j - xs.length) (l ++ xs)) →
    (proveAll w xs k).Fine Ok n j l
  | [], k, j, l, _, _, f => by simpa [proveAll] using f []
  | x :: xs, k, j, l, c, le, f => ⟨by simp at le; omega, c.1, fun π => fine_proveAll xs _ _ _ c.2 (by simp at le; omega) fun πs => by simpa [Nat.sub_sub, Nat.add_comm] using f (π :: πs)⟩

namespace Macro
variable (L : Macro K X Pf K' X' Pf') (w : X → W)
def make (c : K) (below : State → X → PMF (Pf × State)) (s : State) (y : X') : PMF (Pf' × State) := (runAll below (L.pass y) s).map fun a => (L.answer c y a.1, a.2)
def tree (c : K) (env : InstanceView K' X' Pf' → Option (X' × W')) : InstanceVerifier X' Pf' → ℕ → InstanceView K' X' Pf' → Tree X W Pf (InstanceView K' X' Pf')
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query x next, r, v => .query x fun a => tree c env (next a) r { v with trace := v.trace ++ [(x, a)] }
  | .sample b next, r, v => .sample b fun a => tree c env (next a) r { v with randomDraws := v.randomDraws ++ [a.val] }
  | .requestProof next, r + 1, v => (env v).elim (.stop v) fun y => proveAll w (L.pass y.1) fun πs =>
    tree c env (next y.1 (L.answer c y.1 πs)) r { v with proofs := v.proofs ++ [(y.1, L.answer c y.1 πs)] }
theorem tree_seen (c) (answer : State → BitString → PMF (Digest × State)) (below : State → X → W → PMF (Pf × State)) (env : InstanceView K' X' Pf' → Option (X' × W')) (V : InstanceVerifier X' Pf') :
    ∀ r v (u : InstanceView K X Pf) s, ((L.tree w c env V r v).seen answer below u s).map (·.1) = V.steps uniform answer (fun s y _ => L.make c (fun s x => below s x (w x)) s y) env r v s := by
  induction V with
  | stop => intro r v u s; simp only [InstanceVerifier.steps, tree, Tree.seen, PMF.pure_map]; rfl
  | query _ _ ih => intro r v u s; simp only [InstanceVerifier.steps, tree, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | sample _ _ ih => intro r v u s; simp only [InstanceVerifier.steps, tree, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v u s <;> simp only [InstanceVerifier.steps, tree]; · exact PMF.pure_map ..
    rcases env v with _ | ⟨y, a⟩; · exact PMF.pure_map ..
    simp only [Option.elim_some, make, bind, PMF.bind_map]
    exact seen_proveAll w answer below _ id _ _ _ _ fun πs v' s _ => ih ..
variable {L w}
theorem fine {Ok' : List X' → X' → W' → Prop} {Ok : List X → X → W → Prop} {k' m} (chain : ∀ l y u, l.length < k' → Ok' l y u → (L.pass y).length ≤ m ∧ Chain Ok w (l.flatMap L.pass) (L.pass y))
    {env : InstanceView K' X' Pf' → Option (X' × W')} (ok : ∀ v y u, env v = some (y, u) → Ok' (v.proofs.map (·.1)) y u) (c) (V : InstanceVerifier X' Pf') :
    ∀ n r v j, V.QueryBound n → v.proofs.length + r ≤ k' → r * m ≤ j → (L.tree w c env V r v).Fine Ok n j ((v.proofs.map (·.1)).flatMap L.pass) := by
  induction V with
  | stop => exact fun _ _ _ _ _ _ _ => trivial
  | query x _ ih => exact fun n r v j a b d => ⟨a.1, fun e => ih e _ r { v with trace := v.trace ++ [(x, e)] } j (a.2 e) b d⟩
  | sample _ _ ih => exact fun n r v j a b d e => ih e _ r { v with randomDraws := v.randomDraws ++ [e.val] } j (a e) b d
  | requestProof _ ih =>
    rintro n (_ | r) v j a b d; · trivial
    rw [tree]
    rcases e : env v with _ | ⟨y, u⟩; · trivial
    obtain ⟨few, k⟩ := chain _ y u (by simp; omega) (ok _ _ _ e)
    rw [Nat.succ_mul] at d
    refine fine_proveAll _ _ _ _ k (few.trans (le_of_add_le_right d)) fun πs => ?_
    simpa using ih y (L.answer c y πs) n r { v with proofs := v.proofs ++ [(y, L.answer c y πs)] } (j - (L.pass y).length) (a ..) (by simp; omega) (by omega)

variable (L) {ι : Type} {Keys : ι → Type} {K X Pf : ι → Type} (L : ∀ i, Macro (K i) (X i) (Pf i) K' X' Pf') (S : ∀ i, StatefulSimulator (Keys i) (K i) (X i) (Pf i)) (back : Keys' → Σ i, Keys i)
/-- The keys say which simulator runs. -/
def simulator : StatefulSimulator Keys' K' X' Pf' where
  State := Σ i, K i × (S i).State
  start keys := (S _).start (back keys).2 >>= fun y => pure ((L _).begin y.1, ⟨_, y⟩)
  programmed s := (S s.1).programmed s.2.2
  simulateProof s y := simulateAll (S s.1) ((L s.1).pass y) s.2.2 >>= fun a => pure ((L s.1).answer s.2.1 y a.1, ⟨s.1, s.2.1, a.2⟩)
end Macro

theorem steps_map {S S' : Type} (f : S → S') {answer answer' make make'} {env : InstanceView K X Pf → Option (X × W)} (a : ∀ s q, answer' (f s) q = (answer s q).map (Prod.map id f))
    (b : ∀ s x u, make' (f s) x u = (make s x u).map (Prod.map id f)) (V : InstanceVerifier X Pf) : ∀ r v s, V.steps uniform answer' make' env r v (f s) = V.steps uniform answer make env r v s := by
  induction V with
  | stop => intros; simp only [InstanceVerifier.steps]
  | query _ _ ih => intro r v s; simp only [InstanceVerifier.steps, bind, a, PMF.bind_map]; exact congrArg _ (funext fun _ => ih ..)
  | sample _ _ ih => intro r v s; simp only [InstanceVerifier.steps, bind]; exact congrArg _ (funext fun _ => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v s <;> simp only [InstanceVerifier.steps]
    rcases env v with _ | ⟨y, u⟩; · rfl
    simp only [bind, b, PMF.bind_map]; exact congrArg _ (funext fun _ => ih ..)

section
variable (L : Macro K X Pf K' X' Pf') {Z : StatefulProver Keys K X Pf} {Z' : StatefulProver Keys' K' X' Pf'} (w : X → Z.Witness) (x' : Z'.Secrets) (x : Z.Secrets) (keys : Keys) (keys' : Keys') (k' : ℕ) (h : Hash)
/-- **At this hash function, the prover above acts as the one below behind the layer.** -/
def Acts : Prop := ∃ R : List (X' × Pf') → PMF Z'.State → PMF (K × Z.State) → Prop,
  (∀ (β : Type) (f : K' → Z'.State → PMF β) (g : K' → K × Z.State → PMF β), (∀ c p q, R [] p q → p.bind (f c) = q.bind (g c)) →
    (((Z'.start keys' x').run h).bind fun y => f y.1 y.2) = ((Z.start keys x).run h).bind fun y => g (L.begin y.1) y) ∧
  Turns (fun l y u => l.length < k' ∧ Z'.Admits x' (l.map (·.1)) y u) (fun s y u => (Z'.prove keys' s y u).run h)
    (fun s y _ => (L.make s.1 (fun s x => (Z.prove keys s x (w x)).run h) s.2 y).map fun a => (a.1, s.1, a.2)) R
def Fair (m : ℕ) : Prop := ∀ l y u, l.length < k' → Z'.Admits x' l y u → (L.pass y).length ≤ m ∧ Chain (Z.Admits x) w (l.flatMap L.pass) (L.pass y)
variable {L w x' x keys keys' k' h} in
/-- From related states. -/
theorem acts_of (Rel : Z'.State → K × Z.State → Prop)
    (first : ∀ (β : Type) (f : K' → Z'.State → PMF β) (g : K × Z.State → PMF β), (∀ s t, Rel s t → f (L.begin t.1) s = g t) →
      (((Z'.start keys' x').run h).bind fun y => f y.1 y.2) = ((Z.start keys x).run h).bind g)
    (turn : ∀ l y u s t, Z'.Admits x' l y u → Rel s t → ∀ (β : Type) (f : Pf' → Z'.State → PMF β) (g : Pf' → Z.State → PMF β), (∀ π s' t', Rel s' (t.1, t') → f π s' = g π t') →
      (((Z'.prove keys' s y u).run h).bind fun r => f r.1 r.2) = (L.make t.1 (fun s x => (Z.prove keys s x (w x)).run h) t.2 y).bind fun a => g a.1 a.2) : Acts L w x' x keys keys' k' h := by
  refine ⟨fun _ p q => ∃ s t, Rel s t ∧ p = .pure s ∧ q = .pure t, fun β f g k => first β f (fun t => g (L.begin t.1) t) fun s t r => ?_, ?_⟩
  · simpa only [PMF.pure_bind] using k _ _ _ ⟨s, t, r, rfl, rfl⟩
  rintro l _ _ y u ⟨s, t, r, rfl, rfl⟩ ok β f g k
  simp only [PMF.pure_bind, PMF.bind_map]
  exact turn _ y u s t ok.2 r β f (fun π t' => g π (t.1, t')) fun π s' t' r => by simpa only [PMF.pure_bind] using k π _ _ ⟨s', _, r, rfl, rfl⟩
variable {L w x keys keys' k' h} {n k m} (session : Z'.Session n k') (fair : Fair L w session.secrets x k' m) (le : k' * m ≤ k)
def play : Play Z (InstanceView K' X' Pf') n k := ⟨x, fun c => L.tree w c session.environment (session.verifier (L.begin c)) session.proofs { key := L.begin c },
  fun c => Macro.fine fair session.fair c _ n _ { key := L.begin c } k (session.bounded _) (by simpa using session.few) ((Nat.mul_le_mul_right _ session.few).trans le)⟩
theorem play_real (acts : Acts L w session.secrets x keys keys' k' h) : (session.real keys').run h = ((play session fair le).real keys h).map (·.1) := by
  obtain ⟨R, first, turns⟩ := acts
  rw [run_real, Play.real, PMF.map_bind]
  refine (first _ (fun c => (session.verifier c).steps _ _ _ _ _ { key := c }) (fun c => (session.verifier c).steps _ _ _ _ _ { key := c }) fun c p q r =>
    turns.steps h session.fair _ _ { key := c } p q (by simpa using session.few) r).trans (congrArg _ (funext fun y => .trans ?_ (L.tree_seen w y.1 (plain h) ..).symm))
  exact steps_map (y.1, ·) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => rfl) ..
end

/-- **Zero knowledge behind the layer**, where the keys name the prover below. -/
theorem hides_macro {ι : Type} {Keys K X Pf : ι → Type} {L : ∀ i, Macro (K i) (X i) (Pf i) K' X' Pf'} {S : ∀ i, StatefulSimulator (Keys i) (K i) (X i) (Pf i)} {back : Keys' → Σ i, Keys i}
    {Z' : StatefulProver Keys' K' X' Pf'} {Z : Z'.Secrets → ∀ i, StatefulProver (Keys i) (K i) (X i) (Pf i)} {index : ∀ i, DeterministicAlgorithm (Option (Keys i))} {index' : DeterministicAlgorithm (Option Keys')}
    {c N t m ε} (le : N * m ≤ t) (each : ∀ h keys', index'.evaluate h = some keys' → let i := (back keys').1
      (index i).evaluate h = some (back keys').2 ∧ ∀ x', HidesAfter (Z x' i) (S i) c (index i) t ε)
    (acts : ∀ h₀ keys', index'.evaluate h₀ = some keys' → ∀ x', ∀ k ≤ N, let i := (back keys').1; ∃ x w, Fair (Z := Z x' i) (Z' := Z') (L i) w x' x k m ∧
      ∀ h, index'.evaluate h = some keys' → Acts (L i) w x' x (back keys').2 keys' k h) :
    HidesAfter Z' (Macro.simulator L S back) c index' N fun n q k => ε n q (k * m) := fun n q k session keys' Q short fixed E => by
  obtain ⟨x, w, fair, acts⟩ := acts _ _ (fixed default) session.secrets (min k N) (min_le_right ..)
  let P := play (k := min (k * m) t) session fair (le_min (Nat.mul_le_mul_right _ (min_le_left ..)) ((Nat.mul_le_mul_right _ (min_le_right ..)).trans le))
  have event {α β : Type} {p : PMF α} {q : PMF (β × α)} {P : α → Prop} {E : Set β} (e : p.map P = q.map (·.1 ∈ E)) : (q.map (·.1)).toOuterMeasure E = p.toOuterMeasure {a | P a} := by
    simpa only [PMF.toOuterMeasure_map_apply] using! (congrArg (PMF.toOuterMeasure · {won | won}) e).symm
  have ideal' h : (ideal (Macro.simulator L S back) session keys').run h = (P.ideal (S _) (back keys').2 h).map (·.1) := by
    rw [run_ideal, Play.ideal, PMF.map_bind]
    refine (congrArg (PMF.bind · _) (RandomizedAlgorithm.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans (.trans ?_ ((L _).tree_seen w y.1 ..).symm))))
    refine steps_map (S' := Σ i, K i × (S i).State) (⟨_, y.1, ·⟩) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun s y _ => ?_) ..
    simp only [Macro.simulator, Macro.make, RandomizedAlgorithm.run_bind, run_simulateAll, PMF.map_comp]; rfl
  have k := (each _ _ (fixed default)).2 session.secrets n q (k * m) (P.pad E).session _ Q short (fun h => (each _ _ (fixed h)).1) {a | Odd a.randomDraws.length}
  refine le_of_eq_of_le ?_ (k.trans_eq ?_)
  · exact MeasureTheory.lintegral_congr fun h => (congrArg (PMF.toOuterMeasure · E) (play_real session fair _ (acts _ (fixed h)))).trans (event (P.real_pad _ _ E))
  · exact congrArg (· + _) (congrArg _ (funext fun h => ((congrArg (PMF.toOuterMeasure · E) (ideal' h)).trans (event (P.ideal_pad _ _ h E))).symm))

end Proofs.Pair.Steps
