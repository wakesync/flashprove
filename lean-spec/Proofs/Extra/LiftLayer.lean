-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftTree

/-! A prover that acts as another one behind a public layer: zero knowledge and properties of views carry over. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At
variable {Keys K X W Pf K' X' W' Pf' State State' : Type}

/-- Related laws of states stay related through each admitted turn, whose proof has one law. -/
def Turns (Ok : List (X × Pf) → X → W → Prop) (make' : State' → X → W → PMF (Pf × State')) (make : State → X → W → PMF (Pf × State)) (R : List (X × Pf) → PMF State' → PMF State → Prop) : Prop :=
  ∀ l p q x u, R l p q → Ok l x u → ∀ (β : Type) (f : Pf → State' → PMF β) (g : Pf → State → PMF β), (∀ π p q, R (l ++ [(x, π)]) p q → p.bind (f π) = q.bind (g π)) →
    (p.bind fun s => (make' s x u).bind fun r => f r.1 r.2) = q.bind fun s => (make s x u).bind fun r => g r.1 r.2

theorem Turns.steps {Ok : List X → X → W → Prop} {k make' make} {R : List (X × Pf) → PMF State' → PMF State → Prop} (turns : Turns (fun l x u => l.length < k ∧ Ok (l.map (·.1)) x u) make' make R) (h)
    {env : InstanceView K X Pf → Option (X × W)} (fair : ∀ v x u, env v = some (x, u) → Ok (v.proofs.map (·.1)) x u) (V : InstanceVerifier X Pf) : ∀ r v p q, v.proofs.length + r ≤ k → R v.proofs p q →
    (p.bind fun s => V.steps uniform (plain h) make' env r v s) = q.bind fun s => V.steps uniform (plain h) make env r v s := by
  have stop (v : InstanceView K X Pf) (p : PMF State') (q : PMF State) : p.bind (fun _ => pure v) = q.bind fun _ => pure v := (PMF.bind_const ..).trans (PMF.bind_const ..).symm
  induction V with
  | stop => intro r v p q _ _; simp only [InstanceVerifier.steps]; exact stop ..
  | query x _ ih => intro r v p q a b; simp only [InstanceVerifier.steps, bind, PMF.pure_bind]; exact ih _ r { v with trace := v.trace ++ [(x, h x)] } p q a b
  | sample _ _ ih =>
    intro r v p q a b; simp only [InstanceVerifier.steps, bind]
    rw [PMF.bind_comm p, PMF.bind_comm q]; exact congrArg _ (funext fun d => ih d r { v with randomDraws := v.randomDraws ++ [d.val] } p q a b)
  | requestProof next ih =>
    rintro (_ | r) v p q a b <;> simp only [InstanceVerifier.steps]; · exact stop ..
    rcases e : env v with _ | ⟨x, u⟩ ; · exact stop ..
    exact turns _ p q x u b ⟨by omega, fair _ _ _ e⟩ _ (fun π => (next x π).steps _ _ _ _ r { v with proofs := v.proofs ++ [(x, π)] }) (fun π => (next x π).steps _ _ _ _ r { v with proofs := v.proofs ++ [(x, π)] })
      fun π p q b => ih x π r _ p q (by simp; omega) b

/-- What stands in front of a prover and reads no secret. It passes an instance on, or answers alone. -/
structure Layer (Keys K X Pf K' X' Pf' : Type) where
  M : Type
  begin : Keys → K → K' × M
  pass : M → X' → Option X
  answer : M → X' → Option Pf → Pf' × M

namespace Layer
variable (L : Layer Keys K X Pf K' X' Pf')
def simulator (S : StatefulSimulator Keys K X Pf) : StatefulSimulator Keys K' X' Pf' where
  State := S.State × L.M
  start keys := S.start keys >>= fun y => pure ((L.begin keys y.1).1, y.2, (L.begin keys y.1).2)
  programmed s := S.programmed s.1
  simulateProof s y := (L.pass s.2 y).elim (pure ((L.answer s.2 y none).1, s.1, (L.answer s.2 y none).2)) fun x =>
    S.simulateProof s.1 x >>= fun r => pure ((L.answer s.2 y r.1).1, r.2, (L.answer s.2 y r.1).2)
variable (witness : L.M → X' → W' → Option W)
def route (μ : L.M) (y : X') (u : W') : Option (X × W) := (L.pass μ y).bind fun x => (witness μ y u).map (x, ·)
def make (below : State → X → W → PMF (Pf × State)) (s : State × L.M) (y : X') (u : W') : PMF (Pf' × State × L.M) :=
  (L.route witness s.2 y u).elim (.pure ((L.answer s.2 y none).1, s.1, (L.answer s.2 y none).2)) fun x =>
    (below s.1 x.1 x.2).map fun r => ((L.answer s.2 y r.1).1, r.2, (L.answer s.2 y r.1).2)
def tree (env : InstanceView K' X' Pf' → Option (X' × W')) : InstanceVerifier X' Pf' → ℕ → InstanceView K' X' Pf' → L.M → Tree X W Pf (InstanceView K' X' Pf')
  | .stop, _, v, _ | .requestProof _, 0, v, _ => .stop v
  | .query x next, r, v, μ => .query x fun a => tree env (next a) r { v with trace := v.trace ++ [(x, a)] } μ
  | .sample b next, r, v, μ => .sample b fun a => tree env (next a) r { v with randomDraws := v.randomDraws ++ [a.val] } μ
  | .requestProof next, r + 1, v, μ => (env v).elim (.stop v) fun y =>
    let rest π := tree env (next y.1 (L.answer μ y.1 π).1) r { v with proofs := v.proofs ++ [(y.1, (L.answer μ y.1 π).1)] } (L.answer μ y.1 π).2
    (L.route witness μ y.1 y.2).elim (rest none) fun x => .prove x.1 x.2 fun π => rest (some π)

theorem tree_seen (answer : State → BitString → PMF (Digest × State)) (below env) (V : InstanceVerifier X' Pf') : ∀ r v μ (w : InstanceView K X Pf) s,
    V.steps uniform (fun s q => (answer s.1 q).map fun a => (a.1, a.2, s.2)) (L.make witness below) env r v (s, μ) = ((L.tree witness env V r v μ).seen answer below w s).map (·.1) := by
  induction V with
  | stop => intro r v μ w s; simp only [InstanceVerifier.steps, tree, Tree.seen, PMF.pure_map]; rfl
  | query _ _ ih => intro r v μ w s; simp only [InstanceVerifier.steps, tree, Tree.seen, bind, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | sample _ _ ih => intro r v μ w s; simp only [InstanceVerifier.steps, tree, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v μ w s <;> simp only [InstanceVerifier.steps, tree]; · exact Eq.symm (PMF.pure_map ..)
    rcases env v with _ | ⟨y, u⟩; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, make, bind]
    cases L.route witness μ y u <;> simp only [Option.elim_none, Option.elim_some, PMF.pure_bind, Tree.seen, PMF.map_bind, PMF.bind_map]
    exacts [ih .., congrArg _ (funext fun _ => ih ..)]

/-- What is admitted above and passed on is admitted below. The invariant reads the value published below, the memory, and the proofs above and below. -/
structure Fair (keys : Keys) (Ok' : List X' → X' → W' → Prop) (Ok : List X → X → W → Prop) (k' k : ℕ) (Inv : K → L.M → List (X' × Pf') → List (X × Pf) → Prop) : Prop where
  first : ∀ c, Inv c (L.begin keys c).2 [] []
  skip : ∀ c μ l' l y u, Inv c μ l' l → l'.length < k' → Ok' (l'.map (·.1)) y u → L.pass μ y = none → Inv c (L.answer μ y none).2 (l' ++ [(y, (L.answer μ y none).1)]) l
  pass : ∀ c μ l' l y u x, Inv c μ l' l → l.length ≤ l'.length → l'.length < k' → Ok' (l'.map (·.1)) y u → L.pass μ y = some x →
    l.length < k ∧ (∃ w ∈ witness μ y u, Ok (l.map (·.1)) x w) ∧ ∀ π, Inv c (L.answer μ y (some π)).2 (l' ++ [(y, (L.answer μ y (some π)).1)]) (l ++ [(x, π)])

/-- The view above and the view below. -/
def Beneath (Inv : K → L.M → List (X' × Pf') → List (X × Pf) → Prop) (keys : Keys) (v : InstanceView K' X' Pf') (w : InstanceView K X Pf) : Prop :=
  v.key = (L.begin keys w.key).1 ∧ v.trace = w.trace ∧ v.randomDraws = w.randomDraws ∧ ∃ μ, Inv w.key μ v.proofs w.proofs

variable {L witness}
theorem Fair.tree {keys Ok' Ok k' k Inv} (fair : L.Fair witness keys Ok' Ok k' k Inv) {env : InstanceView K' X' Pf' → Option (X' × W')} (ok : ∀ v y u, env v = some (y, u) → Ok' (v.proofs.map (·.1)) y u)
    (V : InstanceVerifier X' Pf') : ∀ n r v μ (w : InstanceView K X Pf), V.QueryBound n → v.proofs.length + r ≤ k' → w.proofs.length ≤ v.proofs.length → Inv w.key μ v.proofs w.proofs →
    v.key = (L.begin keys w.key).1 ∧ v.trace = w.trace ∧ v.randomDraws = w.randomDraws → (L.tree witness env V r v μ).Fine Ok n (k - w.proofs.length) (w.proofs.map (·.1)) ∧
    ∀ answer below (s : State), ∀ z ∈ ((L.tree witness env V r v μ).seen answer below w s).support, L.Beneath Inv keys z.1 z.2 := by
  have stop {n j l v μ} {w : InstanceView K X Pf} (i : Inv w.key μ v.proofs w.proofs) (e : v.key = (L.begin keys w.key).1 ∧ v.trace = w.trace ∧ v.randomDraws = w.randomDraws) :
      (Tree.stop v : Tree X W Pf _).Fine Ok n j l ∧ ∀ answer below (s : State), ∀ z ∈ ((Tree.stop v : Tree X W Pf _).seen answer below w s).support, L.Beneath Inv keys z.1 z.2 :=
    ⟨trivial, fun _ _ _ z m => (PMF.mem_support_pure_iff ..).1 m ▸ ⟨e.1, e.2.1, e.2.2, μ, i⟩⟩
  induction V with
  | stop => exact fun n r v μ w _ _ _ => stop
  | query x _ ih =>
    intro n r v μ w a b c i e
    have k d := ih d _ r { v with trace := v.trace ++ [(x, d)] } μ { w with trace := w.trace ++ [(x, d)] } (a.2 d) b c i ⟨e.1, congrArg (· ++ _) e.2.1, e.2.2⟩
    exact ⟨⟨a.1, fun d => (k d).1⟩, fun _ _ _ z m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (k _).2 _ _ _ z m⟩
  | sample _ _ ih =>
    intro n r v μ w a b c i e
    have k d := ih d _ r { v with randomDraws := v.randomDraws ++ [d.val] } μ { w with randomDraws := w.randomDraws ++ [d.val] } (a d) b c i ⟨e.1, e.2.1, congrArg (· ++ _) e.2.2⟩
    exact ⟨fun d => (k d).1, fun _ _ _ z m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (k _).2 _ _ _ z m⟩
  | requestProof _ ih =>
    rintro n (_ | r) v μ w a b c i e; · exact stop i e
    rw [Layer.tree]
    rcases d : env v with _ | ⟨y, u⟩; · exact stop i e
    simp only [Option.elim_some, route]
    rcases t : L.pass μ y with _ | x
    · exact ih _ _ n r _ _ w (a _ _) (by simp; omega) (by simp; omega) (fair.skip _ _ _ _ _ u i (by omega) (ok _ _ _ d) t) e
    obtain ⟨few, ⟨_, got, fine⟩, next⟩ := fair.pass _ _ _ _ _ u x i c (by omega) (ok _ _ _ d) t
    rw [got]
    have k π := ih _ _ n r { v with proofs := v.proofs ++ [(y, (L.answer μ y (some π)).1)] } _ { w with proofs := w.proofs ++ [(x, π)] } (a y (L.answer μ y (some π)).1) (by simp; omega) (by simpa) (next π) e
    exact ⟨⟨by omega, fine, fun π => by simpa [Nat.sub_add_eq] using (k π).1⟩, fun _ _ _ z m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (k _).2 _ _ _ z m⟩

theorem Fair.told {keys Ok' Ok k' k Inv} (fair : L.Fair witness keys Ok' Ok k' k Inv) {env : InstanceView K' X' Pf' → Option (X' × W')} (ok : ∀ v y u, env v = some (y, u) → Ok' (v.proofs.map (·.1)) y u)
    (answer : State → BitString → PMF (Digest × State)) (below : State → X → PMF (Pf × State)) (c) (V : InstanceVerifier X' Pf') : ∀ r v μ l s, v.proofs.length + r ≤ k' → l.length ≤ v.proofs.length → Inv c μ v.proofs l →
    let lifted (s : State × L.M) q := (answer s.1 q).map fun a => (a.1, a.2, s.2)
    V.steps uniform lifted (L.make (fun _ _ _ => some ()) fun s x _ => below s x) env r v (s, μ) = V.steps uniform lifted (L.make witness fun s x _ => below s x) env r v (s, μ) := by
  induction V with
  | stop => intros; simp only [InstanceVerifier.steps]
  | query x _ ih => intro r v μ l s a b i; simp only [InstanceVerifier.steps, bind, PMF.bind_map]; exact congrArg _ (funext fun d => ih d.1 r { v with trace := v.trace ++ [(x, d.1)] } μ l d.2 a b i)
  | sample _ _ ih => intro r v μ l s a b i; simp only [InstanceVerifier.steps, bind]; exact congrArg _ (funext fun d => ih d r { v with randomDraws := v.randomDraws ++ [d.val] } μ l s a b i)
  | requestProof _ ih =>
    rintro (_ | r) v μ l s a b i <;> simp only [InstanceVerifier.steps]
    rcases d : env v with _ | ⟨y, u⟩; · rfl
    simp only [make, route, bind]
    rcases t : L.pass μ y with _ | x
    · exact (PMF.pure_bind ..).trans (.trans (ih _ _ r _ _ l s (by simp; omega) (by simp; omega) (fair.skip _ _ _ _ _ u i (by omega) (ok _ _ _ d) t)) (Eq.symm (PMF.pure_bind ..)))
    obtain ⟨-, ⟨_, got, -⟩, next⟩ := fair.pass _ _ _ _ _ u x i b (by omega) (ok _ _ _ d) t
    rw [got]
    exact (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun z => ih _ _ r { v with proofs := v.proofs ++ [(y, (L.answer μ y (some z.1)).1)] } _ _ z.2 (by simp; omega) (by simpa) (next z.1))) (Eq.symm (PMF.bind_map ..)))

variable (L) {Z : StatefulProver Keys K X Pf} {Z' : StatefulProver Keys K' X' Pf'} (witness : L.M → X' → Z'.Witness → Option Z.Witness) (x' : Z'.Secrets) (x : Z.Secrets) (keys : Keys) (k' : ℕ) (h : Hash)
/-- **At this hash function, the prover above acts as the one below behind the layer.** -/
def Acts : Prop := ∃ R : List (X' × Pf') → PMF Z'.State → PMF (Z.State × L.M) → Prop,
  (∀ (β : Type) (f : K' → Z'.State → PMF β) (g : K' → Z.State × L.M → PMF β), (∀ c p q, R [] p q → p.bind (f c) = q.bind (g c)) →
    (((Z'.start keys x').run h).bind fun y => f y.1 y.2) = ((Z.start keys x).run h).bind fun y => g (L.begin keys y.1).1 (y.2, (L.begin keys y.1).2)) ∧
  Turns (fun l y u => l.length < k' ∧ Z'.Admits x' (l.map (·.1)) y u) (fun s y u => (Z'.prove keys s y u).run h) (L.make witness fun s y u => (Z.prove keys s y u).run h) R

variable {L witness x keys k' h} {n k Inv} (session : Z'.Session n k') (fair : L.Fair witness keys (Z'.Admits session.secrets) (Z.Admits x) k' k Inv)
def play : Play Z (InstanceView K' X' Pf') n k := ⟨x, fun c => L.tree witness session.environment (session.verifier (L.begin keys c).1) session.proofs { key := (L.begin keys c).1 } (L.begin keys c).2,
  fun c => (fair.tree (State := Unit) session.fair _ n _ _ _ { key := c } (session.bounded _) (by simpa using session.few) le_rfl (fair.first c) ⟨rfl, rfl, rfl⟩).1⟩
theorem play_real (acts : L.Acts witness session.secrets x keys k' h) : (session.real keys).run h = ((play session fair).real keys h).map (·.1) := by
  obtain ⟨R, first, turns⟩ := acts
  rw [run_real, Play.real, PMF.map_bind]
  exact (first _ (fun c => (session.verifier c).steps _ _ _ _ _ { key := c }) (fun c => (session.verifier c).steps _ _ _ _ _ { key := c }) fun c p q r =>
    turns.steps h session.fair _ _ { key := c } p q (by simpa using session.few) r).trans (congrArg _ (funext fun y => .trans (by simp only [PMF.pure_map]) (L.tree_seen witness (plain h) ..)))
theorem play_ideal (S : StatefulSimulator Keys K X Pf) : (ideal (L.simulator S) session keys).run h = ((play session fair).ideal S keys h).map (·.1) := by
  rw [run_ideal, Play.ideal, PMF.map_bind]
  refine (congrArg (PMF.bind · _) (RandomizedAlgorithm.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans (.trans (.trans ?_
    (fair.told session.fair _ _ y.1 _ _ _ _ [] _ (by simpa using session.few) le_rfl (fair.first _))) (L.tree_seen witness ..)))))
  refine congrArg₂ (InstanceVerifier.steps _ · · _ _ _ _ _) (funext₂ fun _ _ => Eq.symm (PMF.pure_map ..)) (funext₃ fun s y u => ?_)
  simp only [simulator, make, route]
  cases L.pass s.2 y; exacts [rfl, RandomizedAlgorithm.run_bind ..]

include fair in
/-- **Each view above lies over a view below.** -/
theorem beneath (acts : L.Acts witness session.secrets x keys k' h) : ∀ v ∈ ((session.real keys).run h).support,
    ∃ below : Z.Session n k, below.secrets = x ∧ ∃ w ∈ ((below.real keys).run h).support, L.Beneath Inv keys v w := fun v m => by
  rw [play_real session fair acts] at m
  obtain ⟨z, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  replace m := m'
  refine ⟨(play session fair).session, rfl, z.2, Play.real_eq .. ▸ (PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩, ?_⟩
  obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact (fair.tree session.fair _ n _ _ _ { key := y.1 } (session.bounded _) (by simpa using session.few) le_rfl (fair.first _) ⟨rfl, rfl, rfl⟩).2 _ _ _ z m
end Layer

section
variable {P P' : Type} {Keys K X Pf : P → Type} {K' X' Pf' : P' → Type} {index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))}
  {Z : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} {S : ∀ pp, StatefulSimulator (Keys pp) (K pp) (X pp) (Pf pp)} {N : P → ℕ} {ζ ζ' : ℕ → ℕ → ℝ≥0∞}
  (f : P' → P) {Z' : ∀ pp, StatefulProver (Keys (f pp)) (K' pp) (X' pp) (Pf' pp)} {N' : P' → ℕ} (L : ∀ pp, Layer (Keys (f pp)) (K (f pp)) (X (f pp)) (Pf (f pp)) (K' pp) (X' pp) (Pf' pp))

/-- **Zero knowledge behind a layer.** -/
theorem hides_behind (zk : StatefulProver.ZeroKnowledge index Z S N ζ) (κ : ℕ → ℕ) (le : ∀ n k, ζ n (κ k) ≤ ζ' n k)
    (each : ∀ pp (x' : (Z' pp).Secrets) keys k, ∃ (x : (Z (f pp)).Secrets), ∃ witness Inv, (L pp).Fair witness keys ((Z' pp).Admits x') ((Z _).Admits x) (min k (N' pp)) (min (κ k) (N (f pp))) Inv ∧
      ∀ h, (index (f pp)).evaluate h = some keys → (L pp).Acts witness x' x keys (min k (N' pp)) h) :
    StatefulProver.ZeroKnowledge (fun pp => index (f pp)) Z' (fun pp => (L pp).simulator (S _)) N' ζ' :=
  hides_ofPlays f zk κ (fun _ => 0) le fun pp _ k session keys => let ⟨_, _, _, fair, acts⟩ := each pp session.secrets keys k
    ⟨Layer.play session fair, fun h e => ⟨Layer.play_real session fair (acts h e), Layer.play_ideal session fair _⟩⟩
end

end Proofs.Extra.Lift
