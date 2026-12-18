-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesSlots
import Proofs.Earlier.Page.PublishedGamesTwins
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing
import Proofs.Bridge.Batches
import Proofs.Bridge.Names
import Proofs.Earlier.Page.PublishedGamesJoint
/-! The page's joint, staggered and linked provers are those that the proofs use. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
attribute [local irreducible] drawSalts withWorkFallback
theorem map_step {α β γ δ} {a : RandomizedAlgorithm α} {f : α → β} {g : γ → δ} {k : β → RandomizedAlgorithm δ} {k' : α → RandomizedAlgorithm γ} (h : ∀ x, k (f x) = g <$> k' x) : (f <$> a) >>= k = g <$> (a >>= k') := by
  rw [bind_map_left, map_bind]; exact bind_congr h

section
variable {K K₀ P X Y : Type}
variable {Z : Surface.StatefulProver K P X Y} {Z₀ : StatefulProver K₀ P X Y} {f : K → K₀}
theorem run_of_session (e : Z = Z₀.pull f) {h keys t k} {s : Z₀.Session t k} {v} (o : v ∈ ((s.real (f keys)).run h).support) (x : Z.Secrets) (hx : x ≍ s.secrets) :
    (v.key, v.proofs) ∈ Z.possibleRuns h keys x := by
  subst e; cases hx; exact runs_pull.2 ⟨t, k, s, rfl, v, o, rfl, rfl⟩
theorem session_of_run (e : Z = Z₀.pull f) {h keys x p l} (m : (p, l) ∈ Z.possibleRuns h keys x) :
    ∃ t k, ∃ s : Z₀.Session t k, x ≍ s.secrets ∧ ∃ v ∈ ((s.real (f keys)).run h).support, p = v.key ∧ l = v.proofs := by
  subst e; obtain ⟨t, k, s, a, v, o, b, c⟩ := runs_pull.1 m; exact ⟨t, k, s, heq_of_eq a.symm, v, o, b.symm, c.symm⟩
theorem runs_of_eq (e : Z = Z₀.pull f) {h keys} (x : Z.Secrets) (y : Z₀.Secrets) (hx : x ≍ y) : Z.possibleRuns h keys x = Z₀.possibleRuns h (f keys) y := by
  subst e; cases hx; exact possibleRuns_pull ..
theorem bound_of_eq (e : Z = Z₀.pull f) (g : K₀ → K) (a : ∀ k, Z₀.start (f (g k)) = Z₀.start k) (b : ∀ k, Z₀.prove (f (g k)) = Z₀.prove k) {t t'} : Z.QueryBound t t' ↔ Z₀.QueryBound t t' := by
  subst e; exact ⟨fun u => ⟨fun k => a k ▸ u.1 (g k), fun k => b k ▸ u.2 (g k)⟩, queryBound_pull _ _⟩
variable {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {g : K₀ → K}
theorem hides_new (e : Z = Z₀.pull f) (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {ε} (h : Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) :
    Z.IsZeroKnowledge index (S.pull f) (Surface.errorUpTo N ε) := e ▸ upTo_in gf i h
theorem hides_all (e : Z = Z₀.pull f) (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {ε} (h : ∀ N, Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) :
    Z.IsZeroKnowledge index (S.pull f) (Surface.errorUpTo ⊤ ε) := e ▸ upTo_all gf i h
theorem hides_old (e : Z = Z₀.pull f) (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {M : ℕ∞} {ε} (h : Z.IsZeroKnowledge index S (Surface.errorUpTo M ε)) (le : N ≤ M) :
    Z₀.IsZeroKnowledge index₀ (S.pull g) N (upTo64 ε) := upTo_out gf i (e ▸ h) le
end
section
variable {K K₀ P P' X Y Y' : Type} {Z : Surface.StatefulProver K P' X Y'} {Z₀ : StatefulProver K₀ P X Y} {f : K → K₀} (c : Surface.Sim (Z₀.pull f) Z)
include c
theorem of_session {h keys t k} {s : Z₀.Session t k} {v} (o : v ∈ ((s.real (f keys)).run h).support) (x : Z.Secrets) (e : s.secrets = c.s x) :
    ∃ p l, (p, l) ∈ Z.possibleRuns h keys x ∧ v.key = c.gP p ∧ v.proofs = l.map (Prod.map id c.gY) := c.runs.1 (runs_pull.2 ⟨t, k, s, e, v, o, rfl, rfl⟩)
theorem to_session {h keys x p l} (m : (p, l) ∈ Z.possibleRuns h keys x) :
    ∃ t k, ∃ s : Z₀.Session t k, s.secrets = c.s x ∧ ∃ v ∈ ((s.real (f keys)).run h).support, v.key = c.gP p ∧ v.proofs = l.map (Prod.map id c.gY) := runs_pull.1 (c.runs.2 ⟨p, l, m, rfl, rfl⟩)
variable {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {g : K₀ → K}
theorem sim_new (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {ε} (h : Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) :
    Z.IsZeroKnowledge index ((S.pull f).recast c.fP c.fY) (Surface.errorUpTo N ε) := c.zk_new (upTo_in gf i h)
theorem sim_all (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {ε} (h : ∀ N, Z₀.IsZeroKnowledge index₀ S N (upTo64 ε)) :
    Z.IsZeroKnowledge index ((S.pull f).recast c.fP c.fY) (Surface.errorUpTo ⊤ ε) := c.zk_new (upTo_all gf i h)
theorem sim_old (gf : ∀ k, g (f k) = k) (i : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {M : ℕ∞} {ε} (h : Z.IsZeroKnowledge index S (Surface.errorUpTo M ε)) (le : N ≤ M) :
    Z₀.IsZeroKnowledge index₀ ((S.recast c.gP c.gY).pull g) N (upTo64 ε) := upTo_out gf i (c.zk_old h) le
theorem sim_bound (g : K₀ → K) (a : ∀ k, Z₀.start (f (g k)) = Z₀.start k) (b : ∀ k, Z₀.prove (f (g k)) = Z₀.prove k)
    (like : ∀ k st x u, ∃ st', discard (Z₀.prove k st x u) = discard (Z₀.prove k (c.σ st') x u)) {t t'} : Z.QueryBound t t' ↔ Z₀.QueryBound t t' :=
  ⟨fun u => (bound_of_eq rfl g a b).1 (c.bound_old (fun _ => like _) u), fun u => c.bound_new (queryBound_pull _ _ u)⟩
end
section
variable {K P P' X Y Y' : Type} {Z : Surface.StatefulProver K P X Y} {Z' : Surface.StatefulProver K P' X Y'}
/-- A simulation of provers gives one of the provers that disclose later. -/
def simLater (c : Surface.Sim Z Z') {C I D D' O} (read : X → Divided C I) (split : Y → Divided D O) (split' : Y' → Divided D' O) (g : D' → D) (f : D → D') (fg : ∀ x, f (g x) = x)
    (e : ∀ y, split (c.gY y) = Prod.map g id (split' y)) (t) : Surface.Sim (Z.disclosingLater read split t) (Z'.disclosingLater read split' t) where
  gP := c.gP; fP := c.fP; gY := Prod.map (Option.map g) id; fY := Prod.map (Option.map f) id; hP := c.hP
  hY := fun (x, _) => by cases x <;> simp [fg]
  s := c.s.prodCongr (Equiv.piCongrRight fun _ => (Equiv.refl _).prodCongr c.w); w := .refl _
  σ st := (fun n => Prod.map id c.w (st.1 n), c.σ st.2.1, st.2.2)
  start k := fun (x, named) => by
    show Z.start k (c.s x) >>= _ = _ <$> (Z'.start k x >>= _)
    rw [c.start, bind_map_left, map_bind]; rfl
  prove k := fun (named, st, log) x _ => by
    rcases x with ⟨_, n⟩ | ⟨n, item⟩
    · show Z.prove k (c.σ st) (named n).1 (c.w (named n).2) >>= _ = _ <$> (Z'.prove k st (named n).1 (named n).2 >>= _)
      rw [c.prove, bind_map_left, map_bind]
      exact bind_congr fun (y, _) => by simp only [Prod.map_apply, e]; rfl
    · rfl
  admits := fun (x, named) l y _ => by
    rcases y with ⟨_, n⟩ | ⟨n, item⟩
    · exact and_congr_right' (and_congr_right' (c.admits ..))
    · exact exists_congr fun (_, _) => and_congr_right' (and_congr_left' (and_congr_right' (c.admits ..)))
end
/-- And one of the provers that open slots. -/
def simOpening {K P P' X D D' : Type} {Z : Surface.StatefulProver K P X (Divided D (Bytes × Bytes))} {Z' : Surface.StatefulProver K P' X (Divided D' (Bytes × Bytes))}
    (c : Surface.Sim Z Z') (r r') (rr : ∀ u, r (c.w u) = r' u) (d) (g : D' → D) (e : ∀ y, c.gY y = Prod.map g id y) : Surface.Sim (Z.openingSlots r d) (Z'.openingSlots r' d) where
  gP := c.gP; fP := c.fP; gY := Prod.map c.gY id; fY := Prod.map c.fY id; hP := c.hP
  hY := fun (x, _) => by simp [c.hY]
  s := c.s; w := c.w; σ := c.σ; start := c.start
  prove k st := fun (x, o) u => by
    have := rr u
    simp only [Surface.StatefulProver.openingSlots]; erw [this, c.prove]
    exact map_step fun ((_, _), _) => by simp only [Prod.map_apply, e, map_pure]; rfl
  admits x l := fun (y, o) u => by
    have := rr u
    simp only [Surface.StatefulProver.openingSlots]; erw [this, c.admits]
theorem pick {α α' β β'} {a : α' → α} {b : β' → β} {f : α → Option β} {f' : α' → Option β'} (e : ∀ x, f (a x) = (f' x).map b) (l : List α') : (l.map a).filterMap f = (l.filterMap f').map b := by
  rw [List.filterMap_map, List.map_filterMap]; exact List.filterMap_congr fun x _ => e x
theorem inOrder_map : ∀ {n} {α β : Fin n → Type} (f : ∀ i, RandomizedAlgorithm (α i)) (g : ∀ i, α i → β i), inOrder (fun i => g i <$> f i) = (fun r i => g i (r i)) <$> inOrder f
  | 0, _, _, _, _ => congrArg pure (funext (·.elim0))
  | _ + 1, _, _, f, g => by
    simp only [inOrder, bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [inOrder_map (fun i => f i.succ) (fun i => g i.succ), bind_map_left]
    exact bind_congr fun b => congrArg pure (funext (Fin.cases rfl fun _ => rfl))
theorem update_map {ι} [DecidableEq ι] {α β : ι → Type} (g : ∀ i, α i → β i) (f : ∀ i, α i) (i a) : Function.update (fun j => g j (f j)) i (g i a) = fun j => g j (Function.update f i a j) :=
  funext fun j => by by_cases e : j = i; exacts [by subst e; simp, by simp [e]]
section
open Surface.HolographicIOP.Provers
variable {P : HolographicProtocol} (H : HonestProvers P) (j)
theorem started (x f) : H.startBatchProver x f = Prod.map Surface.Publication.old Memory.old <$> (H.slim j).start x f := (start_eq H j x f).symm.trans (Surface.start_old ..)
theorem proved (V V' b b' s keys) (m : (H.slim j).Memory) (step u) : (P.batchProver V' H b' s).prove (oldKeys keys) m.old step u =
    Prod.map Surface.StepAnswer.old Memory.old <$> (P.slim.batchProver V (H.slim j) b).prove keys m step u :=
  (congrFun (congrFun (congrFun (batchProver_prove V V' H j b b' s keys) _) _) _).symm.trans ((Surface.batchProver_sim V (H.slim j) b).prove keys m step u)
@[reducible] def newMemory (m : H.Memory) : (H.slim j).Memory := (⟨m.1, m.2.1.1, m.2.1.2, m.2.2.1, m.2.2.2.1⟩, m.2.2.2.2.new)
theorem discard_then {α β} (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) : discard (a >>= f) = a >>= fun x => discard (f x) := by simp [discard, Functor.mapConst]
theorem discard_congr {α β γ} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {g : α → RandomizedAlgorithm γ} (k : ∀ x, discard (f x) = discard (g x)) : discard (a >>= f) = discard (a >>= g) := by
  simp only [discard_then, k]
theorem discard_pure {α β γ} (a : RandomizedAlgorithm α) (a' : RandomizedAlgorithm γ) (f : α → β) (f' : γ → β) (e : discard a = discard a') : discard (a >>= fun x => pure (f x)) = discard (a' >>= fun x => pure (f' x)) := by
  have one {α} (a : RandomizedAlgorithm α) (f : α → β) : discard (a >>= fun x => pure (f x)) = discard a := (discard_then ..).trans rfl
  rw [one, one, e]
theorem batch_like (V b s keys) (m : H.Memory) (step u) : discard ((P.batchProver V H b s).prove keys m step u) = discard ((P.batchProver V H b s).prove keys (newMemory H j m).old step u) := by
  rcases step with _ | ⟨_, _⟩ <;> exact discard_congr fun _ => discard_congr fun _ => discard_congr fun _ => rfl
def batchSim (V b) (s : Set P.Secrets) : Surface.Sim ((P.batchProver V H b.chosen s).pull oldKeys) ((P.slim.batchProver V (H.slim j) b).onSecrets (Subtype.val : s → _)) where
  gP := Surface.Publication.old; fP := Surface.Publication.new; gY := Surface.StepAnswer.old; fY := Surface.StepAnswer.new
  hP _ := rfl; hY _ := rfl; s := .refl _; w := .refl _; σ := Memory.old
  start _ x := started H j x.1 id
  prove k := proved H j V V b b.chosen s k
  admits x _ _ _ := iff_of_eq (congrFun (congrFun (congrFun (batchProver_admits V H j b s x) _) _) _).symm
end
theorem allIndexers_eq : ∀ {n} {α : Fin n → Type} (f : ∀ i, DeterministicAlgorithm (α i)), ∃ p : DeterministicAlgorithm (∀ i, α i), ∀ {β : Fin n → Type} (g : ∀ i, α i → β i),
    allIndexers (fun i => (some ∘ g i) <$> f i) = (some ∘ fun k i => g i (k i)) <$> p
  | 0, _, _ => ⟨pure finZeroElim, fun _ => congrArg pure (congrArg some (funext (·.elim0)))⟩
  | _ + 1, _, f => by
    obtain ⟨p, e⟩ := allIndexers_eq fun i => f (Fin.succ i)
    refine ⟨f 0 >>= fun a => Fin.cons a <$> p, fun g => ?_⟩
    simp only [allIndexers, bind_map_left, map_bind, Function.comp]
    refine bind_congr fun a => ?_
    have := e fun i => g i.succ
    rw [this, bind_map_left, Functor.map_map, ← bind_pure_comp]
    exact bind_congr fun b => congrArg pure (congrArg some (funext (Fin.cases rfl fun _ => rfl)))
variable {n : ℕ} {P : Fin n → HolographicProtocol}
abbrev oldAll (k : ∀ i, (P i).slim.Keys) (i) : (P i).Keys := oldKeys (k i)
abbrev newAll (k : ∀ i, (P i).Keys) (i) : (P i).slim.Keys := newKeys (k i)
theorem index_eq : allIndexers (fun i => (P i).generateKeys) = (some ∘ oldAll) <$> Surface.allKeys fun i => (P i).slim := by
  obtain ⟨p, e⟩ := allIndexers_eq fun i => (P i).slim.generateKeys
  have : (Surface.allKeys fun i => (P i).slim) = p := by
    unfold Surface.allKeys; dsimp only
    erw [e fun _ => id, bind_map_left]; exact bind_pure p
  rw [this]; exact (congrArg _ (funext fun _ => generateKeys_eq)).trans (e fun _ => oldKeys)
theorem all_back (k : ∀ i, (P i).slim.Keys) : newAll (oldAll k) = k := rfl
theorem stepOf_eq {S : Fin n → Type} : Surface.stepOf (Step := S) = stepOf := rfl
theorem read_eq {Q : HolographicProtocol} (s : DisclosedStep Q) : Surface.DisclosedStep.read (P := Q.slim) s = s.read := by rcases s with _ | ⟨_, _⟩ <;> rfl
theorem disclosing_eq' {Q : HolographicProtocol} (s : DisclosedStep Q) (m) : Surface.DisclosedStep.disclosing (P := Q.slim) s m = s.disclosing m := by rcases s with _ | ⟨_, _⟩ <;> rfl
section
open Surface.HolographicIOP.Provers
variable (V : ∀ i, (P i).Secrets → ProofRequest → Prop) (b : Fin n → Surface.ProofBound) (J : JointProvers P) (s : Set (∀ i, (P i).Secrets))
theorem joint_admits : (Surface.jointProver (fun i => (P i).slim) V b J.slim s).Admits = (jointProver P V (fun i => (b i).chosen) J s).Admits := by
  funext x earlier ⟨i, step⟩
  exact congrFun (congrFun (batchProver_admits (V i) (J.provers i) (fun ρ _ => ρ) (b i) .univ ⟨x.1 i, trivial⟩) _) _
def jointSim : Surface.Sim ((jointProver P V (fun i => (b i).chosen) J s).pull oldAll) (Surface.jointProver (fun i => (P i).slim) V b J.slim s) where
  gP p i := (p i).old; fP p i := Surface.Publication.new (p i); gY := Surface.StepAnswer.old; fY := Surface.StepAnswer.new
  hP _ := rfl; hY _ := rfl; s := .refl _; w := .refl _; σ st i := (st i).old
  start k x := by
    show J.draw >>= _ = _ <$> (J.draw >>= _)
    rw [map_bind]; refine bind_congr fun sh => ?_
    simp only [started (J.provers _) fun ρ _ => ρ, inOrder_map]
    exact map_step fun _ => rfl
  prove k st := fun ⟨i, step⟩ u => by
    show ((P i).batchProver (V i) (J.provers i) _ _).prove (oldKeys (k i)) (st i).old step u >>= _ = _ <$> (_ >>= _)
    rw [proved (J.provers i) (fun ρ _ => ρ) (V i) _ (b i)]
    exact map_step fun (y, m) => congrArg (fun z => pure (y.old, z)) (update_map (fun j (m : (J.slim.provers j).Memory) => m.old) st i m)
  admits _ _ _ _ := by rw [joint_admits]; rfl
theorem joint_like (k st x u) : ∃ st', discard ((jointProver P V (fun i => (b i).chosen) J s).prove k st x u) = discard ((jointProver P V (fun i => (b i).chosen) J s).prove k ((jointSim V b J s).σ st') x u) :=
  ⟨fun i => newMemory _ (fun ρ _ => ρ) (st i), discard_pure _ _ _ _ (batch_like _ (fun ρ _ => ρ) ..)⟩
abbrev madeOld (i) (x : Surface.Publication × (J.slim.provers i).Memory) : Publication × (J.provers i).Memory := Prod.map Surface.Publication.old Memory.old x
abbrev madeNew (i) (x : Publication × (J.provers i).Memory) : Surface.Publication × (J.slim.provers i).Memory := (Surface.Publication.new x.1, newMemory _ (fun ρ _ => ρ) x.2)
theorem made_old (i x f) (o : Option _) : (o.map (madeOld J i)).elim ((J.provers i).startBatchProver x f) pure = madeOld J i <$> o.elim ((J.slim.provers i).start x f) pure := by
  cases o; exacts [started _ (fun ρ _ => ρ) .., rfl]
def staggeredSim : Surface.Sim ((staggeredProver P V (fun i => (b i).chosen) J s).pull oldAll) (Surface.staggeredProver (fun i => (P i).slim) V b J.slim s) where
  gP := id; fP := id; gY := Prod.map Surface.Publication.old Surface.StepAnswer.old; fY := Prod.map Surface.Publication.new Surface.StepAnswer.new
  hP _ := rfl; hY _ := rfl; s := .refl _; w := .refl _
  σ st := (st.1, st.2.1, fun i => (st.2.2.1 i).map (madeOld J i), fun i => (st.2.2.2 i).map Memory.old)
  start k x := by
    show J.draw >>= _ = _ <$> (J.draw >>= _)
    rw [map_bind]; rfl
  prove k := fun (x, sh, first, latest) step u => by
    have one i m := update_map (fun j (o : Option _) => o.map (madeOld J j)) first i (some m)
    rcases step with i | ⟨i, step⟩
    · show ((first i).map (madeOld J i)).elim _ pure >>= _ = _ <$> (_ >>= _)
      rw [made_old, bind_map_left, map_bind]
      exact bind_congr fun m => congrArg (fun z => pure (_, x, sh, z, _)) (one i m)
    · show ((first i).map (madeOld J i)).elim _ pure >>= _ = _ <$> (_ >>= _)
      rw [made_old, bind_map_left, map_bind]; refine bind_congr fun m => ?_
      show ((P i).batchProver (V i) (J.provers i) _ _).prove (oldKeys (k i)) (((latest i).map Memory.old).getD m.2.old) step u >>= _ = _ <$> (_ >>= _)
      rw [Option.getD_map, proved (J.provers i) (fun ρ _ => ρ) (V i) _ (b i)]
      exact map_step fun (y, m') => congrArg₂ (fun z z' => pure (_, x, sh, z, z')) (one i m) (update_map (fun j (o : Option (J.slim.provers j).Memory) => o.map Memory.old) latest i (some m'))
  admits _ _ _ _ := by
    show (∀ own ∈ _, (jointProver P V _ J s).Admits _ _ own _) ↔ _
    rw [← joint_admits]; rfl
abbrev staggeredNew (st : (staggeredProver P V (fun i => (b i).chosen) J s).State) : (Surface.staggeredProver (fun i => (P i).slim) V b J.slim s).State :=
  (st.1, st.2.1, fun i => (st.2.2.1 i).map (madeNew J i), fun i => (st.2.2.2 i).map (newMemory _ fun ρ _ => ρ))
theorem staggered_like' (k st x u) : discard ((staggeredProver P V (fun i => (b i).chosen) J s).prove k st x u) =
    discard ((staggeredProver P V (fun i => (b i).chosen) J s).prove k ((staggeredSim V b J s).σ (staggeredNew V b J s st)) x u) := by
  obtain ⟨y, sh, first, latest⟩ := st
  rcases x with i | ⟨i, step⟩
  · show discard ((first i).elim _ pure >>= _) = discard ((((first i).map _).map _).elim _ pure >>= _)
    cases first i; exacts [discard_congr fun _ => rfl, rfl]
  · have one (a c) : discard ((staggeredProver P V (fun i => (b i).chosen) J s).prove k (y, sh, a, c) (.inr ⟨i, step⟩) u) =
        ((a i).elim ((J.provers i).startBatchProver (y i) (J.use sh i)) pure >>= fun m => discard (((P i).batchProver (V i) (J.provers i) (b i).chosen .univ).prove (k i) ((c i).getD m.2) step u)) :=
      (discard_then ..).trans (bind_congr fun _ => (discard_then ..).trans rfl)
    refine (one ..).trans (Eq.trans ?_ (one ..).symm)
    have like := batch_like (J.provers i) (fun ρ _ => ρ) (V i) (b i).chosen .univ (k i)
    dsimp only; cases first i <;> cases latest i <;> simp only [Option.map, Option.elim, pure_bind, Option.getD]
    exacts [bind_congr fun _ => like .., like .., like ..]
end
section
variable {P T : Fin (n + 1) → HolographicProtocol} (V : ∀ i, (P i).Secrets → ProofRequest → Prop) (b : Fin (n + 1) → Surface.ProofBound) (H : LinkedProvers P T)
/-- The online provers read secrets and tape of a memory alone. -/
def Reads : Prop := ∀ i m, H.onlineProver i m = H.onlineProver i ((H.provers i).bareMemory m.1 m.2.1.1)
variable (r : Reads H) (s run)
def linkedSim : Surface.Sim ((linkedProver P T V (fun i => (b i).chosen) H s run).pull oldAll) (Surface.linkedProver (fun i => (P i).slim) (fun i => (T i).slim) V b H.slim s run) :=
  let c := staggeredSim V b H.toJointProvers .univ
  { gP := id, fP := id, gY := c.gY, fY := c.fY, hP _ := rfl, hY _ := rfl, s := .refl _, w := .refl _
    σ st := (c.σ st.1, st.2)
    start k := fun ⟨(x, m), _⟩ => by
      refine (congrArg (· >>= _) (c.start k ⟨x, trivial⟩)).trans ?_
      show _ = _ <$> (_ >>= _)
      rw [bind_map_left, map_bind]; rfl
    prove k := fun ((x, sh, first, latest), m, ref) step u => by
      rcases step with step | i
      · refine (congrArg (· >>= _) (c.prove k (x, sh, first, latest) step u)).trans ?_
        show _ = _ <$> (_ >>= _)
        rw [bind_map_left, map_bind]; rfl
      · show ((first i).map (madeOld H.toJointProvers i)).elim _ pure >>= _ = _ <$> (_ >>= _)
        rw [made_old, bind_map_left, map_bind]; refine bind_congr fun mm => ?_
        show ref.elim (run _) pure >>= _ = _ <$> (ref.elim (run (_ <$> H.committer m >>= _)) pure >>= _)
        rw [bind_map_left, map_bind]; refine bind_congr fun o => ?_
        show H.onlineProver i mm.2.old m o.2 >>= _ = _ <$> (H.onlineProver i _ m o.2 >>= _)
        rw [r, map_bind]; refine bind_congr fun _ => ?_
        show drawSalts 40 >>= _ = _ <$> (drawSalts 40 >>= _)
        rw [map_bind]; refine bind_congr fun _ => ?_
        show withWorkFallback _ >>= _ = _ <$> (withWorkFallback _ >>= _)
        rw [map_bind]
        exact bind_congr fun _ => congrArg (fun z => pure (_, (x, sh, z, _), m, some o)) (update_map (fun j (o : Option _) => o.map (madeOld H.toJointProvers j)) first i (some mm))
    admits := fun ⟨(x, _), _⟩ l step u => by
      rcases step with step | i
      · exact and_congr_left' (c.admits ⟨x, trivial⟩ _ step u)
      · rfl }
theorem linked_like (k st x u) : ∃ st', discard ((linkedProver P T V (fun i => (b i).chosen) H s run).prove k st x u) =
    discard ((linkedProver P T V (fun i => (b i).chosen) H s run).prove k ((linkedSim V b H r s run).σ st') x u) := by
  obtain ⟨⟨y, sh, first, latest⟩, m, ref⟩ := st
  refine ⟨(staggeredNew V b H.toJointProvers .univ (y, sh, first, latest), m, ref), ?_⟩
  rcases x with x | i
  · exact discard_pure _ _ _ _ (staggered_like' V b H.toJointProvers .univ k (y, sh, first, latest) x u)
  · show discard ((first i).elim _ pure >>= _) = discard ((((first i).map _).map _).elim _ pure >>= _)
    cases first i with
    | none => exact discard_congr fun _ => discard_congr fun _ => discard_congr fun _ => discard_congr fun _ => discard_congr fun _ => rfl
    | some a =>
      simp only [Option.map, Option.elim, pure_bind]
      refine discard_congr fun o => ?_
      show discard (H.onlineProver i a.2 m o.2 >>= _) = discard (H.onlineProver i (newMemory _ (fun ρ _ => ρ) a.2).old m o.2 >>= _)
      rw [r i a.2, r i (newMemory _ (fun ρ _ => ρ) a.2).old]
      exact discard_congr fun _ => discard_congr fun _ => discard_congr fun _ => rfl
end
theorem tape_box {files last} {name : Fin (last + 1) → PublishedSameWeights} {number s} : ∀ H ∈ (linkedProvers files name number).on s, H.Tape = RandomTape := by
  have moved {P T P' T' : Fin (last + 1) → HolographicProtocol} (a : P = P') (b : T = T') (f) (k : ∀ s, ∀ H ∈ f s, H.Tape = RandomTape) : ∀ s, ∀ H ∈ Proofs.Linked.moved a b f s, H.Tape = RandomTape := by
    subst a b; exact k
  unfold linkedProvers Proofs.linkedAt Proofs.RealizedTwins.linked
  have own (t) (s) : ∀ H ∈ Proofs.Linked.provers (n := last) t number s, H.Tape = RandomTape := by rintro _ ⟨_, rfl, _⟩; rfl
  dsimp only; intro H m
  exact moved _ _ _ (own _) s H m
theorem reads_box {files last} {name : Fin (last + 1) → PublishedSameWeights} {number s} : ∀ H ∈ (linkedProvers files name number).on s, Reads H := by
  have moved {P T P' T' : Fin (last + 1) → HolographicProtocol} (a : P = P') (b : T = T') (f) (k : ∀ s, ∀ H ∈ f s, Reads H) : ∀ s, ∀ H ∈ Proofs.Linked.moved a b f s, Reads H := by
    subst a b; exact k
  unfold linkedProvers Proofs.linkedAt Proofs.RealizedTwins.linked
  have own (t) (s) : ∀ H ∈ Proofs.Linked.provers (n := last) t number s, Reads H := by rintro _ ⟨_, rfl, _⟩ _ _; rfl
  dsimp only; intro H m
  exact moved _ _ _ (own _) s H m

open Surface in
theorem together_iff {last} {name : Fin (last + 1) → ProtocolName} {b} :
    ProtocolName.RunTogether name b ↔ Published.RunTogether (fun i => (name i).old) fun i => (b i).chosen := by
  have groups : ∀ g ∈ Published.together, g.2 = 26 ∧ (g.1.map fun m => m.new.ctorIdx).Pairwise (· < ·) ∧
      ∀ m ∈ g.1, ∀ o : Published, o ∈ g.1 ↔ ¬o.new.IsRestricted ∧ o.new.Shares m.new .weights := by
    simp only [Published.together, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and]
    refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, by decide, ?_⟩ <;>
      (repeat' apply And.intro) <;> intro o <;> cases o <;> simp [Published.new, ProtocolName.IsRestricted, ProtocolName.Shares, ProtocolName.claim, ClassName.sharing]
  have covered (m : ProtocolName) : ¬m.IsRestricted → ∃ g ∈ Published.together, m.old ∈ g.1 := by
    cases m <;> simp [Published.together, ProtocolName.old, ProtocolName.IsRestricted]
  have mem (o : Published) : o ∈ List.ofFn (fun i => (name i).old) ↔ o.new ∈ Set.range name := by
    rw [List.mem_ofFn]; exact exists_congr fun i => ⟨fun e => by rw [← e, ProtocolName.new_old], fun e => by rw [e, Published.old_new]⟩
  have sorted : StrictMono (ProtocolName.ctorIdx ∘ name) ↔ ((List.ofFn fun i => (name i).old).map fun m => m.new.ctorIdx).Pairwise (· < ·) := by
    rw [List.map_ofFn, List.pairwise_ofFn]; simp only [Function.comp, ProtocolName.new_old]; rfl
  constructor
  · rintro ⟨a, s, c⟩
    obtain ⟨g, u, v⟩ := covered _ ((a _).1 ⟨0, rfl⟩).1
    obtain ⟨l, t, w⟩ := groups g u
    refine ⟨26, ?_, fun i => ⟨(c i).1, (name i).covers_iff.1 (c i).2⟩⟩
    have same o : o ∈ List.ofFn (fun i => (name i).old) ↔ o ∈ g.1 := by rw [mem, a, w _ v, ProtocolName.new_old]
    have inj : Function.Injective fun m : Published => m.new.ctorIdx := fun x y e => by
      have : x.new = y.new := by
        change x.new.ctorIdx = y.new.ctorIdx at e; revert e; generalize x.new = p; generalize y.new = q; cases p <;> cases q <;> first | exact fun _ => rfl | exact fun e => absurd e (by decide)
      rw [← x.old_new, this, y.old_new]
    have : List.ofFn (fun i => (name i).old) = g.1 := List.map_injective_iff.2 inj (List.Pairwise.eq_of_mem_iff (sorted.1 s) t fun k => by simp only [List.mem_map, same])
    rw [this, ← l]; exact u
  · rintro ⟨links, u, c⟩
    obtain ⟨l, t, w⟩ := groups _ u
    refine ⟨fun o => ?_, sorted.2 t, fun i => ⟨(c i).1.trans l, (name i).covers_iff.2 (c i).2⟩⟩
    have := w (name 0).old (List.mem_ofFn.2 ⟨0, rfl⟩) o.old
    rwa [mem, ProtocolName.new_old, ProtocolName.new_old] at this
open Surface in
theorem linked_iff {last} {name : Fin (last + 1) → ProtocolName} {b number} :
    ProtocolName.RunLinked name b number ↔ PublishedSameWeights.RunTogether (fun i => (name i).old) (fun i => (b i).chosen) number := by
  have r (m : ProtocolName) : (PublishedSameWeights.claim m.old).reference = m.old.claim.commitments.weights := by cases m <;> rfl
  have s (m : ProtocolName) : (PublishedSameWeights.claim m.old).served = m.old := rfl
  simp only [ProtocolName.RunLinked, PublishedSameWeights.RunTogether, r, s, ProtocolName.links_eq, ProtocolName.batches_eq, ProtocolName.weights_iff, ProtocolName.safeguard_iff]
  exact and_congr_right' (and_congr_right fun a => ⟨fun k i j => ⟨fun _ => (a i).1.trans (a j).1.symm, k i j⟩, fun k i j => (k i j).2⟩)
end Statements.Bridge
