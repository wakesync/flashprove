-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Running
import Proofs.Bridge.Base
/-! Two provers whose outputs are the same up to their form. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
theorem Proofs.bound_map' {α β} (f : α → β) {a : Statements.RandomizedAlgorithm α} : ∀ {n}, a.QueryBound n → (f <$> a).QueryBound n := by
  induction a with
  | done x => exact fun _ => trivial
  | query i next ih => exact fun {n} => match n with | 0 => id | _ + 1 => fun u x => ih x (u x)
  | sample b next ih => exact fun u x => ih x (u x)
theorem Proofs.bound_unmap' {α β} (f : α → β) {a : Statements.RandomizedAlgorithm α} : ∀ {n}, (f <$> a).QueryBound n → a.QueryBound n := by
  induction a with
  | done x => exact fun {n} _ => by cases n <;> trivial
  | query i next ih => exact fun {n} => match n with | 0 => id | _ + 1 => fun u x => ih x (u x)
  | sample b next ih => exact fun u x => ih x (u x)
namespace Statements.Surface
variable {K P P' X Y Y' M R R' O : Type}

/-- Z' is Z with outputs in another form, from which those of Z are computed. -/
structure Sim (Z : StatefulProver K P X Y) (Z' : StatefulProver K P' X Y') where
  (gP : P' → P) (fP : P → P') (gY : Y' → Y) (fY : Y → Y')
  hP : ∀ p, fP (gP p) = p
  hY : ∀ y, fY (gY y) = y
  s : Z'.Secrets ≃ Z.Secrets
  w : Z'.Witness ≃ Z.Witness
  σ : Z'.State → Z.State
  start : ∀ k x, Z.start k (s x) = Prod.map gP σ <$> Z'.start k x
  prove : ∀ k st x u, Z.prove k (σ st) x (w u) = Prod.map gY σ <$> Z'.prove k st x u
  admits : ∀ x e y u, Z.Admits (s x) e y (w u) ↔ Z'.Admits x e y u
def _root_.Statements.StatefulSimulator.recast (S : StatefulSimulator K P X Y) (f : P → P') (g : Y → Y') : StatefulSimulator K P' X Y' :=
  { S with start k := Prod.map f id <$> S.start k, simulateProof st x := Prod.map g id <$> S.simulateProof st x }
def AdaptiveAdversary.recast {M' : Type} (m : M → M') (f : R' → R) : AdaptiveAdversary M R O → AdaptiveAdversary M' R' O
  | .done o => .done o
  | .query i n => .query i fun a => (n a).recast m f
  | .sample b n => .sample b fun a => (n a).recast m f
  | .send x n => .send (m x) fun a => (n (f a)).recast m f
theorem AdaptiveAdversary.recast_bound {M' : Type} {m : M → M'} {f : R' → R} {A : AdaptiveAdversary M R O} : ∀ {t k}, A.Bound t k → (A.recast m f).Bound t k := by
  induction A with
  | done => exact id
  | query _ _ ih => exact fun h => ⟨h.1, fun a => ih a (h.2 a)⟩
  | sample _ _ ih => exact fun h a => ih a (h a)
  | send _ _ ih => exact fun h => ⟨h.1, fun a => ih _ (h.2 _)⟩
/-- An exchange with recast answers, on related states. -/
theorem interact_recast {W W' S S' : Type} {Ad Ad' pr pr'} {p : S → X → W → RandomizedAlgorithm (Y × S)} {p' : S' → X → W' → RandomizedAlgorithm (Y' × S')}
    {T : Type} (a : T → S) (b : T → S') (w : W' → W) (f : Y → Y') (q : T → X → W' → RandomizedAlgorithm (Y × T))
    (ad : ∀ e x u, Ad e x (w u) ↔ Ad' e x u) (e : ∀ t, pr (a t) = pr' (b t)) (h : ∀ t x u, p (a t) x (w u) = Prod.map id a <$> q t x u) (h' : ∀ t x u, p' (b t) x u = Prod.map f b <$> q t x u)
    (A : AdaptiveAdversary (X × W') Y' O) : ∀ l t, (A.recast (Prod.map id w) f).interact Ad pr p l (a t) = A.interact Ad' pr' p' l (b t) := by
  induction A with
  | done => exact fun _ _ => rfl
  | query i n ih => exact fun l t => by simp only [AdaptiveAdversary.recast, AdaptiveAdversary.interact, e, ih]
  | sample i n ih => exact fun l t => by simp only [AdaptiveAdversary.recast, AdaptiveAdversary.interact, ih]
  | send x n ih =>
    intro l t; obtain ⟨x, u⟩ := x
    simp only [AdaptiveAdversary.recast, AdaptiveAdversary.interact, Prod.map_apply, id, ad, h, h', bind_map_left]
    split; exacts [bind_congr fun (y, t) => ih .., rfl]
/-- Submissions that fail a test are answered with no and aren't sent. -/
def AdaptiveAdversary.guarded {M' : Type} (ok : M → Prop) (m : M → M') : AdaptiveAdversary M Bool O → AdaptiveAdversary M' Bool O
  | .done o => .done o
  | .query i n => .query i fun a => (n a).guarded ok m
  | .sample b n => .sample b fun a => (n a).guarded ok m
  | .send x n => if ok x then .send (m x) fun a => (n a).guarded ok m else (n false).guarded ok m
theorem AdaptiveAdversary.bound_more {A : AdaptiveAdversary M R O} : ∀ {t k k'}, k ≤ k' → A.Bound t k → A.Bound t k' := by
  induction A with
  | done => exact fun _ => id
  | query _ _ ih => exact fun le h => ⟨h.1, fun a => ih a le (h.2 a)⟩
  | sample _ _ ih => exact fun le h a => ih a le (h a)
  | send _ _ ih => exact fun le h => ⟨h.1.trans_le le, fun a => ih _ (by omega) (h.2 _)⟩
theorem AdaptiveAdversary.guarded_bound {M' : Type} {ok} {m : M → M'} {A : AdaptiveAdversary M Bool O} : ∀ {t k}, A.Bound t k → (A.guarded ok m).Bound t k := by
  induction A with
  | done => exact id
  | query _ _ ih => exact fun h => ⟨h.1, fun a => ih a (h.2 a)⟩
  | sample _ _ ih => exact fun h a => ih a (h a)
  | send _ _ ih => intro t k h; unfold guarded; split; exacts [⟨h.1, fun a => ih _ (h.2 _)⟩, bound_more (Nat.sub_le ..) (ih _ (h.2 _))]
theorem AdaptiveAdversary.guarded_submissions {M' : Type} {ok} {m : M → M'} {v : M → DeterministicAlgorithm Bool} {v'} (e : ∀ x, v x = if ok x then v' (m x) else pure false) (A : AdaptiveAdversary M Bool O) :
    (A.guarded ok m).submissions v' = (fun l => (l.filter fun y => ok y.1).map (Prod.map m id)) <$> A.submissions v := by
  induction A with
  | done => rfl
  | query _ _ ih => simp only [guarded, submissions, map_bind, ih]
  | sample _ _ ih => simp only [guarded, submissions, map_bind, ih]
  | send x _ ih =>
    by_cases h : ok x
    · simp only [guarded, submissions, map_bind, ih, e, h, if_true, bind_map_left, map_pure, List.filter_cons, decide_true, List.map_cons, Prod.map_apply, id]
    · simp only [guarded, submissions, e, h, if_false, ih]
      show _ = _ <$> (_ >>= _)
      simp only [map_bind, map_pure, List.filter_cons, h, decide_false]; rfl
theorem AdaptiveAdversary.recast_submissions {M' : Type} {m : M → M'} (v : M' → DeterministicAlgorithm R) (A : AdaptiveAdversary M R O) :
    (A.recast m id).submissions v = List.map (Prod.map m id) <$> A.submissions (v ∘ m) := by
  induction A with
  | done => rfl
  | query _ _ ih => simp only [recast, submissions, map_bind, ih]
  | sample _ _ ih => simp only [recast, submissions, map_bind, ih]
  | send x _ ih => simp only [recast, submissions, map_bind, ih, id, bind_map_left, map_pure, List.map_cons, Prod.map_apply, Function.comp]
namespace Sim
variable {Z : StatefulProver K P X Y} {Z' : StatefulProver K P' X Y'} (c : Sim Z Z') {index : DeterministicAlgorithm K}
include c
theorem zk_new {S ζ} (h : Z.IsZeroKnowledge index S ζ) : Z'.IsZeroKnowledge index (S.recast c.fP c.fY) ζ := fun t t' k A => by
  refine le_of_eq_of_le ?_ (h t t' k ⟨A.State, fun k => ⟨Prod.map c.s id <$> (A.firstStage k).1, Proofs.bound_map' _ (A.firstStage k).2⟩,
    fun st p => ⟨(A.secondStage st (c.fP p)).1.recast (Prod.map id c.w) c.fY, AdaptiveAdversary.recast_bound (A.secondStage st (c.fP p)).2⟩⟩)
  congr 2
  · simp only [StatefulProver.realGame, afterIndexer, bind_assoc, pure_bind, bind_map_left, Prod.map_apply, id]
    refine bind_congr fun k => bind_congr fun (x, st) => ?_
    simp only [Prod.map_fst, Prod.map_snd, id, c.start, bind_map_left, c.hP]
    refine bind_congr fun (p, own) => Eq.symm ?_
    exact interact_recast c.σ id c.w c.fY (fun t x u => Prod.map c.gY id <$> Z'.prove k t x u) (c.admits x) (fun _ => rfl)
      (fun t x u => by rw [c.prove, Functor.map_map]; rfl) (fun t x u => by rw [Functor.map_map]; exact (id_map _).symm.trans (congrArg (· <$> _) (funext fun (y, _) => by simp [c.hY]))) ..
  · simp only [afterIndexer, bind_assoc, pure_bind, bind_map_left, StatefulSimulator.recast]
    refine bind_congr fun k => bind_congr fun (x, st) => bind_congr fun (p, own) => Eq.symm ?_
    exact interact_recast id id c.w c.fY (fun t x _ => S.simulateProof t x) (c.admits x) (fun _ => rfl) (fun _ _ _ => (id_map _).symm) (fun _ _ _ => rfl) ..
theorem zk_old {S ζ} (h : Z'.IsZeroKnowledge index S ζ) : Z.IsZeroKnowledge index (S.recast c.gP c.gY) ζ := fun t t' k A => by
  refine le_of_eq_of_le ?_ (h t t' k ⟨A.State, fun k => ⟨Prod.map c.s.symm id <$> (A.firstStage k).1, Proofs.bound_map' _ (A.firstStage k).2⟩,
    fun st p => ⟨(A.secondStage st (c.gP p)).1.recast (Prod.map id c.w.symm) c.gY, AdaptiveAdversary.recast_bound (A.secondStage st (c.gP p)).2⟩⟩)
  have ad x e y u : Z'.Admits (c.s.symm x) e y (c.w.symm u) ↔ Z.Admits x e y u := by rw [← c.admits]; simp
  congr 2
  · simp only [StatefulProver.realGame, afterIndexer, bind_assoc, pure_bind, bind_map_left, Prod.map_apply, id]
    refine bind_congr fun k => bind_congr fun (x, st) => ?_
    have := c.start k (c.s.symm x); rw [Equiv.apply_symm_apply] at this
    simp only [Prod.map_fst, Prod.map_snd, id, this, bind_map_left]
    refine bind_congr fun (p, own) => Eq.symm ?_
    exact interact_recast id c.σ c.w.symm c.gY (fun t x u => Z'.prove k t x (c.w.symm u)) (ad x) (fun _ => rfl)
      (fun t x u => (id_map _).symm) (fun t x u => by rw [← c.prove, Equiv.apply_symm_apply]) ..
  · simp only [afterIndexer, bind_assoc, pure_bind, bind_map_left, StatefulSimulator.recast]
    refine bind_congr fun k => bind_congr fun (x, st) => bind_congr fun (p, own) => Eq.symm ?_
    exact interact_recast id id c.w.symm c.gY (fun t x _ => S.simulateProof t x) (ad x) (fun _ => rfl) (fun _ _ _ => (id_map _).symm) (fun _ _ _ => rfl) ..
theorem reaches_old {h k x p l st} (r : Z'.Reaches h k x p l st) : Z.Reaches h k (c.s x) (c.gP p) (l.map (Prod.map id c.gY)) (c.σ st) := by
  induction r with
  | start st m => exact .start _ (by rw [c.start, RandomizedAlgorithm.run_map, PMF.mem_support_map_iff]; exact ⟨_, m, rfl⟩)
  | step e st y u π nx _ ad m ih =>
    rw [List.map_append]
    exact .step _ _ y (c.w u) _ _ ih (by rw [List.map_map]; exact (c.admits ..).2 ad) (by rw [c.prove, RandomizedAlgorithm.run_map, PMF.mem_support_map_iff]; exact ⟨_, m, rfl⟩)
theorem reaches_new {h k x p l st} (r : Z.Reaches h k (c.s x) p l st) : ∃ p' l' st', Z'.Reaches h k x p' l' st' ∧ p = c.gP p' ∧ l = l'.map (Prod.map id c.gY) ∧ st = c.σ st' := by
  induction r with
  | start st m => rw [c.start, RandomizedAlgorithm.run_map, PMF.mem_support_map_iff] at m; obtain ⟨⟨p', st'⟩, m, ⟨⟩⟩ := m; exact ⟨_, [], _, .start _ m, rfl, rfl, rfl⟩
  | step e st y u π nx _ ad m ih =>
    obtain ⟨p', l', st', r, rfl, rfl, rfl⟩ := ih
    obtain ⟨u, rfl⟩ := c.w.surjective u
    rw [c.prove, RandomizedAlgorithm.run_map, PMF.mem_support_map_iff] at m; obtain ⟨⟨π', nx'⟩, m, ⟨⟩⟩ := m
    rw [List.map_map] at ad
    exact ⟨_, _, _, .step _ _ y u _ _ r ((c.admits ..).1 ad) m, rfl, by rw [List.map_append]; rfl, rfl⟩
/-- The runs of Z are those of Z', recast. -/
theorem runs {h k x p l} : (p, l) ∈ Z.possibleRuns h k (c.s x) ↔ ∃ p' l', (p', l') ∈ Z'.possibleRuns h k x ∧ p = c.gP p' ∧ l = l'.map (Prod.map id c.gY) :=
  ⟨fun ⟨_, r⟩ => let ⟨_, _, _, r, a, b, _⟩ := c.reaches_new r; ⟨_, _, ⟨_, r⟩, a, b⟩, fun ⟨_, _, ⟨_, r⟩, a, b⟩ => a ▸ b ▸ ⟨_, c.reaches_old r⟩⟩
theorem bound_new {a b} (h : Z.QueryBound a b) : Z'.QueryBound a b :=
  ⟨fun k x => Proofs.bound_unmap' _ (c.start k x ▸ h.1 k _), fun k st x u => Proofs.bound_unmap' _ (c.prove k st x u ▸ h.2 k _ x _)⟩
/-- States that Z' doesn't have have to behave like some that it has. -/
theorem bound_old {a b} (like : ∀ k st x u, ∃ st', discard (Z.prove k st x u) = discard (Z.prove k (c.σ st') x u)) (h : Z'.QueryBound a b) : Z.QueryBound a b :=
  ⟨fun k x => by obtain ⟨x, rfl⟩ := c.s.surjective x; rw [c.start]; exact Proofs.bound_map' _ (h.1 k x), fun k st x u => by
    obtain ⟨st', e⟩ := like k st x u; obtain ⟨u, rfl⟩ := c.w.surjective u
    refine Proofs.bound_unmap' (fun _ => ()) (?_ : RandomizedAlgorithm.QueryBound (discard _) _)
    rw [e, c.prove]; exact Proofs.bound_map' _ (Proofs.bound_map' _ (h.2 ..))⟩
end Sim
end Statements.Surface
