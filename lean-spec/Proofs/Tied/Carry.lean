-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.StaggeredInstallations
import Proofs.Tied.Lifted

/-! Making services, masters and ties when they are first needed gives the same views as making all at the start. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Tied
open Statements Proofs.Wrapper Function
open Proofs.Staggered (placed placed_cases inOrder_first)

section
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
/-- Each coordinate can be drawn first. -/
def Firsts (D : PMF (∀ i, β i)) (f : ∀ i, PMF (β i)) : Prop :=
  ∀ i (γ : Type) (k : (∀ i, β i) → PMF γ), D.bind k = (f i).bind fun y => D.bind fun g => k (update g i y)
def merge (begun : ∀ i, Option (β i)) (g : ∀ i, β i) (i) : β i := (begun i).getD (g i)

theorem Firsts.first {D} {f : ∀ i, RandomizedAlgorithm (β i)} {h} (F : Firsts D fun i => (f i).run h) (begun : ∀ i, Option (β i)) (i) {γ : Type} (k : (∀ i, β i) → PMF γ) :
    (D.bind fun g => k (merge begun g)) = (((begun i).elim (f i) pure).run h).bind fun y => D.bind fun g => k (merge (update begun i (some y)) g) := by
  cases e : begun i
  · rw [F i]
    refine congrArg _ (funext fun y => congrArg _ (funext fun g => congrArg k (funext fun j => ?_)))
    obtain rfl | ne := eq_or_ne j i <;> simp [merge, *]
  · rw [Option.elim, RandomizedAlgorithm.run_pure, PMF.pure_bind, ← e, update_eq_self]
theorem merge_self (begun : ∀ i, Option (β i)) (i y g) : merge (update begun i (some y)) g i = y := by simp [merge]
end

theorem firsts_inOrder {n} {β : Fin n → Type} (f : ∀ i, RandomizedAlgorithm (β i)) (h) : Firsts ((inOrder f).run h) fun i => (f i).run h :=
  fun i _ k => by convert inOrder_first h f i k

theorem Firsts.sum {m n} {β : Fin m ⊕ Fin n → Type} {f : ∀ i, PMF (β i)} {A B} (a : Firsts A fun i => f (.inl i)) (b : Firsts B fun i => f (.inr i)) :
    Firsts (A.bind fun x => B.map fun y => Sum.rec x y) f := by
  rintro (i | i) γ k <;> simp only [PMF.bind_bind, PMF.bind_map]
  · rw [a i]
    refine congrArg _ (funext fun y => congrArg _ (funext fun g => congrArg _ (funext fun g' => congrArg k (funext fun j => ?_))))
    rcases j with j | j
    · obtain rfl | ne := eq_or_ne j i <;> simp [*]
    · simp
  · refine Eq.trans (congrArg _ (funext fun x => b i _ _)) ((PMF.bind_comm ..).trans ?_)
    refine congrArg _ (funext fun y => congrArg _ (funext fun g => congrArg _ (funext fun g' => congrArg k (funext fun j => ?_))))
    rcases j with j | j
    · simp
    · obtain rfl | ne := eq_or_ne j i <;> simp [*]

variable {ι α Q : Type} [DecidableEq ι] {P : ι → HolographicProtocol} {masters ties : ℕ} (Z : ∀ i, Service (P i).interface.withRenewals)
  (draw : RandomizedAlgorithm (α × Q)) (start : α → ∀ i, RandomizedAlgorithm (Commitment × ProofStrings × (Z i).State))
  (release : Fin masters → RandomizedAlgorithm (CommitOutput × RandomTape)) (batchProverOf : Fin ties → ι) (masterOf : Fin ties → Fin masters)
  (prove : ∀ e, (Z (batchProverOf e)).State → CommitOutput × RandomTape → RandomizedAlgorithm EqualityProof)

variable (P Q) in
abbrev lens : Lens := ⟨(jointInterface P).also (((Fin masters → Commitment) × (Fin ties → EqualityProof)) × Q), ι ⊕ Fin ties, Commitment × ProofStrings ⊕ Commitment × EqualityProof, Q,
  fun pub => Sum.map pub.1 fun e => (pub.2.1.1 (masterOf e), pub.2.1.2 e), (·.2.2), none⟩

abbrev Begun := ∀ i, Commitment × ProofStrings × (Z i).State
abbrev Made := (∀ i, Option (Commitment × ProofStrings × (Z i).State)) × (Fin masters → Option (CommitOutput × RandomTape)) × (Fin ties → Option EqualityProof)

/-- The services together, from any start. -/
abbrev eager (st : RandomizedAlgorithm (Begun Z)) (first : RandomizedAlgorithm (Commitment × (lens Q P masterOf).inner.Published × (∀ i, (Z i).State) × List ι)) : Service (lens Q P masterOf).inner :=
  { Service.together Z st with start := first }

variable (h : Hash) (D : PMF (Begun Z))
/-- All that is missing is made. -/
def fill {γ : Type} (s : Made (masters := masters) (ties := ties) Z) (k : Begun Z → (Fin masters → CommitOutput × RandomTape) → (Fin ties → EqualityProof) → PMF γ) : PMF γ :=
  D.bind fun g => ((inOrder release).run h).bind fun m => ((inOrder fun e => prove e (merge s.1 g _).2.2 (merge s.2.1 m (masterOf e))).run h).bind fun p =>
    k (merge s.1 g) (merge s.2.1 m) (merge s.2.2 p)

def stateOf (q : Q) (latest : ∀ i, Option (Z i).State) (turns : List (Option ι)) (g : Begun Z) (m : Fin masters → CommitOutput × RandomTape) (p : Fin ties → EqualityProof) :
    (lens Q P masterOf).inner.Published × List Bool × (∀ i, (Z i).State) × List ι :=
  ((fun i => ((g i).1, (g i).2.1), (fun j => (m j).1.commitment, p), q), turns.map (·.isSome), fun i => (latest i).getD (g i).2.2, turns.filterMap id)

local notation "fill'" => fill Z release batchProverOf masterOf prove h D
variable {Z start release batchProverOf masterOf prove h D} {γ : Type} {a : α}

theorem fill_const (s) (x : PMF γ) : fill' s (fun _ _ _ => x) = x := by simp only [fill, PMF.bind_const]
theorem fill_comm {δ : Type} (s) (x : PMF δ) (k : δ → _ → _ → _ → PMF γ) : (x.bind fun y => fill' s (k y)) = fill' s fun g m p => x.bind fun y => k y g m p :=
  (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => PMF.bind_comm ..))))
theorem fill_congr {s} {k k' : _ → _ → _ → PMF γ} (e : ∀ g m p, k (merge s.1 g) (merge s.2.1 m) (merge s.2.2 p) = k' (merge s.1 g) (merge s.2.1 m) (merge s.2.2 p)) : fill' s k = fill' s k' := by
  simp only [fill, e]

variable (F : Firsts D fun i => (start a i).run h)
include F
theorem fill_service (b r p i) (k : _ → _ → _ → PMF γ) : fill' (b, r, p) k = (((b i).elim (start a i) pure).run h).bind fun y => fill' (update b i (some y), r, p) k :=
  F.first b i fun g => ((inOrder release).run h).bind fun m => ((inOrder fun e => prove e (g _).2.2 (merge r m (masterOf e))).run h).bind fun x => k g (merge r m) (merge p x)
omit F
theorem fill_master (b r p j) (k : _ → _ → _ → PMF γ) : fill' (b, r, p) k = (((r j).elim (release j) pure).run h).bind fun y => fill' (b, update r j (some y), p) k :=
  Eq.trans (congrArg D.bind (funext fun g => (firsts_inOrder release h).first r j fun m =>
    ((inOrder fun e => prove e (merge b g _).2.2 (m (masterOf e))).run h).bind fun x => k (merge b g) m (merge p x))) (PMF.bind_comm ..)
theorem fill_tie (b r p e y x) (k : _ → _ → _ → PMF γ) : let b := update b (batchProverOf e) (some y); let r := update r (masterOf e) (some x)
    fill' (b, r, p) k = (((p e).elim (prove e y.2.2 x) pure).run h).bind fun z => fill' (b, r, update p e (some z)) k := by
  intro b' r'
  refine Eq.trans (congrArg D.bind (funext fun g => Eq.trans (congrArg (PMF.bind _) (funext fun m => ?_)) (PMF.bind_comm ..))) (PMF.bind_comm ..)
  refine ((firsts_inOrder _ h).first p e _).trans ?_
  simp only [b', r', merge_self]

include F
theorem lazy_steps (st first q) (sched : ServiceView (lens Q P masterOf).outer → Option (Batch (lens Q P masterOf).outer.Mode)) (empty : ∀ u i l, sched u = some ⟨.inr i, l⟩ → l = [])
    (adv : Adversary (lens Q P masterOf).outer) : ∀ n u (s : Made Z) (latest : ∀ i, Option (Z i).State) turns, (∀ i, some i ∈ turns → (latest i).isSome) →
    (atHash (I := (lens Q P masterOf).outer) (Service.staggeredWithTies Z draw start release batchProverOf masterOf prove) h).steps sched adv n u (a, s, latest, turns) =
      fill' s fun g m p => (lifted (atHash (eager Z masterOf st first) h)).steps sched adv n u (stateOf Z masterOf q latest turns g m p) := by
  have keeps {latest : ∀ i, Option (Z i).State} {turns turns' : List (Option ι)} {i y}
      (inv : ∀ i, some i ∈ turns → (latest i).isSome) (k : ∀ j ≠ i, some j ∈ turns' → some j ∈ turns) (j) (m : some j ∈ turns') : (update latest i (some y) j).isSome := by
    obtain rfl | e := eq_or_ne j i
    · simp
    · rw [update_of_ne e]; exact inv j (k j e m)
  have set (latest : ∀ i, Option (Z i).State) (g : Begun Z) (i z) : (fun j => (update latest i (some z) j).getD (g j).2.2) = update (fun j => (latest j).getD (g j).2.2) i z :=
    funext fun j => by obtain rfl | e := eq_or_ne j i <;> simp [*]
  induction adv with
  | stop => intros; simp only [World.steps, fill_const]
  | query i next ih =>
    intro m u s latest turns inv
    simp only [World.steps, bind_is, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ _ _ _ _ inv
  | sample b next ih =>
    intro m u s latest turns inv
    simp only [World.steps, bind_is]
    exact Eq.trans (congrArg _ (funext fun x => ih _ _ _ _ _ _ inv)) (fill_comm ..)
  | nextBatch next ih =>
    rintro (_ | n) u ⟨b, r, p⟩ latest turns inv <;> simp only [World.steps, fill_const]
    rcases e : sched u with _ | ⟨⟨i, mode⟩ | i | t, members⟩
    · simp only [fill_const]
    · rw [fill_service F _ _ _ i]
      simp only [bind_is, Sum.elim_inl, PMF.bind_map]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun y => ?_)
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine Eq.trans (congrArg _ (funext fun z => (PMF.pure_bind ..).trans (ih _ _ _ _ _ _ (keeps inv fun j ne m => by simpa [ne] using m)))) ?_
      refine (fill_comm ..).trans (fill_congr fun g m x => ?_)
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      simp only [stateOf, merge_self, set, List.map_append, List.filterMap_append]
      exact congrArg _ (funext fun z => .symm ((PMF.pure_bind ..).trans rfl))
    · obtain rfl := empty _ _ _ e
      rw [fill_service F _ _ _ i]
      simp only [bind_is, Sum.elim_inr, PMF.bind_map, PMF.pure_bind]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun y => (PMF.pure_bind ..).trans ((ih _ _ _ _ _ _ fun j m => inv j (by simpa using m)).trans (fill_congr fun g m x => ?_)))
      simp [stateOf, asked, merge_self]
    · obtain rfl := empty _ _ _ e
      rw [fill_service F _ _ _ (batchProverOf t)]
      simp only [bind_is, Sum.elim_inr, PMF.bind_map, PMF.pure_bind]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun y => ?_)
      rw [fill_master _ _ _ (masterOf t)]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun x => ?_)
      rw [fill_tie]
      erw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
      refine congrArg _ (funext fun z => (PMF.pure_bind ..).trans ((ih _ _ _ _ _ _ fun j m => inv j (by simpa using m)).trans (fill_congr fun g m x => ?_)))
      simp [stateOf, asked, merge_self]
  | ask k what next ih =>
    intro n u s latest turns inv
    simp only [World.steps, bind_is]
    obtain ⟨e, p⟩ | ⟨i, j, e, p, at', before⟩ := placed_cases turns k
    · have real : ((Service.staggeredWithTies Z draw start release batchProverOf masterOf prove).ask (a, s, latest, turns) k what).run h = PMF.pure (none, a, s, latest, turns) := by
        obtain e | e := e <;> simp only [Service.staggeredWithTies, e] <;> rfl
      simp only [real, stateOf, p, Option.elim, PMF.pure_bind]
      exact ih _ _ _ _ _ _ inv
    obtain ⟨y, made⟩ := Option.isSome_iff_exists.1 (inv i (List.mem_of_getElem? e))
    have count : ((turns.take k).filterMap id).count i = (turns.take k).count (some i) := by
      induction turns.take k with
      | nil => rfl
      | cons x l ih => cases x <;> simp_all [List.count_cons]
    have real : ((Service.staggeredWithTies Z draw start release batchProverOf masterOf prove).ask (a, s, latest, turns) k what).run h = (((Z i).ask y ((turns.take k).count (some i)) what).run h).map
        fun z => (z.1, a, s, update latest i (some z.2), turns) := by
      simp only [Service.staggeredWithTies, e, made]
      exact RandomizedAlgorithm.run_bind ..
    have inner (g m x) : ((eager Z masterOf st first).ask (stateOf Z masterOf q latest turns g m x).2.2 j what).run h = (((Z i).ask y ((turns.take k).count (some i)) what).run h).map
          fun z => (z.1, (stateOf Z masterOf q (update latest i (some z.2)) turns g m x).2.2) := by
      simp only [eager, Service.together, stateOf, at', before, count, made, set, Option.getD_some]
      exact RandomizedAlgorithm.run_bind ..
    have p' g m x : placed (stateOf Z masterOf q latest turns g m x).2.1 k = some j := p
    simp only [real, p', Option.elim, inner, PMF.bind_map]
    exact Eq.trans (congrArg _ (funext fun z => ih _ _ _ _ _ _ (keeps inv fun _ _ => id))) (fill_comm ..)

omit F
theorem real_eq {st first limits} {D : Hash → α → PMF (Begun Z)} (F : ∀ h a, Firsts (D h a) fun i => (start a i).run h)
    (now : ∀ h, RandomizedAlgorithm.run h first = (draw.run h).bind fun x => fill Z release batchProverOf masterOf prove h (D h x.1) (fun _ => none, fun _ => none, fun _ => none) fun g m p =>
      let s := stateOf Z masterOf x.2 (fun _ => none) [] g m p; PMF.pure (fun _ => false, s.1, s.2.2))
    (run : Run (lens Q P masterOf).outer (limitsOf limits)) (h : Hash) :
    ((Service.world (I := (lens Q P masterOf).outer) (Service.staggeredWithTies Z draw start release batchProverOf masterOf prove)).experiment run.scheduler run.adversary run.batchCount).run h =
      (lifted (atHash (eager Z masterOf st first) h)).experiment run.scheduler run.adversary run.batchCount := by
  have lazy : (Service.staggeredWithTies Z draw start release batchProverOf masterOf prove).start.run h = (draw.run h).map fun a =>
      (fun _ => false, a.2, a.1, (fun _ => none, fun _ => none, fun _ => none), fun _ => none, []) := RandomizedAlgorithm.run_bind ..
  rw [run_experiment]
  simp only [World.experiment, bind_is, lazy, now, PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  refine (lazy_steps draw (F h a.1) st first a.2 run.scheduler (fun u i l e => List.map_eq_nil_iff.1 (run.fits u _ e)) _ _ _ _ _ [] fun _ m => (List.not_mem_nil m).elim).trans ?_
  simp only [fill, PMF.bind_bind, PMF.pure_bind]
  rfl

end Proofs.Tied
