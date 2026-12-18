-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Weakest preconditions on twins, in every layer of states. -/
import Direct.Transcript
import Direct.Luck
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
noncomputable section
open scoped Classical ENNReal
namespace Readable.Direct
open KL FlashProve.Iop.Proof

/-- A monad of twins with all its states: State for V, and σ × S for a layer σ over S. -/
class Layer (M : Type → Type) (S : outParam Type) [Monad M] where
  run : ∀ {β}, M β → (β → S → Tree) → S → Tree
  run_pure : ∀ {β} (b : β) k, run (pure b) k = k b
  run_bind : ∀ {α β} (m : M α) (f : α → M β) k, run (m >>= f) k = run m fun a => run (f a) k
open Layer
instance : Layer V State := ⟨id, fun _ _ => rfl, fun _ _ _ => rfl⟩
variable {M : Type → Type} {S α β σ : Type} [Monad M] [Layer M S] {s : S}
instance : Layer (StateT σ M) (σ × S) where
  run m k s := run (m s.1) (fun p s' => k p.1 (p.2, s')) s.2
  run_pure b k := funext fun s => congrFun (run_pure (b, s.1) _) s.2
  run_bind m f k := funext fun s => congrFun (run_bind (m s.1) _ _) s.2

/-- What is asked of trees. Lemmas under «variable [Judge]» serve soundness and completeness; without it, the judge is Sound. -/
class Judge where
  Goal : Type
  holds : Goal → Tree → Prop
  fail : ∀ {g}, holds g .fail
  any : ∀ {g next}, (∀ x, holds g (next x)) → holds g (.any next)
  toss : ∀ {g next}, holds g next → holds g (.toss next)
  strings : ∀ {g n risk next}, (∀ x, holds g (next x)) → holds g (.strings n risk next)
  given : ∀ {g fact next}, (∀ x, fact x → holds g (next x)) → holds g (.given fact next)
instance (priority := low) strict [Setting] : Judge where
  Goal := _
  holds := Tree.Sound
  fail := rfl
  any h := ENNReal.iSup_eq_zero.2 h
  toss h := if_pos h
  given h := ENNReal.iSup_eq_zero.2 fun x => ENNReal.iSup_eq_zero.2 (h x)
  strings h := tsub_eq_zero_of_le (((mean_le fun _ => (h _).le).trans (mean_fixed ..).le).trans zero_le)
section
variable [Judge]
/-- Against every prover, m ends in Q if its checks pass, but for the risks. -/
def wp (m : M β) (s : S) (Q : β → S → Prop) : Prop :=
  ∀ goal k, (∀ b s', Q b s' → Judge.holds goal (k b s')) → Judge.holds goal (run m k s)
abbrev wpS (m : StateT σ M β) (x : σ) (s : S) (Q : β → σ → S → Prop) : Prop := wp m (x, s) fun b p => Q b p.1 p.2
theorem wp_mono {m : M β} {Q Q'} (h : wp m s Q) (g : ∀ b s', Q b s' → Q' b s') : wp m s Q' := fun goal k a => h goal k fun b s' q => a b s' (g b s' q)
theorem wp_pure {b : β} {Q} (h : Q b s) : wp (pure b : M β) s Q := fun _ _ a => run_pure (M := M) b _ ▸ a _ _ h
theorem wp_bind {m : M α} {f : α → M β} {Q} (h : wp m s fun a s' => wp (f a) s' Q) : wp (m >>= f) s Q :=
  fun goal k a => run_bind m f k ▸ h goal _ fun _ _ q => q goal k a
/-- A lemma on m, and what follows. -/
theorem wp_then {m : M α} {f : α → M β} {P Q} (h : wp m s P) (g : ∀ a s', P a s' → wp (f a) s' Q) : wp (m >>= f) s Q := wp_bind (wp_mono h g)
theorem wp_ite {c} [Decidable c] {m m' : M β} {Q} (h : c → wp m s Q) (g : ¬ c → wp m' s Q) : wp (if c then m else m') s Q := by split <;> simp [*]
theorem wp_elim {o : Option α} {m : M β} {f Q} (h : o = none → wp m s Q) (g : ∀ a, o = some a → wp (f a) s Q) : wp (o.elim m f) s Q := by
  cases o; exacts [h rfl, g _ rfl]
theorem wp_listCases {l : List α} {m : M β} {f Q} (h : l = [] → wp m s Q) (g : ∀ a t, l = a :: t → wp (f a t) s Q) :
    wp (List.casesOn l m f : M β) s Q := by cases l; exacts [h rfl, g _ _ rfl]
theorem wp_listRec {l : List α} {m : M β} {f : α → List α → M β} {Q} (h : l = [] → wp m s Q) (g : ∀ a t, l = a :: t → wp (f a t) s Q) :
    wp (List.rec (motive := fun _ => M β) m (fun a t _ => f a t) l) s Q := wp_listCases h g
theorem wp_getDM {o : Option β} {m : M β} {Q} (h : o = none → wp m s Q) (g : ∀ a, o = some a → Q a s) : wp (o.getDM m) s Q := by
  cases o; exacts [h rfl, wp_pure (g _ rfl)]
section
variable {x : σ} {Q : β → σ × S → Prop}
theorem wp_state {m : StateT σ M β} : wp m (x, s) Q ↔ wp (m x) s fun p s' => Q p.1 (p.2, s') :=
  ⟨fun h goal k a => h goal (fun b p => k (b, p.1) p.2) fun b p q => a (b, p.1) p.2 q, fun h goal k a => h goal _ fun _ _ q => a _ _ q⟩
theorem wp_lift {m : M β} (h : wp m s fun b s' => Q b (x, s')) : wp (StateT.lift m) (x, s) Q := wp_state.2 (wp_then h fun _ _ q => wp_pure q)
theorem wp_get {Q} (h : Q x (x, s)) : wp (StateT.get : StateT σ M σ) (x, s) Q := wp_state.2 (wp_pure h)
theorem wp_set {y Q} (h : Q () (y, s)) : wp (StateT.set y : StateT σ M PUnit) (x, s) Q := wp_state.2 (wp_pure h)
theorem wp_modifyGet {f : σ → β × σ} (h : Q (f x).1 ((f x).2, s)) : wp (StateT.modifyGet f : StateT σ M β) (x, s) Q := wp_state.2 (wp_pure h)
theorem wp_run {m : StateT σ M β} {Q} (h : wp m (x, s) fun b p => Q (b, p.1) p.2) : wp (m.run x) s Q := wp_state.1 h
end
variable [LawfulMonad M] {l : List α}
theorem wp_map {m : M α} {f : α → β} {Q} (h : wp m s fun a => Q (f a)) : wp (f <$> m) s Q := by
  rw [← bind_pure_comp]; exact wp_then h fun _ _ => wp_pure
theorem wp_run' {m : StateT σ M β} {x Q} (h : wp m (x, s) fun b p => Q b p.2) : wp (m.run' x) s Q := wp_map (wp_state.1 h)
theorem wp_optionMapM {o : Option α} {f : α → M β} {Q} (h : o = none → Q none s) (g : ∀ a, o = some a → wp (f a) s fun b => Q (some b)) :
    wp (o.mapM f) s Q := by cases o; exacts [wp_pure (h rfl), wp_map (g _ rfl)]
theorem wp_forIn {b : β} {f : α → β → M (ForInStep β)} {Q} (I : List α → β → S → Prop) (start : I [] b s)
    (step : ∀ done a rest b s, l = done ++ a :: rest → I done b s → wp (f a b) s fun
      | .yield b => I (done ++ [a]) b | .done b => Q b) (fin : ∀ b s, I l b s → Q b s) : wp (forIn l b f) s Q := by
  suffices ∀ rest done b s, l = done ++ rest → I done b s → wp (forIn rest b f) s Q from this l [] b s rfl start
  intro rest; induction rest with
  | nil => exact fun done b s e h => wp_pure (fin b s (by simpa [e] using h))
  | cons a rest ih =>
    intro done b s e h; rw [List.forIn_cons]
    exact wp_then (step _ _ _ _ _ e h) fun r s' q => by cases r; exacts [wp_pure q, ih _ _ _ (by simp [e]) q]
theorem wp_foldlM {b : β} {f : β → α → M β} (I : List α → β → S → Prop) (start : I [] b s)
    (step : ∀ done a rest b s, l = done ++ a :: rest → I done b s → wp (f b a) s (I (done ++ [a]))) : wp (l.foldlM f b) s (I l) := by
  suffices ∀ rest done b s, l = done ++ rest → I done b s → wp (rest.foldlM f b) s (I l) from this l [] b s rfl start
  intro rest; induction rest with
  | nil => exact fun done b s e h => wp_pure (by simpa [e] using h)
  | cons a rest ih => exact fun done b s e h => wp_then (step _ _ _ _ _ e h) fun r s' => ih _ _ _ (by simp [e])
/-- Any loop that gathers a list. -/
theorem wp_gather {γ} {f : α → M γ} {loop : List α → M (List β)} (g : γ → List β) (nil : loop [] = pure [])
    (cons : ∀ a l, loop (a :: l) = f a >>= fun c => (g c ++ ·) <$> loop l) (I : List α → List β → S → Prop) (start : I [] [] s)
    (step : ∀ done a rest bs s, l = done ++ a :: rest → I done bs s → wp (f a) s fun c => I (done ++ [a]) (bs ++ g c)) : wp (loop l) s (I l) := by
  suffices ∀ rest done bs s, l = done ++ rest → I done bs s → wp (loop rest) s fun cs => I l (bs ++ cs) from this l [] [] s rfl start
  intro rest; induction rest with
  | nil => exact fun done b s e h => nil ▸ wp_pure (by simpa [e] using h)
  | cons a rest ih =>
    intro done b s e h; rw [cons]
    exact wp_then (step _ _ _ _ _ e h) fun r s' q => wp_map (by simpa using ih (done ++ [a]) _ _ (by simp [e]) q)
theorem wp_mapM {f : α → M β} (I : List α → List β → S → Prop) (start : I [] [] s)
    (step : ∀ done a rest bs s, l = done ++ a :: rest → I done bs s → wp (f a) s fun b => I (done ++ [a]) (bs ++ [b])) :
    wp (l.mapM f) s (I l) := wp_gather (loop := (·.mapM f)) ([·]) (by simp) (by simp) I start step
theorem wp_flatMapM {f : α → M (List β)} (I : List α → List β → S → Prop) (start : I [] [] s)
    (step : ∀ done a rest bs s, l = done ++ a :: rest → I done bs s → wp (f a) s fun b => I (done ++ [a]) (bs ++ b)) :
    wp (l.flatMapM f) s (I l) := wp_gather (loop := (·.flatMapM f)) id (by simp) (by simp) I start step
theorem wp_filterMapM {f : α → M (Option β)} (I : List α → List β → S → Prop) (start : I [] [] s)
    (step : ∀ done a rest bs s, l = done ++ a :: rest → I done bs s → wp (f a) s fun b => I (done ++ [a]) (bs ++ b.toList)) :
    wp (l.filterMapM f) s (I l) := wp_gather (loop := (·.filterMapM f)) Option.toList (by simp)
      (fun _ _ => by rw [List.filterMapM_cons]; exact bind_congr fun c => by cases c <;> simp) I start step
theorem wp_forM {f : α → M PUnit} (I : List α → S → Prop) (start : I [] s)
    (step : ∀ done a rest s, l = done ++ a :: rest → I done s → wp (f a) s fun _ => I (done ++ [a])) : wp (l.forM f) s fun _ => I l := by
  suffices ∀ rest done s, l = done ++ rest → I done s → wp (rest.forM f) s fun _ => I l from this l [] s rfl start
  intro rest; induction rest with
  | nil => exact fun done s e h => wp_pure (by simpa [e] using h)
  | cons a rest ih => exact fun done s e h => wp_then (step _ _ _ _ e h) fun r s' => ih _ _ (by simp [e])
/-- A loop without a variable and without break. -/
theorem wp_for {f : α → PUnit → M (ForInStep PUnit)} (I : List α → S → Prop) (start : I [] s)
    (step : ∀ done a rest s, l = done ++ a :: rest → I done s → wp (f a ⟨⟩) s fun r s' => r = .yield ⟨⟩ ∧ I (done ++ [a]) s') :
    wp (forIn l ⟨⟩ f) s fun _ => I l := wp_forIn (fun l _ => I l) start
  (fun _ _ _ _ _ e h => wp_mono (step _ _ _ _ e h) fun _ _ q => q.1 ▸ q.2) fun _ _ => id
/-- One relation for each entry, under an invariant. -/
theorem wp_mapM_each {f : α → M β} (I : S → Prop) (R : α → β → Prop) (start : I s)
    (step : ∀ a ∈ l, ∀ s, I s → wp (f a) s fun b s' => R a b ∧ I s') : wp (l.mapM f) s fun bs s' => List.Forall₂ R l bs ∧ I s' :=
  wp_mapM (fun l bs s => List.Forall₂ R l bs ∧ I s) ⟨.nil, start⟩ fun _ a _ _ _ e h =>
    wp_mono (step a (by simp [e]) _ h.2) fun _ _ q => ⟨List.rel_append h.1 (.cons q.1 .nil), q.2⟩
end

/-! ## Several runs of one toss -/
variable [Setting]
theorem Tree.loss_le (goal) (t : Tree) : t.loss goal ≤ 1 := by
  induction t generalizing goal <;> simp only [loss] <;> (try split) <;> first | assumption | exact le_rfl | exact zero_le | exact iSup_le ‹_› | skip
  all_goals first | (rename_i ih; exact tsub_le_self.trans ((mean_le fun _ => ih _ _).trans (mean_fixed ..).le)) | simp [*]
/-- Without a new toss, m reads runs of these lengths, and ends in R. -/
def Draws (m : M β) (s : S) (ns : List ℕ) (R : Raw → β → S → Prop) : Prop :=
  ∀ goal k (f : Raw → ℝ≥0∞), (∀ x b s', R x b s' → (k b s').loss goal ≤ f x) → (run m k s).loss goal ≤ meanOf ns f
def Raw.cons (x : ℕ → ℕ) (y : Raw) : Raw := fun l => l.casesOn x y
theorem meanOf_cons' (n ns) (f : Raw → ℝ≥0∞) : meanOf (n :: ns) f = meanOf [n] fun x => meanOf ns fun y => f (Raw.cons (x 0) y) :=
  (congrArg _ (funext fun x => congrArg f (funext fun l => by cases l <;> rfl))).trans (meanOf_cons n ns fun x y => f (Raw.cons x y))
variable {ns : List ℕ} {R : Raw → β → S → Prop}
theorem Draws.mono {m : M β} {R'} (h : Draws m s ns R) (g : ∀ x b s', R x b s' → R' x b s') : Draws m s ns R' :=
  fun goal k f a => h goal k f fun x b s' r => a x b s' (g x b s' r)
theorem draws_pure {b} (h : ∀ x, R x b s) : Draws (pure b : M β) s [] R := fun _ k _ a =>
  run_pure (M := M) b k ▸ (mean_fixed ..).ge.trans (mean_le fun _ => a _ _ _ (h _))
/-- A step that reads no run, and then the rest. -/
theorem draws_skip {m : M α} {g : α → M β} (h : Draws m s [] fun _ a s' => Draws (g a) s' ns R) : Draws (m >>= g) s ns R := fun goal k f a =>
  run_bind m g k ▸ (h goal _ (fun _ => meanOf ns f) fun _ _ _ r => r goal k f a).trans (meanOf_nil _).le
/-- A step that reads one run, and then the rest. -/
theorem draws_cons {n} {m : M α} {g : α → M β} (h : Draws m s [n] fun x a s' => Draws (g a) s' ns fun y => R (Raw.cons (x 0) y)) :
    Draws (m >>= g) s (n :: ns) R := fun goal k f a =>
  run_bind m g k ▸ meanOf_cons' n ns f ▸ h goal _ _ fun _ _ _ r => r goal k _ fun _ => a _
theorem draws_state {m : StateT σ M β} {x R} (h : Draws (m x) s ns fun y p s' => R y p.1 (p.2, s')) : Draws m (x, s) ns R :=
  fun goal k f a => h goal _ f fun _ _ _ => a _ _ _
theorem draws_lift {m : M β} {x : σ} {R} (h : Draws m s ns fun y b s' => R y b (x, s')) : Draws (StateT.lift m) (x, s) ns R :=
  fun goal k f a => by
    show (run (m >>= fun a => pure (a, x)) _ s).loss goal ≤ _
    simp only [run_bind, run_pure]; exact h goal _ f fun _ _ _ => a _ _ _
/-- m reads one run at this risk, and gives c. -/
def Pays (m : M α) (s : S) (n : ℕ) (risk : ℚ≥0) (c : (ℕ → ℕ) → α → S → Prop) : Prop :=
  ∀ goal k (f : Raw → ℝ≥0∞), meanOf [n] f ≤ up risk → (∀ x a s', c (x 0) a s' → (k a s').loss goal ≤ f x) → (run m k s).Sound goal
theorem pays_lift {m : M α} {x : σ} {n risk c} (h : Pays m s n risk fun y b s' => c y b (x, s')) : Pays (StateT.lift m) (x, s) n risk c :=
  fun goal k f u a => by
    show (run (m >>= fun a => pure (a, x)) _ s).Sound goal
    simp only [run_bind, run_pure]; exact h goal _ f u fun _ _ _ => a _ _ _
/-- **Joint luck**, at the first run's risk. -/
theorem wp_joint {n risk Q} {m : M α} {g : α → M β} (E : Raw → Prop) (luck : Pr (n :: ns) (¬ E ·) ≤ up risk)
    (h : Pays m s n risk fun x a s' => Draws (g a) s' ns fun y b s'' => E (Raw.cons x y) → Q b s'') : wp (m >>= g) s Q := fun goal k a => by
  rw [Pr_meanOf, meanOf_cons'] at luck
  refine run_bind m g k ▸ h goal _ _ luck fun x _ _ r => r goal k _ fun y b s' q => ?_
  split
  · exact Tree.loss_le ..
  · exact (a _ _ (q (not_not.1 ‹_›))).le
end Readable.Direct
