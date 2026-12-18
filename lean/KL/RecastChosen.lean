-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RecastChosen.lean: files written anew for the one service that the start chooses. No protocol is named. -/
import KL.RecastAll
import KL.JointChosen
noncomputable section
open scoped Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Kits
open Joint (gate gate_eq)
variable {I : Interface} {X : Type} {T M P : X → Type} {F : Type}
/-- What a view shows of the chosen one, as Joint.within, for any files. -/
def ServiceView.among (x : X) (files : P x) (v : ServiceView { I with Mode := Sigma M, Published := Sigma P }) : ServiceView { I with Mode := M x, Published := P x } :=
  { commitment := v.commitment, published := files, batches := v.batches.filterMap fun b => (gate x b.1).map (·, b.2), parts := v.parts.filterMap fun a => (placed (v.batches.map fun b => (gate x b.1).isSome) a.1).map (·, a.2) }
namespace Recast
/-- Beside further first files. -/
def beside {M P : Type} (R : Recast I M P F) (Y : Type) : Recast (I.also Y) M (P × Y) F := { R with start c p := R.start c p.1, shows p k := (R.shows p.1 k, p.2) }
variable (R : ∀ x, Recast { I with Mode := T x, Published := P x } (M x) (P x) F) (other : ∀ x, (R x).Known) (part : F → I.Part → I.Part)
/-- The programs of the chosen one run at the start. Turns of others, which are refused, take any values. -/
def chosen : Recast { I with Mode := Sigma T, Published := Sigma P } (Sigma M) (Sigma P) F where
  Known := ∀ x, (R x).Known
  start c p := do pure (Function.update other p.1 (← (R p.1).start c p.2))
  shows p k := ⟨p.1, (R p.1).shows p.2 (k _)⟩
  mode k m := ⟨m.1, (R m.1).mode (k _) m.2⟩
  back m := ⟨m.1, (R m.1).back m.2⟩
  back_mode _ _ := congrArg (Sigma.mk _) ((R _).back_mode ..)
  file k m := (R m.1).file (k _) m.2
  part := part

/-! ## Proofs -/

variable {R other part}
theorem Asks.chosen {a b} (few : ∀ x, (R x).Asks a b) : (chosen R other part).Asks a b := ⟨fun _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((few _).1 ..), fun _ _ => (few _).2 _ _⟩
theorem chosen_start (h c x p) : ((chosen R other part).start c ⟨x, p⟩).evaluate h x = ((R x).start c p).evaluate h := (congrFun (evaluate_bind ..) x).trans (Function.update_self ..)
theorem among_onRequests (change : Sigma M → ClientRequest → ClientRequest) (x) (p : P x) (v : ServiceView { I with Mode := Sigma M, Published := Sigma P }) :
    (v.among x p).onRequests (fun m => change ⟨x, m⟩) = (v.onRequests change).among x p := by
  simp only [ServiceView.among, ServiceView.onRequests, List.map_map, Function.comp_def, List.filterMap_map, List.map_filterMap, ServiceView.mk.injEq, true_and, and_true]
  refine List.filterMap_congr fun b _ => ?_
  cases e : gate x b.1; rfl
  obtain ⟨m, f⟩ := b; cases gate_eq e; rfl
theorem among_view (same : ∀ x, (R x).part = part) (h : Hash) (u : ServiceView { I with Mode := Sigma T, Published := Sigma P }) {x p} (e : u.published = ⟨x, p⟩) :
    ServiceView.among (I := I.as Unit Unit F) (M := M) x ((R x).shows p (((R x).start u.commitment p).evaluate h)) ((chosen R other part).view h u) = (R x).view h (u.among x p) := by
  have back (m : Sigma T) : (gate x ((chosen R other part).back m)).isSome = (gate x m).isSome := by obtain ⟨y, m⟩ := m; by_cases n : y = x <;> simp [gate, chosen, n]
  have at' (l : List (Shown { I with Mode := Sigma T, Published := Sigma P })) : ∀ t i, placed (l.map fun b => (gate x b.1).isSome) t = some i → ∃ m f, l[t]? = some (⟨x, m⟩, f) ∧ (l.filterMap fun b => (gate x b.1).map (·, b.2))[i]? = some (m, f) := by
    induction l with
    | nil => exact fun _ _ => nofun
    | cons y l ih =>
      obtain ⟨m, f⟩ := y
      rintro (_ | t) i k <;> cases c : gate x m <;> simp only [placed, c, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.isSome_none, Option.isSome_some, Option.ite_none_right_eq_some, Option.some.injEq, List.take_succ_cons, List.filterMap_cons, Option.map] at k ⊢
      · simp at k
      · cases gate_eq c; obtain ⟨-, rfl⟩ := k; exact ⟨_, _, rfl, rfl⟩
      · exact ih t i (by simpa [placed] using k)
      · obtain ⟨k, rfl⟩ := k; rw [List.count_cons_self, List.getElem?_cons_succ]; exact ih t _ (if_pos k)
  obtain ⟨c, _, b, a, _, _⟩ := u; cases e
  have k := chosen_start (R := R) (other := other) (part := part) h c x p
  simp only [ServiceView.among, view, shown, List.map_map, Function.comp_def, back, List.filterMap_map, List.map_filterMap, ServiceView.mk.injEq, true_and, and_true]
  refine ⟨List.filterMap_congr ?_, List.filterMap_congr fun z _ => ?_⟩
  · rintro ⟨⟨y, m⟩, f⟩ -
    by_cases n : y = x
    · subst n; simp only [gate, chosen, dif_pos, Option.map_some] at k ⊢; rw [k]; rfl
    · simp [gate, chosen, n]
  · cases n : placed _ z.1; rfl
    obtain ⟨m, f, u, v⟩ := at' _ _ _ n
    simp only [Option.map_some, u, v, Option.bind_some, same, ← k]; rfl
theorem scheduled {s : Service I} {h} {G : Commitment → I.Published → I.Mode → Prop} {pick : ServiceView I → Option (Batch I.Mode)} (k : ∀ v, ∀ b ∈ pick v, G v.commitment v.published b.mode) (A n) :
    ∀ v ∈ ((s.world.experiment pick A n).run h).support, ∀ y ∈ v.batches, G v.commitment v.published y.1 := by
  have steps (a : Adversary I) : ∀ n (v : ServiceView I) σ, (∀ y ∈ v.batches, G v.commitment v.published y.1) → ∀ w ∈ ((s.world.steps pick a n v σ).run h).support, ∀ y ∈ w.batches, G w.commitment w.published y.1 := by
    induction a with
    | «stop» => exact fun n v σ i w m => by rw [World.steps] at m; exact Compiler.Proof.mem_done m ▸ i
    | query x next ih => intro n v σ i w m; rw [World.steps] at m; exact ih _ _ _ _ (by exact i) w m
    | sample b next ih => intro n v σ i w m; rw [World.steps] at m; obtain ⟨_, -, m⟩ := Compiler.Proof.mem_bind m; exact ih _ _ _ _ (by exact i) w m
    | askPart t x next ih => intro n v σ i w m; rw [World.steps] at m; obtain ⟨_, -, m⟩ := Compiler.Proof.mem_bind m; exact ih _ _ _ _ (by exact i) w m
    | nextBatch next ih =>
      rintro (_ | n) v σ i w m <;> rw [World.steps] at m; · exact Compiler.Proof.mem_done m ▸ i
      split at m; · exact Compiler.Proof.mem_done m ▸ i
      rename_i b e
      obtain ⟨_, u, m⟩ := Compiler.Proof.mem_bind m; obtain ⟨_, -, u⟩ := Compiler.Proof.mem_bind u; obtain rfl := Compiler.Proof.mem_done u
      exact ih _ _ _ _ (List.forall_mem_append.2 ⟨i, List.forall_mem_singleton.2 (k v b e)⟩) w m
  exact fun v m => let ⟨_, _, m⟩ := Compiler.Proof.mem_bind m; steps _ _ _ _ (fun _ y => absurd y List.not_mem_nil) v m
/-- As Recast.holds, with the modes as this run's start names them. -/
theorem holdsAt {M P : Type} {R : Recast I M P F} {s : Service I} {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} (keeps : ∀ k m l, admits m l → limits.admits (R.mode k m) l) {Q} (k : HoldsInEveryRun s limits Q) :
    HoldsInEveryRun (s.recast R) { limits with admits } fun h v => ∃ u, (Q h u ∧ ∀ y ∈ u.batches, ∃ m, y.1 = R.mode ((R.start u.commitment u.published).evaluate h) m) ∧ v = R.view h u := fun run h v seen => by
  let L c p : Lens I M P F := let k := (R.start c p).evaluate h; ⟨R.shows p k, R.mode k, R.shown h k, fun y x => y.bind fun y => x.map (R.part (R.shown h k y).2.1)⟩
  have e := lifting L (fun _ _ => keeps _) (s.world.at h) ((s.recast R).world.at h) (fun c p l τ σ => let k := (R.start c p).evaluate h; τ = (k, l.map fun y => (R.shown h k y).2.1, σ)) (fun U G next => ?_) rfl
    (by rintro _ _ _ _ _ _ U G rfl next; exact (PMF.pure_bind ..).trans ((next _ _ _ rfl).trans (PMF.pure_bind ..).symm)) ?_ ?_ run
  · rw [World.experiment_at, e, PMF.monad_map_eq_map, PMF.support_map, ← World.experiment_at] at seen
    obtain ⟨u, m, rfl⟩ := seen
    exact ⟨u, ⟨k (inner L (fun _ _ => keeps _) run) h u m, scheduled (G := fun c p y => ∃ m, y = R.mode ((R.start c p).evaluate h) m) (fun _ _ a => let ⟨b, _, a⟩ := Option.map_eq_some_iff.1 a; ⟨b.mode, a ▸ rfl⟩) _ _ u m⟩, rfl⟩
  · simp only [World.at, Service.world, Service.recast, bind, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
    exact congrArg _ (funext fun _ => next _ _ _ _ rfl)
  · rintro _ _ _ _ _ _ U G rfl next
    simp only [World.at, Service.world, Service.recast, bind, pure, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
    refine congrArg _ (funext fun _ => .trans ?_ (next _ _ _ rfl))
    simp only [L, shown, R.back_mode, List.map_map, List.map_append]; rfl
  · rintro _ _ _ _ _ _ _ U G rfl next
    simp only [World.at, Service.world, Service.recast, bind, run_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, List.getElem?_map, Option.bind_map]
    exact congrArg _ (funext fun _ => next _ _ _ rfl)
end Recast
end VerifiableInference
