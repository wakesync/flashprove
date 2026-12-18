-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Retie.lean: a service with one more kind of turn, which shows a file made from the present state and changes nothing. No protocol is named. -/
import KL.AheadShy
import KL.Recast
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve.Compiler FlashProve.Compiler.Ride
open Kits (placed count_less)
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {K A B : Type}
/-- A turn is one of I, or names a k. -/
abbrev Interface.retied (I : Interface) (K : Type) : Interface := { I with Mode := I.Mode ⊕ K }
/-- **The service**: a turn that names k shows what tie makes, up to a set number of times for each copy, and not after that. -/
def Service.retying [Inhabited I.Package] [DecidableEq K] (s : Service I) (copy : s.State → K → ℕ) (tie : s.State → K → RA I.BatchFile) (most : K → ℕ) (no : I.BatchFile) : Service (I.retied K) where
  State := s.State × List (Option (K × ℕ))
  start := s.start.bind fun y => .done (y.1, y.2.1, y.2.2, [])
  batch σ
    | .inl m, l => (s.batch σ.1 m l).bind fun y => .done (y.1, y.2.1, y.2.2, σ.2 ++ [none])
    | .inr k, _ => let c := some (k, copy σ.1 k); (if σ.2.count c < most k then tie σ.1 k else .done no).bind fun f => .done (f, fun _ => default, σ.1, σ.2 ++ [c])
  part σ t a := (placed (σ.2.map (·.isNone)) t).elim (.done (none, σ)) fun u => (s.part σ.1 u a).bind fun y => .done (y.1, y.2, σ.2)
/-- The view without these turns. -/
def ServiceView.untied (v : ServiceView (I.retied K)) : ServiceView I :=
  { v with batches := v.batches.filterMap fun y => y.1.getLeft?.map (·, y.2), parts := v.parts.filterMap fun e => (placed (v.batches.map (·.1.isLeft)) e.1).map (·, e.2) }
/-- These turns hold no requests. -/
def Limits.retied (limits : Limits I.Mode) (K : Type) : Limits (I.Mode ⊕ K) := { limits with admits m l := m.elim (limits.admits · l) fun _ => l = [] }
/-- They tell nothing. -/
def retiedLeak (leak : Batch I.Mode → PMF (A × B)) (blank : K → A × B) (b : Batch (I.Mode ⊕ K)) : PMF (A × B) := b.mode.elim (fun m => leak ⟨m, b.members⟩) fun k => PMF.pure (blank k)
namespace Retie
theorem into {α β : Type} {h} {x : RA α} {f : α → RA β} {a b} (u : a ∈ (x.run h).support) (v : b ∈ ((f a).run h).support) : b ∈ ((x.bind f).run h).support := (congrArg (fun μ : PMF _ => _ ∈ μ.support) (Ride.run_bind ..)).mpr ((PMF.mem_support_bind_iff ..).2 ⟨a, u, v⟩)
theorem placed_append {log : List Bool} {t} (lt : t < log.length) (more) : placed (log ++ more) t = placed log t := by simp only [placed, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
theorem placed_lt {log : List Bool} {t u} (e : placed log t = some u) : u < log.count true := by obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
theorem untied_length (v : ServiceView (I.retied K)) : v.untied.batches.length = (v.batches.map (·.1.isLeft)).count true := by
  simp only [ServiceView.untied]; induction v.batches with
  | nil => rfl
  | cons y _ ih => obtain ⟨_ | _, _⟩ := y <;> simp_all
variable [Inhabited I.Package] [DecidableEq K] {s : Service I} {copy : s.State → K → ℕ} {tie : s.State → K → RA I.BatchFile} {most : K → ℕ} {no : I.BatchFile} {h : Hash} {sched : ServiceView (I.retied K) → Option (Batch (I.Mode ⊕ K))} {ok : Batch I.Mode → Prop}
/-- Each run is, without these turns, a run of the service below. -/
theorem path (fits : ∀ v, ∀ b ∈ sched v, ∀ m ∈ b.mode.getLeft?, ok ⟨m, b.members⟩) : ∀ (D : Adversary (I.retied K)) n q p v (σ : (s.retying copy tie most no).State) z, D.Bounded q p v.batches.length →
    σ.2.map (·.isNone) = v.batches.map (·.1.isLeft) → (∀ e ∈ v.parts, e.1 < v.batches.length) → z ∈ (((s.retying copy tie most no).world.steps sched D n v σ).run h).support →
    ∃ (D' : Adversary I) (L : List (Batch I.Mode)), D'.Bounded q p v.untied.batches.length ∧ (∀ b ∈ L, ok b) ∧ L.length ≤ n ∧ ∀ (P : List _) n', P.length = v.untied.batches.length → L.length ≤ n' →
      z.untied ∈ ((s.world.steps (fun u => (P ++ L)[u.batches.length]?) D' n' v.untied σ.1).run h).support
  | .stop, _, _, _, _, _, _, _, _, _, m | .nextBatch _, 0, _, _, _, _, _, _, _, _, m => ⟨.stop, [], trivial, nofun, Nat.zero_le _, fun _ _ _ _ => by cases (PMF.mem_support_pure_iff ..).1 m; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
  | .query x next, n, q, p, v, σ, z, b, f, e, m => let ⟨D', L, k, u, w, r⟩ := path fits (next (h x)) n _ p { v with queryLog := v.queryLog ++ [(x, h x)] } σ z (b.2 _) f e m
    ⟨.query x fun _ => D', L, ⟨b.1, fun _ => k⟩, u, w, r⟩
  | .sample c next, n, q, p, v, σ, z, b, f, e, m => let ⟨d, m₁, m₂⟩ := (PMF.mem_support_bind_iff ..).1 m; let ⟨D', L, k, u, w, r⟩ := path fits (next d) n q p { v with randomSamples := v.randomSamples ++ [d.val] } σ z (b _) f e m₂
    ⟨.sample c fun _ => D', L, fun _ => k, u, w, fun P n' a a' => (PMF.mem_support_bind_iff ..).2 ⟨d, m₁, r P n' a a'⟩⟩
  | .askPart t a next, n, q, p, v, σ, z, b, f, e, m => by
    obtain ⟨y, m₁, m₂⟩ := mem_bind m
    have low : ∀ x ∈ v.parts ++ [(t, a, y.1)], x.1 < v.batches.length := List.forall_mem_append.2 ⟨e, List.forall_mem_singleton.2 b.2.1⟩
    simp only [Service.world, Service.retying, f] at m₁
    cases c : placed (v.batches.map (·.1.isLeft)) t <;> rw [c] at m₁
    · cases (PMF.mem_support_pure_iff ..).1 m₁
      obtain ⟨D', L, k, u, w, r⟩ := path fits (next none) n q _ { v with parts := v.parts ++ [(t, a, none)] } σ z (b.2.2 _) f low m₂
      refine ⟨D', L, k.mono le_rfl (Nat.sub_le ..), u, w, fun P n' x x' => ?_⟩
      simpa only [ServiceView.untied, List.filterMap_append, List.filterMap_cons, c, Option.map_none, List.filterMap_nil, List.append_nil] using r P n' x x'
    obtain ⟨y', m₃, rfl⟩ := mem_map_run m₁
    obtain ⟨D', L, k, u, w, r⟩ := path fits (next y'.1) n q _ { v with parts := v.parts ++ [(t, a, y'.1)] } (y'.2, σ.2) z (b.2.2 _) f low m₂
    refine ⟨.askPart _ a fun _ => D', L, ⟨b.1, (placed_lt c).trans_eq (untied_length v).symm, fun _ => k⟩, u, w, fun P n' x x' => into m₃ ?_⟩
    simpa only [ServiceView.untied, List.filterMap_append, List.filterMap_cons, c, Option.map_some, List.filterMap_nil] using r P n' x x'
  | .nextBatch next, n + 1, q, p, v, σ, z, b, f, e, m => by
    simp only [World.steps] at m
    cases c : sched v <;> rw [c] at m
    · exact ⟨.stop, [], trivial, nofun, Nat.zero_le _, fun _ _ _ _ => by cases (PMF.mem_support_pure_iff ..).1 m; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
    rename_i g
    obtain ⟨_, m₀, m₂⟩ := mem_bind m; obtain ⟨_, m₃, rfl⟩ := mem_map_run m₀; clear m m₀
    have parts (x : Shown (I.retied K)) : ({ v with batches := v.batches ++ [x] } : ServiceView (I.retied K)).untied.parts = v.untied.parts :=
      List.filterMap_congr fun j m => by rw [List.map_append, placed_append (by simpa using e j m)]
    have low (x) : ∀ j ∈ v.parts, j.1 < (v.batches ++ [x]).length := fun j m => (e j m).trans_le (by simp)
    obtain ⟨m | k, members⟩ := g <;> obtain ⟨y, m₁, rfl⟩ := mem_map_run m₃
    · obtain ⟨D', L, k, u, w, r⟩ := path fits (next _) n q p { v with batches := v.batches ++ [_] } (y.2.2, σ.2 ++ [none]) z (by simpa using b _) (by simp [f]) (low _) m₂
      have next x : ({ v with batches := v.batches ++ [(.inl m, x)] } : ServiceView (I.retied K)).untied = { v.untied with batches := v.untied.batches ++ [(m, x)] } := by
        refine Eq.trans ?_ (congrArg (fun u => ({ v.untied with batches := v.untied.batches ++ [(m, x)], parts := u } : ServiceView I)) (parts (.inl m, x))); simp [ServiceView.untied]
      rw [next] at k r
      refine ⟨.nextBatch fun _ => D', ⟨m, members⟩ :: L, fun _ => by simpa using k, List.forall_mem_cons.2 ⟨fits v _ c m rfl, u⟩, Nat.succ_le_succ w, fun P n' x x' => ?_⟩
      obtain _ | n' := n'; · cases x'
      simp only [World.steps, ← x, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      refine into (into m₁ ((PMF.mem_support_pure_iff ..).2 rfl)) ?_
      rw [List.append_cons]; exact r (P ++ [⟨m, members⟩]) n' (by simp [x]) (Nat.le_of_succ_le_succ x')
    obtain ⟨D', L, k', u, w, r⟩ := path fits (next _) n q p { v with batches := v.batches ++ [_] } (σ.1, σ.2 ++ [_]) z (by simpa using b _) (by simp [f]) (low _) m₂
    have next x : ({ v with batches := v.batches ++ [(.inr k, x)] } : ServiceView (I.retied K)).untied = v.untied := by
      refine Eq.trans ?_ (congrArg (fun u => ({ v.untied with parts := u } : ServiceView I)) (parts (.inr k, x))); simp [ServiceView.untied]
    rw [next] at k' r
    exact ⟨D', L, k', u, w.trans (Nat.le_succ _), r⟩
theorem holds {limits P} (k : HoldsInEveryRun s limits P) : HoldsInEveryRun (s.retying copy tie most no) (limits.retied K) fun h v => P h v.untied := fun run h z m => by
  obtain ⟨_, m₀, m₂⟩ := mem_bind m; obtain ⟨y, m₁, rfl⟩ := mem_map_run m₀
  obtain ⟨D', L, b, u, w, r⟩ := path (ok := fun b => limits.admits b.mode (b.members.map (·.1))) (fun v b m x e => by have := run.fits v b m; obtain ⟨_ | _, _⟩ := b <;> cases e; exact this) _ _ _ _ _ (y.2.2, []) z (run.bounded ..) rfl (fun _ m => absurd m List.not_mem_nil) m₂
  exact k ⟨fun v => L[v.batches.length]?, fun _ _ => D', run.batchCount, fun _ _ m => u _ (List.mem_of_getElem? m), fun _ _ => b, run.few⟩ h _ (into m₁ (r [] _ rfl w))
omit h in
theorem steps_ask {a b} (start : s.start.QueryBound a) (k : ∀ σ, (∀ m l, (s.batch σ m l).QueryBound b) ∧ ∀ i y, (s.part σ i y).QueryBound 0) (few : ∀ σ j, (tie σ j).QueryBound b) : let t := s.retying copy tie most no
    t.start.QueryBound a ∧ ∀ σ, (∀ m l, (t.batch σ m l).QueryBound b) ∧ ∀ i y, (t.part σ i y).QueryBound 0 :=
  ⟨qb_done start _, fun σ => ⟨fun | .inl _, _ => qb_done ((k _).1 ..) _ | .inr _, _ => qb_done (by split; exacts [few .., trivial]) _, fun i y => by
    show RandomizedOracleAlgorithm.QueryBound (Option.elim _ _ _) 0; cases placed _ i; exacts [trivial, qb_done ((k _).2 ..) _]⟩⟩
omit h in
theorem timid (k : Ahead.Timid s) (shy : ∀ h ok, Ahead.Shy h ok → ∀ σ j, Star.Avoids h ok (tie σ j)) : Ahead.Timid (s.retying copy tie most no) := fun h ok u =>
  ⟨(k h ok u).1.map _, fun σ => ⟨fun | .inl _, _ => (((k h ok u).2 _).1 ..).map _ | .inr _, _ => Star.Avoids.map (by split; exacts [shy h ok u .., trivial]) _, fun t a => by
    show Star.Avoids h ok (Option.elim _ _ _); cases placed _ t; exacts [trivial, (((k h ok u).2 _).2 ..).map _]⟩⟩
omit h in
theorem asks {a b} (k : s.AsksAtMost a b 0) (few : ∀ σ j, (tie σ j).QueryBound b) : (s.retying copy tie most no).AsksAtMost a b 0 := by
  have bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → RA β} (y : ∀ a, P a → (f a).Always Q) : ∀ x : RA α, x.Always P → (x.bind f).Always Q := by
    intro x; induction x with
    | done a => exact y a
    | query _ _ ih | sample _ _ ih => exact fun k d => ih d (k d)
  have all {α : Type} (x : RA α) : x.Always fun _ => True := by induction x with | done => trivial | query _ _ ih | sample _ _ ih => exact ih
  obtain ⟨R, u, v, w⟩ := k
  refine ⟨(R ·.1), qb_done u _, bind (fun _ => id) _ v, fun σ r => ⟨fun | .inl m, l => ⟨qb_done ((w _ r).1 m l).1 _, bind (fun _ => id) _ ((w _ r).1 m l).2⟩ | .inr _, _ => ⟨qb_done (by split; exacts [few .., trivial]) _, bind (fun _ _ => by exact r) _ (all _)⟩, fun t x => ?_⟩⟩
  show RandomizedOracleAlgorithm.QueryBound (Option.elim _ _ _) 0 ∧ RandomizedOracleAlgorithm.Always _ (Option.elim _ _ _)
  cases placed _ t; exacts [⟨trivial, r⟩, ⟨qb_done ((w _ r).2 ..).1 _, bind (fun _ => id) _ ((w _ r).2 ..).2⟩]
omit [Inhabited I.Package] [DecidableEq K]
theorem at_placed {α β : Type} : ∀ {l : List ((α ⊕ K) × β)} {t u}, placed (l.map (·.1.isLeft)) t = some u → ∃ m y, l[t]? = some (.inl m, y) ∧ (l.filterMap fun y => y.1.getLeft?.map (·, y.2))[u]? = some (m, y)
  | [], _, _, e | (.inr _, _) :: _, 0, _, e => by simp [placed] at e
  | (.inl m, y) :: _, 0, _, e => by obtain rfl : 0 = _ := by simpa [placed] using e
                                    exact ⟨m, y, rfl, rfl⟩
  | (z, y) :: l, t + 1, u, e => by
    obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨m, y', a, b⟩ := at_placed (l := l) (t := t) (if_pos c)
    refine ⟨m, y', a, ?_⟩; cases z <;> simpa [List.count_cons] using b
theorem untied_requests (f : I.Mode → ClientRequest → ClientRequest) (g) (v : ServiceView (I.retied K)) : (v.onRequests (Sum.elim f g)).untied = v.untied.onRequests f := by
  simp only [ServiceView.untied, ServiceView.onRequests, List.map_map, List.filterMap_map, List.map_filterMap, Function.comp_def]
  congr 1; exact List.filterMap_congr fun ⟨z, _⟩ _ => by cases z <;> rfl
theorem untied_view {M P F : Type} {R' : Recast (I.retied K) (M ⊕ K) P F} {R : Recast I M P F} (u : ServiceView (I.retied K)) : let k' := (R'.start u.commitment u.published).evaluate h; let k := (R.start u.commitment u.published).evaluate h
    R'.shows u.published k' = R.shows u.published k → (∀ m y, R'.shown h k' (.inl m, y) = Prod.map .inl id (R.shown h k (m, y))) → (∀ j, (R'.back (.inr j)).isLeft = false) → R'.part = R.part →
    ServiceView.untied (I := I.as M P F) (R'.view h u) = R.view h u.untied := by
  intro k' k shows left right part
  have flags : (u.batches.map (R'.shown h k')).map (·.1.isLeft) = u.batches.map (·.1.isLeft) := by
    rw [List.map_map]; exact List.map_congr_left fun ⟨z, y⟩ _ => by cases z; exacts [congrArg (·.1.isLeft) (left ..), right _]
  simp only [ServiceView.untied, Recast.view]
  congr 1
  · rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun ⟨z, y⟩ _ => ?_
    cases z; · exact congrArg (fun y : Shown ((I.as M P F).retied K) => y.1.getLeft?.map (·, y.2)) (left ..)
    exact congrArg (Option.map _) (Sum.getLeft?_eq_none_iff.2 (Sum.isRight_iff.2 (Sum.isRight_iff.1 (Sum.not_isLeft.1 (Bool.eq_false_iff.1 (right _))))))
  rw [flags, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  dsimp only [Function.comp]; cases c : placed _ e.1; · rfl
  obtain ⟨m, y, a, b⟩ := at_placed c
  simp only [Option.map_some, a, b, Option.bind_some, part]; erw [left]; rfl
end Retie
end VerifiableInference
