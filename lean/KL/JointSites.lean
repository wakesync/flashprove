-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointSites.lean: services with links and more files at the start are their copies with these files. After KL/KitsLinks. -/
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Star Kits Function Counted
open RandomizedOracleAlgorithm (each)
open Sites (stepAt part_all)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {x : ∀ i, (S.node i).Secrets} {y : S.Secrets} (L : S.Lives x y) {limits : Limits (nodes S.node).Mode}
include L
theorem feigned_below (Y : Program (S.face.also X) (Option (List Bool × List ℕ)) (Option (List Report))) : let told := leakOfAll fun e => (S.life e).node.tells (y e); let c := Y.layer told
    Below (((turns S X).on c).world ((turns S X).begin c (Y.begin told))) ((before (turns S X) Y).world (leakOfAll fun i => (S.node i).tells (x i))) limits 0 := .of_along fun h => by
  have told σ (b : VerifiableInference.Batch _) m (u : (turns S X).pass σ b.mode = .inl m) : leakOfAll (fun e => (S.life e).node.tells (y e)) ⟨m, b.members⟩ = leakOfAll (fun i => (S.node i).tells (x i)) b := by
    obtain ⟨⟨i, v⟩, l⟩ := b
    simp only [turns, Sites.turns] at u; split at u; swap; · cases u
    obtain _ | v := v <;> cases u
    generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
    exact congrArg (Prod.map some some) (((L.each e).2.1 v).2 l).symm
  refine ⟨fun _ _ _ σ σ' => σ'.1 = (σ.1, σ.2.1) ∧ σ'.2.length = σ.1.2.2.length ∧ σ.2.2.length = σ.1.2.2.count true ∧ ∀ t, ∀ i ∈ placed σ.1.2.2 t, σ.2.2[i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ ⟨_, l⟩ z ⟨rfl, r⟩
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl, r⟩
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ b - ⟨rfl, u, v, w⟩
    have step (p : Bool) (a) : let l₁ := if p then l ++ [a] else l; (l' ++ [a]).length = (σ.2.2 ++ [p]).length ∧ l₁.length = (σ.2.2 ++ [p]).count true ∧ ∀ t, ∀ i ∈ placed (σ.2.2 ++ [p]) t, l₁[i]? = (l' ++ [a])[t]? := by
      dsimp only at u v w ⊢
      refine ⟨by simp [u], by cases p <;> simp [v], fun t i m => ?_⟩
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
      by_cases lt : t < σ.2.2.length
      · rw [List.getElem?_append_left lt] at c
        rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← w t _ (if_pos c)]
        split; exacts [List.getElem?_append_left (v ▸ count_less c), rfl]
      obtain rfl : t = σ.2.2.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
      obtain rfl : p = true := by simpa using c
      rw [List.take_left' rfl, ← v, ← u]; simp
    have n : ((turns S X).next σ b.mode).2.2 = σ.2.2 ++ [((turns S X).pass σ b.mode).isLeft] := rfl
    have t := told σ b
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert n t; cases (turns S X).pass σ b.mode <;> intro n t
    · simp only [Sum.elim_inl, t _ rfl, Ride.run_map, PMF.map_comp]
      exact .maps fun z _ => ⟨rfl, rfl, n ▸ step true _⟩
    · refine .pure ⟨Prod.ext rfl (Prod.ext rfl ?_), rfl, n ▸ step false _⟩
      dsimp only; conv_lhs => rw [← List.zipIdx_map_fst 0 b.corrupted, List.map_map]
      rfl
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ t a ⟨rfl, u, v, w⟩
    have k : ∀ i ∈ (turns S X).place σ t, l[i]? = l'[t]? := w t
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert k; cases (turns S X).place σ t <;> intro k
    · cases l'[t]? <;> exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, k _ rfl]
    cases l'[t]?; · exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl, u, v, w⟩
  refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩)
variable (more : (∀ i, (S.node i).T.Randomness) → RA X)
theorem drawn_ahead (h sched A n v σ g) : ((service S more x).world.steps sched A n v σ).run h = ((each fun e => (S.life e).honest.sample).run h).bind fun f =>
    (({ service S more x with batch := stepAt L (mix (fun e => S.number e ≤ (σ.1 (S.site e)).1.count .link) g f) } : Service _).world.steps sched A n v σ).run h := by
  refine Kits.ahead _ (service S more x) (stepAt L) (fun σ e => S.number e ≤ (σ.1 (S.site e)).1.count .link) (fun σ ⟨i, m⟩ l => ?_) (fun σ t a z m => ?_) sched A n v σ g; swap
  · erw [part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) fun _ _ _ => Node.part_eq ..] at m; cases (PMF.mem_support_pure_iff ..).1 m; rfl
  have up (z : ((S.node i).service (x i)).State) (e) : (update σ.1 i z (S.site e)).1 = if S.site e = i then z.1 else (σ.1 (S.site e)).1 := by
    split; exacts [by subst i; rw [update_self], by rw [update_of_ne ‹_›]]
  have same (z : ((S.node i).service (x i)).State) (u : z.1.count .link = (σ.1 i).1.count .link) : (fun e => S.number e ≤ (update σ.1 i z (S.site e)).1.count .link) = fun e => S.number e ≤ (σ.1 (S.site e)).1.count .link :=
    funext fun e => by rw [up]; split; exacts [by subst i; rw [u], rfl]
  simp only [service, Service.also, Sites.service, Kits.together, Service.all, turn_eq, stepAt, turnAt]
  split; swap; · exact .inl ⟨fun _ => rfl, fun z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact same _ (by simp)⟩
  obtain _ | m := m; swap
  · exact .inl ⟨fun _ => rfl, fun z m => by obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact same _ (by simp)⟩
  have c := L.counts i _ ‹_›
  simp only [Option.elim]
  generalize found : S.find i _ = e at c; obtain ⟨e, rfl⟩ := e
  refine .inr ⟨e, fun r => let k := (σ.1 (S.site e)).1.count .link + 1; (some (.inr ((renewal _ (x _) (σ.1 _).2.2.1 k (L.fresh e r)).evaluate h).2), fun _ => none,
    update σ.1 _ ((σ.1 (S.site e)).1 ++ [.link], some (k, L.fresh e r), (σ.1 _).2.2), σ.2 ++ [S.site e]), by dsimp only at c; omega, ?_, fun f => ?_, fun r => funext fun e' => ?_⟩
  · rw [Ride.run_map, Ride.run_bind, ((L.each e).2.2 h).1.2, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => (congrArg _ (step_map ..)).trans (PMF.pure_map ..))
  · exact (Ride.run_map ..).trans ((congrArg _ (step_map ..)).trans (PMF.pure_map ..))
  rw [up]; split; swap; · simp [show e' ≠ e by rintro rfl; contradiction]
  rename_i u
  have : S.number e' = (σ.1 (S.site e)).1.count .link + 1 ↔ e' = e := ⟨fun k => by rw [← L.only e', k]; exact (by generalize S.site e' = j at u; subst u; rw [found]), fun k => k ▸ c⟩
  rw [← this, u]; simp; omega
/-- At draws that are fixed ahead, the services' turns are those of their copies. -/
theorem real_steps (h μ) (f : ∀ e, (S.life e).types.Randomness) (start) {sched A n q p seen v} (bounded : Adversary.Bounded A q p seen) : let kept e := ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h
    Lift ((({ service S more x with batch := stepAt L f } : Service _).world.at h).steps sched A n v (fun i => ([], none, S.write i μ (Sites.drawn L (S.find i 0) f).1, []), []))
      (((((turns S X).on (also (plainly (S.toKits.service y)) X)).world start).at h).steps sched A n v ((fun e => ((kept e).2.1.commitment, (kept e).files), fun _ => [], []), fun e => (kept e, [], none, f e, []), [])) (fun _ => Eq) 0 := by
  intro kept
  let C := also (plainly (S.toKits.service y)) X
  let W := ((turns S X).on C).world start
  let pub e := ((kept e).2.1.commitment, (kept e).files)
  let σ₀ : (S.service x).State := (fun i => ([], none, S.write i μ (Sites.drawn L (S.find i 0) f).1, []), [])
  let since (l : List Served) := (l.reverse.takeWhile (· ≠ .link)).count .batch
  let R (σ : (S.service x).State) (σ' : S.turns.State × (S.toKits.service y).State) : Prop := ∃ T : List (Option _), σ'.1 = (pub, fun i => (σ.1 i).1, T.map (·.isSome)) ∧ Answers σ.2 (fun i => (σ.1 i).1) (fun i => (σ.1 i).2.2.2) T ∧
    Answers σ'.2.2 (fun e => (σ'.2.1 e).2.1) (fun e => (σ'.2.1 e).2.2.2.2) (T.filter (·.isSome)) ∧
    (∀ i, let s := σ.1 i; let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((σ₀).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (Sites.drawn L (S.find i k) f).2)) ∧
    ∀ e, let s := σ'.2.1 e; let t := (σ.1 (S.site e)).1; (s.1 = kept e ∧ s.2.2.2.1 = f e) ∧ (S.number e = t.count .link → since s.2.1 = since t) ∧ (t.count .link < S.number e → s.2.1 = [])
  refine Along.steps (ok := fun _ => True) (W := ({ service S more x with batch := stepAt L f } : Service _).world.at h) (W' := W.at h) (R := fun _ _ _ => R) ⟨fun _ => rfl, fun _ _ _ _ _ _ r => .pure ⟨rfl, r⟩, ?_, ?_⟩ (fun _ _ _ => trivial) _ _ _ _ _ _ _ _ _ bounded
    ⟨[], rfl, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, fun _ => ⟨Nat.zero_le _, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩; swap
  · rintro _ _ _ σ ⟨_, τ⟩ t ⟨⟩ ⟨T, rfl, a, b, r⟩
    refine .of (congrArg (RandomizedOracleAlgorithm.run h) (part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) (fun _ _ _ => Node.part_eq ..) σ t)) (b' := PMF.pure (T[t]?.join, _, τ)) ?_ (.pure ⟨a.2 t, T, rfl, a, b, r⟩)
    rw [← placed_at]
    show RandomizedOracleAlgorithm.run h ((placed (T.map (·.isSome)) t).elim _ _) = _
    cases placed _ t; · rfl
    exact (congrArg (fun a : RA _ => (a.bind _).run h) (part_all (s := fun e => (S.life e).service (y e) (S.life e).any) (T := fun _ σ => σ.2.1) (a := fun _ σ => σ.2.2.2.2) (fun _ _ _ => by simp only [Life.service, Node.part_eq]; rfl) τ _)).trans (congrArg (PMF.pure <| Prod.mk · _) (b.2 _))
  rintro _ _ _ ⟨σ, who⟩ ⟨_, τ, who'⟩ ⟨⟨i, m⟩, l⟩ - ⟨T, rfl, a, b, c, d⟩
  dsimp only at a b c d
  have turns' (z : ((S.node i).service (x i)).State) : update (fun i => (σ i).1) i z.1 = fun j => (update σ i z j).1 := funext fun j => (apply_update (fun _ s => s.1) σ i z j).symm
  have push {s o} (z : ((S.node i).service (x i)).State) (u v w) : Answers _ (fun j => (update σ i z j).1) (fun j => (update σ i z j).2.2.2) _ :=
    a.push (i := i) (s := s) (o := o) u (by simp only [update_self]; exact ⟨v, w⟩) fun j ne => by simp only [update_of_ne ne, and_self]
  have shown (p : (nodes S.node).Package) : ((l.zipIdx.filter (·.1.2)).map fun z => (z.1.1, p)) = (VerifiableInference.Batch.corrupted ⟨(⟨i, m⟩ : (nodes S.node).Mode), l⟩).map (·, p) := by rw [Ride.corrupted_eq _ fun _ => p, List.map_map, List.map_map]; rfl
  have site {z} (new) (j) := keep (σ := σ) (i := i) (z := z) (Q := fun i s => let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((σ₀).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (Sites.drawn L (S.find i k) f).2)) (c j) fun _ => new
  have copy {z} e := keep (σ := σ) (i := i) (z := z) (Q := fun _ z => ((τ e).1 = kept e ∧ (τ e).2.2.2.1 = f e) ∧ (S.number e = z.1.count .link → since (τ e).2.1 = since z.1) ∧ (z.1.count .link < S.number e → (τ e).2.1 = [])) (d e)
  simp only [World.at, Service.world, Layer.world, W, Wrap.on, turns, Sites.turns, stepAt, turnAt, bind, pure]
  by_cases yes : (S.node i).budget.Allows (σ i).1 m <;> simp only [yes, if_true, if_false]; swap
  · refine .pure ⟨congrArg (_, _, ·) (shown _), T ++ [none], Prod.ext rfl (Prod.ext (turns' (_, (σ i).2)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl (List.append_nil _).symm, by simpa using b, site (by simpa using c i), fun e => ?_⟩
    exact copy e (by simp [since])
  obtain _ | m := m <;> simp only [Option.elim]
  · have n := L.counts i _ yes
    refine .of ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans ((congrArg _ (step_map ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..))) rfl
      (.pure ⟨Prod.ext rfl (Prod.ext (congrArg (some <| Sum.inr ·) ?_) (shown _)), T ++ [none], Prod.ext rfl (Prod.ext (turns' (_, _, (σ i).2.2)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl (List.append_nil _).symm, by simpa using b,
        site (by simpa using ⟨yes, (c i).2.1⟩), fun e => ?_⟩)
    · rw [(c i).2.1]; simp only [σ₀]
      generalize (Sites.drawn L (S.find i 0) f).1 = ρ; generalize S.find i _ = e at n ⊢; obtain ⟨e, rfl⟩ := e
      rw [show _ + 1 = _ from n.symm]; exact ((((L.each e).2.2 h).2 μ (f e)).2 (n ▸ Nat.succ_ne_zero _) ρ).1
    exact copy e fun k => ⟨k.1, fun u => by rw [k.2.2 (by simp at u; omega)]; simp [since], fun u => k.2.2 (by simp at u; omega)⟩
  have n := L.counts i _ (c i).1; obtain ⟨few, ρ, now⟩ := c i
  generalize found : S.find i _ = e at n now ⊢; obtain ⟨e, rfl⟩ := e
  obtain ⟨⟨u, v⟩, w, -⟩ := d e
  have same : (once _ (x _) (σ _).2.1 (σ _).2.2.1 m (l.map (·.1))).run h = ((S.life e).once (y e) ((τ e).2.2.2.1, (τ e).1) (S.mode e m) (l.map (·.1))).run h := by
    have k := ((L.each e).2.2 h).2 μ (f e)
    rw [u, v, ρ, now, ← n]; simp only [σ₀]; split; swap; · exact (k.2 ‹_› _).2 ..
    rw [show S.find _ 0 = ⟨e, rfl⟩ by rw [← found, ← n]; congr 1; exact Eq.symm ‹_›]; exact (k.1 ‹_›).2 ..
  simp only [Sum.elim_inl, plainly, Service.world, C, Kits.service, Kits.together, Service.all, Sites.into, bind, pure]
  rw [Life.turn_eq _ _ _ _ _ _ ((w n).trans_lt (lt_of_lt_of_eq yes (L.each e).1.symm))]
  simp only [Ride.run_map, PMF.map_comp, same]; erw [Ride.run_map, PMF.map_comp, Ride.run_map, PMF.map_comp, same, Ride.run_map, PMF.map_comp]
  refine .maps fun z _ => ⟨rfl, T ++ [some z.2.2], Prod.ext rfl (Prod.ext (turns' (_, _, _, _)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl rfl, ?_, site (by simpa using c _), fun e' => ?_⟩
  · rw [List.filter_append]
    exact b.push (i := e) (s := .batch) (o := some z.2.2) (by simp) (by simp) fun j ne => by simp only [comp_apply, update_of_ne ne, and_self]
  by_cases o : e' = e
  · subst o; simp only [comp_apply, update_self]
    exact ⟨⟨u, v⟩, fun _ => by simpa [since] using w n, fun k => absurd k (by simp [n])⟩
  simp only [comp_apply, update_of_ne o]
  by_cases s : S.site e' = S.site e; swap; · rw [update_of_ne s]; exact d e'
  have k := d e'; have one := L.only e'
  generalize S.site e' = j at s k one; subst s; rw [update_self]
  exact ⟨k.1, fun q => absurd (one.symm.trans (by rw [q]; simp [found])) o, by simpa using k.2.2⟩
theorem real_below : let c := also (plainly (S.toKits.service y)) X
    Below (service S more x).world (((turns S X).on c).world ((turns S X).begin c (extended (real y) y (more ∘ draws S L.first)).start)) limits 0 := fun run E => prob_le fun h => Lift.event (E := E) <| by
  let C := also (plainly (S.toKits.service y)) X
  let W := ((turns S X).on C).world ((turns S X).begin C (extended (real y) y (more ∘ draws S L.first)).start)
  let D := (each fun e => (S.life e).honest.sample).run h
  let kept μ (f : ∀ e, _) e := ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h
  let pub μ f e := ((kept μ f e).2.1.commitment, (kept μ f e).files)
  let σ₀ μ f : (S.service x).State := (fun i => ([], none, S.write i μ (Sites.drawn L (S.find i 0) f).1, []), [])
  let rest (s : World RA ((nodes S.node).also X)) μ f z := s.steps run.scheduler (run.adversary default (fun i => pub μ f (S.find i 0), z)) run.batchCount { commitment := default, published := (fun i => pub μ f (S.find i 0), z) }
  let M μ f := (more fun i => ((σ₀ μ f).1 i).2.2.1).run h
  have zero i := L.counts i 0 (Nat.zero_le _)
  have at' i f : (Sites.drawn L (S.find i 0) f).1 = (S.find i 0).2 ▸ L.first _ (f (S.find i 0)) := by generalize S.find i 0 = e; obtain ⟨e, rfl⟩ := e; rfl
  refine .of (a' := (S.masters.run h).bind fun μ => D.bind fun f => (M μ f).bind fun z => (rest ({ service S more x with batch := stepAt L f } : Service _).world μ f z (σ₀ μ f)).run h) ?_
    (b' := (S.masters.run h).bind fun μ => D.bind fun f => (M μ f).bind fun z => (rest W μ f z ((pub μ f, fun _ => [], []), fun e => (kept μ f e, [], none, f e, []), [])).run h) ?_ (.both fun μ _ => .both fun f _ => .both fun z _ => ?_)
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    let one i (e : {e // S.site e = i}) r : _ × _ × ((S.node i).service (x i)).State := let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, [], none, S.write i μ (e.2 ▸ L.first e r), [])
    rw [each_map (h := h) (f := fun i => (S.life (S.find i 0)).honest.sample) (fun i => one i (S.find i 0)) fun i => ?_, ← Kits.each_sub (fun e => (S.life e).honest.sample) _ fun i j e => (S.find i 0).2.symm.trans ((congrArg S.site e).trans (S.find j 0).2)]
    · conv_rhs => rw [show D = _ from (each_mix _ fun e => S.number e ≤ 0).symm]
      simp only [PMF.bind_map, PMF.bind_bind, comp_def]
      refine congrArg _ (funext fun g => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ((congrArg _ (funext fun z => drawn_ahead L more h _ _ _ _ _ g)).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun f => ?_)))))
      have u i : mix (fun e => S.number e ≤ 0) g f (S.find i 0) = g (S.find i 0) := if_pos (zero i).le
      simp only [rest, M, pub, kept, σ₀, at', u]; rfl
    have := zero i
    generalize S.find i 0 = e at this ⊢; obtain ⟨e, rfl⟩ := e
    simp only [outset]; rw [Ride.run_bind, ((L.each e).2.2 h).1.1, PMF.bind_map]
    exact congrArg _ (funext fun r => (step_map ..).trans (by rw [((((L.each e).2.2 h).2 μ r).1 this).1]; rfl))
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Ride.assoc ..)))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    refine (congrArg (PMF.bind · _) (each_map (h := h) (f := fun e => (S.life e).honest.sample) (fun e r => (r, ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h)) fun e => (Ride.run_bind ..).trans (congrArg _ (funext fun r => step_map ..)))).trans
      ((PMF.bind_map ..).trans (congrArg _ (funext fun f => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_)))
    simp only [M, σ₀, at']; rfl
  simp only [rest, World.steps_at]
  exact real_steps L more h μ f _ (run.bounded ..)
/-- **The services with links and more files hide as their copies do.** -/
theorem sites_below {more more' : _ → RA X} {b q p ε} (near : Below (extended (real y) y (more ∘ draws S L.first)) (extended (feigned y) S.toKits.blank (more' ∘ draws S L.first)) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S more x).world ((program S L.first more').world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p) ε := by
  let Y := copies (K := S.toKits) (more' ∘ draws S L.first); let told := leakOfAll fun e => (S.life e).node.tells (y e)
  have e : extended (feigned y) S.toKits.blank (more' ∘ draws S L.first) = (Y.layer told).world (Y.begin told) := congrArg (Y.layer told).world (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))))
  rw [e] at near
  have := ((real_below L more).trans (Wrap.near (w := turns S X) (c := also (plainly (S.toKits.service y)) X) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => ?_) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L Y)
  · rwa [zero_add, add_zero] at this
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _ + (S.turns.pass σ m).isLeft.toNat; cases (S.turns.pass σ m).isLeft <;> simp
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
  simp only [turns, Sites.turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
omit L
variable {more} {f : ℕ} (few : ∀ r, (more r).QueryBound f)
include few
theorem service_asks {a} (good : ∀ i, ∃ V f b z o, Nonempty (((S.node i).narrow V f).Good b z o a)) : (service S more x).AsksAtMost (S.m * a + f) a 0 := asks_also (S.service_asks good) fun _ => few _
theorem program_asks {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) (first) : (program S first more).Asks (S.n * (9 * once + 14) + f) (turn sizes once asks) :=
  ⟨qb_done (ManyProofsKit.qb_bind (Nat.zero_add (S.n * _) ▸ ManyProofsKit.qb_bind Sites.quiet fun _ => qb_done (qb_each fun e => Life.begin_asks (good.life e) ..) _) fun _ => qb_done (few _) _) _, (S.program_asks good).2⟩
end FlashProve.Compiler.Joint
