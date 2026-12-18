-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Staggered.Carry

/-! As in Proofs/Staggered, for any interface: a world gives a staggered one, which keeps back what is published until it is asked for.
A run of the second is a function of a run of the first. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Tied
open Statements Proofs.Wrapper
open Proofs.Prover (Coupled)
open Proofs.Staggered (placed placed_cases same_bind)

/-- What is published at once, and what is shown when it is asked for. -/
structure Lens where
  inner : Interface
  (Item File Now : Type)
  see : inner.Published → Item → File
  now : inner.Published → Now
  nothing : inner.Package

abbrev Lens.outer (L : Lens) : Interface :=
  { L.inner with Mode := L.inner.Mode ⊕ L.Item, Published := L.Now, BatchString := L.inner.BatchString ⊕ L.File }

variable {L : Lens}
local notation "I" => Lens.inner L
local notation "K" => Lens.outer L

def up (x : Shown I) : Shown K := (.inl x.1, .inl x.2.1, x.2.2)
def asked (pub : (I).Published) (i : L.Item) : Shown K := (.inr i, .inr (L.see pub i), [])
abbrev kept (u : ServiceView K) : List Bool := u.batches.map (·.1.isLeft)

@[reducible] def lifted (V : World PMF I) : World PMF K where
  State := (I).Published × List Bool × V.State
  start := V.start.map fun x => (x.1, L.now x.2.1, x.2.1, [], x.2.2)
  draw := V.draw
  query s i := (V.query s.2.2 i).map fun x => (x.1, s.1, s.2.1, x.2)
  batch s b := b.mode.elim (fun m => (V.batch s.2.2 ⟨m, b.members⟩).map fun x => (up x.1, s.1, s.2.1 ++ [true], x.2))
    fun i => PMF.pure (asked s.1 i, s.1, s.2.1 ++ [false], s.2.2)
  ask s k a := (placed s.2.1 k).elim (PMF.pure (none, s)) fun j => (V.ask s.2.2 j a).map fun x => (x.1, s.1, s.2.1, x.2)

variable (sched : ServiceView (L.outer) → Option (Batch (L.outer).Mode)) (pub : (L.inner).Published)

/-- The view in which all is published at the start. -/
def ahead (u : ServiceView K) : ServiceView I :=
  { u with
    published := pub
    batches := u.batches.filterMap fun x => x.1.getLeft?.bind fun m => x.2.1.getLeft?.map (m, ·, x.2.2)
    asks := u.asks.filterMap fun a => (placed (kept u) a.1).map (·, a.2) }

def Shows (u : ServiceView K) : Prop := u.published = L.now pub ∧ ∀ turn ∈ u.batches, turn.2.1.getRight? = turn.1.getRight?.map (L.see pub)

theorem ahead_bitChecks (u : ServiceView K) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (x) :
    (ahead pub { u with batches := u.batches ++ [x] }).asks = (ahead pub u).asks :=
  List.filterMap_congr fun a m => by
    have := ok a m
    simp only [placed, kept]
    rw [List.map_append, List.getElem?_append_left (by simpa), List.take_append_of_le_length (by simpa using this.le)]

theorem ahead_up (u : ServiceView K) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (x) :
    ahead pub { u with batches := u.batches ++ [up x] } = { ahead pub u with batches := (ahead pub u).batches ++ [x] } := by
  have := ahead_bitChecks pub u ok (up x)
  simp only [ahead] at this ⊢
  rw [this, List.filterMap_append]; rfl

theorem ahead_asked (u : ServiceView K) (ok : ∀ a ∈ u.asks, a.1 < u.batches.length) (i) :
    ahead pub { u with batches := u.batches ++ [asked pub i] } = ahead pub u := by
  have := ahead_bitChecks pub u ok (asked pub i)
  simp only [ahead] at this ⊢
  rw [this]; simp [asked]

theorem ahead_bitCheck (u : ServiceView K) (k x) : ahead pub { u with asks := u.asks ++ [(k, x)] } =
    (placed (kept u) k).elim (ahead pub u) fun j => { ahead pub u with asks := (ahead pub u).asks ++ [(j, x)] } := by
  cases e : placed (kept u) k <;> simp only [kept] at e <;>
    simp only [ahead, kept, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, e, Option.map, Option.elim, List.append_nil]

def adversary : Adversary K → ℕ → ServiceView K → Adversary I
  | .stop, _, _ => .stop
  | .query i next, m, u => .query i fun x => adversary (next x) m { u with trace := u.trace ++ [(i, x)] }
  | .sample b next, m, u => .sample b fun x => adversary (next x) m { u with randomSamples := u.randomSamples ++ [x.val] }
  | .nextBatch _, 0, _ => .stop
  | .nextBatch next, m + 1, u => (sched u).elim .stop fun b => b.mode.elim
      (fun _ => .nextBatch fun x => adversary (next (up x)) m { u with batches := u.batches ++ [up x] })
      fun i => adversary (next (asked pub i)) m { u with batches := u.batches ++ [asked pub i] }
  | .ask k what next, m, u => (placed (kept u) k).elim (adversary (next none) m { u with asks := u.asks ++ [(k, what, none)] })
      fun j => .ask j what fun x => adversary (next x) m { u with asks := u.asks ++ [(k, what, x)] }

/-- The staggered view, as far as these answers determine it. -/
def replay : Adversary K → ℕ → ServiceView K → List (Shown I) → List (ℕ × (I).Ask × Option (I).Answer) → Trace → List ℕ → ServiceView K
  | .stop, _, u, _, _, _, _ => u
  | .query _ next, m, u, bs, ps, qs, cs => qs.head?.elim u fun q => replay (next q.2) m { u with trace := u.trace ++ [q] } bs ps qs.tail cs
  | .sample b next, m, u, bs, ps, qs, cs => cs.head?.elim u fun c =>
      replay (next (Fin.ofNat (b + 1) c)) m { u with randomSamples := u.randomSamples ++ [c] } bs ps qs cs.tail
  | .nextBatch _, 0, u, _, _, _, _ => u
  | .nextBatch next, m + 1, u, bs, ps, qs, cs => (sched u).elim u fun b => b.mode.elim
      (fun _ => bs.head?.elim u fun x => replay (next (up x)) m { u with batches := u.batches ++ [up x] } bs.tail ps qs cs)
      fun i => replay (next (asked pub i)) m { u with batches := u.batches ++ [asked pub i] } bs ps qs cs
  | .ask k what next, m, u, bs, ps, qs, cs => (placed (kept u) k).elim (replay (next none) m { u with asks := u.asks ++ [(k, what, none)] } bs ps qs cs)
      fun _ => ps.head?.elim u fun p => replay (next p.2.2) m { u with asks := u.asks ++ [(k, what, p.2.2)] } bs ps.tail qs cs

def Tracks (F : ServiceView I → ServiceView K) (v : ServiceView I) (a : Adversary K) (m : ℕ) (u : ServiceView K) : Prop :=
  ∀ bs ps qs cs, F ⟨v.commitment, v.published, v.batches ++ bs, v.asks ++ ps, v.trace ++ qs, v.randomSamples ++ cs⟩ =
    replay sched pub a m u bs ps qs cs

def scheduler (F : ServiceView I → ServiceView K) (v : ServiceView I) : Option (Batch (I).Mode) :=
  (sched (F v)).bind fun b => b.mode.getLeft?.map (⟨·, b.members⟩)

variable {sched pub} in
theorem Tracks.now {F v a m u} (t : Tracks sched pub F v a m u) : F v = replay sched pub a m u [] [] [] [] := by
  simpa using t [] [] [] []

theorem steps_coupled (V : World PMF I) (F) (a : Adversary K) : ∀ m m' (u : ServiceView K) s q r, m ≤ m' → a.Bounded q r u.batches.length →
    (∀ a ∈ u.asks, a.1 < u.batches.length) → Shows pub u → ∀ v l, v = ahead pub u → l = kept u → Tracks sched pub F v a m u →
    Coupled (fun u v => u = F v ∧ v = ahead pub u ∧ Shows pub u) ((lifted V).steps sched a m u (pub, l, s))
      (V.steps (scheduler sched F) (adversary sched pub a m u) m' v s) := by
  induction a with
  | stop =>
    intro m m' u s q r le B ok shows v l e _ t
    simp only [adversary, World.steps]
    exact Coupled.pure ⟨by rw [t.now, replay], e, shows⟩
  | query i next ih =>
    rintro m m' u s q r le B ok shows v l rfl rfl t
    simp only [adversary, World.steps, bind_is, PMF.bind_map]
    refine same_bind _ fun x => ih _ m m' { u with trace := u.trace ++ [(i, x.1)] } _ _ _ le (B.2 _) ok shows _ _ rfl rfl fun bs ps qs cs => ?_
    simpa [replay] using t bs ps ((i, x.1) :: qs) cs
  | sample b next ih =>
    rintro m m' u s q r le B ok shows v l rfl rfl t
    simp only [adversary, World.steps, bind_is]
    refine same_bind _ fun x => ih _ m m' { u with randomSamples := u.randomSamples ++ [x.1] } _ _ _ le (B _) ok shows _ _ rfl rfl fun bs ps qs cs => ?_
    simpa [replay] using t bs ps qs (x.1 :: cs)
  | nextBatch next ih =>
    rintro (_ | m) m' u s q r le B ok shows v l rfl rfl t
    · simp only [adversary, World.steps]
      exact Coupled.pure ⟨by rw [t.now, replay], rfl, shows⟩
    have more (x : Shown K) : ∀ a ∈ u.asks, a.1 < (u.batches ++ [x]).length := fun a m => (ok a m).trans_le (by simp)
    have now := t.now
    rw [World.steps]
    rcases e : sched u with _ | ⟨mode | i, members⟩ <;> simp only [adversary, replay, e, Option.elim, Sum.elim_inl, Sum.elim_inr, List.head?] at now ⊢
    · rw [World.steps]
      exact Coupled.pure ⟨now.symm, rfl, shows⟩
    · obtain _ | m' := m'
      · omega
      simp only [World.steps, scheduler, now, e, Option.bind, Sum.getLeft?, Option.map, bind_is, PMF.bind_map]
      refine same_bind _ fun x => ih _ m m' { u with batches := u.batches ++ [up x.1] } _ q r (by omega) (by simpa using B _) (more _)
        ⟨shows.1, List.forall_mem_append.2 ⟨shows.2, List.forall_mem_singleton.2 rfl⟩⟩ _ _ (ahead_up pub u ok _).symm (by simp [kept, up]) fun bs ps qs cs => ?_
      simpa [replay, e] using t (x.1 :: bs) ps qs cs
    · simp only [bind_is, PMF.pure_bind]
      refine ih _ m m' { u with batches := u.batches ++ [asked pub i] } _ q r (by omega) (by simpa using B _) (more _)
        ⟨shows.1, List.forall_mem_append.2 ⟨shows.2, List.forall_mem_singleton.2 rfl⟩⟩ _ _ (ahead_asked pub u ok _).symm (by simp [kept, asked]) fun bs ps qs cs => ?_
      simpa [replay, e] using t bs ps qs cs
  | ask k what next ih =>
    rintro m m' u s q r le ⟨-, lt, B⟩ ok shows v l rfl rfl t
    have more (x : Option (K).Answer) : ∀ a ∈ u.asks ++ [(k, what, x)], a.1 < u.batches.length :=
      List.forall_mem_append.2 ⟨ok, List.forall_mem_singleton.2 lt⟩
    have view := ahead_bitCheck pub u k
    rw [World.steps]
    cases e : placed (kept u) k <;> simp only [adversary, e, Option.elim] at view ⊢
    · simp only [bind_is, PMF.pure_bind]
      refine ih _ m m' { u with asks := u.asks ++ [(k, what, none)] } _ _ _ le (B _) (more _) shows _ _ (view _).symm rfl fun bs ps qs cs => ?_
      simpa only [replay, e, Option.elim] using t bs ps qs cs
    · rename_i j
      simp only [World.steps, bind_is, PMF.bind_map]
      refine same_bind _ fun x => ih _ m m' { u with asks := u.asks ++ [(k, what, x.1)] } _ _ _ le (B _) (more _) shows _ _ (view _).symm rfl fun bs ps qs cs => ?_
      simpa only [replay, e, Option.elim, List.head?, List.tail, List.append_assoc, List.singleton_append] using t bs ((j, what, x.1) :: ps) qs cs

theorem bounded (a : Adversary K) : ∀ m (u : ServiceView K) q r seen, a.Bounded q r seen →
    (adversary sched pub a m u).Bounded q r ((kept u).count true) := by
  induction a with
  | stop => intros; trivial
  | query i next ih => exact fun m u q r _ B => ⟨B.1, fun x => ih x m { u with trace := u.trace ++ [(i, x)] } _ _ _ (B.2 x)⟩
  | sample b next ih => exact fun m u q r _ B x => ih x m { u with randomSamples := u.randomSamples ++ [x.1] } _ _ _ (B x)
  | nextBatch next ih =>
    rintro (_ | m) u q r _ B
    · trivial
    have k x := ih x m { u with batches := u.batches ++ [x] } _ _ _ (B x)
    rw [adversary]
    rcases sched u with _ | ⟨mode | i, members⟩
    · trivial
    · intro x; simpa [kept, up] using k (up x)
    · simpa [kept, asked] using k (asked pub i)
  | ask k what next ih =>
    rintro m u q r _ ⟨pos, -, B⟩
    have rest x := ih x m { u with asks := u.asks ++ [(k, what, x)] } _ _ _ (B x)
    rw [adversary, placed]
    split
    · next e =>
      refine ⟨pos, lt_of_lt_of_le ?_ ((List.take_sublist (k + 1) _).count_le true), rest⟩
      rw [List.take_succ, e]; simp
    · exact Staggered.bounded_mono _ (Nat.sub_le ..) (rest none)

def limitsOf (limits : Limits (I).Mode) : Limits (K).Mode := { limits with admits := Sum.elim limits.admits fun _ r => r = [] }

theorem reduces {limits : Limits (I).Mode} (run : Run K (limitsOf limits)) : ∃ (run' : Run I limits) (F : ServiceView I → ServiceView K),
    run'.batchCount = run.batchCount ∧ ∀ V : World PMF I, Coupled (fun u v => u = F v ∧ ∃ pub, v = ahead pub u ∧ Shows pub u)
      ((lifted V).experiment run.scheduler run.adversary run.batchCount) (V.experiment run'.scheduler run'.adversary run.batchCount) := by
  let F (v : ServiceView I) := replay run.scheduler v.published (run.adversary v.commitment (L.now v.published)) run.batchCount
    { commitment := v.commitment, published := L.now v.published } v.batches v.asks v.trace v.randomSamples
  refine ⟨⟨scheduler run.scheduler F, fun c p => adversary run.scheduler p (run.adversary c (L.now p)) run.batchCount { commitment := c, published := L.now p },
    run.batchCount, fun v b e => ?_, fun c p => bounded _ _ _ _ { commitment := c, published := L.now p } _ _ _ (run.bounded c (L.now p)), run.few⟩, F, rfl, fun V => ?_⟩
  · obtain ⟨⟨mode | i, members⟩, m, e⟩ := Option.mem_bind_iff.1 e <;> cases e
    exact run.fits _ _ m
  · simp only [World.experiment, bind_is, PMF.bind_map]
    exact same_bind _ fun x => (steps_coupled run.scheduler x.2.1 V F _ _ _ { commitment := x.1, published := L.now x.2.1 } _ _ _ le_rfl (run.bounded _ _)
      nofun ⟨rfl, nofun⟩ _ _ rfl rfl fun _ _ _ _ => rfl).mono fun _ _ _ _ k => ⟨k.1, _, k.2⟩

variable {limits : Limits L.inner.Mode} {E : Service L.inner} {Z : Service L.outer}
  (real : ∀ (run : Run L.outer (limitsOf limits)) h, (Z.world.experiment run.scheduler run.adversary run.batchCount).run h =
    (lifted (atHash E h)).experiment run.scheduler run.adversary run.batchCount)

include real in
theorem holds {property} (k : HoldsInEveryRun E limits property) :
    HoldsInEveryRun Z (limitsOf limits) fun h u => ∃ pub, Shows pub u ∧ property h (ahead pub u) := by
  intro run h u m
  obtain ⟨run', F, count, c⟩ := reduces run
  rw [real] at m
  obtain ⟨v, mv, -, pub, rfl, shows⟩ := (c _).left m
  exact ⟨pub, shows, k run' h _ (by rwa [run_experiment, count])⟩

variable {A B : Type}

@[reducible] def simulator (S : ServiceSimulator I A B) : ServiceSimulator K A B where
  State := (I).Published × List Bool × S.State
  start count := (S.start count).map fun x => (x.1, L.now x.2.1, x.2.1, [], x.2.2)
  query s i := (S.query s.2.2 i).map fun x => (x.1, s.1, s.2.1, x.2)
  batch s mode l told := mode.elim (fun m => (S.batch s.2.2 m l told).map fun x => (.inl x.1, x.2.1, s.1, s.2.1 ++ [true], x.2.2))
    fun i => PMF.pure (.inr (L.see s.1 i), fun _ => L.nothing, s.1, s.2.1 ++ [false], s.2.2)
  ask s k a told := (placed s.2.1 k).elim (PMF.pure (none, s)) fun j => (S.ask s.2.2 j a told).map fun x => (x.1, s.1, s.2.1, x.2)

def leakOf (leak : Batch (I).Mode → PMF (A × B)) (nothing : A × B) (turn : Batch (K).Mode) : PMF (A × B) :=
  turn.mode.elim (leak ⟨·, turn.members⟩) fun _ => PMF.pure nothing

theorem ideal_eq (S : ServiceSimulator I A B) (leak nothing N) (run : Run K (limitsOf limits)) :
    ((simulator S).world (leakOf leak nothing) N).experiment run.scheduler run.adversary run.batchCount =
      (lifted (S.world leak N)).experiment run.scheduler run.adversary run.batchCount := by
  refine Worlds.experiment (V := (simulator S).world (leakOf leak nothing) N) (V' := lifted (S.world leak N)) (R := fun _ s t => ∃ pub σ, ∃ T : List (Option B), s = ((pub, T.map (·.isSome), σ), T.map (·.getD nothing.2)) ∧
    t = (pub, T.map (·.isSome), σ, T.filterMap id)) ⟨?_, rfl, ?_, ?_, ?_⟩ run
  · simp only [ServiceSimulator.world, PMF.map_comp]
    exact Lift.maps fun x => ⟨rfl, rfl, _, _, [], rfl, rfl⟩
  · rintro - _ _ i ⟨pub, σ, T, rfl, rfl⟩
    simp only [ServiceSimulator.world, PMF.map_comp]
    exact Lift.maps fun x => ⟨rfl, _, _, T, rfl, rfl⟩
  · rintro _ _ _ ⟨m | i, members⟩ ⟨pub, σ, T, rfl, rfl⟩ - admits
    · simp only [ServiceSimulator.world, leakOf, Sum.elim_inl, bind_is, pure_is, PMF.bind_map, PMF.map_bind, PMF.pure_map]
      exact Lift.same fun told => Lift.same fun x => Lift.pure ⟨rfl, pub, x.2.2, T ++ [some told.2], by simp, by simp⟩
    · obtain rfl : members = [] := List.map_eq_nil_iff.1 admits
      simp only [ServiceSimulator.world, leakOf, Sum.elim_inr, bind_is, pure_is, PMF.pure_bind]
      exact Lift.pure ⟨rfl, pub, σ, T ++ [none], by simp, by simp⟩
  · rintro _ _ _ k a ⟨pub, σ, T, rfl, rfl⟩ -
    obtain ⟨e | e, p⟩ | ⟨b, j, e, p, at', -⟩ := placed_cases T k
    iterate 2
      simp only [ServiceSimulator.world, List.getElem?_map, e, p, Option.map, Option.elim, PMF.pure_map]
      exact Lift.pure ⟨rfl, _, _, T, rfl, rfl⟩
    simp only [ServiceSimulator.world, List.getElem?_map, e, p, at', Option.map, Option.elim, PMF.map_comp]
    exact Lift.maps fun x => ⟨rfl, _, _, T, rfl, rfl⟩

include real in
theorem hides {S : ServiceSimulator I A B} {leak ε} (nothing) (k : ZeroKnowledgeBy S E leak limits ε) :
    ZeroKnowledgeBy (simulator S) Z (leakOf leak nothing) (limitsOf limits) ε := by
  intro run
  obtain ⟨run', F, count, c⟩ := reduces run
  have image (V) : (lifted V).experiment run.scheduler run.adversary run.batchCount = (V.experiment run'.scheduler run'.adversary run.batchCount).map F :=
    (PMF.map_id _).symm.trans ((c V).map_eq fun _ _ k => k.1)
  obtain ⟨near, consistent⟩ := k run'
  rw [count] at near consistent
  dsimp only
  rw [ideal_eq]
  constructor
  · refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ (F ⁻¹' E)).trans near)
    simp only [Prob, real run]
    simp only [image, run_experiment, PMF.toOuterMeasure_map_apply]
  · rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left] at consistent ⊢
    intro u m
    obtain ⟨v, mv, -, pub, rfl, -⟩ := (c _).left m
    exact consistent mv

end Proofs.Tied
