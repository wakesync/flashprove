-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingBegunGame.lean: services that make their first files only when a turn needs them serve and hide as those that make them at the start. After KL/FinalBegun. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.FinalBegun
import KL.LaterWrap
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve.Compiler.Kits (placed)
open Function
variable (I : Interface) (ι X : Type)
/-- Nothing is shown at the start. A turn is a turn of the underlying service, or shows some of the first files. -/
abbrev Interface.coming : Interface := { I with Mode := I.Mode ⊕ ι, Published := Unit, BatchFile := I.BatchFile ⊕ X }
variable {I ι X} [Inhabited I.Package] [Nonempty X] {N A B C : Type} {see : I.Published → List I.BatchFile → ι → X}
/-- **Files as they come.** The state notes which turns were turns of the underlying service. -/
def Service.coming (core : Service { I with Published := Unit }) (make : core.State → ι → RandomizedOracleAlgorithm (X × core.State)) : Service (I.coming ι X) where
  State := core.State × List Bool
  start := core.start.bind fun y => .done (y.1, (), y.2.2, [])
  batch state move requests := match move with
    | .inl mode => (core.batch state.1 mode requests).bind fun y => .done (.inl y.1, y.2.1, y.2.2, state.2 ++ [true])
    | .inr i => (make state.1 i).bind fun y => .done (.inr y.1, default, y.2, state.2 ++ [false])
  part state turn ask := (placed state.2 turn).elim (.done (none, state)) fun batch => (core.part state.1 batch ask).bind fun y => .done (y.1, y.2, state.2)
variable (see) in
/-- The simulator makes all first files ahead and shows each when its turn comes. What shows may follow the files of earlier turns. -/
def ServiceSimulator.coming (below : ServiceSimulator I A B) : ServiceSimulator (I.coming ι X) (Option A) (Option B) where
  State := (I.Published × List I.BatchFile) × List Bool × below.State
  start count := (below.start count).map fun x => (x.1, (), (x.2.1, []), [], x.2.2)
  query state input := (below.query state.2.2 input).map fun x => (x.1, state.1, state.2.1, x.2)
  batch state
    | .inl mode, requests, some told => (below.batch state.2.2 mode requests told).map fun x => (.inl x.1, x.2.1, (state.1.1, state.1.2 ++ [x.1]), state.2.1 ++ [true], x.2.2)
    | move, _, _ => PMF.pure (.inr (move.elim (fun _ => Classical.ofNonempty) (see state.1.1 state.1.2)), default, state.1, state.2.1 ++ [false], state.2.2)
  part state turn ask told := match placed state.2.1 turn, told with
    | some batch, some told => (below.part state.2.2 batch ask told).map fun x => (x.1, state.1, state.2.1, x.2)
    | _, _ => PMF.pure (none, state)
/-- The view with all first files at the start, and only the turns of the underlying service. -/
def ServiceView.before (view : ServiceView (I.coming ι X)) (published : I.Published) : ServiceView I :=
  { view with
    published
    batches := view.batches.filterMap fun | (.inl mode, .inl file, packages) => some (mode, file, packages) | _ => none
    parts := view.parts.filterMap fun asked => (placed (view.batches.map (·.1.isLeft)) asked.1).map (·, asked.2) }
def filesOf (turns : List (Shown (I.coming ι X))) : List I.BatchFile := turns.filterMap (·.2.1.getLeft?)
variable (see) in
/-- The property holds for some first files, among them all that were shown. -/
def Came (property : ServiceView I → Prop) (view : ServiceView (I.coming ι X)) : Prop := ∃ published, property (view.before published) ∧
  ∀ (turn : ℕ) (shown : Shown (I.coming ι X)), view.batches[turn]? = some shown → shown.1.elim (fun _ => shown.2.1.isLeft) fun i => shown.2.1 = .inr (see published (filesOf (view.batches.take turn)) i)
/-- What is told ahead of a turn of the underlying service; nothing for the others. -/
def onTurns {Mode ι A : Type} (told : Batch Mode → A) : Batch (Mode ⊕ ι) → Option A
  | ⟨.inl mode, members⟩ => some (told ⟨mode, members⟩)
  | ⟨.inr _, _⟩ => none

namespace Coming
open FlashProve FlashProve.Compiler Posting
open Beginning (after placed_lt placed_more)
variable (see) (sched : ServiceView (I.coming ι X) → Option (Batch (I.coming ι X).Mode)) (pub : I.Published)
def build : Adversary (I.coming ι X) → ℕ → ServiceView (I.coming ι X) → List Bool → Posting.Tree I (ServiceView (I.coming ι X))
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, k, v, old => .query x fun d => build (next d) k { v with queryLog := v.queryLog ++ [(x, d)] } old
  | .sample b next, k, v, old => .sample b fun d => build (next d) k { v with randomSamples := v.randomSamples ++ [d.val] } old
  | .nextBatch next, k + 1, v, old => let rest (s : Shown (I.coming ι X)) := build (next s) k { v with batches := v.batches ++ [s] } (old ++ [s.1.isLeft]); match sched v with
    | none => .stop v
    | some ⟨.inl m, l⟩ => .nextBatch v ⟨m, l⟩ fun y => rest (.inl m, .inl y.2.1, y.2.2)
    | some ⟨.inr i, _⟩ => rest (.inr i, .inr (see pub (filesOf v.batches) i), [])
  | .askPart t a next, k, v, old => let rest p := build (next p) k { v with parts := v.parts ++ [(t, a, p)] } old
    (placed old t).elim (rest none) fun i => .askPart i a rest
theorem files_more (l : List (Shown (I.coming ι X))) (y) : filesOf (l ++ [y]) = filesOf l ++ y.2.1.getLeft?.toList := by rw [filesOf, List.filterMap_append]; obtain ⟨_, _ | _, _⟩ := y <;> rfl
variable {see sched pub} {admits : I.Mode → List ClientRequest → Prop} (fits : ∀ v, ∀ b ∈ sched v, Sum.elim admits (fun _ => (· = [])) b.mode (b.members.map (·.1)))
include fits
theorem build_ok : ∀ (D : Adversary (I.coming ι X)) k v old q p s, D.Bounded q p s → (build see sched pub D k v old).Batches (fun b => admits b.mode (b.members.map (·.1))) ∧ (build see sched pub D k v old).erase.Bounded q p (old.count true)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, _, _, _, b => ⟨fun d => (build_ok (next d) _ _ _ _ _ _ (b.2 d)).1, b.1, fun d => (build_ok (next d) _ _ _ _ _ _ (b.2 d)).2⟩
  | .sample _ next, _, _, _, _, _, _, b => ⟨fun d => (build_ok (next d) _ _ _ _ _ _ (b d)).1, fun d => (build_ok (next d) _ _ _ _ _ _ (b d)).2⟩
  | .askPart t _ next, k, _, old, _, _, _, b => by
    have ih d v := build_ok (next d) k v old _ _ _ (b.2.2 d)
    rw [build]
    cases e : placed old t
    exacts [(ih ..).imp_right (·.mono le_rfl (Nat.sub_le ..)), ⟨fun _ => (ih ..).1, b.1, (placed_lt e).1, fun _ => (ih ..).2⟩]
  | .nextBatch next, k + 1, v, old, _, _, _, b => by
    have ih d v old := build_ok (next d) k v old _ _ _ (b d)
    rw [build]
    rcases e : sched v with _ | ⟨m | i, l⟩
    exacts [⟨trivial, trivial⟩, ⟨⟨fits _ _ e, fun _ => (ih ..).1⟩, fun _ => by simpa using (ih _ _ (old ++ [true])).2⟩, by simpa using ih _ _ (old ++ [false])]
theorem build_ideal {S : ServiceSimulator I A B} {leak c} : ∀ (D : Adversary (I.coming ι X)) k m v σ (kept : List (Option B)), k ≤ m →
    (build see sched pub D k v (kept.map (·.isSome))).out (S.world leak c) m (σ, kept.filterMap id) = ((S.coming see).world (leakBegun leak) c).steps sched D k v (((pub, filesOf v.batches), kept.map (·.isSome), σ), kept)
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => rfl
  | .nextBatch _, _ + 1, 0, _, _, _, le => absurd le (by omega)
  | .query x next, _, _, _, _, _, le => (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (build_ideal (next _) _ _ _ _ _ le).symm)))))
  | .sample _ next, _, _, _, _, _, le => congrArg (PMF.bind _) (funext fun _ => build_ideal (next _) _ _ _ _ _ le)
  | .askPart t a next, k, m, v, σ, kept, le => by
    have at' : ∀ (L : List (Option B)) t, ∀ i ∈ placed (L.map (·.isSome)) t, ∃ b, L[t]? = some (some b) ∧ (L.filterMap id)[i]? = some b := by
      intro L t i e
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      induction L generalizing t with
      | nil => cases c
      | cons x L ih => rcases x with _ | x <;> rcases t with _ | t <;> simp at c ⊢ <;> simpa using ih t (by simpa using c) (if_pos (by simpa using c))
    rw [build, World.steps]
    cases e : placed (kept.map (·.isSome)) t with
    | none =>
      refine (build_ideal (next _) _ _ _ _ _ le).trans (Eq.symm ?_)
      cases u : kept[t]?
      · erw [Later.part_none u, Later.pure_then]
      · erw [Later.part_some u]; simp only [ServiceSimulator.coming, e]; erw [PMF.pure_map, Later.pure_then]
    | some i =>
      obtain ⟨b, u, w⟩ := at' _ _ _ e
      erw [Option.elim_some, Tree.out, Later.part_some u, Later.part_some w]
      conv_rhs => enter [1]; simp only [ServiceSimulator.coming, e]
      exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (build_ideal (next _) _ _ _ _ _ le).symm)))))
  | .nextBatch next, k + 1, m + 1, v, σ, kept, le => by
    have ih s v σ b m (le : k ≤ m) := build_ideal (S := S) (leak := leak) (c := c) (next s) k m v σ (kept ++ [b]) le
    simp only [List.map_append, List.filterMap_append] at ih
    rw [build, World.steps]
    rcases e : sched v with _ | ⟨x | i, l⟩
    · rfl
    · refine (PMF.bind_bind ..).trans (Eq.symm ((PMF.bind_bind ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun t => (PMF.bind_bind ..).trans ((PMF.bind_map ..).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => ?_))))))))))
      refine (PMF.pure_bind ..).trans ((ih _ _ _ (some t.2) m (by omega)).trans (Eq.symm ((PMF.pure_bind ..).trans ?_)))
      rw [files_more]; rfl
    · cases List.map_eq_nil_iff.1 (fits _ _ e)
      have := ih (.inr i, .inr (see pub (filesOf v.batches) i), []) { v with batches := v.batches ++ [(.inr i, .inr (see pub (filesOf v.batches) i), [])] } σ none (m + 1) (by omega)
      erw [List.append_nil, files_more, List.append_nil] at this
      refine this.trans (Eq.symm ?_)
      exact (PMF.bind_bind ..).trans ((PMF.pure_bind ..).trans ((PMF.bind_bind ..).trans ((PMF.pure_bind ..).trans (PMF.pure_bind ..))))
variable (see) in
/-- At this hash function, "rest" draws what isn't made yet, and so gives the files and state of the service s. -/
structure Fills (h : Hash) (s : Service I) (core : Service { I with Published := Unit }) (make : core.State → ι → RandomizedOracleAlgorithm (X × core.State)) where
  rest : core.State → PMF (I.Published × s.State)
  ok : core.State → List I.BatchFile → Prop
  start : ∀ G : _ → _ → PMF (ServiceView (I.coming ι X)), ((s.start.run h).bind fun y => G y.1 y.2) = (core.start.run h).bind fun y => (rest y.2.2).bind (G y.1)
  batch : ∀ σ past, ok σ past → ∀ m l (G : _ → _ → _ → PMF (ServiceView (I.coming ι X))), ((rest σ).bind fun z => ((s.batch z.2 m l).run h).bind fun y => G y.1 y.2.1 (z.1, y.2.2)) = ((core.batch σ m l).run h).bind fun y => (rest y.2.2).bind (G y.1 y.2.1)
  made : ∀ σ past, ok σ past → ∀ i (G : _ → _ → PMF (ServiceView (I.coming ι X))), ((rest σ).bind fun z => G (see z.1 past i) z) = ((make σ i).run h).bind fun y => (rest y.2).bind (G y.1)
  part : ∀ σ past, ok σ past → ∀ t a (G : _ → _ → PMF (ServiceView (I.coming ι X))), ((rest σ).bind fun z => ((s.part z.2 t a).run h).bind fun y => G y.1 (z.1, y.2)) = ((core.part σ t a).run h).bind fun y => (rest y.2).bind (G y.1)
  started : ∀ y ∈ (core.start.run h).support, ok y.2.2 []
  kept : ∀ σ past, ok σ past → (∀ m l, ∀ y ∈ ((core.batch σ m l).run h).support, ok y.2.2 (past ++ [y.1])) ∧ (∀ i, ∀ y ∈ ((make σ i).run h).support, ok y.2 past) ∧ ∀ t a, ∀ y ∈ ((core.part σ t a).run h).support, ok y.2 past
variable {h : Hash} {s : Service I} {core : Service { I with Published := Unit }} {make : core.State → ι → RandomizedOracleAlgorithm (X × core.State)}
theorem build_real (F : Fills see h s core make) : ∀ (D : Adversary (I.coming ι X)) k m v σ old, k ≤ m → F.ok σ (filesOf v.batches) →
    ((Service.coming core make).world.at h).steps sched D k v (σ, old) = (F.rest σ).bind fun z => (build see sched z.1 D k v old).out (s.world.at h) m z.2
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => (PMF.bind_const ..).symm
  | .nextBatch _, _ + 1, 0, _, _, _, le, _ => absurd le (by omega)
  | .query x next, _, _, _, _, _, le, r => (PMF.pure_bind ..).trans ((build_real F (next _) _ _ _ _ _ le (by exact r)).trans (congrArg _ (funext fun _ => Eq.symm (PMF.pure_bind ..))))
  | .sample _ next, _, _, _, _, _, le, r => (congrArg (PMF.bind _) (funext fun _ => build_real F (next _) _ _ _ _ _ le (by exact r))).trans (PMF.bind_comm ..)
  | .askPart t a next, k, m, v, σ, old, le, r => by
    have ih p v σ := build_real F (next p) k m v σ old le
    simp only [build, World.steps]
    conv_lhs => enter [1]; simp only [World.at, Service.world, Service.coming]
    obtain _ | b := placed old t; · exact (PMF.pure_bind ..).trans (ih _ _ _ (by exact r))
    simp only [Option.elim_some, Ride.run_map, bind]
    refine (PMF.bind_map ..).trans ((Star.bind_on fun y u => ih _ _ _ (by exact (F.kept σ _ r).2.2 _ _ y u)).trans ?_)
    exact (F.part σ _ r b a fun p z => (build see sched z.1 (next p) k { v with parts := v.parts ++ [(t, a, p)] } old).out (s.world.at h) m z.2).symm
  | .nextBatch next, k + 1, m + 1, v, σ, old, le, r => by
    have ih y v σ old m (le : k ≤ m) := build_real F (next y) k m v σ old le
    simp only [build, World.steps]
    rcases e : sched v with _ | ⟨x | i, l⟩
    · exact (PMF.bind_const ..).symm
    · let shown (p : ℕ → I.Package) := (l.zipIdx.filter (·.1.2)).map fun member => (member.1.1, p member.2)
      refine Eq.trans ?_ ((F.batch σ _ r x (l.map (·.1)) fun f p z => (build see sched z.1 (next (.inl x, .inl f, shown p)) k { v with batches := v.batches ++ [(.inl x, .inl f, shown p)] } (old ++ [true])).out (s.world.at h) m z.2).symm.trans
        (congrArg _ (funext fun z => Eq.symm ((after (Ride.run_map ..) _).trans (PMF.bind_map ..)))))
      refine (after ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_map ..)) _).trans ((PMF.bind_map ..).trans (Star.bind_on fun y u => ?_))
      exact ih _ _ _ _ m (by omega) (by erw [files_more]; exact (F.kept σ _ r).1 _ _ y u)
    · cases List.map_eq_nil_iff.1 (fits _ _ e)
      refine Eq.trans ?_ (F.made σ _ r i fun y z => (build see sched z.1 (next (.inr i, .inr y, [])) k { v with batches := v.batches ++ [(.inr i, .inr y, [])] } (old ++ [false])).out (s.world.at h) (m + 1) z.2).symm
      exact (after ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_map ..)) _).trans ((PMF.bind_map ..).trans (Star.bind_on fun y u => ih _ _ _ _ (m + 1) (by omega) (by erw [files_more, List.append_nil]; exact (F.kept σ _ r).2.1 _ y u)))
omit fits
/-- The view below is the view above, with all first files ahead. -/
theorem build_view {s : Service I} {root w} : ∀ (D : Adversary (I.coming ι X)) k m v σ q p, D.Bounded q p v.batches.length → (∀ x ∈ v.parts, x.1 < v.batches.length) →
    (∀ (t : ℕ) (shown : Shown (I.coming ι X)), v.batches[t]? = some shown → shown.1.elim (fun _ => shown.2.1.isLeft) fun i => shown.2.1 = .inr (see pub (filesOf (v.batches.take t)) i)) → let t := build see sched pub D k v (v.batches.map (·.1.isLeft))
    InStep root (v.before pub) t → w ∈ ((s.world.at h).steps (scheduler root) t.erase m (v.before pub) σ).support → Came see (· = w) (back root w)
  | .stop, _, _, v, _, _, _, _, _, c | .nextBatch _, 0, _, v, _, _, _, _, _, c => fun i u => by
    cases (PMF.mem_support_pure_iff ..).1 u; rw [back, i]; exact ⟨pub, rfl, c⟩
  | .query x next, k, m, v, _, _, _, b, a, c => fun i u => let ⟨y, _, u⟩ := (PMF.mem_support_bind_iff ..).1 u; build_view (next y.1) k m { v with queryLog := v.queryLog ++ [(x, y.1)] } _ _ _ (b.2 _) a c (i.query _) u
  | .sample x next, k, m, v, _, _, _, b, a, c => fun i u => let ⟨y, _, u⟩ := (PMF.mem_support_bind_iff ..).1 u; build_view (next y) k m { v with randomSamples := v.randomSamples ++ [y.val] } _ _ _ (b _) a c (i.sample _) u
  | .askPart t x next, k, m, v, _, _, _, b, a, c => by
    have ih y σ := build_view (s := s) (root := root) (w := w) (next y) k m { v with parts := v.parts ++ [(t, x, y)] } σ _ _ (b.2.2 _) (List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2 b.2.1⟩) c
    simp only [ServiceView.before, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, build] at ih ⊢
    revert ih; cases placed (v.batches.map (·.1.isLeft)) t <;> intro ih i u
    · simp only [Option.map_none, List.append_nil] at ih; exact ih _ _ i u
    · obtain ⟨y, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih _ _ (i.part _) u
  | .nextBatch next, k + 1, m, v, _, _, _, b, a, c => by
    have ih y m σ (e : y.1.elim (fun _ => y.2.1.isLeft) fun i => y.2.1 = .inr (see pub (filesOf v.batches) i)) := build_view (s := s) (root := root) (w := w) (next y) k m { v with batches := v.batches ++ [y] } σ _ _ (by rw [List.length_append]; exact b _) (fun x u => by have := a x u; simp; omega)
      fun t z u => by
        by_cases lt : t < v.batches.length
        · rw [List.take_append_of_le_length lt.le]; exact c t z (List.getElem?_append_left lt ▸ u)
        obtain ⟨long, rfl⟩ := List.getElem?_eq_some_iff.1 u
        obtain rfl : t = v.batches.length := by simp at long; omega
        simpa using e
    have same y : v.parts.filterMap (fun x => (placed (v.batches.map (·.1.isLeft) ++ [y]) x.1).map (·, x.2)) = _ := List.filterMap_congr fun x u => by rw [placed_more (by simpa using a x u)]
    simp only [ServiceView.before, List.filterMap_append, List.map_append, List.map_singleton, same, build] at ih ⊢
    have stop (e : back root (v.before pub) = v) (u : w ∈ (PMF.pure (v.before pub)).support) : Came see (· = w) (back root w) := by cases (PMF.mem_support_pure_iff ..).1 u; rw [e]; exact ⟨pub, rfl, c⟩
    rcases sched v with _ | ⟨x | j, l⟩ <;> intro i u
    · exact stop (congrArg (·.1) (i [] [] [] [])) u
    · obtain _ | m := m; · exact stop (congrArg (·.1) (i [] [] [] [])) u
      simp only [Tree.erase, World.steps, show scheduler root _ = _ from congrArg (·.2) (i [] [] [] []), Tree.replay] at u
      obtain ⟨y, z, u⟩ := (PMF.mem_support_bind_iff ..).1 u
      obtain ⟨_, -, rfl⟩ := Ride.mem_map_run z
      exact ih (.inl x, .inl _, _) _ _ rfl (i.batch (x, _, _)) u
    · have := ih (.inr j, .inr (see pub (filesOf v.batches) j), []) m
      simp only [List.filterMap_cons, List.filterMap_nil, List.append_nil] at this
      exact this _ rfl i u
variable {limits : Limits I.Mode} (run : Run (I.coming ι X) (limits.begun ι))
variable (see) in
def root (c : Commitment) (p : I.Published) := build see run.scheduler p (run.adversary c ()) run.batchCount { commitment := c, published := () } []
variable (see) in
def below : Run I limits := have ok c p := build_ok (see := see) (pub := p) run.fits _ run.batchCount { commitment := c, published := () } [] _ _ _ (run.bounded c ())
  ⟨scheduler (root see run), fun c p => (root see run c p).erase, run.batchCount, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, run.few⟩
theorem real (F : Fills see h s core make) : ((Service.coming core make).world.experiment run.scheduler run.adversary run.batchCount).run h =
    (back (root see run) <$> s.world.experiment (scheduler (root see run)) (fun c p => (root see run c p).erase) run.batchCount).run h := by
  rw [Extending.run_map, World.experiment_at, World.experiment_at]
  refine Eq.trans ?_ (Extending.experiment_back _ (root see run) _).symm
  refine ((after (Ride.run_map ..) _).trans (PMF.bind_map ..)).trans (Eq.trans (Star.bind_on fun y u => build_real run.fits F _ _ run.batchCount _ _ _ le_rfl (F.started y u)) ?_)
  exact (F.start fun c z => (root see run c z.1).out (s.world.at h) run.batchCount z.2).symm
omit run
variable (F : ∀ h, Fills see h s core make)
include F
theorem holds {P} (k : HoldsInEveryRun s limits P) : HoldsInEveryRun (Service.coming core make) (limits.begun _) fun h => Came see (P h) := fun run h v m => by
  rw [real run (F h), Extending.run_map] at m
  obtain ⟨w, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have := k (below see run) h w u
  rw [World.experiment_at] at u
  obtain ⟨s, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
  obtain ⟨p, c⟩ := build_view (see := see) (pub := s.2.1) _ _ _ { commitment := s.1, published := () } _ _ _ (run.bounded ..) nofun nofun (fun _ _ _ _ => rfl) u
  exact ⟨p, (congrArg (P h) c.1).mpr this, c.2⟩
theorem hides {S : ServiceSimulator I A B} {leak ε} (k : ZeroKnowledgeBy S s leak limits ε) :
    ZeroKnowledgeBy ((S.coming see).extend (Star.same _).remembering) (Service.coming core make) (leakBegun leak) (limits.begun _) ε := Star.remembered fun run => by
  have e : run.ideal (S.coming see) (leakBegun leak) = ((S.world leak run.batchCount).experiment (scheduler (root see run)) (fun c p => (root see run c p).erase) run.batchCount).map (back (root see run)) :=
    Eq.symm ((Extending.experiment_back (S.world leak run.batchCount) (root see run) _).trans ((PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun s => (build_ideal run.fits _ _ _ _ _ [] le_rfl).symm)))))))
  have := Later.near_map (back (root see run)) (k (below see run)).1
  rw [e]; unfold VerifiableInference.Prob at this ⊢; simp only [real run (F _)]; exact this
omit F
theorem asks {a b} (made : ∀ σ i, (make σ i).QueryBound b) (always : ∀ σ, (∀ m l, (core.batch σ m l).QueryBound b) ∧ ∀ t x, (core.part σ t x).QueryBound 0) (first : core.start.QueryBound a) : (Service.coming core make).AsksAtMost a b 0 := by
  refine ⟨fun _ => True, qb_done first _, KL.always_true _, fun σ _ => ⟨fun m l => ⟨?_, KL.always_true _⟩, fun t x => ⟨?_, KL.always_true _⟩⟩⟩
  · cases m; exacts [qb_done ((always _).1 ..) _, qb_done (made ..) _]
  simp only [Service.coming]
  cases placed σ.2 t; exacts [trivial, qb_done ((always _).2 ..) _]

/-! ## Clients that show their files later -/
open Later
variable {S : ServiceSimulator I A B} (O : Opening S N C) {join}
variable (see) in
abbrev opening : Opening (S.coming see) (Option N) C where
  Mark := Option O.Mark
  draft state
    | .inl mode, some now => (O.draft state.2.2 mode now).map fun z => (.inl z.1, fun i u => (z.2.1 i u).map (Prod.map id some), (state.1.1, state.1.2 ++ [z.1]), state.2.1 ++ [true], z.2.2)
    | move, _ => PMF.pure (.inr (move.elim (fun _ => Classical.ofNonempty) (see state.1.1 state.1.2)), fun _ _ => PMF.pure (default, none), state.1, state.2.1 ++ [false], state.2.2)
  lay state mark := (state.1, state.2.1, mark.elim state.2.2 (O.lay state.2.2))
variable {O}
def opening_good (g : Good O join) : Good (opening see O) fun m n c => m.elim (fun m => n.map (join m · c)) fun _ => none where
  inputs m := m.elim [] g.inputs
  Ahead l σ τ := σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ g.Ahead (l.filterMap id) σ.2.2 τ.2.2
  start σ := ⟨rfl, rfl, g.start _⟩
  sealed l σ τ r := fun | some m, a => g.sealed _ _ _ r.2.2 m (by simpa using a) | none, _ => nofun
  query := by rintro l ⟨_, _, σ⟩ ⟨_, _, τ⟩ y ⟨⟨⟩, ⟨⟩, r⟩ u; exact (g.query _ _ _ y r fun m a => u (some m) (by simpa using a)).map fun _ _ k => ⟨k.1, rfl, rfl, k.2⟩
  part := by
    rintro l ⟨_, old, σ⟩ ⟨_, _, τ⟩ k a t ⟨⟨⟩, ⟨⟩, r⟩
    simp only [ServiceSimulator.coming]
    cases placed old k <;> cases t
    exacts [.pure ⟨rfl, rfl, rfl, r⟩, .pure ⟨rfl, rfl, rfl, r⟩, .pure ⟨rfl, rfl, rfl, r⟩, (g.part _ _ _ _ _ _ r).map fun _ _ k => ⟨k.1, rfl, rfl, k.2⟩]
  batch := by
    rintro l ⟨p, old, σ⟩ ⟨_, _, τ⟩ m n x ⟨⟨⟩, ⟨⟩, r⟩
    have idle {α : Type} (z : α) : (draws (x.zipIdx.map fun _ => PMF.pure ((default : I.Package), (none : Option O.Mark)))).map (z, ·) = PMF.pure (z, x.map fun _ => (default, none)) := by
      rw [show (x.zipIdx.map fun _ => PMF.pure ((default : I.Package), (none : Option O.Mark))) = (x.map fun _ => (default, none)).map PMF.pure from List.ext_getElem (by simp) (by simp), draws_pure, PMF.pure_map]
    obtain m | i := m; obtain _ | n := n
    on_goal 2 =>
      refine .of (.map (g := fun b => ((.inl b.1.1, fun i u => (b.1.2.1 i u).map (Prod.map id some), (p.1, p.2 ++ [b.1.1]), old ++ [true], b.1.2.2), b.2.map (Prod.map id some))) (g.batch _ σ τ m n x r)
        fun a b k => ⟨congrArg _ k.1, k.2.1.trans (by simp), congrArg (p.1, p.2 ++ [·]) k.1, rfl, by simpa [List.filterMap_map, comp_def] using k.2.2⟩) rfl ?_
      simp only [whole, opening, PMF.bind_map, PMF.map_bind, comp_def, draws_seats, PMF.map_comp]; rfl
    all_goals exact .of (.pure (by exact ⟨rfl, List.ext_getElem (by simp) (by simp), rfl, rfl, by simpa [List.filterMap_map, comp_def] using r⟩)) rfl ((PMF.pure_bind ..).trans (idle ..))
  lay := fun
    | l, none, l', σ, τ, r, _ => ⟨r.1, r.2.1, by simpa using r.2.2⟩
    | l, some m, l', σ, τ, r, u => ⟨r.1, r.2.1, List.filterMap_append ▸ g.lay _ m _ _ _ (by simpa using r.2.2) fun m' a => u (some m') (by simpa using a)⟩
  rare := fun
    | _, .inl _, some _, z, u, _, _ => let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map (g.rare _ _ _ y v _ _)
    | _, .inl _, none, z, u, _, _ | _, .inr _, _, z, u, _, _ => by cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl
end Coming
end VerifiableInference
