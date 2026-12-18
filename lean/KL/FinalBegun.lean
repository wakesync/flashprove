-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBegun.lean: statements 4 and 5 for kits on one commitment to the weights that are begun at any turn, from a list fixed ahead. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.LaterStep
import KL.FinalKits
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve.Compiler.Kits (placed)
open Function
variable {n : ℕ} (I : Interface) (M : Fin n → Type)
/-- Services side by side that pick the mode of a batch. -/
abbrev Interface.kits : Interface := KL.naming (I.all M)
/-- Nothing is shown at the start. A turn is one of before, or shows a kit's first files. -/
abbrev Interface.begun : Interface := { I.kits M with Mode := (Σ i, M i) ⊕ Fin n, Published := Unit, BatchFile := (I.kits M).BatchFile ⊕ Commitment × I.Published }
variable {I M} [Inhabited I.Package] {N A B : Type}
/-- **Kits as they come.** The common draw is made at the start; a kit starts at its first turn. The state notes which turns were of before, and their kits. -/
def Service.begun (route : (Σ i, M i) → List ClientRequest → Σ i, M i) (draw : RandomizedOracleAlgorithm N) (kit : ∀ i, Service (I.moded (M i)))
    (outset : ∀ i, N → RandomizedOracleAlgorithm (Commitment × I.Published × (kit i).State)) : Service (I.begun M) where
  State := N × (∀ i, Option (Commitment × I.Published × (kit i).State)) × List Bool × List (Fin n)
  start := draw.bind fun drawn => .done (default, (), drawn, fun _ => none, [], [])
  batch := fun (drawn, made, old, who) move requests => match move with
    | .inr i => ((made i).elim (outset i drawn) .done).bind fun y => .done (.inr (y.1, y.2.1), default, drawn, update made i (some y), old ++ [false], who)
    | .inl asked => let mode := route asked requests; ((made mode.1).elim (outset _ drawn) .done).bind fun y => ((kit _).batch y.2.2 mode.2 requests).bind fun z =>
      .done (.inl (mode, z.1), z.2.1, drawn, update made _ (some (y.1, y.2.1, z.2.2)), old ++ [true], who ++ [mode.1])
  part := fun (drawn, made, old, who) turn ask => let no := .done (none, drawn, made, old, who)
    (placed old turn).elim no fun batch => who[batch]?.elim no fun i => (made i).elim no fun y => ((kit i).part y.2.2 ((who.take batch).count i) ask).bind fun z => .done (z.1, drawn, update made i (some (y.1, y.2.1, z.2)), old, who)
/-- The simulator makes all kits ahead and shows each when it is begun. -/
def ServiceSimulator.begun (below : ServiceSimulator (I.kits M) A B) : ServiceSimulator (I.begun M) (Option A) (Option B) where
  State := (I.kits M).Published × List Bool × below.State
  start count := (below.start count).map fun x => (x.1, (), x.2.1, [], x.2.2)
  query state input := (below.query state.2.2 input).map fun x => (x.1, state.1, state.2.1, x.2)
  batch state
    | .inl mode, requests, some told => (below.batch state.2.2 mode requests told).map fun x => (.inl x.1, x.2.1, state.1, state.2.1 ++ [true], x.2.2)
    | move, _, _ => PMF.pure (.inr (state.1 (move.elim (·.1) id)), default, state.1, state.2.1 ++ [false], state.2.2)
  part state turn ask told := match placed state.2.1 turn, told with
    | some batch, some told => (below.part state.2.2 batch ask told).map fun x => (x.1, state.1, state.2.1, x.2)
    | _, _ => PMF.pure (none, state)
/-- To begin a kit tells nothing but that it happens; it has no request and counts as a turn. -/
def leakBegun {Mode ι : Type} (leak : Batch Mode → PMF (A × B)) : Batch (Mode ⊕ ι) → PMF (Option A × Option B)
  | ⟨.inl mode, members⟩ => (leak ⟨mode, members⟩).map (Prod.map some some)
  | ⟨.inr _, _⟩ => PMF.pure (none, none)
def Limits.begun {Mode : Type} (limits : Limits Mode) (ι : Type) : Limits (Mode ⊕ ι) := { limits with admits := Sum.elim limits.admits fun _ => (· = []) }
/-- The view with all first files at the start, and only the turns of before. -/
def ServiceView.ahead (view : ServiceView (I.begun M)) (published : (I.kits M).Published) : ServiceView (I.kits M) :=
  { view with
    published
    batches := view.batches.filterMap fun | (.inl mode, .inl file, packages) => some (mode, file, packages) | _ => none
    parts := view.parts.filterMap fun asked => (placed (view.batches.map (·.1.isLeft)) asked.1).map (·, asked.2) }
/-- The property holds for some first files of all kits, among them those that were shown. -/
def Begun (property : ServiceView (I.kits M) → Prop) (view : ServiceView (I.begun M)) : Prop :=
  ∃ published, property (view.ahead published) ∧ ∀ shown ∈ view.batches, shown.1.elim (fun _ => shown.2.1.isLeft) fun i => shown.2.1 = .inr (published i)

namespace Beginning
open FlashProve FlashProve.Compiler Posting
open Kits (count_less together)
open RandomizedOracleAlgorithm (each)
variable (sched : ServiceView (I.begun M) → Option (Batch (I.begun M).Mode)) (pub : (I.kits M).Published)
def build : Adversary (I.begun M) → ℕ → ServiceView (I.begun M) → List Bool → Posting.Tree (I.kits M) (ServiceView (I.begun M))
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, k, v, old => .query x fun d => build (next d) k { v with queryLog := v.queryLog ++ [(x, d)] } old
  | .sample b next, k, v, old => .sample b fun d => build (next d) k { v with randomSamples := v.randomSamples ++ [d.val] } old
  | .nextBatch next, k + 1, v, old => let rest (s : Shown (I.begun M)) := build (next s) k { v with batches := v.batches ++ [s] } (old ++ [s.1.isLeft]); match sched v with
    | none => .stop v
    | some ⟨.inl m, l⟩ => .nextBatch v ⟨m, l⟩ fun y => rest (.inl m, .inl y.2.1, y.2.2)
    | some ⟨.inr i, _⟩ => rest (.inr i, .inr (pub i), [])
  | .askPart t a next, k, v, old => let rest p := build (next p) k { v with parts := v.parts ++ [(t, a, p)] } old
    (placed old t).elim (rest none) fun i => .askPart i a rest
theorem after {α β : Type} {p p' : PMF α} (e : p = p') (k : α → PMF β) : p.bind k = p'.bind k := e ▸ rfl
theorem placed_lt {old t i} (e : placed old t = some i) : i < old.count true ∧ old[t]? = some true := by
  obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact ⟨count_less c, c⟩
theorem placed_more {old t} (lt : t < List.length old) (b) : placed (old ++ [b]) t = placed old t := by simp only [placed, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
variable {sched pub} {admits : (Σ i, M i) → List ClientRequest → Prop} (fits : ∀ v, ∀ b ∈ sched v, Sum.elim admits (fun _ => (· = [])) b.mode (b.members.map (·.1)))
include fits
theorem build_ok : ∀ (D : Adversary (I.begun M)) k v old q p s, D.Bounded q p s → (build sched pub D k v old).Batches (fun b => admits b.mode (b.members.map (·.1))) ∧ (build sched pub D k v old).erase.Bounded q p (old.count true)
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
theorem build_ideal {S : ServiceSimulator (I.kits M) A B} {leak c} : ∀ (D : Adversary (I.begun M)) k m v σ (kept : List (Option B)), k ≤ m →
    (build sched pub D k v (kept.map (·.isSome))).out (S.world leak c) m (σ, kept.filterMap id) = (S.begun.world (leakBegun leak) c).steps sched D k v ((pub, kept.map (·.isSome), σ), kept)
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
      · erw [Later.part_some u]; simp only [ServiceSimulator.begun, e]; erw [PMF.pure_map, Later.pure_then]
    | some i =>
      obtain ⟨b, u, w⟩ := at' _ _ _ e
      erw [Option.elim_some, Tree.out, Later.part_some u, Later.part_some w]
      conv_rhs => enter [1]; simp only [ServiceSimulator.begun, e]
      exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (build_ideal (next _) _ _ _ _ _ le).symm)))))
  | .nextBatch next, k + 1, m + 1, v, σ, kept, le => by
    have ih s v σ b m (le : k ≤ m) := build_ideal (S := S) (leak := leak) (c := c) (next s) k m v σ (kept ++ [b]) le
    simp only [List.map_append, List.filterMap_append] at ih
    rw [build, World.steps]
    rcases e : sched v with _ | ⟨x | i, l⟩
    · rfl
    · refine (PMF.bind_bind ..).trans (Eq.symm ((PMF.bind_bind ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun t => (PMF.bind_bind ..).trans ((PMF.bind_map ..).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => ?_))))))))))
      exact (PMF.pure_bind ..).trans ((ih _ _ _ (some t.2) m (by omega)).trans (Eq.symm (PMF.pure_bind ..)))
    · cases List.map_eq_nil_iff.1 (fits _ _ e)
      have := ih (.inr i, .inr (pub i), []) { v with batches := v.batches ++ [(.inr i, .inr (pub i), [])] } σ none (m + 1) (by omega)
      erw [List.append_nil] at this
      refine this.trans (Eq.symm ?_)
      exact (PMF.bind_bind ..).trans ((PMF.pure_bind ..).trans ((PMF.bind_bind ..).trans ((PMF.pure_bind ..).trans (PMF.pure_bind ..))))
variable {route} {draw : RandomizedOracleAlgorithm N} {kit : ∀ i, Service (I.moded (M i))} {outset} {h : Hash}
theorem build_real {ν} : ∀ (D : Adversary (I.begun M)) k m v made old who, k ≤ m → (∀ i ∈ who, Option.isSome (made i)) →
    ((Service.begun route draw kit outset).world.at h).steps sched D k v (ν, made, old, who) = ((each (outset · ν)).run h).bind fun f =>
      (build sched (fun i => (((made i).getD (f i)).1, ((made i).getD (f i)).2.1)) D k v old).out ((KL.routed route (together draw kit outset)).world.at h) m (fun i => ((made i).getD (f i)).2.2, who)
  | .stop, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _ => (PMF.bind_const ..).symm
  | .nextBatch _, _ + 1, 0, _, _, _, _, le, _ => absurd le (by omega)
  | .query x next, _, _, _, _, _, _, le, r => (PMF.pure_bind ..).trans ((build_real (next _) _ _ _ _ _ _ le r).trans (congrArg _ (funext fun _ => Eq.symm (PMF.pure_bind ..))))
  | .sample _ next, _, _, _, _, _, _, le, r => (congrArg (PMF.bind _) (funext fun _ => build_real (next _) _ _ _ _ _ _ le r)).trans (PMF.bind_comm ..)
  | .askPart t a next, k, m, v, made, old, who, le, r => by
    have ih p v made := build_real (ν := ν) (next p) k m v made old who le
    simp only [build, World.steps]
    conv_lhs => enter [1]; simp only [World.at, Service.world, Service.begun]
    obtain _ | b := placed old t; · exact (PMF.pure_bind ..).trans (ih _ _ _ r)
    simp only [Option.elim_some, Tree.out]
    conv_rhs => enter [2, f, 1]; simp only [World.at, Service.world, KL.routed, together, Service.all]
    cases e : who[b]? with
    | none => exact (PMF.pure_bind ..).trans ((ih _ _ _ r).trans (congrArg _ (funext fun _ => Eq.symm (PMF.pure_bind ..))))
    | some i =>
      obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (r i (List.mem_of_getElem? e))
      simp only [Option.elim_some, u, Option.getD_some, Ride.run_map, bind]
      refine (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun z => (ih _ _ _ fun j c => ?_).trans (congrArg _ (funext fun f => ?_)))) ((PMF.bind_comm ..).trans (congrArg _ (funext fun f => Eq.symm (PMF.bind_map ..)))))
      · by_cases x : j = i; exacts [by subst x; simp, by simpa [x] using r j c]
      simp only [comp_def]
      congr 2 <;> funext j <;> by_cases x : j = i <;> first | (subst x; simp [u]) | simp [x]
  | .nextBatch next, k + 1, m + 1, v, made, old, who, le, r => by
    have ih s v made old who m (le : k ≤ m) := build_real (ν := ν) (next s) k m v made old who le
    have first {β : Type} (i) (G : (∀ j, Commitment × I.Published × (kit j).State) → PMF β) : (((each (outset · ν)).run h).bind fun f => G fun j => (made j).getD (f j)) =
        (((made i).elim (outset i ν) .done).run h).bind fun y => ((each (outset · ν)).run h).bind fun f => G fun j => (update made i (some y) j).getD (f j) := by
      cases u : made i with
      | some y => exact Eq.symm ((PMF.pure_bind ..).trans (by rw [← u, update_eq_self]))
      | none =>
        conv_lhs => rw [Star.each_first (g := (outset · ν)) i fun _ _ => rfl]
        simp only [PMF.bind_bind, PMF.bind_map, comp_def]
        refine congrArg _ (funext fun y => congrArg _ (funext fun f => congrArg G (funext fun j => ?_)))
        by_cases x : j = i; exacts [by subst x; simp [u], by simp [x]]
    have more i y j (c : j ∈ who ++ [i]) : (update made i (some y) j).isSome := by
      by_cases x : j = i; exacts [by subst x; simp, by simpa [x] using r j (by simpa [x] using c)]
    simp only [build, World.steps]
    rcases e : sched v with _ | ⟨x | i, l⟩
    · exact (PMF.bind_const ..).symm
    · refine Eq.trans ?_ (first (route x (l.map (·.1))).1 fun y => Tree.out ((KL.routed route (together draw kit outset)).world.at h) (.nextBatch v ⟨x, l⟩ fun s => build sched (fun i => ((y i).1, (y i).2.1)) (next (.inl x, .inl s.2.1, s.2.2)) k
        { v with batches := v.batches ++ [(.inl x, .inl s.2.1, s.2.2)] } (old ++ [true])) (m + 1) (fun i => (y i).2.2, who)).symm
      simp only [Tree.out]
      conv_lhs => enter [1]; simp only [World.at, Service.world, Service.begun]
      conv_rhs => enter [2, y, 2, f, 1]; simp only [World.at, Service.world, KL.routed, together, Service.all, update_self, Option.getD_some]
      simp only [bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
      refine (PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.bind_bind ..).trans (Eq.trans (congrArg _ (funext fun z => (PMF.pure_bind ..).trans ((ih _ _ _ _ _ m (by omega) (more _ _)).trans (congrArg _ (funext fun f => ?_)))))
        ((PMF.bind_comm ..).trans (congrArg _ (funext fun f => Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun z => PMF.pure_bind ..)))))))))
      dsimp only
      congr 2 <;> funext j <;> by_cases c : j = (route x (l.map (·.1))).1 <;> first | (subst c; simp) | simp [c]
    · cases List.map_eq_nil_iff.1 (fits _ _ e)
      refine Eq.trans ?_ (first i fun y => Tree.out ((KL.routed route (together draw kit outset)).world.at h) (build sched (fun i => ((y i).1, (y i).2.1)) (next (.inr i, .inr ((y i).1, (y i).2.1), [])) k
        { v with batches := v.batches ++ [(.inr i, .inr ((y i).1, (y i).2.1), [])] } (old ++ [false])) (m + 1) (fun i => (y i).2.2, who)).symm
      simp only [update_self, Option.getD_some]
      exact (after ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_map ..)) _).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => ih _ _ _ _ _ (m + 1) (by omega) fun j c => more _ _ j (List.mem_append_left _ c))))
omit fits
/-- The view below is the view above, with all first files ahead. -/
theorem build_view {s : Service (I.kits M)} {root w} : ∀ (D : Adversary (I.begun M)) k m v σ q p, D.Bounded q p v.batches.length → (∀ x ∈ v.parts, x.1 < v.batches.length) →
    (∀ shown ∈ v.batches, shown.1.elim (fun _ => shown.2.1.isLeft) fun i => shown.2.1 = .inr (pub i)) → let t := build sched pub D k v (v.batches.map (·.1.isLeft))
    InStep root (v.ahead pub) t → w ∈ ((s.world.at h).steps (scheduler root) t.erase m (v.ahead pub) σ).support → Begun (· = w) (back root w)
  | .stop, _, _, v, _, _, _, _, _, c | .nextBatch _, 0, _, v, _, _, _, _, _, c => fun i u => by
    cases (PMF.mem_support_pure_iff ..).1 u; rw [back, i]; exact ⟨pub, rfl, c⟩
  | .query x next, k, m, v, _, _, _, b, a, c => fun i u => let ⟨y, _, u⟩ := (PMF.mem_support_bind_iff ..).1 u; build_view (next y.1) k m { v with queryLog := v.queryLog ++ [(x, y.1)] } _ _ _ (b.2 _) a c (i.query _) u
  | .sample x next, k, m, v, _, _, _, b, a, c => fun i u => let ⟨y, _, u⟩ := (PMF.mem_support_bind_iff ..).1 u; build_view (next y) k m { v with randomSamples := v.randomSamples ++ [y.val] } _ _ _ (b _) a c (i.sample _) u
  | .askPart t x next, k, m, v, _, _, _, b, a, c => by
    have ih y σ := build_view (s := s) (root := root) (w := w) (next y) k m { v with parts := v.parts ++ [(t, x, y)] } σ _ _ (b.2.2 _) (List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2 b.2.1⟩) c
    simp only [ServiceView.ahead, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, build] at ih ⊢
    revert ih; cases placed (v.batches.map (·.1.isLeft)) t <;> intro ih i u
    · simp only [Option.map_none, List.append_nil] at ih; exact ih _ _ i u
    · obtain ⟨y, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact ih _ _ (i.part _) u
  | .nextBatch next, k + 1, m, v, _, _, _, b, a, c => by
    have ih y m σ e := build_view (s := s) (root := root) (w := w) (next y) k m { v with batches := v.batches ++ [y] } σ _ _ (by rw [List.length_append]; exact b _) (fun x u => by have := a x u; simp; omega)
      (List.forall_mem_append.2 ⟨c, List.forall_mem_singleton.2 e⟩)
    have same y : v.parts.filterMap (fun x => (placed (v.batches.map (·.1.isLeft) ++ [y]) x.1).map (·, x.2)) = _ := List.filterMap_congr fun x u => by rw [placed_more (by simpa using a x u)]
    simp only [ServiceView.ahead, List.filterMap_append, List.map_append, List.map_singleton, same, build] at ih ⊢
    have stop (e : back root (v.ahead pub) = v) (u : w ∈ (PMF.pure (v.ahead pub)).support) : Begun (· = w) (back root w) := by cases (PMF.mem_support_pure_iff ..).1 u; rw [e]; exact ⟨pub, rfl, c⟩
    rcases sched v with _ | ⟨x | j, l⟩ <;> intro i u
    · exact stop (congrArg (·.1) (i [] [] [] [])) u
    · obtain _ | m := m; · exact stop (congrArg (·.1) (i [] [] [] [])) u
      simp only [Tree.erase, World.steps, show scheduler root _ = _ from congrArg (·.2) (i [] [] [] []), Tree.replay] at u
      obtain ⟨y, z, u⟩ := (PMF.mem_support_bind_iff ..).1 u
      obtain ⟨_, -, rfl⟩ := Ride.mem_map_run z
      exact ih (.inl x, .inl _, _) _ _ rfl (i.batch (x, _, _)) u
    · have := ih (.inr j, .inr (pub j), []) m
      simp only [List.filterMap_cons, List.filterMap_nil, List.append_nil] at this
      exact this _ rfl i u
variable {limits : Limits (Σ i, M i)} (run : Run (I.begun M) (limits.begun (Fin n)))
def root (c : Commitment) (p : (I.kits M).Published) := build run.scheduler p (run.adversary c ()) run.batchCount { commitment := c, published := () } []
def below : Run (I.kits M) limits := have ok c p := build_ok (pub := p) run.fits _ run.batchCount { commitment := c, published := () } [] _ _ _ (run.bounded c ())
  ⟨scheduler (root run), fun c p => (root run c p).erase, run.batchCount, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, run.few⟩
theorem real : ((Service.begun route draw kit outset).world.experiment run.scheduler run.adversary run.batchCount).run h =
    (back (root run) <$> (KL.routed route (together draw kit outset)).world.experiment (scheduler (root run)) (fun c p => (root run c p).erase) run.batchCount).run h := by
  rw [Extending.run_map, World.experiment_at, World.experiment_at]
  refine Eq.trans ?_ (Extending.experiment_back _ (root run) _).symm
  refine ((after (Ride.run_map ..) _).trans (PMF.bind_map ..)).trans (Eq.symm ((after (Ride.run_bind ..) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun ν => ?_)))))
  exact (after (Ride.run_map ..) _).trans ((PMF.bind_map ..).trans (build_real (route := route) (draw := draw) (outset := outset) (h := h) (ν := ν) run.fits (run.adversary default ()) _ run.batchCount { commitment := default, published := () } (fun _ => none) [] [] le_rfl nofun).symm)
omit run
theorem holds {P} (k : HoldsInEveryRun (KL.routed route (together draw kit outset)) limits P) : HoldsInEveryRun (Service.begun route draw kit outset) (limits.begun _) fun h => Begun (P h) := fun run h v m => by
  rw [real, Extending.run_map] at m
  obtain ⟨w, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have := k (below run) h w u
  rw [World.experiment_at] at u
  obtain ⟨s, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
  obtain ⟨p, c⟩ := build_view (pub := s.2.1) _ _ _ { commitment := s.1, published := () } _ _ _ (run.bounded ..) nofun nofun (fun _ _ _ _ => rfl) u
  exact ⟨p, (congrArg (P h) c.1).mpr this, c.2⟩
theorem hides {S : ServiceSimulator (I.kits M) A B} {leak ε} (k : ZeroKnowledgeBy S (KL.routed route (together draw kit outset)) leak limits ε) :
    ZeroKnowledgeBy (S.begun.extend (Star.same _).remembering) (Service.begun route draw kit outset) (leakBegun leak) (limits.begun _) ε := Star.remembered fun run => by
  have e : run.ideal S.begun (leakBegun leak) = ((S.world leak run.batchCount).experiment (scheduler (root run)) (fun c p => (root run c p).erase) run.batchCount).map (back (root run)) :=
    Eq.symm ((Extending.experiment_back (S.world leak run.batchCount) (root run) _).trans ((PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun s => (build_ideal run.fits _ _ _ _ _ [] le_rfl).symm)))))))
  have := Later.near_map (back (root run)) (k (below run)).1
  rw [e]; unfold VerifiableInference.Prob at this ⊢; simp only [real]; exact this
theorem asks {a} (quiet : draw.QueryBound 0) (k : ∀ i, (∀ ν, (outset i ν).QueryBound a) ∧ ∀ σ, (∀ m l, ((kit i).batch σ m l).QueryBound a) ∧ ∀ t x, ((kit i).part σ t x).QueryBound 0) : (Service.begun route draw kit outset).AsksAtMost 0 (a + a) 0 := by
  refine ⟨fun _ => True, qb_done quiet _, KL.always_true _, fun ⟨ν, made, old, who⟩ _ => ⟨fun m l => ⟨?_, KL.always_true _⟩, fun t x => ⟨?_, KL.always_true _⟩⟩⟩
  · have one i : ((made i).elim (outset i ν) .done).QueryBound a := by cases made i; exacts [(k i).1 ν, trivial]
    cases m; exacts [ManyProofsKit.qb_bind (one _) fun _ => qb_done (((k _).2 _).1 ..) _, ManyProofsKit.qb_bind (one _) fun _ => trivial]
  simp only [Service.begun]
  obtain _ | b := placed old t; · trivial
  simp only [Option.elim_some]; obtain _ | i := who[b]?; · trivial
  simp only [Option.elim_some]; cases made i; exacts [trivial, qb_done (((k _).2 _).2 ..) _]
end Beginning
end VerifiableInference
namespace KL.Final.Beside
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference Counted
variable {J : Beside} (tables : J.Tables) (x : J.Secrets)
variable (J) in
abbrev interfaceBegun : Interface := (Ride.Linked Unit ℕ).begun fun i => Option (J.member i).Places
def unruledBegun : Service J.interfaceBegun := .begun (route x) J.masters (fun i => (J.member i).unruled (tables i) (x i)) fun i drawn =>
  Kits.outset ((J.member i).node (tables i)) (x i) (((J.site i).troupe (tables i)).written J.size (drawn ∘ J.master i))
/-- **The service**: as Beside.service, but a kit commits and proves its first copies only at its first turn. -/
def serviceBegun : Service J.interfaceBegun := (unruledBegun tables x).underRule endRule
def drawnBegun {count} (tables : Fin (count + 1) → J.Tables) (x : J.Secrets) (keys : Option (KeyPlan J.interfaceBegun.Call)) : Service J.interfaceBegun := Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruledBegun (tables c) x
def simulatorBegun := (ServiceSimulator.begun (I := Ride.Linked Unit ℕ) (simulator tables x)).extend (Star.same _).remembering
variable {tables x}
theorem Proof.foundBegun [Lifetime] (renews : ∀ i, (J.member i).Renews) (k : Tied tables x) :
    HoldsInEveryRun (unruledBegun tables x) (J.limits.begun _) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Begun (I := Ride.Linked Unit ℕ) (Served x hash) view :=
  fun run h v m finds hash e => (Beginning.holds (I := Ride.Linked Unit ℕ) (Proof.found renews k) run h v m).imp fun _ => And.imp_left (· finds hash e)
set_option maxHeartbeats 800000 in
theorem Proof.asksBegun (room : J.HasRoom) : (unruledBegun tables x).AsksAtMost 0 (2 ^ 54 + 2 ^ 54) 0 := by
  let P i := (J.site i).provider.taking (tables i)
  have each {A : Star.Node ℕ} {V f b z o a} (g : (A.narrow V f).Good b z o a) (y) (L : Labels _ (Option ℕ)) {N : Type} (w : N → _) : let s := (A.service y).grading L
      (∀ ν, RandomizedOracleAlgorithm.QueryBound (α := Commitment × List ProofFiles × s.State) (Kits.outset A y (w ν)) a) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound a) ∧ ∀ t x, (s.part σ t x).QueryBound 0 :=
    ⟨fun _ => Nat.zero_add a ▸ ManyProofsKit.qb_bind g.form.draws.1 fun r => qb_done (Star.Node.start_asks g y _) _, fun σ => ((Star.Node.service_asks g y).2 σ).imp_left fun k m _ => k m _⟩
  refine Beginning.asks (Proof.masters tables x ▸ Kits.Sites.quiet) fun i => ?_
  obtain ⟨r, q, u⟩ := Rooms.Proof.steady (P i).toStaff
  obtain ⟨g⟩ := r.1.nodeGood (C := (P i).troupe.best) (trees := 2 ^ 26) (budget := (J.site i).budget) (asks := 2 ^ 54) (first := (P i).somePlaces) (blank := (P i).blank) (V := fun _ => False) (admits := fun _ _ => False) r.2 q
    (by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact (Rooms.Proof.idle (P i).toStaff m).met) (by norm_num) (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some (Rooms.Proof.work (P i)) (by norm_num) u ⟨le_rfl, le_rfl⟩ (room.renews i).1.1
  exact each (A := (J.member i).node (tables i)) g (x i) { Member.classes with label := (J.member i).score (x i) } _
/-- **4 for kits begun at any turn.** -/
theorem completenessBegun [Lifetime] (tied : Tied tables x) (renews : ∀ i, (J.member i).Renews) : HoldsInEveryRun (serviceBegun tables x) (J.limits.begun _) fun hash => Begun (I := Ride.Linked Unit ℕ) (Served x hash) :=
  fun run h view seen => Compiler.Proof.underRule_of_found (Proof.foundBegun renews tied) (fun _ _ _ => id) run h view seen h rfl
end KL.Final.Beside
