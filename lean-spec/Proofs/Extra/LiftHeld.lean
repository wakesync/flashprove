-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftLayer
import Proofs.Goals.ExtraRunning
import Proofs.Held.Real

/-! Turns that show nothing: dropped tries and held proofs. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At Proofs.Held
section
variable {Keys K X W W' Pf : Type}

variable (Keys K X Pf) in
/-- It passes on the instances that are shown, and remembers them. -/
abbrev skipping : Layer Keys K X Pf K (Option X) (Option Pf) := ⟨List X, fun _ c => (c, []), fun _ y => y, fun μ y π => (π, μ ++ y.toList)⟩
def Shown (_ : K) (μ : List X) (l' : List (Option X × Option Pf)) (l : List (X × Pf)) : Prop :=
  l.map (·.1) = μ ∧ (l'.map (·.1)).reduceOption = μ ∧ l'.filter (· ≠ (none, none)) = l.map (Prod.map some some)
theorem skipping_fair {witness : List X → Option X → W' → Option W} {keys : Keys} {Ok' Ok} {k' k N : ℕ} (room : ∀ j < k', j < N → j < k)
    (ok : ∀ l x u, Ok' l (some x) u → l.reduceOption.length < N ∧ ∃ w ∈ witness l.reduceOption (some x) u, Ok l.reduceOption x w) : (skipping Keys K X Pf).Fair witness keys Ok' Ok k' k Shown where
  first _ := ⟨rfl, rfl, rfl⟩
  skip := by rintro c _ l' l _ u ⟨rfl, a, b⟩ - - ⟨⟩; exact ⟨by simp, by simpa [List.reduceOption_append] using a, by simpa using b⟩
  pass := by
    rintro c _ l' l _ u x ⟨rfl, a, b⟩ le lt fine ⟨⟩
    obtain ⟨few, w⟩ := a ▸ ok _ _ _ fine
    exact ⟨room _ (by omega) (by simpa using few), w, fun π => ⟨by simp, by simpa [List.reduceOption_append] using a, by rw [List.filter_append, b]; simp⟩⟩

variable (Z : StatefulProver Keys K X Pf) (N b : ℕ) (x : Z.Secrets) (keys : Keys) (k : ℕ) (h : Hash)
def tried (μ : List X) (y : Option X) (u : (Z.aborting N b).Witness) : Option Z.Witness := y.bind fun y =>
  if e : ∃ w, Z.Admits x μ y w ∧ ∀ keys s h, (u keys s).1.run h = (some <$> Z.prove keys s y w).run h then some e.choose else none
theorem tried_acts : (skipping Keys K X Pf).Acts (Z' := Z.aborting N b) (tried Z N b x) x x keys k h := by
  refine ⟨fun l p q => ∃ s, p = .pure s ∧ q = .pure (s, (l.map (·.1)).reduceOption), fun _ f g next => congrArg _ (funext fun y => ?_), ?_⟩
  · exact (PMF.pure_bind ..).symm.trans ((next y.1 _ _ ⟨y.2, rfl, rfl⟩).trans (PMF.pure_bind ..))
  rintro l _ _ y u ⟨s, rfl, rfl⟩ ⟨-, ok⟩ _ f g next
  replace next π s : f π s = g π (s, (l.map (·.1)).reduceOption ++ y.toList) := by
    simpa only [PMF.pure_bind] using next π _ (.pure (s, (l.map (·.1)).reduceOption ++ y.toList)) ⟨s, rfl, by cases y <;> simp [List.reduceOption_append]⟩
  simp only [PMF.pure_bind, StatefulProver.aborting, RandomizedAlgorithm.run_bind, Layer.make, Layer.route, PMF.bind_bind]
  obtain _ | y := y
  · rw [ok]; simp only [RandomizedAlgorithm.run_pure, PMF.pure_bind, Option.bind_none, Option.elim_none]; exact next ..
  · rw [show tried Z N b x _ (some y) u = _ from dif_pos ok.2, ok.2.choose_spec.2]
    simp only [Option.bind_some, Option.map_some, Option.elim_some, RandomizedAlgorithm.run_map, PMF.bind_map]
    exact congrArg _ (funext fun r => (PMF.pure_bind ..).trans (next ..))

def released (_ : List X) (_ : Option X) : PrecomputeCommand X W → Option W | .deliver _ u _ => some u | _ => none
def numbers (A : RandomizedAlgorithm Unit) : PMF (RandomizedAlgorithm Unit × List ℕ) := (A.withDraws.run h).map fun y => (A, y.2)
def allNumbers : List (RandomizedAlgorithm Unit) → PMF (List (RandomizedAlgorithm Unit × List ℕ))
  | [] => PMF.pure []
  | j :: rest => (numbers h j).bind fun y => (allNumbers rest).map (y :: ·)
theorem numbers_more (j) : ∀ l, allNumbers h (l ++ [j]) = (allNumbers h l).bind fun L => (numbers h j).map (L ++ [·])
  | [] => by simp only [List.nil_append, allNumbers, PMF.pure_bind, PMF.pure_map]; rfl
  | i :: l => by simp only [List.cons_append, allNumbers, numbers_more j l, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
theorem numbers_pick {γ} : ∀ l (i : ℕ) (k : _ → _ → PMF γ), (allNumbers h l).bind (fun L => k L[i]? (L.eraseIdx i)) = (l[i]?.elim (PMF.pure none) fun j => (numbers h j).map some).bind fun o => (allNumbers h (l.eraseIdx i)).bind (k o)
  | [], _, _ => by simp [allNumbers]
  | j :: l, 0, _ => by simp [allNumbers, PMF.bind_map, Function.comp_def]
  | j :: l, i + 1, k => by
    simp only [allNumbers, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.getElem?_cons_succ, List.eraseIdx_cons_succ, fun y => numbers_pick l i fun o L => k o (y :: L)]
    exact PMF.bind_comm ..
theorem mem_numbers : ∀ l, ∀ L ∈ (allNumbers h l).support, L.map (·.1) = l
  | [], _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | j :: l, _, m => by
    obtain ⟨y, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨L, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact congrArg _ (mem_numbers l L v)
theorem numbers_discard {α : Type} (A : RandomizedAlgorithm α) : numbers h (discard A) = (A.withDraws.run h).map fun y => (discard A, y.2) := by
  rw [numbers, show (discard A).withDraws = _ from draws_map (fun _ => ()) A, RandomizedAlgorithm.run_bind, PMF.map_bind]
  exact congrArg _ (funext fun _ => PMF.pure_map ..)
theorem on_support {α β : Type} {p : PMF α} {f g : α → PMF β} (e : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; exact tsum_congr fun a => by by_cases c : p a = 0; exacts [by simp [c], by rw [e a c]]

theorem held_acts : (skipping Keys K X Pf).Acts (Z' := Z.precomputing N) released x x keys k h := by
  refine ⟨fun _ p q => ∃ s first jobs μ, p = (allNumbers h jobs).map (s, first, ·) ∧ q = .pure (s, μ), fun _ f g next => ?_, ?_⟩
  · simp only [StatefulProver.precomputing, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind]
    rw [← draws_law (Z.start keys x), PMF.bind_map]
    exact congrArg _ (funext fun y => (PMF.pure_bind ..).symm.trans ((next y.1.1 _ _ ⟨y.1.2, y.2, [], [], Eq.symm (PMF.pure_map ..), rfl⟩).trans (PMF.pure_bind ..)))
  rintro l _ _ y u ⟨s, first, jobs, μ, rfl, rfl⟩ ⟨-, ok⟩ _ f g next
  replace next π s jobs μ : ((allNumbers h jobs).bind fun L => f π (s, first, L)) = g π (s, μ) := (PMF.bind_map ..).symm.trans ((next π _ _ ⟨s, first, jobs, μ, rfl, rfl⟩).trans (PMF.pure_bind ..))
  refine (PMF.bind_map ..).trans ?_
  simp only [PMF.pure_bind, PMF.bind_map, Function.comp_def, Layer.make, Layer.route]
  obtain ⟨z, u⟩ | ⟨z, u, i⟩ | i := u
  · cases ok
    simp only [StatefulProver.precomputing, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind, Option.bind_none, Option.elim_none]
    rw [← next _ _ (jobs ++ [discard (Z.prove keys s z u)]), numbers_more, numbers_discard]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  swap
  · cases ok
    simp only [StatefulProver.precomputing, RandomizedAlgorithm.run_pure, PMF.pure_bind, Option.bind_none, Option.elim_none]
    exact (numbers_pick h jobs i fun _ L => f none (s, first, L)).trans ((PMF.bind_const ..).trans (next ..))
  obtain ⟨rfl, -⟩ := ok
  simp only [released, Option.bind_some, Option.map_some, Option.elim_some, PMF.bind_map, Function.comp_def]
  generalize e : Z.prove keys s z u = A
  by_cases c : jobs[i]? = some (discard A)
  · refine .trans (on_support fun L m => ?_) ((numbers_pick h jobs i fun o L => let r := (A.withCoins ((o.elim [] (·.2)).getD · 0)).evaluate h; f (some r.1) (r.2, first, L)).trans ?_)
    · rw [← mem_numbers h _ L m, List.getElem?_map] at c
      obtain ⟨a, d, c⟩ := Option.map_eq_some_iff.1 c
      simp only [StatefulProver.precomputing, e, d, Option.filter_some, c, decide_true, if_true, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, Option.elim_some]
    rw [c, Option.elim_some, numbers_discard, ← draws_law A]
    simp only [PMF.bind_map, Function.comp_def, Option.elim_some]
    exact on_support fun r m => by rw [draws_again A r m]; exact next ..
  refine .trans (on_support (g := fun L => (A.run h).bind fun r => f (some r.1) (r.2, first, L)) fun L m => ?_) ((PMF.bind_comm ..).trans (congrArg _ (funext fun r => next ..)))
  have no : L[i]?.filter (·.1 = discard A) = none := Option.filter_eq_none_iff.2 fun a d v => c (by rw [← mem_numbers h _ L m, List.getElem?_map, d]; simpa using v)
  simp only [StatefulProver.precomputing, e, no, RandomizedAlgorithm.run_bind, PMF.bind_bind, PMF.pure_bind, RandomizedAlgorithm.run_pure]
end

theorem _root_.Proved.abortingAndPrecomputingPreserveGuarantees : delta% Statements.Goal.abortingAndPrecomputingPreserveGuarantees := by
  refine ⟨⟨fun S => (skipping _ _ _ _).simulator S, fun P Keys K X Pf Z N a b => ?_⟩, fun _ A h r d m => draws_again A (r, d) m⟩
  intro Follows
  have all Z' own (few : ∀ pp, (Z pp).QueryBound a b → (Z' pp).QueryBound a b) (each : ∀ pp x, ∃ witness, (∀ keys k h, (skipping _ _ _ _).Acts (Z' := Z' pp) witness x (own pp x) keys k h) ∧
      ∀ l y u, (Z' pp).Admits x l (some y) u → l.reduceOption.length < N pp ∧ ∃ w ∈ witness l.reduceOption (some y) u, (Z pp).Admits (own pp x) l.reduceOption y w) : Follows Z' own := by
    refine ⟨fun pp => ⟨?_, few pp⟩, fun index S ζ M turns most zk => hides_behind id (fun _ => skipping ..) zk (min · M) (fun _ _ => le_rfl) fun pp x keys k =>
      let ⟨_, acts, ok⟩ := each pp x; ⟨_, _, _, skipping_fair (fun j u v => lt_min (lt_min (u.trans_le (min_le_left ..)) (v.trans_le (most pp))) v) ok, fun h _ => acts ..⟩⟩
    rintro h keys _ _ _ ⟨n, k, session, rfl, v, seen, ⟨⟩⟩
    obtain ⟨_, acts, ok⟩ := each pp session.secrets
    obtain ⟨below, e, w, m, key, -, -, _, -, -, shown⟩ := Layer.beneath session (skipping_fair (fun _ u _ => u) ok) (acts ..) v seen
    exact ⟨_, ⟨n, k, below, e, w, m, Prod.ext key rfl⟩, shown⟩
  refine ⟨all _ _ (fun pp few => ⟨few.1, fun _ _ _ u => bound_bind (n := 0) (u _ _).2 fun | none => trivial | some _ => trivial⟩) fun pp x => ⟨_, tried_acts (Z pp) _ _ x, fun l y u ok => ⟨ok.1, _, dif_pos ok.2, ok.2.choose_spec.1⟩⟩,
    all _ _ (fun pp few => ⟨fun _ _ => bound_bind (n := 0) (bound_draws _ _ (few.1 _ _)) fun _ => trivial, ?_⟩) fun pp x => ⟨_, held_acts (Z pp) _ x, ?_⟩⟩
  · rintro keys ⟨s, first, held⟩ y (_ | _ | _)
    · exact bound_bind (n := 0) (bound_draws _ _ (few.2 ..)) fun _ => trivial
    · simp only [StatefulProver.precomputing]; split
      exacts [bound_bind (n := 0) (bound_coins _ _ _ (few.2 ..)) fun _ => trivial, bound_bind (n := 0) (few.2 ..) fun _ => trivial]
    · exact Proofs.Keys.bound_pure ..
  · rintro l y (_ | _ | _) ok; exacts [(nomatch ok), (by obtain ⟨⟨⟩, few, ok⟩ := ok; exact ⟨few, _, rfl, ok⟩), (nomatch ok)]

end Proofs.Extra.Lift
