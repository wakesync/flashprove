-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysToyRun.lean: one commitment alone hides, on kept releases; what releases give and ask. -/
import KL.KeysToy
import KL.KeysVeil
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
open Function (comp_def)
open HashCore (bitsOfBytes bitsOfBytes_injective)
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
section
variable {I J : Interface} (ρ : Renaming I J) {limits : Limits J.Mode} {X Y X' Y' : Type}
theorem services_below {s : Service J} {s' : Service I} (R : Hash → ℕ → s.State → s'.State → Prop)
    (start : ∀ h, ∀ i ≤ limits.batches, Lift (s.start.run h) (s'.start.run h) (fun c u v => u.1 = v.1 ∧ u.2.1 = ρ.published v.1 v.2.1 ∧ R h i u.2.2 v.2.2 ∧ c = 0) 0)
    (batch : ∀ h i σ σ' m l, R h (i + 1) σ σ' → Lift ((s.batch σ m l).run h) ((s'.batch σ' (ρ.mode m) l).run h) (fun c u v => u.1 = ρ.file v.1 ∧ u.2.1 = ρ.package ∘ v.2.1 ∧ R h i u.2.2 v.2.2 ∧ c = 0) 0)
    (part : ∀ h i σ σ' t a, R h i σ σ' → Lift ((s.part σ t a).run h) ((s'.part σ' t (ρ.ask a)).run h) (fun c u v => u.1 = v.1.map ρ.part ∧ R h i u.2 v.2 ∧ c = 0) 0) : Below s.world (ρ.world s'.world) limits 0 := .of_along fun h => by
  refine ⟨fun i _ c σ σ' => R h i σ σ' ∧ c = 0, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun i le => .of (PMF.bind_pure _).symm (Ride.run_bind ..) ((start h i le).bind fun _ _ _ e => .pure e)⟩
  · rintro _ _ _ _ _ _ ⟨r, rfl⟩; exact .pure ⟨rfl, r, rfl⟩
  · rintro _ _ _ _ _ b - ⟨r, rfl⟩
    refine .of (Ride.run_bind ..) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((batch _ _ _ _ _ _ r).bind ?_)
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, e⟩
    exact .pure ⟨Prod.ext rfl (Prod.ext rfl (by symm; exact List.map_map)), e⟩
  · rintro _ _ _ _ _ _ _ ⟨r, rfl⟩
    exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) ((part _ _ _ _ _ _ r).bind fun _ _ _ e => .pure e)
theorem programs_below {P : Program I X Y} {P' : Program J X' Y'} {told told'} (f : X' → X) (f' : Y' → Y) (tells : ∀ b : Batch J.Mode, told ⟨ρ.mode b.mode, b.members⟩ = Prod.map f f' (told' b)) (R : Hash → ℕ → P.State → P'.State → Prop)
    (laid : ∀ h i σ σ', R h i σ σ' → P.laid σ = P'.laid σ')
    (start : ∀ h, ∀ i ≤ limits.batches, Lift (P.start.run h) (P'.start.run h) (fun c v u => v.1 = u.1 ∧ ρ.published v.1 v.2.1 = u.2.1 ∧ R h i v.2.2 u.2.2 ∧ c = 0) 0)
    (batch : ∀ h i σ σ' m l a, R h (i + 1) σ σ' → Lift ((P.batch σ (ρ.mode m) l (f a)).run h) ((P'.batch σ' m l a).run h) (fun c v u => ρ.file v.1 = u.1 ∧ ρ.package ∘ v.2.1 = u.2.1 ∧ R h i v.2.2 u.2.2 ∧ c = 0) 0)
    (part : ∀ h i σ σ' t a y, R h i σ σ' → Lift ((P.part σ t (ρ.ask a) (f' y)).run h) ((P'.part σ' t a y).run h) (fun c v u => v.1.map ρ.part = u.1 ∧ R h i v.2 u.2 ∧ c = 0) 0) :
    Below (ρ.world (P.world told)) (P'.world told') limits 0 := .of_along fun h => by
  refine ⟨fun i _ c σ σ' => R h i σ.1 σ'.1 ∧ σ.2 = σ'.2.map f' ∧ c = 0, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun i le => .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..)
    ((start h i le).bind fun _ _ _ e => .pure ⟨e.1, e.2.1, e.2.2.1, rfl, e.2.2.2⟩)⟩
  · rintro _ _ _ σ σ' y ⟨r, e, rfl⟩
    exact .of (run_ask ..) (run_ask ..) (.pure ⟨congrArg (fun T : VerifiableInference.Table => (T y).getD (h y)) (laid _ _ _ _ r), r, e, rfl⟩)
  · rintro _ _ _ ⟨_, _⟩ ⟨_, l⟩ b - ⟨r, ⟨⟩, rfl⟩
    refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..) ?_
    rw [tells]
    refine (batch _ _ _ _ _ _ _ r).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, e⟩
    exact .pure ⟨Prod.ext rfl (Prod.ext rfl List.map_map), e.1, (List.map_append (l₂ := [_])).symm, e.2⟩
  · rintro _ _ _ ⟨σ, _⟩ ⟨σ', l⟩ t a ⟨r, ⟨⟩, rfl⟩
    simp only [World.at, Renaming.world, Layer.world, Program.layer, List.getElem?_map]
    cases l[t]?; · exact .pure ⟨rfl, r, rfl, rfl⟩
    refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..) ((part _ _ _ _ _ _ _ r).bind fun _ _ _ e => .pure ⟨e.1, e.2.1, rfl, e.2.2⟩)
end
theorem look_all {α : Type} (a : List α) (t) : batchAt (List.replicate a.length .batch) t = if t < a.length then some t else none := by
  unfold batchAt; by_cases lt : t < a.length <;> simp [lt, List.getElem?_replicate, List.take_replicate, Nat.min_eq_left, Nat.le_of_lt]
theorem allows {α : Type} {i s} (lt : i < s) (m : α) : LinkBudget.Allows ⟨0, s⟩ (List.replicate i .batch) (some m) := by
  simpa [LinkBudget.Allows, List.takeWhile_replicate] using lt
variable {V Report : Type} {h : Hash}
theorem write_on {W G} {p : Protocol W G V} (files : p.model.publicFiles = []) {c} {q : p.Prover} {l : ℕ × ℕ} {both} (e : (p.release c).evaluate h = both) (a : both.1.statement q.copy = statementOf l.1 both.1.commitment both.1.weightsFile (both.1.namesFile q.copy))
    (b : both.2.statement q.copy = statementOf l.2 both.2.commitment both.2.weightsFile (both.2.namesFile q.copy)) (seals retry) : (writeOn p l both ((drawString p.randomString).evaluate h) q seals retry).evaluate h = (p.writeBatch c q seals retry).evaluate h := by
  rw [Protocol.writeBatch, evaluate_bind, e]
  simp only [writeOn, evaluate_bind, evaluate_pure, Committed.fileHashes, files, List.mapM_nil, List.flatten_nil, List.append_nil, a, b]
namespace LoneGood
variable {A : Store} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks)
abbrev keys (_ : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks) := lone A name B vo pieces trees leaves
def names : Renaming g.node.face g.keys.face := ⟨(some ·.2), fun c l => let f := l.headD CodeToy.Argument.noFiles; ((c, f.weights, f.names), fun _ => (f.safeguardCommitment, f.safeguardWeights, f.safeguardNames)),
  fun f => (f.bind (·.getLeft?)).getD (CodeToy.Argument.noFiles, default), (·.getD default), id, id⟩
def Tie (h : Hash) (b : Bool) (y : g.keys.Kept) (r : A.Drawn × Salts) : Prop := y.1 = (drawString pieces).evaluate h ∧ y.2.1.1.1 = r.1 ∧ y.2.1.2 = (A.release (g.secret b) r).evaluate h ∧
  ∀ i, (y.2.2 i).2 = ((Keys.empty name).release () ((), KL.upper r.2)).evaluate h
def Salted (y : g.keys.Kept) (r : A.Drawn × Salts) : Prop := Low y.2.1.1.2 r.2 ∧ ∀ i, Low (y.2.2 i).1.2 (KL.upper r.2)
theorem made_eq (m b r) : ((g.protocol m).salted.release (g.honest.committers m b r)).evaluate h = ((A.release (g.secret b) r).evaluate h, ((Keys.empty name).release () ((), KL.upper r.2)).evaluate h) := by
  simp only [Protocol.release, evaluate_bind, evaluate_pure]; rfl
theorem begin_lift (b) : let a := (g.keys.begin (g.secret b, fun _ => ())).run h; let a' := g.honest.sample.run h
    Lift a a' (fun c y r => g.Tie h b y r ∧ g.Salted y r ∧ c = 0) 0 ∧ Lift a' a (fun c r y => g.Tie h b y r ∧ g.Salted y r ∧ c = 0) 0 := by
  obtain ⟨μ, e, e', low⟩ := halves trees leaves
  let f (d : A.Drawn) (σ : Salts × Salts) : g.keys.Kept := ((drawString pieces).evaluate h, ((d, σ.1), (A.release (g.secret b) (d, σ.1)).evaluate h), fun _ => (((), σ.2), ((Keys.empty name).release () ((), σ.2)).evaluate h))
  have u : (g.keys.begin (g.secret b, fun _ => ())).run h = (lawOf A.draw).bind fun d => μ.map fun x => f d (x.1, x.2.1) := by
    have one {D} {draw : RA D} (quiet : draw.QueryBound 0) : (withSalts draw trees leaves 32).run h = _ := (run_quiet h (fun _ _ => false) _ (withSalts_noQuery quiet ..)).trans (drawn_withSalts ..)
    simp only [Keys.begin, Store.make, each, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, one g.store.stock.draw, one (draw := .done ()) trivial, lawOf, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun d => .trans ?_ ((congrArg (PMF.map (f d)) e).trans (PMF.map_comp ..)))
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (fun t => PMF.pure (_, _, t)) (funext (Fin.cases rfl (·.elim0)))))
  have v : g.honest.sample.run h = (lawOf A.draw).bind fun d => μ.map fun x => (d, x.2.2) :=
    ((run_quiet h (fun _ _ => false) _ g.formed.draws.1).trans (drawn_withSalts ..)).trans (congrArg _ (funext fun d => (congrArg (PMF.map (d, ·)) e').trans (PMF.map_comp ..)))
  have tie d x (m : x ∈ μ.support) : g.Tie h b (f d (x.1, x.2.1)) (d, x.2.2) := ⟨rfl, rfl, congrArg _ ((low x m).1.release ..), fun _ => congrArg (DeterministicOracleAlgorithm.evaluate h) ((low x m).2.release [] (hollowProver name))⟩
  intro a a'; rw [show a = _ from u, show a' = _ from v]
  exact ⟨.both fun d _ => .maps fun x m => ⟨tie d x m, ⟨(low x m).1, fun _ => (low x m).2⟩, rfl⟩, .both fun d _ => .maps fun x m => ⟨tie d x m, ⟨(low x m).1, fun _ => (low x m).2⟩, rfl⟩⟩
variable {g} {b y r} (tie : g.Tie h b y r)
include tie
theorem shown_eq : let u := (g.honest.release g.bare.first b r).evaluate h; y.shown.1 = u.1 ∧ y.shown.2 = g.names.published u.1 u.2 := by
  obtain ⟨-, -, p, q⟩ := tie
  simp only [Strategies.release, evaluate_bind, evaluate_pure, g.one, Kept.shown, p, q]; rw [made_eq]; exact ⟨rfl, rfl⟩
theorem write_eq (m t l seals retry) : (writeOn (g.keys.protocol m) (g.keys.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (g.keys.prover (g.secret b, fun _ => ()) y m t l) seals retry).evaluate h =
    ((g.protocol m.2).salted.writeBatch (g.honest.committers m.2 b r) (g.honest.strategy m.2 b r t l) seals retry).evaluate h := by
  obtain ⟨p, q, e, e'⟩ := tie
  have a := (release_one h A.part.salted g.one [] ((A.committer (g.secret b) r.1).salted r.2)).1; have a' := (release_one h (hollow name).salted rfl [] ((hollowProver name).salted (KL.upper r.2))).1
  have w := write_on (p := (g.protocol m.2).salted) (c := g.honest.committers m.2 b r) (q := g.honest.strategy m.2 b r t l) (l := (A.part.indexLength, 0)) g.store.stock.plain.2.2.1 (g.made_eq m.2 b r) a a' seals retry
  have same both s : writeOn (g.keys.protocol m) (g.keys.lengths m.1) both s (g.keys.prover (g.secret b, fun _ => ()) y m t l) seals retry = writeOn (g.protocol m.2).salted (A.part.indexLength, 0) both s (g.honest.strategy m.2 b (y.2.1.1.1, r.2) t l) seals retry := rfl
  rw [same, p, q, e, e' m.1]; exact w
theorem prove_eq (m t l) : (proveOn (g.keys.protocol m) (g.keys.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (g.keys.prover (g.secret b, fun _ => ()) y m t l)).evaluate h = (g.honest.prove m.2 b r t l fun _ => zeros).evaluate h := by
  have := write_eq tie m t l
  simp only [proveOn, Strategies.prove, Protocol.prove, evaluate_bind, evaluate_pure, this]
  rfl
omit tie
variable (g)
theorem serves {n q p} (few : n ≤ bounds.serves) : Below (g.keys.service (x, fun _ => ())).world (g.names.world (g.node.service false).world) ⟨g.keys.admits, n, q, p⟩ 0 := by
  refine services_below _ (fun h i σ σ' => ∃ r, g.Tie h false σ.1 r ∧ σ' = (List.replicate σ.2.length .batch, none, r, σ.2) ∧ σ.2.length + i ≤ bounds.serves) (fun h i le => ?_) ?_ ?_
  · simp only [Keys.service, Node.service, LinkingService.within, Honest.linkingService, Service.linking, Honest.service, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    exact (g.begin_lift false).1.bind fun _ y r ⟨tie, _, e⟩ => .pure ⟨(shown_eq tie).1, (shown_eq tie).2, ⟨r, tie, rfl, (Nat.zero_add _).trans_le (le.trans few)⟩, e⟩
  · rintro h i ⟨y, a⟩ _ m l ⟨r, tie, rfl, le⟩
    simp only [Keys.service, Node.service, LinkingService.within, names]
    rw [if_pos (allows (by dsimp only at le; omega) _)]
    simp only [Honest.linkingService, Service.linking, Honest.service, Option.elim, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun tape _ => ?_
    erw [prove_eq tie]
    exact .pure ⟨rfl, rfl, ⟨r, tie, by rw [List.length_append, List.length_singleton, List.replicate_succ']; rfl, by rw [List.length_append]; dsimp only at le ⊢; simp; omega⟩, rfl⟩
  · rintro h i ⟨y, a⟩ _ t _ ⟨r, tie, rfl, le⟩
    rw [Node.part_eq]
    refine .pure ⟨?_, ⟨r, tie, rfl, le⟩, rfl⟩
    simp only [Ride.look, look_all, names, Option.map_id]; split
    exacts [rfl, List.getElem?_eq_none (by omega)]
def lift (d : Draft (Σ m, (g.node.protocol m).Outcome)) : Draft g.keys.Outcome := ⟨d.files, d.root, ⟨⟨(0 : Fin 1), d.outcome.1⟩, d.outcome.2⟩, d.slot⟩
theorem drafts {n q p} (few : n ≤ bounds.serves) : Below (g.names.world (g.node.program.world (g.node.tells false))) ((g.keys.program (z, fun _ => ())).world (g.keys.told (x, fun _ => ()))) ⟨g.keys.admits, n, q, p⟩ 0 := by
  obtain ⟨fine⟩ := g.nodeGood
  refine programs_below _ some some (fun _ => rfl) (fun h i σ σ' => ∃ r a, g.Tie h true σ'.1 r ∧ σ = (σ'.2.1, List.replicate a.length .batch, (none, r), a) ∧ σ'.2.2 = a.map (Prod.map g.lift id) ∧ a.length + i ≤ bounds.serves)
    (by rintro _ _ _ _ ⟨_, _, -, rfl, -⟩; rfl) (fun h i le => ?_) ?_ ?_
  · rw [Node.start_blank fine]
    simp only [Keys.program, Node.service, LinkingService.within, Honest.linkingService, Service.linking, Honest.service, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    exact (g.begin_lift true).2.bind fun _ r y ⟨tie, _, e⟩ => .pure ⟨(shown_eq tie).1.symm, (shown_eq tie).2.symm, ⟨r, [], tie, rfl, rfl, (Nat.zero_add _).trans_le (le.trans few)⟩, e⟩
  · rintro h i _ ⟨y, T, _⟩ ⟨j, m⟩ l told ⟨r, a, tie, rfl, ⟨⟩, le⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    simp only [Keys.program, Node.program, Node.turn, names]
    rw [if_pos (allows (by omega) _)]
    have e : (g.keys.draft (z, fun _ => ()) y ⟨(0 : Fin 1), m⟩).run h = ((g.node.core.draft (none, r) m).run h).map g.lift := by
      erw [run_unasked ((Avoids.quiet (fine.form.draws.2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step
        ((Node.before fine (Node.unsealed (A := g.node)).1 (Node.unsealed (h := h)).2 ..).2 _ _ _ _)).map _)]
      simp only [Keys.draft, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
      erw [write_eq tie]
      simp only [Option.map, Option.isNone, Bool.false_eq_true, and_false, if_false]; rfl
    simp only [Ride.run_map, e, PMF.map_comp]
    refine .maps fun d _ => ?_
    have same : ∀ (s : List ℕ) (c) {β} (F : ℕ → β), (s.filterMap fun i => if lt : i < c then some (⟨i, lt⟩ : Fin c) else none).map (F ·.1) = (s.filter (· < c)).map F := fun s c _ F => by
      induction s with
      | nil => rfl
      | cons i s ih => by_cases lt : i < c <;> simp [lt, ih]
    have fit : g.node.fitted m d l told = ((l.zip told.1).zip (told.2.filter (· < (B.Q m).slots))).map fun ((r, passes), slot) => (slot, if passes then g.keys.core.fit ⟨(0 : Fin 1), m⟩ (g.lift d) slot r.prompt r.output else none) := by
      rw [← List.map_id (List.filter _ _), ← same _ _ id, List.zip_map_right, List.map_map]; rfl
    simp only [Function.comp, fit]
    exact ⟨rfl, rfl, ⟨r, a ++ [(d, none)], tie, by rw [List.length_append, List.length_singleton, List.replicate_succ']; rfl, by rw [List.map_append]; rfl, by simp; omega⟩, trivial⟩
  · rintro h i _ ⟨y, T, _⟩ t _ reports ⟨r, a, tie, rfl, ⟨⟩, le⟩
    simp only [Keys.program, Node.program, Node.bitCheck, Keys.opening, look_all, List.getElem?_map]
    by_cases lt : t < a.length; swap
    · rw [if_neg lt, List.getElem?_eq_none (by omega)]; exact .pure ⟨rfl, ⟨r, a, tie, rfl, rfl, le⟩, rfl⟩
    rw [if_pos lt]; dsimp only
    rcases a[t]? with _ | ⟨d, _ | _⟩
    on_goal 2 =>
      simp only [Option.map, Prod.map, id, Ride.run_map, PMF.map_comp]
      exact .maps fun _ _ => ⟨rfl, ⟨r, _, tie, by rw [List.length_set]; rfl, by rw [List.map_set]; rfl, by rwa [List.length_set]⟩, rfl⟩
    all_goals exact .pure ⟨rfl, ⟨r, a, tie, rfl, rfl, le⟩, rfl⟩
end LoneGood
/-- **One commitment alone hides.** -/
theorem alone {A name} {B : Desk _ _ V Report} {vo pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks) {b} (few : b ≤ bounds.serves) (q p) :
    let L := lone A name B vo pieces trees leaves; (L.service (x, fun _ => ())).world.Near ((L.program (z, fun _ => ())).world (L.told (x, fun _ => ()))) ⟨L.admits, b, q, p⟩ (loneError bounds sizes once asks b q) := by
  obtain ⟨fine⟩ := g.nodeGood
  have := ((g.serves few).trans (g.names.near (Node.near fine (x := false) rfl b q p) fun _ _ => id)).trans (g.drafts few)
  rw [zero_add, add_zero] at this; exact this.near

/-! ## What releases give and ask -/
theorem avoids_make {A : Store} {trees leaves ok} (lets : Lets' h ok) (quiet : A.draw.QueryBound 0) (plain : Plain A.part) (even : ∀ x d a b c, ((A.committer x d).attempts [] a b c).2.EvenLeaves) (first : ∀ y, Begins A.part y → ok y) (x) :
    Avoids h ok (A.make trees leaves x) := (Avoids.quiet (withSalts_noQuery quiet ..)).bind fun d _ => (Avoids.step (lets.release (part := A.part.salted) [] _ plain (fun _ _ _ => (even ..).salted _) first).1).map _
theorem unsealing : Lets' h (¬HasUse [6, 23, 24, 26] ·) ∧ ∀ s l d, ¬HasUse [6, 23, 24, 26] (chainInput s l d) := by
  have use {u x} (lt : u < 128) (no : u ∉ [6, 23, 24, 26]) : ¬HasUse [6, 23, 24, 26] (bitsOfBytes (tagged u x)) := fun ⟨v, m, _, e⟩ =>
    no ((HashCore.Hide.Twin2.tagged_use lt (by clear e; revert v; decide) (bitsOfBytes_injective e)).1 ▸ m)
  exact ⟨⟨fun b even ⟨_, _, _, e⟩ => HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m _ => use (by revert u; decide) (by revert u; decide),
    fun _ _ _ _ => use (u := 2) (by decide) (by decide), fun _ u m _ => use (by revert u; decide) (by revert u; decide)⟩, fun _ _ _ => use (u := 2) (by decide) (by decide)⟩
theorem begins_off {N X} {P : Committed N X} (labels : ∀ l ∈ [P.label, P.sampleLabel], Ride.Fit l ∧ l ≠ "batch") (y) (u : Begins P y) : ¬First y := by
  have fit : Ride.Fit "batch" := by simp [Ride.Fit]; decide
  rintro ⟨_, e⟩; obtain ⟨_, rfl | ⟨-, rfl⟩⟩ := u
  exacts [(labels _ (.head _)).2 (chainInput_inj length_zeros length_zeros (labels _ (.head _)).1 fit e).2.1, (labels _ (.tail _ (.head _))).2 (chainInput_inj length_zeros length_zeros (labels _ (.tail _ (.head _))).1 fit e).2.1]
section
variable {A : Store} {trees leaves room abort once} (g : A.Good trees leaves room abort once)
include g
theorem Store.Good.shape (x) (d : A.Drawn × Salts) : ∃ (head proof root : Bytes) (u : Bytes × (ℕ → Bytes)), head.length = 66 ∧ root.length = 32 ∧ (A.Fit x d.1 (u.1, u.2 1) ∧ u.1.length = A.part.indexLength) ∧ let a := (A.release x d).evaluate h
    a.weightsFile = head ++ u.1 ++ proof ∧ a.namesFile 1 = littleEndian 4 1 ++ root ++ u.2 1 ∧ a.data 1 = (u.1, u.2 1) ∧
    a.trees 1 = [(A.part.copy.1, (A.part.copy.2.build (A.part.copy.2.salted ((A.committer x d.1).copy [] 1) (d.2 ⟨1, 1, ·⟩))).evaluate h)] := by
  have one : A.part.copies = 1 := g.stock.plain.2.2.2
  have write u v label statement trees : let w := ((((A.committer x d.1).attempts [] u v).salted d.2).write true label statement trees).evaluate h
      w.1.length = 2 ∧ A.Fit x d.1 (w.2.2.1.1, w.2.2.1.2 1) ∧ w.2.2.1.1.length = A.part.indexLength := by
    have each c t := And.intro (g.fits x d.1 u v c).1 (((Strategy.always_salted _ (d.2 ⟨2 + c.toNat, ·⟩)).2 (g.fits x d.1 u v c).2).run h t trees [])
    simp only [Attempts.write, evaluate_bind, evaluate_pure]; split
    · simp only [evaluate_bind, evaluate_pure]; exact ⟨(g.fits x d.1 u v true).1, (each true _).2.imp_right And.left⟩
    · exact ⟨(g.fits x d.1 u v false).1, (each false _).2.imp_right And.left⟩
  simp only [Store.release, Committed.release, one, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours, List.append_nil]
  refine ⟨_, _, _, _, ?_, TreeShape.length_root .., (write ..).2, rfl, rfl, rfl, rfl⟩
  rw [List.length_append, List.length_append, TreeShape.length_root]; erw [(write ..).1]; simp [top]
theorem Store.Good.made (x) (d : A.Drawn × Salts) : let a := (A.release x d).evaluate h
    A.Fit x d.1 (a.data 1) ∧ a.trees 1 = [(A.part.copy.1, (A.part.copy.2.build (A.part.copy.2.salted ((A.committer x d.1).copy [] 1) (d.2 ⟨1, 1, ·⟩))).evaluate h)] :=
  let ⟨_, _, _, _, _, _, fit, _, _, e, t⟩ := g.shape (h := h) x d; ⟨e ▸ fit.1, t⟩
theorem Store.Good.read (x) (d : A.Drawn × Salts) : let a := (A.release x d).evaluate h; dataIn A.part.indexLength (posted a) = a.data 1 := by
  obtain ⟨_, _, root, _, l, l', fit, w, u, e, -⟩ := g.shape (h := h) x d
  simp only [dataIn, posted, w, u, e, List.append_assoc, List.drop_left' l, List.take_left' fit.2]
  rw [← List.append_assoc, List.drop_left' (by simp [littleEndian, l'])]
theorem Store.Good.asks (x) : (A.make trees leaves x).QueryBound once.start :=
  Nat.zero_add once.start ▸ ManyProofsKit.qb_bind (withSalts_noQuery g.stock.draw ..) fun d => qb_done (FewAlg.queryBound (g.stock.asks x d.1 d.2).1) _
theorem Store.Good.avoids (x) : Avoids h (¬First ·) (A.make trees leaves x) ∧ Avoids h (¬HasUse [6, 23, 24, 26] ·) (A.make trees leaves x) :=
  ⟨avoids_make lets.1 g.stock.draw g.stock.plain g.stock.even (begins_off g.labels) x, avoids_make unsealing.1 g.stock.draw g.stock.plain g.stock.even (by rintro _ ⟨_, rfl | ⟨-, rfl⟩⟩ <;> exact (unsealing (h := h)).2 _ _ _) x⟩
end
theorem empty_avoids (name trees leaves) : Avoids h (¬First ·) ((empty name).make trees leaves ()) :=
  avoids_make (A := empty name) lets.1 trivial ⟨nofun, nofun, rfl, rfl⟩ (fun _ _ _ _ _ => trivial) (begins_off (by simp [Ride.Fit])) ()
theorem empty_trees (name d) : ∃ T, (((empty name).release () d).evaluate h).trees 1 = [(name, T)] := (release_one h (hollow name).salted rfl ..).2
end FlashProve.Compiler.Keys
