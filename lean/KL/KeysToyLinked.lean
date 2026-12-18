-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysToyLinked.lean: one commitment alone hides with links, on kept releases; what links give and ask. -/
import KL.KeysToyLinks
import KL.KeysToyRelabel
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
open Function (comp_def)
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report : Type} {h : Hash}
def Coupled {α β : Type} (a : PMF α) (b : PMF β) (P : α → β → Prop) : Prop := ∃ (Ω : Type) (μ : PMF Ω) (f : Ω → α) (g : Ω → β), a = μ.map f ∧ b = μ.map g ∧ ∀ ω, P (f ω) (g ω)
theorem Coupled.pure {α β : Type} {P : α → β → Prop} {x y} (e : P x y) : Coupled ((RandomizedOracleAlgorithm.done x).run h) ((RandomizedOracleAlgorithm.done y).run h) P := ⟨Unit, .pure (), fun _ => x, fun _ => y, (PMF.pure_map (fun _ => x) ()).symm, (PMF.pure_map (fun _ => y) ()).symm, fun _ => e⟩
theorem Coupled.maps {α β γ : Type} {P : α → β → Prop} {a : RA γ} {f : γ → α} {g : γ → β} (e : ∀ ω, P (f ω) (g ω)) : Coupled ((a.bind fun x => .done (f x)).run h) ((a.bind fun x => .done (g x)).run h) P := ⟨_, _, f, g, Ride.run_map .., Ride.run_map .., e⟩
/-- Worlds whose steps give the same at related states lie under each other. -/
theorem both_ways {I : Interface} {W W' : World RandomizedOracleAlgorithm I} (limits) (R : W.State → W'.State → Prop) (draw : W.draw = W'.draw)
    (start : ∀ h, Coupled (W.start.run h) (W'.start.run h) fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ R u.2.2 v.2.2)
    (query : ∀ h σ σ' y, R σ σ' → ∃ d, (W.query σ y).run h = PMF.pure (d, σ) ∧ (W'.query σ' y).run h = PMF.pure (d, σ'))
    (batch : ∀ h σ σ' b, R σ σ' → Coupled ((W.batch σ b).run h) ((W'.batch σ' b).run h) fun u v => u.1 = v.1 ∧ R u.2 v.2)
    (part : ∀ h σ σ' t a, R σ σ' → Coupled ((W.part σ t a).run h) ((W'.part σ' t a).run h) fun u v => u.1 = v.1 ∧ R u.2 v.2) :
    Below W W' limits 0 ∧ Below W' W limits 0 :=
  ⟨.of_along fun h => ⟨fun _ _ _ => R, ⟨fun b => by simp only [World.at, draw], fun _ _ _ _ _ y r => let ⟨_, a, b⟩ := query h _ _ y r; .of a b (.pure ⟨rfl, r⟩),
      fun _ _ _ _ _ x _ r => let ⟨_, _, _, _, a, b, c⟩ := batch h _ _ x r; .of a b (.maps fun ω _ => c ω), fun _ _ _ _ _ t x r => let ⟨_, _, _, _, a, b, c⟩ := part h _ _ t x r; .of a b (.maps fun ω _ => c ω)⟩,
      fun _ _ => let ⟨_, _, _, _, a, b, c⟩ := start h; .of a b (.maps fun ω _ => c ω)⟩,
    .of_along fun h => ⟨fun _ _ _ a b => R b a, ⟨fun b => by simp only [World.at, draw], fun _ _ _ _ _ y r => let ⟨_, a, b⟩ := query h _ _ y r; .of b a (.pure ⟨rfl, r⟩),
      fun _ _ _ _ _ x _ r => let ⟨_, _, _, _, a, b, c⟩ := batch h _ _ x r; .of b a (.maps fun ω _ => (c ω).imp_left .symm), fun _ _ _ _ _ t x r => let ⟨_, _, _, _, a, b, c⟩ := part h _ _ t x r; .of b a (.maps fun ω _ => (c ω).imp_left .symm)⟩,
      fun _ _ => let ⟨_, _, _, _, a, b, c⟩ := start h; .of b a (.maps fun ω _ => ⟨(c ω).1.symm, (c ω).2.1.symm, (c ω).2.2⟩)⟩⟩
section
variable {K : Keys V Report} (R : K.Links) (budget : LinkBudget)
/-- **The service with links is the world served.** -/
theorem Links.service_served (x limits) : let W := (R.service budget x).world; let W' := K.served budget x (K.begin x) fun y _ => R.relink x y; Below W W' limits 0 ∧ Below W' W limits 0 := by
  refine both_ways limits Eq rfl (fun h => ⟨_, (K.begin x).run h, _, _, ?_, Ride.run_map .., fun _ => ⟨rfl, rfl, rfl⟩⟩) (by rintro h _ _ y rfl; exact ⟨h y, rfl, rfl⟩) ?_ ?_
  · simp only [Service.world, LinkingService.within, Links.linking, bind, pure, Ride.assoc]; exact Ride.run_map ..
  · rintro h ⟨t, y, σ⟩ _ ⟨m, l⟩ rfl
    simp only [Service.world, LinkingService.within, Links.linking, served, renewed, renewing, Layer.world, plainly, bind, pure]
    split; swap
    · refine .pure ⟨?_, rfl⟩
      rw [corrupted_eq ⟨m, l⟩ fun _ => (none : K.linked.Package), List.map_map, List.map_map]; rfl
    cases m <;> simp only [Ride.assoc]
    · refine .maps fun _ => ⟨?_, rfl⟩
      rw [corrupted_eq ⟨none, l⟩ fun _ => (none : K.linked.Package), List.map_map, List.map_map]; rfl
    exact .maps fun _ => ⟨Prod.ext rfl (Prod.ext rfl (by symm; exact List.map_map)), rfl⟩
  · rintro h ⟨t, y, σ⟩ _ j a rfl
    simp only [Service.world, LinkingService.within, Links.linking, served, renewed, renewing, Layer.world, plainly, bind, pure]
    cases batchAt t j <;> exact .pure ⟨rfl, rfl⟩
/-- **The program with links is the world made.** -/
theorem Links.program_made (x z limits) : let W := (R.program budget z).world (K.tells x); let W' := K.made budget x z (K.begin z) fun y _ => R.relink z y; Below W W' limits 0 ∧ Below W' W limits 0 := by
  refine both_ways limits (fun σ σ' => σ.1 = (σ'.1, σ'.2.1, σ'.2.2.1) ∧ σ.2.length = σ'.1.length ∧ σ'.1.count .batch = σ'.2.2.2.length ∧ ∀ j, σ'.1[j]? = some .batch → ∃ a ∈ look σ'.1 σ'.2.2.2 j, σ.2[j]? = some (some a)) rfl
    (fun h => ⟨_, (K.begin z).run h, _, _, (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_map ..), Ride.run_map .., fun _ => ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩⟩)
    (by rintro h ⟨_, _⟩ ⟨_, _, _, _⟩ y ⟨⟨⟩, -⟩; exact ⟨_, run_ask .., run_ask ..⟩) ?_ ?_
  · rintro h ⟨_, L⟩ ⟨t, y, σ, a⟩ ⟨m, l⟩ ⟨⟨⟩, len, count, old⟩
    dsimp only at len count old
    have keep {s e v} (j) (lt : j < t.length) (b : (t ++ [s])[j]? = some .batch) : ∃ u ∈ look (t ++ [s]) (a ++ e) j, (L ++ [v])[j]? = some (some u) := by
      rw [List.getElem?_append_left lt] at b; rw [look_old count b, List.getElem?_append_left (len ▸ lt)]; exact old j b
    have other {s v} (n : s ≠ Served.batch) : (L ++ [v]).length = (t ++ [s]).length ∧ (t ++ [s]).count .batch = a.length ∧ ∀ j, (t ++ [s])[j]? = some .batch → ∃ u ∈ look (t ++ [s]) a j, (L ++ [v])[j]? = some (some u) :=
      ⟨by simp [len], by simp [count, n], fun j b => by
        by_cases lt : j < t.length; · simpa using keep (e := []) j lt b
        rw [List.getElem?_append_right (by omega)] at b; exact absurd (List.mem_singleton.1 (List.mem_of_getElem? b)).symm n⟩
    simp only [Program.world, Program.layer, Links.program, made, renewed, renewing, Layer.world]
    have flat {P : Type} (u : P) : (VerifiableInference.Batch.corrupted ⟨m, l⟩).zipIdx.map (fun member => (member.1, u)) = (VerifiableInference.Batch.corrupted ⟨m, l⟩).map (·, u) := by
      conv_rhs => rw [← List.zipIdx_map_fst 0 (VerifiableInference.Batch.corrupted _), List.map_map]
      rfl
    split; swap; · exact .pure ⟨Prod.ext rfl (Prod.ext rfl (flat _)), rfl, other nofun⟩
    cases m <;> simp only [tells, Prod.map, Ride.assoc]
    · exact .maps fun _ => ⟨Prod.ext rfl (Prod.ext rfl (flat _)), rfl, other nofun⟩
    refine .maps fun u => ⟨Prod.ext rfl (Prod.ext rfl (List.map_map (f := fun member : ClientRequest × ℕ => (member.1, u.2.1 member.2)) (g := Prod.map id some)).symm), rfl, by simp [len], by simp [count], fun j b => ?_⟩
    by_cases lt : j < t.length; · exact keep j lt b
    obtain rfl : j = t.length := by have := (List.getElem?_eq_some_iff.1 b).1; simp at this; omega
    exact ⟨_, look_new count, by simp [← len]⟩
  · rintro h ⟨_, L⟩ ⟨t, y, σ, a⟩ j q ⟨⟨⟩, len, count, old⟩
    dsimp only at len count old
    simp only [Program.world, Program.layer, Links.program, made, renewed, renewing, Layer.world]
    by_cases b : t[j]? = some .batch
    · obtain ⟨u, m, e⟩ := old j b
      simp only [Ride.look, batchAt, b, if_true, Option.bind_some, Option.mem_def] at m
      simp only [batchAt, b, if_true, e, m, Option.elim, Ride.assoc]
      exact .maps fun _ => ⟨rfl, rfl, len, count, old⟩
    simp only [batchAt, b, if_false]
    cases L[j]? <;> exact .pure ⟨rfl, rfl, len, count, old⟩
end
theorem Low.merge {a a' b b'} (u : Low a a') (v : Low b b') : Low (KL.mergeSalts a b) (KL.mergeSalts a' b') | 0, lt, i => u 0 lt i | g + 1, lt, i => v (g + 1) lt i
theorem commitment_eq {N X} [DecidableEq N] (P : Committed N X) (s q) : ((P.release s q).evaluate h).commitment = (do
    let anchor ← P.anchor.2.build (P.leaf s q.secret q.randomness)
    P.commitment (← P.sealShape.build (P.sealLeaf s q.secret q.randomness anchor.root (← P.point anchor.root))).root).evaluate h := by
  simp only [Committed.release, evaluate_bind, evaluate_pure]
theorem allows_map {α β : Type} (f : α → β) (budget : LinkBudget) (t m) : budget.Allows t (Option.map f m) ↔ budget.Allows t m := by cases m <;> rfl
namespace LoneGood
variable {A : Store} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks)
  {R : A.Renewal} {opens} (r : R.Good trees leaves (bounds.opens * bounds.serves) bounds.spare opens bounds.abort once) (budget : LinkBudget)
variable (R) in
abbrev links : g.keys.Links := loneLinks R name B vo pieces trees leaves
variable (R) in
def labels : Relabel (g.linkedNode R budget).face g.keys.linked := ⟨Option.map (·.2), g.names.published, fun c => Option.map (Sum.map id (g.names.published c)), id, id, id⟩
variable (R) in
/-- What is kept after the last link, if there is one. -/
def Now (h : Hash) (b : Bool) (y : g.keys.Kept) (d : A.Drawn × Salts) : Option (ℕ × A.Drawn × Salts) → Prop
  | none => g.Tie h b y d
  | some (_, f) => y.1 = (drawString pieces).evaluate h ∧ y.2.1.1.1 = R.renew d.1 f.1 ∧ y.2.1.2 = (R.store.release (g.secret b) ((d.1, f.1), KL.mergeSalts d.2 f.2)).evaluate h ∧
    ∀ j, (y.2.2 j).2 = ((hollowLink name).store.release () (((), ()), KL.mergeSalts (KL.upper d.2) (KL.upper f.2))).evaluate h
theorem made_later (i m b d f) : (((g.later R).after m).release ((g.honest.afterLink (g.later R) i f).committers m b d)).evaluate h =
    ((R.store.release (g.secret b) ((d.1, f.1), KL.mergeSalts d.2 f.2)).evaluate h, ((hollowLink name).store.release () (((), ()), KL.mergeSalts (KL.upper d.2) (KL.upper f.2))).evaluate h) := by
  simp only [Protocol.release, evaluate_bind, evaluate_pure]; rfl
variable {g} {b : Bool} {y : g.keys.Kept} {d : A.Drawn × Salts}
theorem relink_lift (tie : g.Tie h b y d) (salted : g.Salted y d) (i) : let a := ((g.links R).relink (g.secret b, fun _ => ()) y).run h; let a' := (g.later R).draw.run h
    Lift a a' (fun c u f => g.Now R h b u d (some (i, f)) ∧ c = 0) 0 ∧ Lift a' a (fun c f u => g.Now R h b u d (some (i, f)) ∧ c = 0) 0 := by
  obtain ⟨μ, e, e', low⟩ := halves trees leaves
  let F (f : A.Drawn) (σ : Salts × Salts) : g.keys.Kept := (y.1, (R.relinked (g.secret b) y.2.1 (f, σ.1)).evaluate h, fun j => ((hollowLink name).relinked () (y.2.2 j) ((), σ.2)).evaluate h)
  have one {D} {draw : RA D} (quiet : draw.QueryBound 0) : (withSalts draw trees leaves 32).run h = _ := (run_quiet h (fun _ _ => false) _ (withSalts_noQuery quiet ..)).trans (drawn_withSalts ..)
  have u : ((g.links R).relink (g.secret b, fun _ => ()) y).run h = (lawOf A.draw).bind fun f => μ.map fun x => F f (x.1, x.2.1) := by
    unfold links Links.relink loneLinks
    simp only [Store.Renewal.relink, each, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, one g.store.stock.draw, one (draw := .done ()) trivial, lawOf, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun f => .trans ?_ ((congrArg (PMF.map (F f)) e).trans (PMF.map_comp ..)))
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (fun t => PMF.pure (_, _, t)) (funext (Fin.cases (Fin.cons_zero ..) (·.elim0)))))
  have v : (g.later R).draw.run h = (lawOf A.draw).bind fun f => μ.map fun x => (f, x.2.2) := (one g.store.stock.draw).trans (congrArg _ (funext fun f => (congrArg (PMF.map (f, ·)) e').trans (PMF.map_comp ..)))
  have now f x (m : x ∈ μ.support) : g.Now R h b (F f (x.1, x.2.1)) d (some (i, f, x.2.2)) := by
    simp only [Now, F, Store.Renewal.relinked, evaluate_bind, evaluate_pure, tie.2.1]
    exact ⟨tie.1, trivial, congrArg (DeterministicOracleAlgorithm.evaluate h) ((salted.1.merge (low x m).1).release [] (R.store.committer (g.secret b) (d.1, f))),
      fun j => congrArg (DeterministicOracleAlgorithm.evaluate h) (((salted.2 j).merge (low x m).2).release [] ((hollowLink name).store.committer () ((), ())))⟩
  intro a a'; rw [show a = _ from u, show a' = _ from v]
  exact ⟨.both fun f _ => .maps fun x m => ⟨now f x m, rfl⟩, .both fun f _ => .maps fun x m => ⟨now f x m, rfl⟩⟩
section
variable {i f} (now : g.Now R h b y d (some (i, f)))
include now
theorem shown_later {y₀} (tie : g.Tie h b y₀ d) : y.shown.2 = g.names.published y₀.shown.1 (((g.honest.afterLink (g.later R) i f).release g.bare.first b d).evaluate h).2 := by
  obtain ⟨-, -, p, q⟩ := now
  have c : y.2.1.2.commitment = y₀.2.1.2.commitment := by
    rw [p, tie.2.2.1, Store.release, Store.release, commitment_eq, commitment_eq]; rfl
  have one : ((g.later R).after g.bare.first).model.copies = 1 := g.one
  simp only [Strategies.release, evaluate_bind, evaluate_pure]; rw [made_later, ← p, one]
  exact Prod.ext (Prod.ext c rfl) (funext fun j => congrArg posted (q j))
theorem write_later (m t l seals retry) : let H := g.honest.afterLink (g.later R) i f
    (writeOn (g.keys.protocol m) (g.keys.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (g.keys.prover (g.secret b, fun _ => ()) y m t l) seals retry).evaluate h =
    (((g.later R).after m.2).writeBatch (H.committers m.2 b d) (H.strategy m.2 b d t l) seals retry).evaluate h := by
  obtain ⟨p, q, e, e'⟩ := now; intro H
  have a := (release_one h R.store.part.salted g.one [] ((R.store.committer (g.secret b) (d.1, f.1)).salted (KL.mergeSalts d.2 f.2))).1
  have a' := (release_one h (hollowLink name).store.part.salted rfl [] (((hollowLink name).store.committer () ((), ())).salted (KL.mergeSalts (KL.upper d.2) (KL.upper f.2)))).1
  have w := write_on (p := (g.later R).after m.2) (c := H.committers m.2 b d) (q := H.strategy m.2 b d t l) (l := (A.part.indexLength, 0)) g.store.stock.plain.2.2.1 (g.made_later i m.2 b d f) a a' seals retry
  have same both s : writeOn (g.keys.protocol m) (g.keys.lengths m.1) both s (g.keys.prover (g.secret b, fun _ => ()) y m t l) seals retry = writeOn (g.protocol m.2).salted (A.part.indexLength, 0) both s (g.honest.strategy m.2 b (y.2.1.1.1, d.2) t l) seals retry := rfl
  rw [same, p, q, e, e' m.1]; exact w
theorem prove_later (m t l) : (proveOn (g.keys.protocol m) (g.keys.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (g.keys.prover (g.secret b, fun _ => ()) y m t l)).evaluate h =
    ((g.honest.afterLink (g.later R) i f).prove m.2 b d t l fun _ => zeros).evaluate h := by
  have a := write_later now m t l; dsimp only at a
  have e : (g.keys.prover (g.secret b, fun _ => ()) y m t l).seat = ((g.honest.afterLink (g.later R) i f).strategy m.2 b d t l).seat := rfl
  simp only [proveOn, Strategies.prove, Protocol.prove, evaluate_bind, evaluate_pure, a, e]
  rfl
end
variable (g R)
theorem servesLinked (limits) : Below ((g.links R).service budget (x, fun _ => ())).world ((g.labels R budget).world ((g.linkedNode R budget).service false).world) limits 0 := by
  refine services_under _ (fun h c σ σ' => ∃ d now, g.Tie h false σ.2.1 d ∧ g.Salted σ.2.1 d ∧ c = σ.2.1.shown.1 ∧ g.Now R h false σ.2.2.1 d now ∧ σ' = (σ.1, now, d, σ.2.2.2)) (fun h => ?_) ?_ ?_
  · simp only [Links.linking, Node.service, LinkingService.within, Honest.linkingService, Service.linking, Honest.service, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    exact (g.begin_lift false).1.bind fun _ y r ⟨tie, s, e⟩ => .pure ⟨(shown_eq tie).1, (shown_eq tie).2, ⟨r, none, tie, s, (shown_eq tie).1.symm, tie, rfl⟩, e⟩
  · rintro h _ ⟨t, y₀, y, a⟩ _ m l ⟨d, now, tie, s, rfl, κ, rfl⟩
    simp only [Node.service, LinkingService.within, labels, allows_map]
    split; swap; · exact .pure ⟨rfl, rfl, ⟨d, now, tie, s, rfl, κ, rfl⟩, rfl⟩
    obtain _ | m := m <;> simp only [Links.linking, Keys.service, Honest.linkingService, Service.linking, Option.map, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    · exact (relink_lift tie s _).1.bind fun _ u f ⟨κ, e⟩ => .pure ⟨congrArg (fun u => some (Sum.inr u)) (shown_later κ tie), rfl, ⟨d, _, tie, s, rfl, κ, rfl⟩, e⟩
    obtain _ | ⟨i, f⟩ := now <;> simp only [Honest.service, Option.elim, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind] <;> refine .both fun tape _ => ?_
    · erw [prove_eq κ]; exact .pure ⟨rfl, rfl, ⟨d, _, tie, s, rfl, κ, rfl⟩, rfl⟩
    · erw [prove_later κ]; exact .pure ⟨rfl, rfl, ⟨d, _, tie, s, rfl, κ, rfl⟩, rfl⟩
  · rintro h _ ⟨t, y₀, y, a⟩ _ j _ ⟨d, now, tie, s, rfl, κ, rfl⟩
    rw [Node.part_eq]
    simp only [LinkingService.within, Ride.look, labels, Option.map_id]
    cases batchAt t j <;> exact .pure ⟨rfl, ⟨d, now, tie, s, rfl, κ, rfl⟩, rfl⟩
variable {R}
include r
theorem draftsLinked (room : budget.links * opens ≤ bounds.spare) (limits) : let N := g.linkedNode R budget
    Below ((g.labels R budget).world (N.program.world (N.tells false))) (((g.links R).program budget (z, fun _ => ())).world (g.keys.tells (x, fun _ => ()))) limits 0 := by
  obtain ⟨fine⟩ := g.linkedGood r room; intro N
  have lets h := Node.unsealed (A := N) (h := h)
  refine programs_under _ id id (fun ⟨m, _⟩ => by cases m <;> rfl) (fun h c σ σ' => ∃ d now a, g.Tie h true σ'.2.1 d ∧ g.Salted σ'.2.1 d ∧ c = σ'.2.1.shown.1 ∧ g.Now R h true σ'.2.2.1 d now ∧
    σ = (σ'.2.2.2.1, σ'.1, (now, d), a) ∧ σ'.2.2.2.2 = a.map (Prod.map g.lift id)) (by rintro _ _ _ _ ⟨_, _, _, -, -, -, -, rfl, -⟩; rfl) (fun h => ?_) ?_ ?_
  · rw [Node.start_blank fine]
    simp only [Links.program, Node.service, LinkingService.within, Honest.linkingService, Service.linking, Honest.service, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    exact (g.begin_lift true).2.bind fun _ r y ⟨tie, s, e⟩ => .pure ⟨(shown_eq tie).1.symm, (shown_eq tie).2.symm, ⟨r, none, [], tie, s, (shown_eq tie).1.symm, tie, rfl, rfl⟩, e⟩
  · rintro h _ _ ⟨t, y₀, y, T, _⟩ m l told ⟨d, now, a, tie, s, rfl, κ, rfl, ⟨⟩⟩
    have link i : (N.core.link (now, d) i).run h = ((g.later R).draw.run h).map fun f => ((((g.honest.afterLink (g.later R) i f).release g.bare.first true d).evaluate h).2, some (i, f), d) := by
      refine (Ride.run_map ..).trans ?_
      erw [run_unasked ((Avoids.quiet fine.draw).bind fun f _ => (Avoids.step (Node.after fine (lets h).1 (lets h).2 ..).1).map _)]
      simp only [bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    have linked i {t' : List Served} : Lift ((((N.core.link (now, d) i).bind fun made => .done (((some (.inr made.1) : N.face.BatchFile), (fun _ : ℕ => (none : N.face.Package)), t', made.2, a), ([] : Points))).bind fun y => .done (y.1.1, y.1.2.1, programAll T y.2, y.1.2.2)).run h)
        ((((g.links R).relink (z, fun _ => ()) y₀).bind fun u => .done ((some (.inr u.shown.2) : g.keys.linked.BatchFile), (fun _ : ℕ => (none : g.keys.linked.Package)), t', y₀, u, T, a.map (Prod.map g.lift id))).run h)
        (fun c v u => (g.labels R budget).file y₀.shown.1 v.1 = u.1 ∧ (g.labels R budget).package ∘ v.2.1 = u.2.1 ∧ (∃ d now a, g.Tie h true u.2.2.2.1 d ∧ g.Salted u.2.2.2.1 d ∧ y₀.shown.1 = u.2.2.2.1.shown.1 ∧ g.Now R h true u.2.2.2.2.1 d now ∧
          v.2.2 = (u.2.2.2.2.2.1, u.2.2.1, (now, d), a) ∧ u.2.2.2.2.2.2 = a.map (Prod.map g.lift id)) ∧ c = 0) 0 := by
      simp only [Ride.run_bind, link, RandomizedOracleAlgorithm.run, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
      erw [PMF.bind_map]
      exact (relink_lift (R := R) tie s i).2.bind fun _ f u ⟨κ, e⟩ => .pure ⟨congrArg (fun u => some (Sum.inr u)) (shown_later κ tie).symm, rfl, ⟨d, _, a, tie, s, rfl, κ, rfl, rfl⟩, e⟩
    simp only [Links.program, Node.program, Node.turn, labels, allows_map, id]
    split; swap; · exact .pure ⟨rfl, rfl, ⟨d, now, a, tie, s, rfl, κ, rfl, rfl⟩, rfl⟩
    obtain _ | ⟨j, m⟩ := m <;> obtain _ | told := told
    iterate 3 exact linked _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    have e : (g.keys.draft (z, fun _ => ()) y ⟨(0 : Fin 1), m⟩).run h = ((N.core.draft (now, d) m).run h).map g.lift := by
      obtain _ | ⟨i, f⟩ := now
      · erw [run_unasked ((Avoids.quiet (fine.form.draws.2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step ((Node.before fine (lets h).1 (lets h).2 ..).2 _ _ _ _)).map _)]
        simp only [Keys.draft, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
        erw [write_eq κ]
        simp only [Option.map, Option.isNone, Bool.false_eq_true, and_false, if_false]; rfl
      · erw [run_unasked ((Avoids.quiet (fine.form.draws.2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step ((Node.after fine (lets h).1 (lets h).2 ..).2 _ _ _ _)).map _)]
        simp only [Keys.draft, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
        erw [write_later κ]
        simp only [Option.map, Option.isNone, Bool.false_eq_true, and_false, if_false]; rfl
    simp only [Option.map, Keys.program, Ride.run_map, e, PMF.map_comp]
    refine .maps fun u _ => ?_
    have same : ∀ (s : List ℕ) (c) {β} (F : ℕ → β), (s.filterMap fun i => if lt : i < c then some (⟨i, lt⟩ : Fin c) else none).map (F ·.1) = (s.filter (· < c)).map F := fun s c _ F => by
      induction s with
      | nil => rfl
      | cons i s ih => by_cases lt : i < c <;> simp [lt, ih]
    have fit : N.fitted m u l told = ((l.zip told.1).zip (told.2.filter (· < (B.Q m).slots))).map fun ((r, passes), slot) => (slot, if passes then g.keys.core.fit ⟨(0 : Fin 1), m⟩ (g.lift u) slot r.prompt r.output else none) := by
      rw [← List.map_id (List.filter _ _), ← same _ _ id, List.zip_map_right, List.map_map]; rfl
    simp only [Function.comp, fit]
    exact ⟨rfl, rfl, ⟨d, now, a ++ [(u, none)], tie, s, trivial, κ, rfl, by rw [List.map_append]; rfl⟩, trivial⟩
  · rintro h _ _ ⟨t, y₀, y, T, _⟩ j _ reports ⟨d, now, a, tie, s, rfl, κ, rfl, ⟨⟩⟩
    simp only [Links.program, Keys.program, Node.program, Node.bitCheck, Keys.opening, id]
    obtain _ | i := batchAt t j <;> obtain _ | reports := reports
    iterate 3 exact .pure ⟨rfl, ⟨d, now, a, tie, s, rfl, κ, rfl, rfl⟩, rfl⟩
    simp only [List.getElem?_map]
    rcases a[i]? with _ | ⟨u, _ | _⟩
    on_goal 2 =>
      simp only [Option.map, Prod.map, id, Ride.run_map, PMF.map_comp]
      exact .maps fun _ _ => ⟨rfl, ⟨d, now, _, tie, s, rfl, κ, rfl, by rw [List.map_set]; rfl⟩, rfl⟩
    all_goals exact .pure ⟨rfl, ⟨d, now, a, tie, s, rfl, κ, rfl, rfl⟩, rfl⟩
end LoneGood
theorem Links.worlds {K : Keys V Report} (R : K.Links) (budget x z limits) : (let W := (R.service budget x).world; let W' := K.served budget x (K.begin x) fun y _ => R.relink x y; Below W W' limits 0 ∧ Below W' W limits 0) ∧
    let W := (R.program budget z).world (K.tells x); let W' := K.made budget x z (K.begin z) fun y _ => R.relink z y; Below W W' limits 0 ∧ Below W' W limits 0 := ⟨R.service_served budget x limits, R.program_made budget x z limits⟩
/-- **One commitment alone hides with links.** -/
theorem aloneLinked {A name} {B : Desk _ _ V Report} {vo pieces trees leaves x z bounds sizes once asks} (g : LoneGood A name B vo pieces trees leaves x z bounds sizes once asks) {R : A.Renewal} {opens} {budget : LinkBudget}
    (r : R.Good trees leaves (bounds.opens * bounds.serves) bounds.spare opens bounds.abort once) (room : budget.links * opens ≤ bounds.spare ∧ budget.batches ≤ bounds.serves) (b q p) :
    let L := lone A name B vo pieces trees leaves; let S := loneLinks R name B vo pieces trees leaves
    (L.served budget (x, fun _ => ()) (L.begin (x, fun _ => ())) fun y _ => S.relink (x, fun _ => ()) y).Near (L.made budget (x, fun _ => ()) (z, fun _ => ()) (L.begin (z, fun _ => ())) fun y _ => S.relink (z, fun _ => ()) y) ⟨L.takes, b, q, p⟩ (linkedError bounds sizes once budget b q) := by
  obtain ⟨fine⟩ := g.linkedGood r room.1
  have w := (g.links R).worlds budget (x, fun _ => ()) (z, fun _ => ()) ⟨g.keys.takes, b, q, p⟩
  have := (((w.1.2.trans (g.servesLinked R budget _)).trans ((g.labels R budget).near (Node.near fine (x := false) rfl b q p) fun m _ => by cases m <;> exact id)).trans (g.draftsLinked r budget room.1 _)).trans w.2.1
  simp only [zero_add, add_zero] at this; exact this.near

/-! ## What links give and ask -/
theorem Store.Good.holds {A : Store} {trees leaves room abort once} (g : A.Good trees leaves room abort once) {x a} (made : a ∈ ((A.make trees leaves x).run h).support) : A.Holds h x a := by
  obtain ⟨d, u, m⟩ := mem_bind made; obtain ⟨_, v, rfl⟩ := mem_map_run m
  rw [run_step, PMF.mem_support_pure_iff] at v; subst v
  exact ⟨(g.made x d).1, g.read x d, fun i => (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery g.stock.draw ..) u)).2).trans (ite_self _), (g.made x d).2⟩
theorem avoids_relink {A : Store} {R : A.Renewal} {trees leaves ok} (lets : Lets' h ok) (quiet : A.draw.QueryBound 0) (plain : Plain A.part) (even : ∀ x d a b c, ((R.store.committer x d).attempts [] a b c).2.EvenLeaves)
    (first : ∀ y, Begins R.store.part y → ok y) (x a) : Avoids h ok (R.relink trees leaves x a) :=
  (Avoids.quiet (withSalts_noQuery quiet ..)).bind fun d _ => Avoids.step ((lets.release (part := R.store.part.salted) [] _ plain (fun _ _ _ => (even ..).salted _) first).1.bind (only_pure _))
section
variable {A : Store} {R : A.Renewal} {trees leaves room spare opens abort once} (g : R.Good trees leaves room spare opens abort once)
include g
theorem Store.Renewal.Good.holds {x a b} (made : a ∈ ((A.make trees leaves x).run h).support) (m : b ∈ ((R.relink trees leaves x a).run h).support) : A.Holds h x b := by
  obtain ⟨f, u, v⟩ := mem_bind m
  rw [run_step, PMF.mem_support_pure_iff] at v; subst v
  have long i : (f.2 i).length = 32 := (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery g.first.stock.draw ..) u)).2).trans (ite_self _)
  have k := g.later.made (h := h) x ((a.1.1, f.1), KL.mergeSalts a.1.2 f.2)
  simp only [Store.Holds, Store.Renewal.relinked, evaluate_bind, evaluate_pure]
  exact ⟨k.1, g.later.read x _, fun | (0, _) => (g.first.holds made).2.2.1 _ | (_ + 1, _) => long _, k.2⟩
theorem Store.Renewal.Good.asks (x a) : (R.relink trees leaves x a).QueryBound once.start :=
  Nat.zero_add once.start ▸ ManyProofsKit.qb_bind (withSalts_noQuery g.first.stock.draw ..) fun f => FewAlg.queryBound (Q := Any) (step (m := DA) (g.later.stock.asks x (a.1.1, f.1) _).1 (fun _ _ => done trivial) le_rfl)
theorem Store.Renewal.Good.avoids (x a) : Avoids h (¬First ·) (R.relink trees leaves x a) ∧ Avoids h (¬HasUse [6, 23, 24, 26] ·) (R.relink trees leaves x a) :=
  ⟨avoids_relink lets.1 g.first.stock.draw g.first.stock.plain g.later.stock.even (begins_off g.later.labels) x a,
    avoids_relink unsealing.1 g.first.stock.draw g.first.stock.plain g.later.stock.even (by rintro _ ⟨_, rfl | ⟨-, rfl⟩⟩ <;> exact (unsealing (h := h)).2 _ _ _) x a⟩
end
theorem hollow_avoids (name trees leaves a) : Avoids h (¬First ·) ((hollowLink name).relink trees leaves () a) :=
  avoids_relink (A := empty name) (R := hollowLink name) lets.1 trivial ⟨nofun, nofun, rfl, rfl⟩ (fun _ _ _ _ _ => trivial) (begins_off (P := hollow name) (by simp [Ride.Fit])) () a
theorem hollow_trees {name trees leaves a b} (m : b ∈ (((hollowLink name).relink trees leaves () a).run h).support) : ∃ T, b.2.trees 1 = [(name, T)] := by
  obtain ⟨f, -, v⟩ := mem_bind m
  rw [run_step, PMF.mem_support_pure_iff] at v; subst v
  simp only [Store.Renewal.relinked, evaluate_bind, evaluate_pure]
  exact (release_one h (hollowLink name).store.part.salted rfl ..).2
end FlashProve.Compiler.Keys
