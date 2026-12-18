-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardBelow.lean: the service of a yard is below its program at blank weights. -/
import KL.YardModel
import KL.YardEarly
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function Prob
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {h : Hash}
theorem chance_nil {α : Type} (a : RA α) (E) : @Star.At.Chance ⟨[]⟩ α a E = VerifiableInference.Prob a E := by
  unfold Star.At.Chance Star.At.law
  rw [show HashCore.ZK.ovr (@Star.At.table ⟨[]⟩) = id from funext₂ fun _ _ => rfl, MeasureTheory.Measure.map_id]; rfl
theorem restart {I : Interface} (W : World PMF I) (a sched) : ∀ (D : Adversary I) n v s, W.steps sched D n v s = World.steps { W with start := a } sched D n v s
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query _ next, _, _, _ | .sample _ next, _, _, _ | .askPart _ _ next, _, _, _ => congrArg (PMF.bind _) (funext fun _ => restart W a sched (next _) ..)
  | .nextBatch next, j + 1, v, s => by
    simp only [World.steps]; cases sched v; · rfl
    exact congrArg (PMF.bind _) (funext fun _ => restart W a sched (next _) ..)
namespace Lode
variable {A : Lode Tail} {trees leaves name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {x z : A.Root} {bounds sizes once asks}
  (g : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks) (f l : ℕ)
/-- The row with the word's master. -/
def rowsOn (b : Bool) : RA (Master Tail × (Fin (f + 1 + l) → (keys g).Kept)) := (toy g f l).masters.bind fun μ => (each fun e => ((toy g f l).life e).begin b (μ ∘ (toy g f l).of e)).bind fun y => .done (μ 0, fun e => keptOf g (y e).1 (y e).2)
theorem rowsOn_row (b) : (rows g f l b).run h = ((rowsOn g f l b).run h).map (·.2) := by simp only [rows, rowsOn, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
theorem rowsOn_law (b) {β : Type} (F : Master Tail → (Fin (f + 1 + l) → (A.store false).Made) → PMF β) : (((rowsOn g f l b).run h).bind fun w => F w.1 fun e => (w.2 e).2.1) =
    ((master Tail (A.part false).anchor.2.leaves).run h).bind fun μ => ((each fun e : Fin (f + 1 + l) => A.make trees leaves (f < e.1) ((g false).secret b) μ).run h).bind (F μ) := by
  have one (μ : Fin 2 → Master Tail) : (each fun e : Fin (f + 1 + l) => A.make trees leaves (f < e.1) ((g false).secret b) (μ 0)).run h =
      ((each fun e => ((toy g f l).life e).begin b (μ ∘ (toy g f l).of e)).run h).map fun y e => (keptOf g (y e).1 (y e).2).2.1 := each_map (h := h) (h' := h) (fun e (y : ((toy g f l).life e).Begun) => (keptOf g y.1 y.2).2.1) fun e => by
    simp only [make, Life.begin, Life.made, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map, evaluate_bind, evaluate_pure]; rfl
  simp only [rowsOn, Kits.masters, each, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun μ => Eq.trans (congrArg _ (funext fun ν => (PMF.bind_map _ _ (F μ)).symm.trans (congrArg (PMF.bind · _) (one (Fin.cons μ (Fin.cons ν finZeroElim))).symm))) ?_)
  simp only [Fin.cons_zero, PMF.bind_const]
theorem rowsOn_avoid {moves} (good : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once moves) (b) : Avoids h (¬First ·) (rowsOn g f l b) := by
  refine (Avoids.each fun _ => Avoids.quiet (master_still _)).bind fun μ _ => (Avoids.each fun e => (Avoids.quiet (withSalts_noQuery good.quiet ..)).bind fun r _ => (Avoids.step ?_).map _).map _
  refine (Keys.lets.1.string _).bind ((good.only Keys.lets.1 _ (fun y u => (good.begins _ y u).1) _ _ _ _ _).bind (Only.bind ?_ (only_pure _)))
  exact (Keys.lets.1.release (part := (filled (void name)).salted) _ _ ⟨nofun, nofun, rfl, rfl⟩ (fun _ _ _ => by exact trivial) (begins_off (by simp [Ride.Fit]; decide))).1
end Lode
namespace Yard
variable {Y : Yard V Report Tail} {x : Y.Secrets} (any : Any x) {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks) (μ₀ : Master Tail) {X : Type}
  (g : ∀ link, LoneGood (Y.model.store link) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves x.1 Y.model.blank bounds sizes once asks)
variable (Y) in
/-- Two copies of the weights with one statement. -/
def apartError (once : ProverSizes) : ℝ≥0∞ := (Y.size * 2 * (Y.size * 2) * (2 * Star.At.strand once.start 0) : ℕ) * (1 / 2 ^ 256)
def turnCost (once : ProverSizes) (asks : ℕ) : ℕ := 5 * once.start + asks + 12
variable (X) in
def partyAlso : Veil ((rowFace x).also X) (Y.face.also X) := { party any good μ₀ with start c p := ((party any good μ₀).start c p.1).bind fun y => .done (y.1, (y.2.1, p.2), y.2.2) }
abbrev rowsOf (b : Bool) := Lode.rows g (Y.firsts none - 1) (Y.links none) b
def ahead' (b : Bool) : RA (Master Tail × Early x) := (Lode.rowsOn g (Y.firsts none - 1) (Y.links none) b).bind fun w => (Y.statements fun e => (w.2 e).shown.2).bind fun s => .done (w.1, w.2, s)
theorem statements_run (p) : (Y.statements p).run h = PMF.pure (fun e => if lt : e < Y.size then (said (Y.model.whole false).indexLength (p ⟨e, lt⟩).1).evaluate h else [], fun e => if lt : e < Y.size then (said 0 ((p ⟨e, lt⟩).2 0)).evaluate h else []) := by
  simp only [statements, Ride.run_bind, each_sure, PMF.pure_bind, evaluate_bind, evaluate_pure]; rfl
theorem statements_off (p) : Avoids h (¬First ·) (Y.statements p) := by
  refine (Avoids.each fun e => Avoids.step ?_).map _
  exact (Keys.lets.1.statement _ _ _ _).bind ((Keys.lets.1.statement _ _ _ _).bind (only_pure _))
theorem tabled (D : Deck Y) (y any U a) (X : Type) : Steps (((D.eager y (wide any U)).world a).at h) ((Star.Layer.world (I := Y.face) ⟨_, (D.table y any X).laid, (D.table y any X).batch, (D.table y any X).part⟩ (.done (default, (), D.begin (Classical.arbitrary _, default, default), U))).at h) fun s s' => s' = (s, U) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro s _ y _ F G rfl e; simp only [World.at, Star.Layer.world, run_ask, PMF.pure_bind]; exact e _ _ _ rfl
  · rintro s _ y _ F G rfl e; simp only [World.at, Star.Layer.world, Deck.table, Ride.run_map, PMF.bind_map]; exact congrArg _ (funext fun _ => e _ _ _ rfl)
  · rintro s _ t y _ F G rfl e; simp only [World.at, Star.Layer.world, Deck.table, Ride.run_map, PMF.bind_map]; exact congrArg _ (funext fun _ => e _ _ _ rfl)
include good
theorem apart (some : 2 ≤ once.start) (b) : VerifiableInference.Prob (ahead' g b) {v | ¬∀ e < Y.size, ∀ e' < Y.size, v.2.2.1 e = v.2.2.1 e' → e = e'} ≤ Y.apartError once := by
  letI : Star.At.Given := ⟨[]⟩
  refine (chance_nil ..).symm.trans_le (namings_apart (Lode.toyGood g good.model good.modelBlind some (Y.firsts none - 1) (Y.links none)) (fun _ => b) [] le_rfl fun h => ?_)
  simp only [ahead', Lode.rowsOn, kitsBegun, Ride.run_bind, statements_run, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, event_bind]
  refine expect_mono _ fun μ => ?_
  rw [← PMF.bind_pure (RandomizedOracleAlgorithm.run h (each _)), event_bind, PMF.bind_pure]
  refine expect_mono _ fun y => ?_
  simp only [eventProbability, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]; split; swap; · exact zero_le
  rename_i c; rw [if_pos fun k => c fun e lt e' lt' q => ?_]
  have last n (p : Posted) : ∃ a, (said n p).evaluate h = a ++ digestBytes (h (HashCore.bitsOfBytes (tagged 9 p.2.2))) := by simp only [said, statementOf, evaluate_bind, evaluate_pure]; exact ⟨_, congrArg _ ((fun _ => rfl : ∀ u, (Compiler.hash u).evaluate h = digestBytes (h (HashCore.bitsOfBytes u))) _)⟩
  simp only [dif_pos lt, dif_pos lt'] at q
  obtain ⟨_, u⟩ := last (Y.model.whole false).indexLength (Lode.keptOf g (y ⟨e, lt⟩).1 (y ⟨e, lt⟩).2).shown.2.1; obtain ⟨_, u'⟩ := last (Y.model.whole false).indexLength (Lode.keptOf g (y ⟨e', lt'⟩).1 (y ⟨e', lt'⟩).2).shown.2.1
  have := Keys.digestBytes_injective (List.append_inj' (u.symm.trans (q.trans u')) (by rw [length_digestBytes, length_digestBytes])).2
  exact congrArg (·.1.1) (k.1 (a₁ := (⟨e, lt⟩, false)) (a₂ := (⟨e', lt'⟩, false)) this)
theorem fair : (partyAlso any good μ₀ X).Turns true (turnCost once asks) (fun b => (row x).rowTakes b.mode (b.members.map (·.1))) fun b => Y.takes b.mode (b.members.map (·.1)) where
  batch σ b o := by
    have made i link ν a : (besides x.2 i link ν a).QueryBound (5 * once.start + 7) := qb_mono _ (ManyProofsKit.qb_bind ((good.guard _).asks ..) fun _ => qb_done (FewAlg.queryBound (few_strings _)) _) (by have := good.pieces i; omega)
    refine qb_done (qb_mono _ (ManyProofsKit.qb_bind (m := 5 * once.start + asks + 10) ?_ (n := 2) fun z => qb_done (FewAlg.queryBound (Q := fun _ => True) ?_) _) (by unfold turnCost; omega)) _; swap
    · unfold theirsOf; cases z.2.2.1.site (siteOf b.mode); exacts [done (m := DA) (Q := fun _ => True) trivial, few_statement ..]
    obtain ⟨⟨i, move⟩ | i, _⟩ := b <;> simp only [Ground.turnWith] <;> split <;> try trivial
    · split; swap; · trivial
      cases move; exacts [qb_done (qb_mono _ (made i true _ _) (by omega)) _, qb_done (qb_done (qb_mono _ (FewAlg.queryBound (few_mend fun _ => (good.formed _).costs ..)) (by omega)) _) _]
    refine qb_mono _ (ManyProofsKit.qb_bind (m := 0) (n := 5 * once.start + 7) ?_ fun _ => qb_done (made i false _ _) _) (by omega)
    cases Soil.late _ _; exacts [master_still _, trivial]
  part _ _ _ _ := trivial
  call σ b k := ⟨fun _ => rfl, by
    rintro _ ⟨⟩
    rcases q : Cover.called any σ b.mode with _ | u; · exact rfl
    obtain ⟨i, m, _, _, _, _, _, mode, -, -, -, rfl⟩ := called_some any q
    rw [mode] at k; exact k⟩
  ask := by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩
theorem side (some : 2 ≤ once.start) (b) (D : Deck Y) (c : Star.Layer (rowFace x)) (begin : (Fin Y.size → (row x).Kept) → c.State) (none : ∀ y, c.laid (begin y) = fun _ => none) {more : (Fin Y.size → Y.Print) → RA X} (off : ∀ h U, Avoids h (¬Y.Ours ·) (more U))
    (steps : ∀ h μ (v : Early x), v.Fine h ((g false).secret b) → ∀ a a', ∃ R, Steps (((party any good μ₀).world c a).at h) (((D.eager x.2 (v.model any)).world a').at fun y => h (v.names y)) R ∧
      R (⟨fun e => posted (v.model any e).2, v.2.1, v.2.2, bare μ₀, fun _ => []⟩, begin v.1) (D.begin μ)) {a} (start : ∀ h, a.run h = ((rowsOf g b).run h).bind fun y => ((more fun e => (y e).2.1).run h).map fun m => (default, (fun e => (y e).shown.2, m), begin y))
    {limits} (run : Run (Y.face.also X) limits) (E) : let P (W : World RA _) := VerifiableInference.Prob (W.experiment run.scheduler run.adversary run.batchCount) E
    let W := (partyAlso any good μ₀ X).world ⟨c.State, c.laid, c.batch, c.part⟩ a; let W' := D.early x.2 any.1 ((g false).secret b) more
    P W ≤ P W' + Y.apartError once ∧ P W' ≤ P W + Y.apartError once := by
  intro P W W'
  let z := (g false).secret b
  let tail (μ) (U : Fin Y.size → Y.Print) := (more U).bind fun m => W'.steps run.scheduler (run.adversary default ((), m)) run.batchCount { commitment := default, published := ((), m) } (D.begin μ, U)
  let true' (v : Master Tail × Early x) := tail v.1 fun e => (v.2.1 e).2.1
  let Bad := {v : Master Tail × Early x | ¬∀ e < Y.size, ∀ e' < Y.size, v.2.2.1 e = v.2.2.1 e' → e = e'}
  have blind h : Avoids h (¬First ·) (ahead' g b) := (Lode.rowsOn_avoid g _ _ good.model b).bind fun _ _ => (statements_off _).map _
  have first : P W' = VerifiableInference.Prob ((ahead' g b).bind fun v => through v.2.names (true' v)) E := by
    rw [picked_each (ι := fun v : Master Tail × Early x => v.2.names) (fun v => (narrowed_renames ..).2) blind]
    refine MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) ?_
    simp only [ahead', Ride.run_bind, statements_run, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, true']
    rw [Lode.rowsOn_law g _ _ b fun μ U => (tail μ U).run h]
    simp only [W', tail, World.experiment, Star.Layer.world, Deck.opening, bind, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  let played h (v : Master Tail × Early x) := ((more fun e => (v.2.1 e).2.1).run h).bind fun m => (W.at h).steps run.scheduler (run.adversary default ((), m)) run.batchCount { commitment := default, published := ((), m) }
    (⟨fun e => posted (v.2.model any e).2, v.2.2.1, v.2.2.2, bare μ₀, fun _ => []⟩, begin v.2.1)
  have second h : (W.experiment run.scheduler run.adversary run.batchCount).run h = ((ahead' g b).run h).bind (played h) := by
    rw [World.experiment_at]
    simp only [W, World.experiment, World.at, Veil.world, partyAlso, veil, ahead', bind, Ride.run_bind, start, Lode.rowsOn_row, run_withValues, statements_run, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, comp_def, none]
    refine congrArg _ (funext fun w => congrArg _ (funext fun m => ?_))
    rw [show hashWithValues (fun _ => Option.none) h = h from funext fun y => by simp [hashWithValues]]
    refine congrArg (fun p => (W.at h).steps _ _ _ _ ((⟨p, _, _, _, _⟩ : Y.Cover), _)) (funext fun e => ?_)
    simp only [Early.model, wide]; split <;> rfl
  have same h v (m : v ∈ ((ahead' g b).run h).support) (ok : v ∉ Bad) : played h v = (through v.2.names (true' v)).run h := by
    obtain ⟨w, u, m⟩ := mem_bind m; rw [Ride.run_map, statements_run, PMF.pure_map, PMF.mem_support_pure_iff] at m; subst m
    have u' : w.2 ∈ ((rowsOf g b).run h).support := by rw [Lode.rowsOn_row]; exact (PMF.mem_support_map_iff ..).2 ⟨w, u, rfl⟩
    obtain ⟨R, k, r⟩ := steps h w.1 (w.2, _) ⟨fun e => ⟨Lode.rows_hold g _ _ good.model u' e, dif_pos e.2, dif_pos e.2⟩, not_not.1 ok⟩ (.done (default, fun _ => default, begin w.2)) (.done (default, (), D.begin w.1))
    rw [through_run]; simp only [true', tail, played, Ride.run_bind]
    erw [(off h _).run fun y n => congrArg h ((narrowed_renames ..).1.off y n)]
    refine congrArg _ (funext fun m => (k.run (a := (W.at h).start) (a' := .pure (default, ((), m), D.begin w.1)) _ _ _ _ _ r).trans ?_)
    exact ((tabled D x.2 any.1 _ _ X).run (a' := (W'.at _).start) _ _ _ _ _ rfl).trans (World.steps_at W' ..).symm
  have bound := apart good g some b
  have both h : let x := eventProbability ((W.experiment run.scheduler run.adversary run.batchCount).run h) E; let y := eventProbability (((ahead' g b).bind fun v => through v.2.names (true' v)).run h) E
      let e := eventProbability ((ahead' g b).run h) Bad; x ≤ y + e ∧ y ≤ x + e := by
    rw [second, Ride.run_bind, ← PMF.bind_pure ((ahead' g b).run h), event_bind, event_bind, event_bind, PMF.bind_pure]; simp only [← expect_add]
    have one v (m : v ∈ ((ahead' g b).run h).support) : let x := eventProbability (played h v) E; let y := eventProbability ((through v.2.names (true' v)).run h) E; let e := eventProbability (PMF.pure v) Bad; x ≤ y + e ∧ y ≤ x + e := by
      by_cases q : v ∈ Bad
      · have : eventProbability (PMF.pure v) Bad = 1 := (PMF.toOuterMeasure_pure_apply ..).trans (if_pos q)
        exact ⟨(event_le_one ..).trans (this.ge.trans le_add_self), (event_le_one ..).trans (this.ge.trans le_add_self)⟩
      rw [same h v m q]; exact ⟨le_self_add, le_self_add⟩
    exact ⟨expect_mono_support _ fun v m => (one v m).1, expect_mono_support _ fun v m => (one v m).2⟩
  rw [first]
  exact ⟨(prob_add _ _ fun h => (both h).1).trans (add_le_add le_rfl bound), (prob_add _ _ fun h => (both h).2).trans (add_le_add le_rfl bound)⟩
omit any μ₀
theorem Good.anyOne : Nonempty (Any x) := ⟨((Y.model.make Y.trees Y.leaves false x.1 (Classical.arbitrary _, default, default)).run fun _ => default).support_nonempty.some, fun i => (good.pub ((good.guard _).store false) _).some⟩
/-- **Step B, with more files at the start.** -/
theorem below_early (any : Y.Print) (some : 2 ≤ once.start) {most} (cap : ∀ i, (Y.budget i).batches ≤ most) {more more' : (Fin Y.size → Y.Print) → RA X} (off : ∀ h U, Avoids h (¬Y.Ours ·) (more U) ∧ Avoids h (¬Y.Ours ·) (more' U)) {b q p ε}
    (near : Below (((row x).rowService (rowsOf g false) most (x.1, fun _ => ())).also fun σ => more fun e => (σ.1 e).2.1).world
      ((((row x).rowProgram (rowsOf g true) most (Y.model.blank, fun _ => ())).also fun σ => more' fun e => (σ.1 e).2.1).world ((row x).rowTells (x.1, fun _ => ()))) ⟨(row x).rowTakes, b, q + (4 * Y.size + b * turnCost once asks), p⟩ ε) :
    Below ((served x).early x.2 any x.1 more) ((drafting x (Y.model.blank, x.2)).early x.2 any Y.model.blank more') ⟨Y.takes, b, q, p⟩ (ε + 2 * Y.apartError once) := fun run E => by
  let all : Any x := (any, good.anyOne.some.2); let μ₀ : Master Tail := (Classical.arbitrary _, default, default)
  have base h (v : Early x) : Base all h v ⟨fun e => posted (v.model all e).2, v.2.1, v.2.2, bare μ₀, fun _ => []⟩ fun _ => 0 :=
    ⟨⟨rfl, rfl, rfl⟩, ⟨⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨by simp [bare], Nat.zero_le _⟩, rfl⟩, nofun, fun _ _ => rfl, nofun⟩
  have items {α : Type} {Item : Y.Site → Type} ψ : Items (α := α) (Item := Item) ψ (bare μ₀) (fun _ => []) [] := ⟨⟨rfl, rfl, nofun⟩, fun _ _ => rfl, nofun, nofun⟩
  have a := (side all good μ₀ g some false (served x) (plainly ((row x).rowService (rowsOf g false) most (x.1, fun _ => ()))) (fun y => (y, fun _ => 0, [])) (fun _ => rfl) (fun h U => (off h U).1)
    (fun h μ v fine _ _ => ⟨_, real_alike all good μ₀ μ cap fine _ _ _, fun _ => [], rfl, rfl, base h v, items _⟩) (a := (((row x).rowService (rowsOf g false) most (x.1, fun _ => ())).also fun σ => more fun e => (σ.1 e).2.1).start)
    (fun h => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun y => Ride.run_map ..)))) run E).2
  have c := (side all good μ₀ g some true (drafting x (Y.model.blank, x.2)) (((row x).rowProgram (rowsOf g true) most (Y.model.blank, fun _ => ())).layer ((row x).rowTells (x.1, fun _ => ()))) (fun y => ((y, fun _ => 0, fun _ _ => none, []), []))
    (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) (fun h U => (off h U).2)
    (fun h μ v fine _ _ => ⟨_, made_alike all good μ₀ μ cap fine _ _ _, fun _ => [], rfl, rfl, base h v, items _, ⟨fun _ => rfl, fun _ _ c => absurd rfl c⟩, ⟨rfl, rfl⟩, fun _ _ => rfl⟩)
    (a := (((row x).rowProgram (rowsOf g true) most (Y.model.blank, fun _ => ())).also fun σ => more' fun e => (σ.1 e).2.1).begin ((row x).rowTells (x.1, fun _ => ())))
    (fun h => (congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun y => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_map ..))))) run E).1
  have first c p : ((partyAlso all good μ₀ X).start c p).QueryBound (4 * Y.size) := qb_done (qb_done (qb_done (qb_mono _ (qb_each (c := 4) fun _ => FewAlg.queryBound (Q := fun _ => True)
    (step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => done trivial) (by omega)) (by omega))) (by omega)) _) _) _
  let s := ((row x).rowService (rowsOf g false) most (x.1, fun _ => ())).also fun σ => more fun e => (σ.1 e).2.1
  let P := ((row x).rowProgram (rowsOf g true) most (Y.model.blank, fun _ => ())).also fun σ => more' fun e => (σ.1 e).2.1
  have m := Veil.nearFrom (fair all good μ₀) first (c := plainly s) (c' := P.layer ((row x).rowTells (x.1, fun _ => ()))) (a := s.start) (a' := P.begin _) near.near run E
  dsimp only at a c
  refine a.trans ((add_le_add_left (m.trans (add_le_add_left c _)) _).trans_eq ?_)
  exact (by intro P a b; ring : ∀ P a b : ℝ≥0∞, P + b + a + b = P + (a + 2 * b)) _ _ _
omit good in
theorem early_run (D : Deck Y) (y any z) (room : 0 < Y.firsts none) {limits} (run : Run Y.face limits) : let ρ : Renaming (Y.face.also Unit) Y.face := ⟨id, fun _ p => p.1, id, id, id, id⟩
    (∀ s b o, (D.finish s b o).1.1 = b.mode) → (((D.lazy y z).world ((master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => .done (default, (), D.begin μ))).experiment run.scheduler run.adversary run.batchCount).run h =
      ((ρ.world (D.early y any z fun _ => .done ())).experiment run.scheduler run.adversary run.batchCount).run h := by
  intro ρ mode
  rw [ahead y z any room]
  simp only [World.experiment, Renaming.world, Star.Layer.world, Deck.opening, bind, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, World.steps_at]
  refine congrArg _ (funext fun μ => congrArg _ (funext fun U => ?_))
  refine Drawn.Alike.steps (R := fun s s' => s' = (s, U)) (ok := fun _ => True) (A := { ((D.eager y (wide any U)).world (.done (default, (), D.begin μ))).at h with start := .pure (default, (), D.begin μ) })
    (B := { (ρ.world (D.early y any z fun _ => .done ())).at h with start := .pure (default, (), D.begin μ, U) }) ⟨fun F G e => ?_, fun _ => rfl, ?_, ?_, ?_⟩ (fun _ _ _ => trivial) _ _ _ _ _ rfl |>.trans (restart ..).symm
  · rw [PMF.pure_bind, PMF.pure_bind]; exact e _ _ _ _ rfl
  · rintro s _ y F G rfl e; simp only [World.at, Renaming.world, Star.Layer.world, run_ask, PMF.pure_bind]; exact e _ _ _ rfl
  · rintro s _ b F G - rfl e
    simp only [World.at, Renaming.world, Star.Layer.world, Deck.table, Deck.layer, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun o => (e _ _ _ rfl).trans (congrArg (fun a => G (a, _)) ?_))
    exact Prod.ext (mode ..) (Prod.ext rfl (List.map_id _).symm)
  · rintro s _ t y F G rfl e
    simp only [World.at, Renaming.world, Star.Layer.world, Deck.table, Deck.layer, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun o => (e _ _ _ rfl).trans (congrArg (fun a => G (a, _)) (Option.map_id' ..).symm))
omit good in
attribute [local irreducible] Star.Below in
theorem also_unit {I : Interface} {A B : Type} {s : Service I} {P : Program I A B} {told limits ε} (k : Below s.world (P.world told) limits ε) : Below (s.also fun _ => .done ()).world ((P.also fun _ => .done ()).world told) limits ε :=
  have a := near_also (c := plainly s) (c' := P.layer told) (a := s.start) (a' := P.begin told) k.near (more := fun _ => .done ()) fun _ => trivial
  have b := same_start (I := I.also Unit) ⟨(P.layer told).State, (P.layer told).laid, (P.layer told).batch, (P.layer told).part⟩ (a := (P.begin told).bind fun y => (RandomizedOracleAlgorithm.done ()).bind fun ν => .done (y.1, (y.2.1, ν), y.2.2))
    (b := (P.also fun _ => .done ()).begin told) (fun h => congrArg _ ((Ride.assoc ..).trans (by symm; exact Ride.assoc ..))) limits
  by have := a.trans b; rwa [zero_add] at this
/-- **Step B.** -/
theorem at_model (some : 2 ≤ once.start) {b} (most : bounds.serves ≤ b) (q p) : Below (Y.service x).world ((Y.program (Y.model.blank, x.2)).world (Y.tells x)) ⟨Y.takes, b, q, p⟩
    ((Lode.toy g (Y.firsts none - 1) (Y.links none)).error (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b (q + (4 * Y.size + b * turnCost once asks)) + 2 * Y.apartError once) := fun run E => by
  have room := good.room none
  have row := Lode.row_alone g (Y.firsts none - 1) (Y.links none) good.model good.modelBlind some (by rw [Nat.sub_add_cancel room]; exact good.covers.1) most (q + (4 * Y.size + b * turnCost once asks)) p
  have early := below_early good g good.anyOne.some.1 some good.serves (more := fun _ => .done ()) (more' := fun _ => .done ()) (fun _ _ => ⟨trivial, trivial⟩)
    (also_unit row)
  have one {a b : RA (ServiceView Y.face)} (e : ∀ h, a.run h = b.run h) : VerifiableInference.Prob a E = VerifiableInference.Prob b E := MeasureTheory.lintegral_congr fun h => by rw [e]
  rw [one fun h => ((World.experiment_at ..).trans ((congrArg (World.experiment · _ _ _) (served_eq x)).trans (World.experiment_at ..).symm)).trans (early_run _ _ good.anyOne.some.1 _ room run fun _ _ _ => rfl),
    one fun h => ((World.experiment_at ..).trans ((congrArg (World.experiment · _ _ _) (drafting_eq x _)).trans (World.experiment_at ..).symm)).trans (early_run _ _ good.anyOne.some.1 _ room run fun _ _ _ => rfl)]
  exact Renaming.near (I := Y.face.also Unit) (J := Y.face) ⟨id, fun _ p => p.1, id, id, id, id⟩ early.near (fun _ _ => id) run E
end Yard
end FlashProve.Compiler
