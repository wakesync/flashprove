-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysTimid.lean: the holder of one copy asks for no index's sample or ID, asks little, and marks the files of links. -/
import KL.AheadShy
import KL.KeysLateLinked
import KL.KeysLinkRuns
import KL.KeysToyLinked
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Joint Kits Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {α β V Report : Type}
def Tame (n : ℕ) (x : RA α) : Prop := (∀ h ok, Compiler.Ahead.Shy h ok → Avoids h ok x) ∧ x.QueryBound n
theorem Tame.done (a : α) (n) : Tame n (.done a) := ⟨fun _ _ _ => trivial, trivial⟩
theorem Tame.bind {x : RA α} {f : α → RA β} {m n k} (a : Tame m x) (b : ∀ y, Tame n (f y)) (le : m + n ≤ k := by omega) : Tame k (x.bind f) :=
  ⟨fun h ok u => (a.1 h ok u).bind fun y _ => (b y).1 h ok u, ManyProofsKit.qb_mono le (ManyProofsKit.qb_bind a.2 fun y => (b y).2)⟩
theorem Tame.map {x : RA α} {n k} (a : Tame n x) (f : α → β) (le : n ≤ k := by omega) : Tame k (x.bind fun y => .done (f y)) := a.bind (fun _ => .done _ 0) le
theorem Tame.each {n c} {A : Fin n → Type} {x : ∀ i, RA (A i)} (a : ∀ i, Tame c (x i)) : Tame (n * c) (each x) := ⟨fun h ok u => Avoids.each fun i => (a i).1 h ok u, qb_each fun i => (a i).2⟩
def Meek {I : Interface} (s : Service I) (a b : ℕ) : Prop := Tame a s.start ∧ ∀ σ, (∀ m l, Tame b (s.batch σ m l)) ∧ ∀ i y, Tame 0 (s.part σ i y)
theorem Meek.both {I : Interface} {s : Service I} {a b} (k : Meek s a b) : Compiler.Ahead.Timid s ∧ s.start.QueryBound a ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound b) ∧ ∀ i y, (s.part σ i y).QueryBound 0 :=
  ⟨fun h ok u => ⟨k.1.1 h ok u, fun σ => ⟨fun m l => ((k.2 σ).1 m l).1 h ok u, fun i y => ((k.2 σ).2 i y).1 h ok u⟩⟩, k.1.2, fun σ => ⟨fun m l => ((k.2 σ).1 m l).2, fun i y => ((k.2 σ).2 i y).2⟩⟩
theorem Meek.within {I : Interface} {F} {s : LinkingService I F} {a b} (start : Tame a s.start) (rest : ∀ σ, (∀ m l, Tame b (s.batch σ m l)) ∧ (∀ i y, Tame 0 (s.part σ i y)) ∧ ∀ n, Tame b (s.link σ n)) (budget) : Meek (s.within budget) a b := by
  refine ⟨start.map _, fun ⟨t, σ⟩ => ⟨fun m l => ?_, fun i y => ?_⟩⟩ <;> simp only [LinkingService.within]
  · split; swap; · exact .done ..
    cases m; exacts [((rest σ).2.2 _).map _, ((rest σ).1 ..).map _]
  · cases batchAt t i; exacts [.done .., ((rest σ).2.1 ..).map _]
theorem Store.Good.tame {A : Store} {trees leaves room abort once} (g : A.Good trees leaves room abort once) (other : Other A.part) (x) : Tame once.start (A.make trees leaves x) :=
  ⟨fun _ _ u => (Avoids.quiet (withSalts_noQuery g.stock.draw ..)).bind fun _ _ => (Avoids.step (u.release (part := A.part.salted) [] _ g.stock.plain other fun _ _ _ => (g.stock.even ..).salted _).1).map _, g.asks x⟩
theorem Store.Renewal.Good.tame {A : Store} {R : A.Renewal} {trees leaves room spare opens abort once} (g : R.Good trees leaves room spare opens abort once) (other : Other R.store.part) (x a) : Tame once.start (R.relink trees leaves x a) :=
  ⟨fun _ _ u => (Avoids.quiet (withSalts_noQuery g.first.stock.draw ..)).bind fun _ _ =>
    Avoids.step ((u.release (part := R.store.part.salted) [] _ g.first.stock.plain other fun _ _ _ => (g.later.stock.even ..).salted _).1.bind (only_pure _)), g.asks x a⟩
variable (K : Keys V Report) (x : K.Secrets)
/-- What the start and the batches ask. -/
structure Mild (start slots asks : ℕ) : Prop where
  stores : Tame start (K.model.make K.trees K.leaves x.1) ∧ ∀ k, Tame start ((K.guard k).make K.trees K.leaves (x.2 k))
  pieces : K.pieces.length ≤ start
  desk : ∀ k m, let B := K.desk k; (B.tape m).QueryBound 0 ∧ (B.Q m).label = "batch" ∧ (B.Q m).slots ≤ slots ∧ ∀ y d t l s a b c, let q := (B.attempts m y d t l s a b c).2; Aside q ∧ ∀ u trees file, Few (q.run u trees file) asks Any
variable {K x} {start slots asks : ℕ} (mild : K.Mild x start slots asks)
include mild
theorem Mild.string : Tame start (drawString K.pieces).asExperimentStep := ⟨fun _ _ u => .step (u.string _), ManyProofsKit.qb_mono mild.pieces (FewAlg.queryBound (few_strings _))⟩
theorem Mild.begin : Tame ((K.n + 2) * start) (K.begin x) := mild.stores.1.bind (fun _ => (Tame.each mild.stores.2).bind (fun _ => mild.string.map _ le_rfl) le_rfl) (by nlinarith)
omit mild in
theorem shy_proveOn {h ok W G} (u : Compiler.Ahead.Shy h ok) {p : Protocol W G V} {q : p.Prover} (label : p.label = "batch") (even : ∀ s a b c, (q.attempts s a b c).2.EvenLeaves) (l both s) : Only h ok (proveOn p l both s q) := by
  have write seals : Only h ok (writeOn p l both s q seals true) := (only_mapM fun _ _ => u.tagged 22 _).bind ((u.levelsAbove _ _ (by simp)).bind ((u.statement _ _ _ _).bind ((u.statement _ _ _ _).bind
    ((u.write (even _ _ _) (fun _ => label ▸ u.first _ (.head _) _) _ _).bind (only_pure _)))))
  refine (only_mapM fun slot _ => ?_).bind ((write _).bind (only_pure _))
  refine (u.tagged 23 _).bind ((u.tagged 6 _).bind ((u.tagged 26 _).bind (only_bind.2 ⟨?_, nofun⟩)))
  split; exacts [u.tagged 24 _, only_pure _]
theorem Mild.batch (σ m l) : Tame (6 * slots + 2 * asks + 6) ((K.service x).batch σ m l) := by
  obtain ⟨a, b, c, d⟩ := mild.desk m.1 m.2
  obtain ⟨y, bitChecks⟩ := σ
  have one t : Tame (6 * ((K.desk m.1).Q m.2).slots + 2 * asks + 6) (proveOn (K.protocol m) (K.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (K.prover x y m t (Desk.texts l))).asExperimentStep :=
    ⟨fun h ok u => .step (shy_proveOn (p := K.protocol m) u b (fun _ _ _ c => (Fixed.even (d _ _ _ _ _ _ _ c).1).salted _) _ _ _), FewAlg.queryBound (few_proveOn (n := asks) (fun _ _ _ c _ _ _ => few_run (d _ _ _ _ _ _ _ c).2 ..) ..)⟩
  have reel : Tame 0 (K.reel m) := ⟨fun _ _ _ => .quiet (withSalts_noQuery a ..), withSalts_noQuery a ..⟩
  exact reel.bind (fun t => (one t).map _ le_rfl) (by omega)
theorem Mild.meek : Meek (K.service x) ((K.n + 2) * start) (6 * slots + 2 * asks + 6) := ⟨mild.begin.map _, fun σ => ⟨mild.batch σ, fun _ _ => .done ..⟩⟩
theorem Mild.beginLate : Tame (2 * start) (K.beginLate x) := mild.stores.1.bind fun _ => mild.string.map _ le_rfl
theorem Mild.late : Meek (K.lateService x) (2 * start) (start + (6 * slots + 2 * asks + 6)) :=
  have kept y k : Tame start (K.kept x y k) := by unfold Keys.kept; cases y.2.2 k; exacts [mild.stores.2 k, .done ..]
  ⟨mild.beginLate.map _, fun _ => ⟨fun _ _ => ((kept ..).map _ le_rfl).bind (fun _ => (mild.batch ..).map _ le_rfl) le_rfl, fun _ _ => .done ..⟩⟩
variable {R : K.Links} (links : (∀ a, Tame start (R.model.relink K.trees K.leaves x.1 a)) ∧ ∀ k a, Tame start ((R.guard k).relink K.trees K.leaves (x.2 k) a)) (budget : LinkBudget)
include links
theorem Mild.linked : Meek (R.service budget x) ((K.n + 2) * start) ((K.n + 2) * start + (6 * slots + 2 * asks + 6)) :=
  .within (mild.begin.map _) (fun _ => ⟨fun _ _ => (mild.batch ..).map _, fun _ _ => .done .., fun _ => ((links.1 _).bind (fun _ => (Tame.each fun k => links.2 k _).map _ le_rfl) le_rfl).map _ (by nlinarith)⟩) budget
theorem Mild.lateLinked : Meek (R.lateService budget x) (2 * start) ((K.n + 2) * start + (6 * slots + 2 * asks + 6)) :=
  have joined y k : Tame (2 * start) (R.joined x y k) := by
    unfold Links.joined; cases y.2.2.2 k; swap; · exact .done ..
    exact (mild.stores.2 k).bind fun g => Tame.map (n := start) (by cases y.2.2.1; exacts [.done .., links.2 ..]) _ le_rfl
  have one y k : Tame start (R.renewedOne x y k) := by unfold Links.renewedOne; cases y.2.2.2 k; exacts [.done .., (links.2 ..).map _]
  .within ((mild.beginLate.map _ le_rfl).map _) (fun _ => ⟨fun _ _ => ((joined ..).map _ le_rfl).bind (fun _ => (mild.batch ..).map _ le_rfl) (by nlinarith), fun _ _ => .done ..,
    fun _ => ((links.1 _).bind (fun _ => (Tame.each (one _)).map _ le_rfl) le_rfl).map _ (by nlinarith)⟩) budget
omit mild links
theorem Links.mark (marks : ∀ y d a b c, (R.model.attempts y d a b c).1.head? = some 1) {h first y} (m : y ∈ ((R.relink x first).run h).support) : y.shown.2.1.2.1.head? = some 1 := by
  obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨b, -, rfl⟩ := mem_map_run m
  obtain ⟨f, -, v⟩ := mem_bind u; rw [Ride.run_step, PMF.mem_support_pure_iff] at v; subst v
  simp only [Kept.shown, posted, Store.Renewal.relinked, evaluate_bind, evaluate_pure]
  exact Committed.release_mark _ _ fun _ _ _ => marks ..
/-- After a link a client's batch lies on files that begin with 1. -/
theorem Links.marked (marks : ∀ y d a b c, (R.model.attempts y d a b c).1.head? = some 1) {b q p} : HoldsInEveryRun (R.service budget x) (Limits.withLinks ⟨K.admits, b, q, p⟩) fun _ view =>
    ∀ turn m file own more, view.batches[turn]? = some (some m, some (.inl file), own :: more) → (view.linkBefore turn).isSome → file.1.weights.head? = some 1 := fun run h view seen turn m file own more e => by
  have lies := (VerifiableInference.Links.within_keeps (R.linking x) budget ⟨K.admits, b, q, p⟩ b h (fun _ l σ => l.getLast?.isSome → σ.2.1.shown.2.1.2.1.head? = some 1) (fun _ l s => l.isSome → s.2.1.1.weights.head? = some 1)
    (fun _ _ => nofun) (fun _ _ _ _ _ k => k)
    (fun u l ⟨first, y, bitChecks⟩ ⟨m, members⟩ k _ s w => by
      obtain ⟨_, w₁, rfl⟩ := mem_map_run w
      obtain ⟨t, -, w₂⟩ := mem_bind w₁; obtain ⟨f, z, rfl⟩ := mem_map_run w₂; rw [Ride.run_step, PMF.mem_support_pure_iff] at z; obtain rfl : K.files x h y m t _ = f := z.symm
      exact ⟨k, fun z => (congrArg (·.2.1.head?) (K.files_on x h y m t _).1).symm.trans (k z)⟩)
    (fun u l ⟨first, y, bitChecks⟩ i ask k _ s w => by obtain ⟨_, w₁, rfl⟩ := mem_map_run w; obtain rfl := Proof.mem_done w₁; exact k)
    (fun u l ⟨first, y, bitChecks⟩ _ _ s w => by obtain ⟨z, w₁, rfl⟩ := mem_map_run w; exact fun _ => Links.mark marks w₁) run view seen).2
  obtain ⟨s, u, k⟩ | k := lies turn _ e
  · obtain ⟨_, _, _⟩ := s; cases (Prod.mk.inj u).1; cases (Prod.mk.inj (Prod.mk.inj u).2).1; exact k
  have := VerifiableInference.Links.served _ run h view seen turn _ e
  split at this
  exacts [absurd (this.2 own (.head _)) (by rw [k own (.head _)]; nofun), nomatch this]
end FlashProve.Compiler.Keys
