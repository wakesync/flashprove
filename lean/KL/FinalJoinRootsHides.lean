-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinRootsHides.lean: statement 5 for sites that join on the way, with roots and twins. After KL/FinalJoinWrap, FinalJoinHides. -/
import KL.FinalJoinRootsGood
import KL.FinalJoinHides
import KL.YardRootsAcross
import KL.YardRootsCount
noncomputable section
namespace FlashProve.Compiler.Yard.Roots
open VerifiableInference Ride Counted Star Kits Keys
theorem meek {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {R : Y.Roots} (s : R.Secrets) {x b start cost} (k : Meek (Y.service x) 0 b) (stock : ∀ j y, Tame start ((R.stock j).make y))
    (bond : ∀ e, Joint.Ties (R.bond e) ∧ ∀ D o s side, Few ((R.bond e).make D o s side) cost fun _ => True) : Meek (service s x) (R.m * start) (b + R.k * (cost + 2)) := by
  have each {n c} {α : Fin n → Type} {f : ∀ i, RandomizedOracleAlgorithm (α i)} (u : ∀ i, Tame c (f i)) : Tame (n * c) (RandomizedOracleAlgorithm.each f) := ⟨fun h ok l => Avoids.each fun i => (u i).1 h ok l, qb_each fun i => (u i).2⟩
  have tie made a e : Tame (cost + 2) (tie s made a e) := Tame.bind (m := 0) ⟨fun _ _ _ => .quiet (own_quiet _), own_quiet _⟩ (fun _ => Tame.bind (m := 2) (n := cost)
    ⟨fun _ _ l => .step ((l.statement _ _ _ _).bind (only_pure _)), by exact fun _ _ => trivial⟩ (fun _ => ⟨fun _ _ l => .step (l.bond (bond e).1 _ _ _ _), FewAlg.queryBound ((bond e).2 ..)⟩) (by omega)) (Nat.zero_add _).le
  refine ⟨by exact k.1.bind (fun _ => (each fun j => stock j _).map _ le_rfl) (Nat.zero_add _).le, fun σ => ⟨fun m l => ((k.2 σ.1).1 m l).bind (fun z => Tame.map (n := R.k * (cost + 2)) ?_ _ le_rfl) le_rfl, fun i y => Tame.map ((k.2 σ.1).2 i y) (fun z => (z.1, z.2, σ.2))⟩⟩
  unfold after; cases Option.bind _ _; · exact .done ..
  exact each fun e => by split; exacts [(tie ..).map _ le_rfl, .done ..]
end FlashProve.Compiler.Yard.Roots
namespace KL.Final.Joining.Roots.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function Joining.Proof
open scoped ENNReal Classical
variable {J : Joining} {R : J.Roots} (formed : J.Formed)
theorem fewer : R.m ≤ R.k := (Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (LeftInverse.injective R.makes)).trans (Fintype.card_fin _).le)
theorem front_by (others : J.Others) : (J.runBy others).front = J.front :=
  have a (σ m) : (J.runBy others).front.call σ m = J.front.call σ m := by obtain ⟨i, m⟩ | i := m <;> rfl
  have b (σ m f) : (J.runBy others).front.file σ m f = J.front.file σ m f := by obtain ⟨i, m⟩ | i := m <;> obtain f | _ | f := f <;> rfl
  congrArg₂ (fun a b => ({ J.front with call := a, file := b } : Front _ _ _ _)) (funext₂ a) (funext₃ b)
attribute [local irreducible] Joining.front in
theorem front_runBy (others : J.Others) : (R.runBy others).front = R.front := by unfold Roots.front; rw [front_by]; rfl
include formed
theorem meekAt (few : R.k ≤ 32) {x : J.Secrets} (hands : R.Hands x) (tag) : ∃ a ≤ 2 ^ 59, ∃ b ≤ 3 * 2 ^ 58, Keys.Meek (provers hands tag) a b := by
  have m := fewer (R := R)
  refine ⟨_, ?_, _, ?_, Yard.Roots.meek _ (start := 2 ^ 53 + 2 ^ 48 + 2) (cost := 2 * (2 ^ 53 + 2 ^ 48) + 7) (Joining.Proof.meekAt tag formed x) (fun j y => ⟨fun _ _ l => l.stock ((Ridden.formed (R.tie _).each).1 (R.blank _)) _, ?_⟩)
    fun e => ⟨(Ridden.formed (R.tie e).each).2 (R.blank e, fun _ _ => 0, fun _ _ => 0), fun _ _ _ _ => Ridden.few_made (R.tie e).each ((R.tie e).facts.2.2.2.1.trans (Nat.le_add_right ..)) (R.blank e, fun _ _ => 0, fun _ _ => 0) _ _ _ _⟩⟩
  · show R.m * _ ≤ _; omega
  · show _ + R.k * _ ≤ _; omega
  have g := Ridden.stockGood (R.tie (R.maker j)).each (R.blank _)
  exact Nat.zero_add (2 ^ 53 + 2 ^ 48 + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery g.draw _ _ _) fun d => qb_done (FewAlg.queryBound (g.asks _ d.1 d.2).2) _
theorem frontAsks : R.front.Asks (2 ^ 42) (2 ^ 53 + 2 ^ 49) := fun σ => have f := Joining.Proof.frontAsks (fun i => (formed i).1) σ; ⟨f.1, fun m y => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (f.2 m y.1)⟩
attribute [local irreducible] ZeroKnowledgeBy in
theorem wrapped [Lifetime] (few : R.k ≤ 32) {x : J.Secrets} (hands : R.Hands x) {sim : Bytes → ServiceSimulator R.taggedFace _ _} {ε}
    (zk : ∀ tag, ZeroKnowledgeBy (sim tag) (provers hands tag) (taggedLeak x) ⟨taggedTakes x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (routedSimulator (I := R.interfaceAsRun) (ServiceSimulator.grading (I := R.interfaceAsRun) (R.front.simulator (J.indexes.simulator id fun tags => sim (tags ())) :) Member.classes)) (unruled hands) (leak x) J.limits (ε + 1 / 2 ^ 143) := by
  have := Lifetime.most; have f i := (formed i).1
  have meek tag : Keys.Meek (provers hands tag) (2 ^ 59) (3 * 2 ^ 58) := let ⟨_, a, _, b, k⟩ := meekAt formed few hands tag
    ⟨⟨k.1.1, ManyProofsKit.qb_mono a k.1.2⟩, fun σ => ⟨fun m l => ⟨((k.2 σ).1 m l).1, ManyProofsKit.qb_mono b ((k.2 σ).1 m l).2⟩, (k.2 σ).2⟩⟩
  have near := Indexes.hides (goodIndexes f) (by simp [indexes]) (pack := id) made (T := fun tags => provers hands (tags ())) (t := fun model => provers hands (J.indexes.tags model ())) (fun _ => rfl) (fun _ => (meek _).both.1) (fun _ => (meek _).both.2)
    (limits := ⟨taggedTakes x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)), 2 ^ 64⟩) (by show 2 ^ 59 + (_ + Lifetime.turns * _ + Lifetime.turns * _) ≤ _; omega) (sim := fun tags => sim (tags ())) fun _ => zk _
  have added := Front.hides (w := R.front) (limits := ⟨taggedTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (frontAsks formed) (called x f) near
  let inner : Limits J.Mode := ⟨plainTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩; let graded : Limits J.Mode := { inner with admits m l := inner.admits m (l.map ((scores x).tag m)) }
  rw [leak_eq]
  exact Routing.hides (I := R.interfaceAsRun) (route := route x) (back := Sum.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id) (limits := graded) (admits := J.limits.admits) (Joining.Proof.keeps x)
    (Grading.zeroKnowledge (I := R.interfaceAsRun) (scores x) (limits := inner) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
theorem asks (few : R.k ≤ 32) {x : J.Secrets} (hands : R.Hands x) : (unruled hands).AsksAtMost (2 ^ 42 + 2 ^ 59) (2 ^ 42 + (3 * 2 ^ 58 + (2 ^ 53 + 2 ^ 49))) 0 := by
  have each tag : (provers hands tag).start.QueryBound (2 ^ 59) ∧ ∀ σ, (∀ m l, ((provers hands tag).batch σ m l).QueryBound (3 * 2 ^ 58)) ∧ ∀ i y, ((provers hands tag).part σ i y).QueryBound 0 :=
    let ⟨_, a, _, b, k⟩ := meekAt formed few hands tag; ⟨ManyProofsKit.qb_mono a k.1.2, fun σ => ⟨fun m l => ManyProofsKit.qb_mono b ((k.2 σ).1 m l).2, fun i y => ((k.2 σ).2 i y).2⟩⟩
  have left {α β γ : Type} (f : α → DeterministicOracleAlgorithm β) (g : α → γ) : ∀ (c : DeterministicOracleAlgorithm α) n, (c.bind f).asExperimentStep.QueryBound n → (c.bind fun a => pure (g a)).asExperimentStep.QueryBound n := fun c => by
    induction c with
    | done => exact fun _ _ => trivial
    | query _ _ ih => rintro (_ | n) b; exacts [b, fun d => ih d n (b d)]
  have first : J.making.asExperimentStep.QueryBound (2 ^ 42) := left _ _ _ _ (Rooms.cheap (formed J.first).1).1
  have f := frontAsks (R := R) formed
  have all {I : Interface} {N M P F} (w : Front (I.also N) M P F) (first : RandomizedOracleAlgorithm N) (s : N → Service I) {a b c d e} (f : w.Asks c d) (u : first.QueryBound e)
      (each : ∀ n, (s n).start.QueryBound a ∧ ∀ σ, (∀ m l, ((s n).batch σ m l).QueryBound b) ∧ ∀ i y, ((s n).part σ i y).QueryBound 0) : (Service.fronted w (.after first s)).AsksAtMost (e + a) (c + (b + d)) 0 :=
    ⟨fun _ => True, qb_done (ManyProofsKit.qb_bind u fun _ => qb_done (each _).1 _) _, Front.always _, fun σ _ => ⟨fun m l => ⟨ManyProofsKit.qb_bind ((f _).1 _) fun _ => ManyProofsKit.qb_bind (qb_done (((each _).2 _).1 ..) _) fun _ => qb_done ((f _).2 ..) _, Front.always _⟩,
      fun _ _ => ⟨qb_done (qb_done (((each _).2 _).2 ..) _) _, Front.always _⟩⟩⟩
  have a := all R.front _ (fun model => provers hands (J.indexes.tags model ())) f first fun _ => each _
  exact Rooms.Proof.routed_asks (I := R.interfaceAsRun) (Guarded.asks_change a _) le_rfl le_rfl
variable {opens serves shows : ℕ} (room : J.HasRoom opens serves) (space : R.HasRoom opens serves shows) {standIn : J.Secrets} (quiet : J.Quiet standIn) (stands : R.Hands standIn) {others : J.Others} {x : (J.runBy others).Secrets} (hands : (R.runBy others).Hands x)
include room space quiet hands
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt [Lifetime] {q} (le : q ≤ Lifetime.turns * (9 * 2 ^ 50)) (p tag) : ZeroKnowledgeBy (I := R.taggedFace) (simulatorAt stands tag) (provers (R := R.runBy others) hands tag) (taggedLeak (J := J.runBy others) x) ⟨taggedTakes (J := J.runBy others) x, Lifetime.turns, q, p⟩
    (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + ((J.firsts none + J.links none + 1) * Lifetime.turns : ℕ) / 2 ^ 158) := by
  let K := J.runBy others; have f : K.Formed := formed; let Y := duo others standIn x tag; let y : Y.Secrets := (true, fun _ => true)
  let own : R.Hands x := ⟨hands.hand, hands.own, hands.rows⟩
  have k := Compiler.Yard.Roots.hides (Y := Y) (duoGood others standIn x tag formed room quiet) room.few (goodUpon others standIn x tag space)
    ⟨⟨fewer.trans space.few.1, space.few.1, by norm_num⟩, space.few.2.1.ne', le_rfl, space.few.2.2, fun i => space.copies.1 i.1⟩ (readyUpon others standIn x tag formed room quiet own true rfl) (readyUpon others standIn x tag formed room quiet stands false rfl) le p
  have k' := Camp.Other.simulatedRooted (B := campAt standIn tag) (O := Joining.Proof.other others standIn x tag) (x := (x.1, fun g => x.2 g.1)) (admits := fittingAt (J := K) x tag x) (fun i => (steadyAt f x tag i).1) (taking_eq others standIn x tag ▸ firmAt f x tag le_rfl) (taking_eq others standIn x tag ▸ lendsAt f x tag)
    (fun i m l y => y.met) _ _ k
  rw [Camp.Other.program_rooted fun _ _ _ => True] at k'
  have a : taggedTakes (J := K) x = Y.takes := funext fun | .inl ⟨_, some _⟩ | .inl ⟨_, none⟩ | .inr _ => rfl
  have b : taggedLeak (J := K) x = fun b => PMF.pure (Y.tells y b) := funext fun | ⟨.inl ⟨_, some _⟩, _⟩ => PMF.pure_map .. | ⟨.inl ⟨_, none⟩, _⟩ | ⟨.inr _, _⟩ => rfl
  have by' {I : Interface} {A P ε} {X : ServiceSimulator I A P} {s l l' m m'} (c : l = l') (d : m = m') (z : ZeroKnowledgeBy X s l' ⟨m', Lifetime.turns, q, p⟩ ε) : ZeroKnowledgeBy X s l ⟨m, Lifetime.turns, q, p⟩ ε := by subst_vars; exact z
  exact by' (I := R.taggedFace) b a k'
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hides [Lifetime] : ZeroKnowledgeBy (I := R.interface) (simulator stands) (unruled (R := R.runBy others) hands) (leak (J := J.runBy others) x) J.limits
    (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + ((J.firsts none + J.links none + 1) * Lifetime.turns : ℕ) / 2 ^ 158 + 1 / 2 ^ 143) := by
  have q : 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48 ≤ Lifetime.turns * (9 * 2 ^ 50) := by have := Lifetime.least; omega
  have k tag : ZeroKnowledgeBy (I := (R.runBy others).taggedFace) (simulatorAt (R := R) stands tag) _ _ _ _ := hidesAt formed room space quiet stands hands q (2 ^ 64) tag
  have w := wrapped (J := J.runBy others) (R := R.runBy others) formed space.few.1 hands (sim := simulatorAt (R := R) stands) k
  rw [front_runBy] at w; exact w
end KL.Final.Joining.Roots.Proof
