-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinWrap.lean: from the provers at each tag to the service of KL/FinalJoin. -/
import KL.FinalJoin
noncomputable section
namespace KL.Final.Joining.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {J : Joining} (x : J.Secrets)
abbrev staff (i : J.Name) := (J.site i).provider.toStaff
def taggedLeak : VerifiableInference.Batch J.taggedFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))
  | ⟨.inl ⟨i, m⟩, members⟩ => leakWithLinks ((staff i.1).tagged.best.tells (x.at i.1)) ⟨m, members⟩
  | ⟨.inr _, _⟩ => PMF.pure (none, none)
def plainLeak : VerifiableInference.Batch J.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))
  | ⟨.inl ⟨i, m⟩, members⟩ => leakWithLinks ((staff i).troupe.best.tells (x.at i)) ⟨m, members⟩
  | ⟨.inr _, _⟩ => PMF.pure (none, none)
def taggedTakes : J.taggedFace.Mode → List ClientRequest → Prop
  | .inl ⟨i, some m⟩ => (staff i.1).tagged.Fits (x.at i.1) m
  | _ => (· = [])
def plainTakes : J.Mode → List ClientRequest → Prop
  | .inl ⟨i, some m⟩ => (staff i).troupe.Fits (x.at i) m
  | _ => (· = [])
theorem leak_eq : leak x = routedLeak (I := J.interfaceAsRun) (route x) ((scores x).leak (plainLeak x)) := funext fun
  | ⟨.inr _, _⟩ => Eq.symm ((PMF.map_comp ..).trans (PMF.pure_map ..))
  | ⟨.inl ⟨i, m⟩, members⟩ => by
    have := congrFun (Rooms.Proof.leak_eq (J.site i).provider (x.at i).2 (x.at i).1) ⟨m, members⟩
    exact (congrArg (PMF.map _) this.symm).trans ((PMF.map_comp ..).trans ((congrArg (PMF.map _) rfl).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))))
theorem keeps [Lifetime] : ∀ m l, J.limits.admits m l → plainTakes x (route x m l) (l.map ((scores x).tag (route x m l))) ∧ (route x m l).map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id = m
  | .inr _, _, y | .inl ⟨_, none⟩, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | .inl ⟨i, some u⟩, l, y => let P := (J.site i).provider; let m := P.pick (x.at i).1 (x.at i).2 u l
    (Rooms.Proof.picks P (x.at i).2 (x.at i).1 u l y).imp (congrArg (P.troupe.Fits (x.at i) m <| l.map ·) (Rooms.Proof.tag_eq _ (x.at i).1 _ m.2)).mpr fun e => congrArg (Sum.inl <| Sigma.mk i ·) (congrArg some e)
variable (formed : ∀ i, (J.sets i).FormedOnce)
include formed
theorem called (σ m) : (J.front.call σ m).asExperimentStep.Always fun y => (∀ l, plainTakes x m l → taggedTakes x y.1 l) ∧ ∀ members, taggedLeak x ⟨y.1, members⟩ = plainLeak x ⟨m, members⟩ := by
  obtain ⟨i, m⟩ | i := m; swap
  · have all {α β : Type} {R : β → Prop} (f : α → β) (k : ∀ a, R (f a)) : ∀ c : DeterministicOracleAlgorithm α, (c.bind fun a => pure (f a)).asExperimentStep.Always R := fun c => by
      induction c with
      | done => exact k _
      | query _ _ ih => exact ih
    exact all _ (fun _ => ⟨fun _ => id, fun _ => rfl⟩) _
  show (∀ l, _ → taggedTakes x (Option.elim (σ.2.1 i) _ _) l) ∧ ∀ members, taggedLeak x ⟨Option.elim (σ.2.1 i) _ _, members⟩ = _
  cases σ.2.1 i <;> cases m
  exacts [⟨fun _ => id, fun _ => rfl⟩, ⟨fun _ y => (Keyed.Proof.fits (formed i).1 (staff i) ..).2 y, fun _ => rfl⟩, ⟨fun _ => id, fun _ => rfl⟩, ⟨fun _ y => (Keyed.Proof.fits (formed i).1 (staff i) ..).2 y, fun _ => rfl⟩]
theorem frontAsks : J.front.Asks (2 ^ 42) (2 ^ 53 + 2 ^ 49) := fun σ => by
  have adds i g : (adder σ.1 i g).Asks (2 ^ 53 + 2 ^ 49) (5 * 2 ^ 47 + 4) := (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll _ (formed i).1) ((Rooms.cheap (formed i)).2 _)).withLinks _
  refine ⟨fun | .inl _ => trivial | .inr i => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (Rooms.cheap (formed i)).1, fun m f => ?_⟩
  obtain ⟨i, m⟩ | i := m <;> obtain f | _ | f := f <;> try exact trivial
  · show RandomizedOracleAlgorithm.QueryBound (DeterministicOracleAlgorithm.asExperimentStep (Option.elim (σ.2.1 i.1) _ _)) _
    cases σ.2.1 i.1; exacts [trivial, ManyProofsKit.qb_mono (by norm_num) (Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((adds ..).2 ..))]
  exact Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((adds ..).1 ..)
omit x in
theorem goodIndexes : J.indexes.Good := ⟨fun _ => .head _, fun _ u => ((formed _).2 0).1.2.1.1 _ u, fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
omit x formed in
theorem made (h) : J.making.evaluate h = J.indexes.made h := by
  simp only [making, evaluate_bind, evaluate_pure]; funext _; unfold makeOne Guarded.makeOne Indexes.made; exact (apply_ite _ _ _ _).trans rfl
attribute [local irreducible] ZeroKnowledgeBy in
/-- **From all fixed tags to the service.** -/
theorem wrappedReaching [Lifetime] {admits} (reach : ∀ m l, admits m l → plainTakes x (route x m l) (l.map ((scores x).tag (route x m l))) ∧ (route x m l).map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id = m) {sim : Bytes → ServiceSimulator J.taggedFace _ _} {b ε} (meek : ∀ tag, Keys.Meek (provers x tag) 0 b) (cheap : b ≤ 2 ^ 57)
    (zk : ∀ tag, ZeroKnowledgeBy (sim tag) (provers x tag) (taggedLeak x) ⟨taggedTakes x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (routedSimulator (I := J.interfaceAsRun) (ServiceSimulator.grading (I := J.interfaceAsRun) (J.front.simulator (J.indexes.simulator id fun tags => sim (tags ())) :) Member.classes)) (unruled x) (leak x) { J.limits with admits } (ε + 1 / 2 ^ 143) := by
  have := Lifetime.most
  have near := Indexes.hides (goodIndexes formed) (by simp [indexes]) (pack := id) made (T := fun tags => provers x (tags ())) (t := fun model => provers x (J.indexes.tags model ())) (fun _ => rfl) (fun _ => (meek _).both.1) (fun _ => (meek _).both.2)
    (limits := ⟨taggedTakes x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)), 2 ^ 64⟩) (by have := Nat.mul_le_mul this cheap; show 0 + (_ + Lifetime.turns * _ + Lifetime.turns * _) ≤ _; omega) (sim := fun tags => sim (tags ())) fun _ => zk _
  have added := Front.hides (w := J.front) (limits := ⟨taggedTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (frontAsks formed) (called x formed) near
  let inner : Limits J.Mode := ⟨plainTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩; let graded : Limits J.Mode := { inner with admits m l := inner.admits m (l.map ((scores x).tag m)) }
  rw [leak_eq]
  exact Routing.hides (I := J.interfaceAsRun) (route := route x) (back := Sum.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id) (limits := graded) (admits := admits) reach
    (Grading.zeroKnowledge (I := J.interfaceAsRun) (scores x) (limits := inner) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
attribute [local irreducible] ZeroKnowledgeBy in
theorem wrapped [Lifetime] {sim : Bytes → ServiceSimulator J.taggedFace _ _} {b ε} (meek : ∀ tag, Keys.Meek (provers x tag) 0 b) (cheap : b ≤ 2 ^ 57)
    (zk : ∀ tag, ZeroKnowledgeBy (sim tag) (provers x tag) (taggedLeak x) ⟨taggedTakes x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (routedSimulator (I := J.interfaceAsRun) (ServiceSimulator.grading (I := J.interfaceAsRun) (J.front.simulator (J.indexes.simulator id fun tags => sim (tags ())) :) Member.classes)) (unruled x) (leak x) J.limits (ε + 1 / 2 ^ 143) :=
  wrappedReaching x formed (keeps x) meek cheap zk
end KL.Final.Joining.Proof
