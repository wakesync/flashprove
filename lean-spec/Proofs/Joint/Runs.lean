-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Below
import Proofs.Joint.Servers
import Proofs.Joint.Well
import Proofs.Joint.Within

/-! The completeness of installations, fixed and picked. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Sites Proofs.Wrapper
variable {n : ℕ} {V : Installation n} (c : Fin (V.coServices.last + 1)) (y : V.Secrets)

theorem same_provers (i) : (V.provers y c i).ServesTurns = (V.provers y 0 i).ServesTurns ∧ (V.provers y c i).renewingLeak = (V.provers y 0 i).renewingLeak :=
  have k := Keys.same_classes (H := V.provers y c i) (H' := V.provers y 0 i) (by cases i <;> rfl)
  ⟨k.2.2.1, k.2.2.2.2.2⟩

theorem startOf_usual {N h h' shared} (drawn : ∀ g, shared g ∈ ((drawShared N).run h').support) (i) :
    ∀ a ∈ ((startOf c y shared i).run h).support, a ∈ ((batchProverOf c y i).start.run h).support := by
  intro a m
  erw [run_renewing_start]
  obtain i | j := i <;> rw [startOf, run_startWith] at m <;> obtain ⟨d, md, e⟩ := (PMF.mem_support_map_iff ..).1 m
  · exact (PMF.mem_support_map_iff ..).2 ⟨_, withShared_mem (plan := V.offline (.inl i)) _ drawn md, e⟩
  · let plan g := oneTimeProgramOf ⟨(V.judge j).judge.contents, none, false⟩ ((V.judge j).proverSetup c).description g false (V.judge j).judge.conditions
    have same : V.offline (.inr j) = plan := funext fun g => by simp only [plan, Installation.offline, (V.judge j).same c]
    rw [same] at e
    exact (PMF.mem_support_map_iff ..).2 ⟨_, withShared_mem (plan := plan) _ drawn md, e⟩

/-- Each server serves every turn. -/
def TurnsServed (S) (h : Hash) (v : ServiceView (V.interface S)) : Prop := ∀ i, (V.provers y 0 i).ServesTurns (V.server i).bound (y.own i) h
  (ServiceView.partBelow (P := fun i => (V.server i).iop) { v with published := v.published.1 } i)

theorem turns_served [V.Total] (S) {N draw} (drawn : ∀ h, ∀ shared ∈ (RandomizedAlgorithm.run h draw).support, ∃ h', ∀ k, shared k ∈ ((drawShared N).run h').support) (searches t asks) :
    HoldsInEveryRun (V.service S y c draw searches) { V.limits y t with asks } (TurnsServed y S) := by
  intro run h v m
  rw [Wrapper.run_experiment] at m
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  dsimp only at mx
  rw [run_start] at mx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at mx
  obtain ⟨shared, ms, a, ma, b, mb, _, -, found, -, rfl⟩ := mx
  obtain ⟨h', drawn⟩ := drawn h shared ms
  let start : RandomizedAlgorithm (∀ i, Started c y i) := do pure (both (← sitesStart c y shared) (← judgesStart c y shared))
  have all := holds_together (batchProverOf c y) start (limits := { V.limits y t with asks }) (server_serves c y t asks) fun h z m => by
    simp only [start, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨a, ma, b, mb, rfl⟩ := m
    rintro (i | j)
    exacts [startOf_usual c y (fun _ => drawn _) _ _ (mem_inOrder ma i), startOf_usual c y (fun _ => drawn _) _ _ (mem_inOrder mb j)]
  have on : PassesOn (V.service S y c draw searches) (Service.together (batchProverOf c y) start) h (V.limits y 0).admits (V.limits y 0).admits
      (fun bs xs => ⟨fun _ => false, fun i => ((both a b i).1, (both a b i).2.1), bs, xs, [], []⟩) fun _ s s' => s = s' :=
    ⟨fun _ _ _ _ b e _ fit x m => .inr ⟨b, fit, x, e ▸ m, rfl, rfl⟩, fun _ _ _ _ k a e lt x m => .inr ⟨k, lt, a, x, e ▸ m, rfl, rfl⟩⟩
  have k := (PassesOn.holds (I := V.interface S) (limits := { V.limits y t with asks }) on all run (x := (fun _ => false, fun i => ((both a b i).1, (both a b i).2.1), fun i => (both a b i).2.2, [])) (by
    simp only [Service.together, start, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, ⟨a, ma, b, mb, rfl⟩, rfl⟩) rfl rfl m).1
  intro i
  rw [steps_published _ _ _ _ _ _ _ m, ← (same_provers c y i).1]
  exact k i

theorem searches_drawn {S draw searches h a} (m : a ∈ ((V.service S y c draw searches).start.run h).support) : a.2.1.2.2 ∈ (searches.run h).support := by
  rw [run_start] at m
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, -, _, m, rfl⟩ := m
  exact m

theorem release_opens {files plans} (E : SameWeightsProverDescription files plans) {l : DomainSeparators} {κ matrix σ h x} (m : x ∈ ((E.release (l.withReference κ) matrix σ).run h).support) :
    ∃ r, x.1.commitment = (E.sameWeights.commit matrix r κ.1).evaluate h := by
  rw [Masters.release_eq E l κ matrix σ] at m
  simp only [RandomizedAlgorithm.run_bind, Prover.run_ruled, RandomizedAlgorithm.run_pure, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨ρ, -, salts, -, rfl⟩ := m
  have k (S : CommitmentFormat) (a b) (p : Padding) (s x) : ({ S with label := a, proofLabel := b } : CommitmentFormat).encoding.commit true [] x (p, salts) = ({ S with label := a } : CommitmentFormat).encoding.commit true s x (fun _ => p [], salts) := rfl
  simp only [SameWeightsVerifierDescription.commit, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, Serves.release_commitment]
  exact ⟨_, congrArg _ (k E.sameWeights.format κ.1 κ.2.1 _ _ _)⟩

abbrev Opened (h : Hash) (ties : V.ties.Published) : Prop := ∀ j, ∃ r, ties.1 j = ((V.ties.tie (V.ties.maker j)).sameWeights.commit (y.masters.master j) r (V.ties.labels (V.ties.maker j)).2.1).evaluate h

theorem masters_open {S draw searches h a} (m : a ∈ ((V.service S y c draw searches).start.run h).support) : Opened y h a.2.1.2.1 := by
  rw [run_start] at m
  simp only [tiesOf, Ties.prove, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, _, ⟨_, m, _, -, rfl⟩, _, -, rfl⟩ := m
  exact fun j => release_opens _ (mem_inOrder m j)

variable {y} in
theorem serves_of {S : Statements.Searches} {M : S.Secrets} {h v} (turns : TurnsServed y S h v) (well : Well V h v.published.1 v.published.2.1) (opened : Opened y h v.published.2.1) : V.ServesBelow S y M h v :=
  ⟨fun i => ⟨turns i, well.1 i⟩, ⟨well.2, opened⟩, trivial⟩

theorem one_serves [V.Total] (consistent : V.Consistent) (S M t asks) : HoldsInEveryRun (fixedInner V c S y M) { V.limits y t with asks } (V.ServesBelow S y M) := by
  intro run h v m
  have turns := turns_served c y S (fun h _ m => ⟨h, mem_inOrder m⟩) _ t asks run h v m
  rw [Wrapper.run_experiment] at m
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have e := steps_published _ _ _ _ _ _ _ m
  refine serves_of turns ?_ ?_ <;> rw [e]
  exacts [fixed_well consistent c S y M h x mx, masters_open c y mx]

omit c y in
theorem picked_serves {S} (R : InstallationRule S) [∀ x, (R.pick x).Total] (y : R.Secrets) (keys t asks) : HoldsInEveryRun (R.service y keys)
    ⟨fun ⟨x, m⟩ => ((R.pick x).limits (y.each x) 0).admits m, t, 2 ^ 64, asks⟩ (R.ServesBelow y) := by
  rw [picked_eq]
  refine Keys.keys_holds (fun c run h v m => ?_) keys
  rw [Wrapper.run_experiment] at m
  obtain ⟨a, ma, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have well := picked_well R y c h a ma
  let Z x shared found := (R.pick x).service S (y.each x) (c.cast (R.choices x)) (pure shared) (pure found)
  obtain ⟨N, shared, ms, x, found, b, mb, rfl⟩ : ∃ N, ∃ shared ∈ ((inOrder fun _ => drawShared N).run h).support, ∃ x, ∃ found : Fin S.count → _,
      ∃ b ∈ ((Z x shared found).start.run h).support, a = (b.1, ⟨x, b.2.1⟩, ⟨x, shared, found, b.2.2, []⟩) := by
    simp only [pickedInner, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ma
    obtain ⟨shared, ms, first, mf, _, -, anew, mn, b, mb, rfl⟩ := ma
    exact ⟨_, shared, ms, _, _, b, mb, rfl⟩
  have on : PassesOn (pickedInner R y c) (Z x shared found) h (fun ⟨x, m⟩ => ((R.pick x).limits (y.each x) 0).admits m) ((R.pick x).limits (y.each x) 0).admits
      (fun bs xs => ⟨b.1, b.2.1, ownTurns x bs, ownBitChecks x (bs.map (·.1.1)) xs, [], []⟩) fun bs s s' => s = ⟨x, shared, found, s', bs.map (·.1.1)⟩ := by
    clear m
    constructor
    · rintro bs xs _ s ⟨⟨j, mode⟩, members⟩ rfl ok fit _ shown
      obtain ⟨z, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 shown
      simp only [List.map_append, ownBitChecks_turn x (turns := bs.map (·.1.1)) («as» := xs) (by simpa only [List.length_map] using ok)]
      by_cases same : j = x
      · subst same
        simp only [pickedInner, dif_pos, RandomizedAlgorithm.run_bind] at m
        obtain ⟨w, mw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
        exact .inr ⟨⟨mode, members⟩, fit, _, (PMF.mem_support_map_iff ..).2 ⟨w, mw, rfl⟩, by rw [ownTurns_self], rfl⟩
      · simp only [pickedInner, dif_neg same] at m
        obtain rfl := (PMF.mem_support_pure_iff ..).1 m
        exact .inl ⟨by rw [ownTurns_other x _ same], rfl⟩
    · rintro bs xs _ s k what rfl - z m
      simp only [ownBitChecks_bitCheck]
      by_cases same : (bs.map (·.1.1))[k]? = some x
      · simp only [pickedInner, if_pos same, RandomizedAlgorithm.run_bind] at m
        obtain ⟨w, mw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
        exact .inr ⟨_, (count_take_lt x same).trans_eq (ownTurns_length x bs).symm, what, w, mw, by rw [if_pos same], rfl⟩
      · simp only [pickedInner, if_neg same] at m
        obtain rfl := (PMF.mem_support_pure_iff ..).1 m
        exact .inl ⟨by rw [if_neg same], rfl⟩
  have turns := PassesOn.holds (limits := ⟨_, t, 2 ^ 64, asks⟩) on
    (turns_served _ (y.each x) S (N := N) (draw := pure shared) (fun _ _ m => ⟨h, (PMF.mem_support_pure_iff shared _).1 m ▸ mem_inOrder ms⟩) _ t asks) run mb rfl rfl m
  have e := steps_published _ _ _ _ _ _ _ m
  obtain ⟨C, _, bs, xs, _, _⟩ := v
  obtain rfl : _ = (⟨x, b.2.1⟩ : R.interface.Published) := e
  exact ⟨well.1, serves_of turns well.2 (masters_open _ _ mb)⟩

end Proofs.Joint
