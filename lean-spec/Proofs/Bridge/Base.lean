-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Adversaries
import Proofs.Bridge.Plays
/-! The games of the page and those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K K₀ P X Y : Type}

@[reducible] def StatefulProver.pull (Z : StatefulProver K₀ P X Y) (f : K → K₀) : Surface.StatefulProver K P X Y :=
  { Z with start k := Z.start (f k), prove k := Z.prove (f k) }
@[reducible] def StatefulSimulator.pull (S : StatefulSimulator K₀ P X Y) (f : K → K₀) : StatefulSimulator K P X Y :=
  { S with start k := S.start (f k) }
@[reducible] def Surface.StatefulProver.old (Z : Surface.StatefulProver K P X Y) : Statements.StatefulProver K P X Y := { Z with }
theorem Surface.StatefulProver.pull_old (Z : Surface.StatefulProver K P X Y) : Z.old.pull id = Z := rfl

@[simp] theorem Surface.lift_eq {α} (a : DeterministicAlgorithm α) : (liftM a : RandomizedAlgorithm α) = a.toRandomized := rfl
namespace Bridge
open Proofs.Family Proofs.Core.At Proofs.Extra.Lift
variable {Z : StatefulProver K₀ P X Y} {index : DeterministicAlgorithm K} {index₀ : DeterministicAlgorithm (Option K₀)} {f : K → K₀} {g : K₀ → K}
/-- From sessions to two-stage adversaries. -/
theorem zk_pull (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S N ζ} (h : Z.IsZeroKnowledge index₀ S N ζ) :
    (Z.pull f).IsZeroKnowledge index (S.pull f) fun t t' k => if k ≤ N then ζ t t' k else 1 := by
  refine zk_new.2 fun t t' k A => ?_
  split; swap; · exact distance_le_one ..
  have le : min k N = k := min_eq_left ‹_›
  have := plays h (k := k) (t' := t') (A.firstStage ∘ g)
    (real := fun c k₀ => Z.start k₀ c.1 >>= fun y => (A.secondStage c.2 y.1).val.interact (Z.Admits c.1) (fun _ _ => none) (Z.prove k₀) [] y.2)
    (sim := fun c k₀ => S.start k₀ >>= fun y => (A.secondStage c.2 y.1).val.interact (Z.Admits c.1) S.programmed (fun own x _ => S.simulateProof own x) [] y.2)
    fun c k₀ => ⟨⟨c.1, fun p => toTree (Z.Admits c.1) (A.secondStage c.2 p).1 [], fun p => le.symm ▸ toTree_fine [] (A.secondStage c.2 p).2⟩, fun h _ => by
      constructor <;> simp only [RandomizedAlgorithm.run_bind, Play.real, Play.ideal, PMF.map_bind] <;> exact congrArg _ (funext fun y => run_toTree ..)⟩
  refine le_trans (le_of_eq ?_) ((distance_map (fun y => y.bind (·.2.2)) _ _).trans this)
  refine congrArg₂ statisticalDistance (prob_congr fun h => ?_) (prob_congr fun h => ?_) <;>
    rw [map_bind, run_after, e, DeterministicAlgorithm.evaluate_map] <;>
    simp only [run_realGame, run_idealGame, Function.comp, Option.elim_some, gf, map_bind, map_pure, Option.bind_some, bind_pure, RandomizedAlgorithm.run_bind]
theorem zk_pull_all (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S ζ} (h : ∀ N, Z.IsZeroKnowledge index₀ S N ζ) :
    (Z.pull f).IsZeroKnowledge index (S.pull f) ζ := fun t t' k A => by simpa using zk_pull gf e (h k) t t' k A
/-- And back. -/
theorem zk_push (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S ζ} (h : (Z.pull f).IsZeroKnowledge index S ζ) (N) :
    Z.IsZeroKnowledge index₀ (S.pull g) N fun t t' k => ζ t t' (min k N) := by
  refine zk_eq.2 fun t t' k a => ?_
  let A : Surface.MaliciousVerifier K Z.Secrets P (X × Z.Witness) Y (K₀ × Z.Session t' (min k N) × InstanceView P X Y) t t' (min k N) :=
    ⟨K₀ × Z.Session t' (min k N), fun keys => ⟨(a (f keys)).1 >>= fun c => pure (c.secrets, f keys, c), bound_bind (n := 0) (a _).2 fun _ => trivial⟩,
      fun s p => ⟨ofTree (fun v => (s.1, s.2, v)) ((asPlay s.2).root p), ofTree_bound _ ((asPlay s.2).fine p)⟩⟩
  refine le_trans (le_of_eq ?_) (zk_any h A)
  refine congrArg₂ statisticalDistance (prob_congr fun h => ?_) (prob_congr fun h => ?_) <;>
    rw [run_after, e, DeterministicAlgorithm.evaluate_map] <;>
    simp only [run_realGame, run_idealGame, A, Function.comp, Option.elim_some, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind] <;>
    refine congrArg _ (funext fun c => ?_)
  · rw [asPlay_real, Play.real, PMF.map_bind, PMF.bind_bind]
    exact congrArg _ (funext fun y => (PMF.bind_map ..).trans (Eq.symm ((run_ofTree h _ _ _ _ _ { key := y.1 } ((asPlay c).fine _)).trans rfl)))
  · rw [asPlay_ideal, Play.ideal, PMF.map_bind, PMF.bind_bind]; dsimp only; rw [gf]
    exact congrArg _ (funext fun y => (PMF.bind_map ..).trans (Eq.symm ((run_ofTree h _ _ _ _ _ { key := y.1 } ((asPlay c).fine _)).trans rfl)))
theorem zk_mono {Z : Surface.StatefulProver K P X Y} {S ζ ζ'} (h : Z.IsZeroKnowledge index S ζ) (le : ∀ a b k, ζ a b k ≤ ζ' a b k) :
    Z.IsZeroKnowledge index S ζ' := fun a b k A => (h a b k A).trans (le ..)
theorem reaches_seen {hash keys secrets published O} (T : Proofs.Extra.Lift.Tree X Z.Witness Y O) : ∀ {n k} (v : InstanceView P X Y) s, T.Fine (Z.Admits secrets) n k (v.proofs.map (·.1)) →
    (Z.pull f).Reaches hash keys secrets published v.proofs s → ∀ y ∈ (T.seen (plain hash) (fun s x u => (Z.prove (f keys) s x u).run hash) v s).support,
      y.2.key = v.key ∧ ∃ s', (Z.pull f).Reaches hash keys secrets published y.2.proofs s' := by
  induction T with
  | stop => intro n k v s _ r y m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, s, r⟩
  | query x _ ih => intro n k v s b r y m; rw [Proofs.Extra.Lift.Tree.seen, PMF.pure_bind] at m; exact ih _ { v with trace := v.trace ++ [(x, hash x)] } _ (b.2 _) r y m
  | sample _ _ ih => intro n k v s b r y m; obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih _ { v with randomDraws := v.randomDraws ++ [a.val] } _ (b _) r y m
  | prove x u _ ih =>
    intro n k v s b r y m; obtain ⟨a, c, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ { v with proofs := v.proofs ++ [(x, a.1)] } _ (by simpa using b.2.2 a.1) (.step _ _ _ _ _ _ r b.2.1 c) y m
theorem seen_reaches {hash keys secrets published steps s} (r : (Z.pull f).Reaches hash keys secrets published steps s) :
    ∀ (T : Proofs.Extra.Lift.Tree X Z.Witness Y Unit) k, T.Fine (Z.Admits secrets) 0 k (steps.map (·.1)) → ∃ k', ∃ play : Play Z Unit 0 k', play.secrets = secrets ∧
      (T.seen (plain hash) (fun s x u => (Z.prove (f keys) s x u).run hash) { key := published, proofs := steps } s).support ⊆ (play.real (f keys) hash).support := by
  induction r with
  | start s m => exact fun T k b => ⟨k, ⟨secrets, fun _ => T, fun _ => b⟩, rfl, fun y c => (PMF.mem_support_bind_iff ..).2 ⟨(published, s), m, c⟩⟩
  | step l s x u π s' _ a m ih =>
    intro T k b
    obtain ⟨k', play, e, sub⟩ := ih (.prove x u fun π' => if π' = π then T else .stop ()) (k + 1) ⟨k.succ_pos, a, fun π' => by
      dsimp only; split; exacts [by simpa using b, trivial]⟩
    exact ⟨k', play, e, fun y c => sub ((PMF.mem_support_bind_iff ..).2 ⟨(π, s'), m, by simpa using c⟩)⟩
/-- Runs: the views of sessions. -/
theorem runs_pull {hash keys secrets published steps} : (published, steps) ∈ (Z.pull f).possibleRuns hash keys secrets ↔
    ∃ t k, ∃ session : Z.Session t k, session.secrets = secrets ∧ ∃ view ∈ ((session.real (f keys)).run hash).support, view.key = published ∧ view.proofs = steps := by
  constructor
  · rintro ⟨s, r⟩
    obtain ⟨k, play, e, sub⟩ := seen_reaches r (.stop ()) 0 trivial
    refine ⟨0, k, play.session, e, { key := published, proofs := steps }, ?_, rfl, rfl⟩
    rw [Play.real_eq]; exact (PMF.mem_support_map_iff ..).2 ⟨((), { key := published, proofs := steps }), sub ((PMF.mem_support_pure_iff ..).2 rfl), rfl⟩
  · rintro ⟨t, k, session, rfl, v, m, rfl, rfl⟩
    have eq := Play.real_eq (asPlay session) (f keys) hash
    rw [run_real] at m
    obtain ⟨y, a, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    have : ∀ (V : InstanceVerifier X Y) r (w : InstanceView P X Y) s, (Z.pull f).Reaches hash keys session.secrets y.1 w.proofs s →
        v ∈ (V.steps uniform (plain hash) (fun s x u => (Z.prove (f keys) s x u).run hash) session.environment r w s).support →
        v.key = w.key ∧ ∃ s', (Z.pull f).Reaches hash keys session.secrets y.1 v.proofs s' := by
      intro V
      induction V with
      | stop => intro r w s b m; rw [InstanceVerifier.steps] at m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, s, b⟩
      | query x _ ih =>
        intro r w s b m; simp only [InstanceVerifier.steps, bind, PMF.pure_bind] at m
        exact ih _ r { w with trace := w.trace ++ [(x, hash x)] } s b m
      | sample _ _ ih =>
        intro r w s b m; simp only [InstanceVerifier.steps, bind] at m; obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
        exact ih _ r { w with randomDraws := w.randomDraws ++ [a.val] } s b m
      | requestProof _ ih =>
        rintro (_ | r) w s b m <;> simp only [InstanceVerifier.steps] at m
        · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, s, b⟩
        revert m
        rcases d : session.environment w with _ | ⟨x, u⟩ <;> intro m
        · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, s, b⟩
        obtain ⟨a, c, m⟩ := (PMF.mem_support_bind_iff ..).1 m
        exact ih _ _ r { w with proofs := w.proofs ++ [(x, a.1)] } a.2 (.step _ _ _ _ _ _ b (session.fair _ _ _ d) c) m
    obtain ⟨e, r⟩ := this _ _ { key := y.1 } _ (.start _ a) m
    rw [show v.key = y.1 from e]; exact r
theorem runs_prefix {Z : Surface.StatefulProver K P X Y} {hash keys secrets published steps l} (h : (published, steps) ∈ Z.possibleRuns hash keys secrets) (p : l <+: steps) :
    (published, l) ∈ Z.possibleRuns hash keys secrets := by
  obtain ⟨s, r⟩ := h
  induction r with
  | start s m => obtain rfl := List.prefix_nil.1 p; exact ⟨s, .start s m⟩
  | step l' s x u π s' r a m ih => obtain rfl | p := List.prefix_concat_iff.1 p; exacts [⟨s', .step _ _ _ _ _ _ r a m⟩, ih p]
end Bridge

/-- Adaptive adversaries, without the output, with messages in another form. -/
def Surface.AdaptiveAdversary.old {M M₀ R O : Type} (m : M → M₀) : Surface.AdaptiveAdversary M R O → Statements.AdaptiveAdversary M₀ R
  | .done _ => .stop
  | .query i n => .query i fun a => (n a).old m
  | .sample b n => .sample b fun a => (n a).old m
  | .send x n => .send (m x) fun a => (n a).old m
def AdaptiveAdversary.new {M M₀ R : Type} (m : M₀ → M) : AdaptiveAdversary M₀ R → Surface.AdaptiveAdversary M R Unit
  | .stop => .done ()
  | .query i n => .query i fun a => (n a).new m
  | .sample b n => .sample b fun a => (n a).new m
  | .send x n => .send (m x) fun a => (n a).new m
namespace Bridge
variable {M M₀ R O : Type}
theorem bound_old (m : M → M₀) {A : Surface.AdaptiveAdversary M R O} {t k} : (A.old m).Bound t k ↔ A.Bound t k := by
  induction A generalizing t k <;> simp only [Surface.AdaptiveAdversary.old, AdaptiveAdversary.Bound, Surface.AdaptiveAdversary.Bound, *]
theorem bound_new (m : M₀ → M) {A : AdaptiveAdversary M₀ R} {t k} : (A.new m).Bound t k ↔ A.Bound t k := by
  induction A generalizing t k <;> simp only [AdaptiveAdversary.new, AdaptiveAdversary.Bound, Surface.AdaptiveAdversary.Bound, *]
theorem run_old (m : M → M₀) (A : Surface.AdaptiveAdversary M R O) (v : M₀ → DeterministicAlgorithm R) :
    (A.old m).run v = List.map (Prod.map m id) <$> A.submissions (v ∘ m) := by
  induction A with
  | done => rfl
  | query i _ ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
  | sample b _ ih => exact congrArg (RandomizedAlgorithm.sample b) (funext ih)
  | send x _ ih => simp only [Surface.AdaptiveAdversary.old, AdaptiveAdversary.new, AdaptiveAdversary.run, Surface.AdaptiveAdversary.submissions, ih, map_bind, bind_map_left, map_pure]; rfl
theorem submissions_new (m : M₀ → M) (A : AdaptiveAdversary M₀ R) (v : M → DeterministicAlgorithm R) :
    (A.new m).submissions v = List.map (Prod.map m id) <$> A.run (v ∘ m) := by
  induction A with
  | stop => rfl
  | query i _ ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
  | sample b _ ih => exact congrArg (RandomizedAlgorithm.sample b) (funext ih)
  | send x _ ih => simp only [Surface.AdaptiveAdversary.old, AdaptiveAdversary.new, AdaptiveAdversary.run, Surface.AdaptiveAdversary.submissions, ih, map_bind, bind_map_left, map_pure]; rfl
theorem trace_map {α β : Type} (φ : α → β) (a : RandomizedAlgorithm α) : (φ <$> a).withTrace = Prod.map φ id <$> a.withTrace := Proofs.Core.Alike.log_map φ a
theorem after_eq {K K₀ α : Type} {t} (index : DeterministicAlgorithm K) (f : K → K₀) (A : K₀ → Bounded t α) :
    afterIndexer ((some ∘ f) <$> index) A = (some ∘ Prod.map f id) <$> Surface.afterIndexer index (A ∘ f) := by
  induction index with
  | done x => exact (map_bind (m := RandomizedAlgorithm) (some ∘ Prod.map f id) (A (f x)).1 fun c => pure (x, c)).symm
  | query i _ ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
/-- The first stage after the indexer. -/
theorem after_old {K K₀ α : Type} {t} {index : DeterministicAlgorithm K} {index₀} {f : K → K₀} {g : K₀ → K} (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index)
    (A : K → Bounded t α) : (afterIndexer index₀ (A ∘ g)).withTrace = Prod.map (some ∘ Prod.map f id) id <$> (Surface.afterIndexer index A).withTrace := by
  rw [e, after_eq, trace_map, show (A ∘ g) ∘ f = A from funext fun k => congrArg A (gf k)]
theorem after_new {K K₀ α : Type} {t} {index : DeterministicAlgorithm K} {index₀} {f : K → K₀} (e : index₀ = (some ∘ f) <$> index)
    (A : K₀ → Bounded t α) : (afterIndexer index₀ A).withTrace = Prod.map (some ∘ Prod.map f id) id <$> (Surface.afterIndexer index (A ∘ f)).withTrace := by
  rw [e, after_eq, trace_map]
end Bridge
end Statements
