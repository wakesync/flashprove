-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestRootMove.lean: from the games on requests to those under a root, for any verifiers. After KL/RootGame and KL/RootTurns. -/
import KL.RequestRootGame
import KL.RequestMove
noncomputable section
namespace KL.OnRequest
open KL.Bond KL.Visit KL.Final FlashProve FlashProve.Compiler VerifiableInference MeasureTheory ManyProofsKit
open scoped ENNReal Classical
variable {F P R W S : Type} {n : ℕ} {r : Reader R} {ε' δ : ℕ → ℝ≥0∞} {variants : List Token → List (List Token)}
/-- The request was accepted at some variant and doesn't hold there. -/
def Refuted (V : Verifier) (e : Reader W) (g : Reader S) (H : V.Key → W → S → Request → Prop) (c : Ids) (log : QueryLog) (x : Request × V.Proof) (each : List (List Token × Bool)) : Prop :=
  ∃ prompt, (prompt, true) ∈ each ∧ ¬∃ w ∈ e c.1 log, ∃ s ∈ g c.2 log, H (V.key x.2) w s { x.1 with prompt }
namespace Follows
def atSites {E : Type} {V : Fin n → Verifier} {B : Fin n → BitCheck} (F : ∀ i, Follows (V i) (B i)) (put : ∀ i, E → (B i).Evidence) (back : ∀ i, (B i).Evidence → E) (same : ∀ i y, put i (back i y) = y) :
    Follows (Verifier.atSites V) (Final.atSites B put) :=
  ⟨fun π => let x := (F π.1).files π.2; (⟨π.1, x.1⟩, back _ x.2), fun k => (F k.1).allows k.2, fun k b => ⟨k.1, (F k.1).want k.2 b⟩, fun h c q π => by
    refine ((F π.1).same h (c.2 π.1) q π.2).trans (and_congr_right' (and_congr_right' ?_))
    simp only [through_evaluate_bind, same]
    exact ⟨congrArg (Option.map _), fun e => let ⟨_, a, b⟩ := Option.map_eq_some_iff.1 e; a.trans (congrArg some (eq_of_heq (Sigma.mk.inj b).2))⟩⟩
theorem bench {V : Verifier} {B : BitCheck} (F : Follows V B) {e : Reader W} {g : Reader S} {right} (k : Bench (B.answer variants) fun log l => ∃ y ∈ l, Readings B e g right y.1 log y.2.1 y.2.2) :
    Bench (V.answer variants) fun log l => ∃ y ∈ l, Refuted V e g (F.Holds right) y.1 log y.2.1 y.2.2 := by
  refine k.map (fun c x => (c, F.sent x)) (fun _ => F.seen) (fun h _ => F.answer_eq h) ?_
  rintro log l ⟨_, m, p, yes, no⟩; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨⟨_, b⟩, j, z⟩ := List.mem_map.1 yes; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; obtain ⟨u, v, w⟩ := of_decide_eq_true z'
  obtain rfl : b = true := v
  exact ⟨_, List.mem_map_of_mem m', _, j, _, w, fun ⟨w, a, s, b, c⟩ => no ⟨w, a, s, b, u, c⟩⟩
end Follows
namespace Verifier
section
variable {V : Verifier} {twinTest : Commitment → Commitment → F → Test} {e : Reader W} {g : Reader S} {Same : R → W → Prop} {H : V.Key → W → S → Request → Prop}
  (j : Holds twinTest r e Same ε') (still : Stable r (fun c l => some (g c l)) δ)
theorem underRoot_eq {A} (V : Verifier A) (h c q π) : ((V.underRoot twinTest).verify c q π).evaluate h = ((twinTest c.1 π.1.1 π.1.2).evaluate h && (V.verify (π.1.1, c.2) q π.2).evaluate h) := by
  simp only [underRoot, evaluate_bind, evaluate_pure]
theorem AlwaysAfterTwin.imp {G G' ε} (k : V.AlwaysAfterTwin twinTest variants G ε) (imp : ∀ c l a, G c l a → G' c l a) : V.AlwaysAfterTwin twinTest variants G' ε := fun a b c d _ _ t u v x y z => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b c d _ _ t u v x y z)
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  exact Bond.ep_bind_le fun _ => Bond.ep_bind_le fun _ => Bond.ep_bind_le fun _ => ep_pure_le (And.imp_right (mt (imp _ _ _)))
include j still
theorem Sound.underRoot {ε} (k : V.Sound e g H ε) : (V.underRoot twinTest).Sound r g (fun key x s q => ∃ w, Same x w ∧ H key w s q) fun q => ε (q + 1) + ε' (q + 1) + δ q := fun m m' St a ha b hb => by
  refine (late (Final.Proof.ties g j) still (·.1) (fun y => ((y.2.1.1, y.2.1.1), y.2.1.2)) ha (fun x => hb x.2) _ (fun x y => ((y.2.1.1, x.1.2), y)) _ fun h x y l l' u v tied => ?_).trans
    (add_le_add_left (add_le_add_left (k (m + m' + 1) 0 _ _ (qb_joint ha (fun x => hb x.2) _) (fun y => .done (y.1, y.2.2)) fun _ => trivial) _) _)
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine ep_pure_le fun ⟨yes, no⟩ => ?_
  obtain ⟨ok, yes⟩ := Bool.and_eq_true_iff.1 ((underRoot_eq ..).symm.trans yes)
  refine ⟨yes, fun ⟨w, i, s, i', right⟩ => no ?_⟩
  obtain ⟨c, d, -, -, rel⟩ := tied ok w i () rfl
  exact ⟨c, u.trans d, s, (Option.some.inj v).trans i', w, rel, right⟩
theorem SoundForMany.afterTwin {ε} (up : Monotone ε' ∧ Monotone δ) (k : V.SoundForMany e g H variants ε) :
    V.AlwaysAfterTwin twinTest variants (fun told log accepted => ∃ one, AllHoldOfRows Same H (r told.1 log) one (g told.2 log) accepted) fun q n => ε (q + 1) n + ε' (q + 1) + δ q := fun m m' m'' t St St' a b c ha hb hc => by
  refine (late (Final.Proof.ties g j) still (·.1) (fun y => ((y.1.1, y.1.1), y.1.2)) ha (fun x => hb x.2) _ (fun x y => ((y.1.1, x.1.2), y.2)) _ fun h x y l l' u v tied => ?_).trans
    (add_le_add (add_le_add ((k (m + m' + 1) m'' t _ _ (qb_joint ha (fun x => hb x.2) _) c hc).trans_eq (by rw [add_right_comm])) (up.1 (by omega))) (up.2 (by omega)))
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine Bond.ep_bind_le fun z => ep_pure_le fun ⟨ok, no⟩ all => no ⟨e y.1.1 l', fun key q yes => ?_⟩
  obtain ⟨w, i, s, i', right⟩ := all key q yes
  obtain ⟨c, d, -, -, rel⟩ := tied ok w i () rfl
  exact ⟨c, u.trans d, w, i, rel, s, (Option.some.inj v).trans i', right⟩
end
variable {V : Fin n → Verifier} {twinTest : Fin n → Commitment → Commitment → F → Test} {opens : Commitment → P → Test} {ε : ℕ → ℕ → ℝ≥0∞}
/-- One proof under one of several names costs the sum. -/
theorem Sound.among {S : Fin n → Type} {g : ∀ i, Reader (S i)} {H : ∀ i, (V i).Key → R → S i → Request → Prop} {ε : Fin n → ℕ → ℝ≥0∞} (any : ∀ i, (V i).Proof) (each : ∀ i, (V i).Sound r (g i) (H i) (ε i)) :
    (among V).Sound r (fun c l => some fun i => g i (c i) l) (fun key x found q => ∃ s ∈ found key.1, H key.1 key.2 x s q) fun q => ∑ i, ε i q := fun m m' St a ha b hb => by
  let move (j) (x : (Verifier.among V).Proof) : (V j).Proof := if h : x.1 = j then h ▸ x.2 else any j
  refine (prob_sum (E := fun _ => {won | won}) (a.withQueryLog.bind fun x => (b x.1.2).bind fun y => .done (x, y))
    (fun h z => ((Verifier.among V).verify z.1.1.1 z.2.1 z.2.2).evaluate h = true ∧ ¬∃ x ∈ r z.1.1.1.1 z.1.2, ∃ found ∈ some fun i => g i (z.1.1.1.2 i) z.1.2, ∃ s ∈ found z.2.2.1, H _ ((V _).key z.2.2.2) x s z.2.1)
    (fun j h z => ((V j).verify (z.1.1.1.1, z.1.1.1.2 j) z.2.1 (move j z.2.2)).evaluate h = true ∧ ¬∃ x ∈ r z.1.1.1.1 z.1.2, ∃ s ∈ g j (z.1.1.1.2 j) z.1.2, H j ((V j).key (move j z.2.2)) x s z.2.1)
    (fun h => ?_) (fun j h => ?_) fun h z bad => ⟨z.2.2.1, ?_⟩).trans
    (Finset.sum_le_sum fun j _ => each j m m' St (a.bind fun x => .done ((x.1.1, x.1.2 j), x.2)) (qb_bind (n := 0) ha fun _ => trivial) (fun x => (b x).bind fun y => .done (y.1, move j y.2)) fun x => qb_bind (n := 0) (hb x) fun _ => trivial)
  iterate 2 simp only [bind, pure, log_map, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
  simp only [move, dif_pos]
  exact ⟨bad.1, fun ⟨x, i, s, i', k⟩ => bad.2 ⟨x, i, _, rfl, s, i', k⟩⟩
theorem AlwaysUnderOpenRoot.imp {G G' ε'} (k : AlwaysUnderOpenRoot V twinTest variants opens G ε) (imp : ∀ p t l a, G p t l a → G' p t l a) (le : ∀ q c, ε q c ≤ ε' q c) : AlwaysUnderOpenRoot V twinTest variants opens G' ε' :=
  fun a b c d _ _ t u v x y z => by
  refine (le_trans (lintegral_mono fun h => ?_) (k a b c d _ _ t u v x y z)).trans (le ..)
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  exact Bond.ep_bind_le fun _ => Bond.ep_bind_le fun _ => Bond.ep_bind_le fun _ => ep_pure_le (And.imp_right (mt (imp _ _ _ _)))
/-- Each watched site costs its own game, its twin and a change of what is read. -/
theorem underOpenRoot {W G : Fin n → Type} (watched : Finset (Fin n)) {e : ∀ i, Reader (W i)} {g : ∀ i, Commitment → QueryLog → G i} {Same : ∀ i, R → W i → Prop} {H : ∀ i, (V i).Key → W i → G i → Request → Prop}
    (holds : ∀ i, Holds (twinTest i) r (e i) (Same i) ε') (still : ∀ i, Stable r (fun c l => some (g i c l)) δ) (up : Monotone ε' ∧ Monotone δ)
    (sound : ∀ i, (atSites V).Always variants (fun c l accepted => ∀ key q, accepted ⟨i, key⟩ q → ∃ w ∈ e i (c.2 i).1 l, H i key w (g i (c.2 i).2 l) q) ε) :
    AlwaysUnderOpenRoot V twinTest variants opens (fun _ told log accepted => ∃ one : ∀ i, Option (W i), ∀ i ∈ watched, ∀ key q, accepted ⟨i, key⟩ q →
      ∃ x ∈ r told.1 log, ∃ w ∈ one i, Same i x w ∧ H i key w (g i (told.2 i) log) q) fun q k => watched.card * (ε (q + 1) k + ε' (q + 1) + δ q) := fun m m' m'' k St St' a b c ha hb hc => by
  let run {β : Type} (f : ToldFirst n → QueryLog → Bool → List (Fin n × Bool) → (atSites V).Log → β) : Alg β := a.withQueryLog.bind fun x => (b x.1.2).bind fun y => (opens x.1.1.1.1 x.1.1.2).asExperimentStep.bind fun o =>
    (twinsPassed twinTest x.1.1.1.1 y.1).asExperimentStep.bind fun s => ((c y.2).interact ((atSites V).answer variants (x.1.1.1.1, fun i => ((y.1 i).1, x.1.1.1.2 i)))).bind fun z => .done (f x.1.1.1 x.2 o s z)
  have ran {β : Type} (f : _ → _ → _ → _ → _ → β) h : (run f).run h = ((run fun t l o s z => (t, l, o, s, z)).run h).map fun z => f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
    simp only [run, ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.map_bind, PMF.pure_map]
  let Fine (i) (t : ToldFirst n) (l) (one : Option (W i)) key q : Prop := ∃ x ∈ r t.1 l, ∃ w ∈ one, Same i x w ∧ H i key w (g i (t.2 i) l) q
  let At (i) (t l) (_ : Bool) (s : List (Fin n × Bool)) (z : (atSites V).Log) : Prop := (i, true) ∈ s ∧ ¬∃ one, ∀ key q, z.Accepts ⟨i, key⟩ q → Fine i t l one key q
  let All (t l) (o : Bool) (s : List (Fin n × Bool)) (z : (atSites V).Log) : Prop := o = true ∧ ¬∃ one : ∀ i, Option (W i), ∀ i ∈ watched, ∀ key q, (i, true) ∈ s ∧ z.Accepts ⟨i, key⟩ q → Fine i t l (one i) key q
  show Prob (run All) {won | won} ≤ _
  refine (prob_sum (g := fun i : watched => run (At i)) (E := fun _ => {won | won}) (run fun t l o s z => (t, l, o, s, z)) _ _ (fun h => ran All h) (fun i h => ran (At i) h) ?_).trans
    ((Finset.sum_le_card_nsmul _ _ (ε (m + m' + m'' + 1) k + ε' (m + m' + m'' + 1) + δ (m + m' + m'')) fun ⟨i, _⟩ _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]))
  · rintro - z ⟨-, no⟩
    by_contra all
    have pick i : ∃ one : Option (W i), i ∈ watched → ∀ key q, (i, true) ∈ z.2.2.2.1 ∧ z.2.2.2.2.Accepts ⟨i, key⟩ q → Fine i z.1 z.2.1 one key q := by
      by_cases u : (i, true) ∈ z.2.2.2.1 ∧ i ∈ watched; swap; · exact ⟨none, fun v _ _ w => absurd ⟨w.1, v⟩ u⟩
      exact by_contra fun k => all ⟨⟨i, u.2⟩, u.1, fun ⟨one, t⟩ => k ⟨one, fun _ key q w => t key q w.2⟩⟩
    choose one pick using pick
    exact no ⟨one, pick⟩
  refine (late (Final.Proof.ties (g i) (holds i)) (still i) (fun x => (x.1.1.1, x.1.1.2 i)) (fun y => (((y.1 i).1, (y.1 i).1), (y.1 i).2)) ha (fun x => hb x.2) _
    (fun x y => ((x.1.1.1, fun j => ((y.1 j).1, x.1.1.2 j)), y.2)) _ fun h x y l l' u v tied => ?_).trans
    (add_le_add (add_le_add ((sound i (m + m' + 1) m'' k _ _ (qb_joint ha (fun x => hb x.2) _) c hc).trans_eq (by rw [add_right_comm])) (up.1 (by omega))) (up.2 (by omega)))
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine Bond.ep_bind_le fun z => ep_pure_le fun ⟨ok, no⟩ all => no ⟨e i (y.1 i).1 l', fun key q yes => ?_⟩
  obtain ⟨w, found, right⟩ := all key q yes
  obtain ⟨c, d, -, -, rel⟩ := tied (Final.Proof.passes ok) w found () rfl
  exact ⟨c, u.trans d, w, found, rel, Option.some.inj v ▸ right⟩
/-- What is published is what is read, if the test binds. -/
theorem AlwaysUnderRoot.published {G} {Is : P → Commitment → QueryLog → Prop} (k : AlwaysUnderRoot V twinTest variants G ε)
    (binds : ∀ q (a : Alg (Commitment × P)), a.QueryBound q → Prob (a.withQueryLog.bind fun x => (opens x.1.1 x.1.2).asExperimentStep.bind fun ok => .done (x, ok)) {z | z.2 = true ∧ ¬Is z.1.1.2 z.1.1.1 z.1.2} ≤ δ q) (up : Monotone δ) :
    AlwaysUnderOpenRoot V twinTest variants opens (fun p told log accepted => Is p told.1 log ∧ G told log accepted) fun q c => ε q c + δ q := fun m m' m'' c St St' a b d ha hb hd => by
  refine (union (E := ∅) a.withQueryLog _ (fun h z => ((b z.1.2).bind fun y => (twinsPassed twinTest z.1.1.1.1 y.1).asExperimentStep.bind fun s =>
      ((d y.2).interact ((atSites V).answer variants (z.1.1.1.1, fun i => ((y.1 i).1, z.1.1.1.2 i)))).bind fun w : (atSites V).Log => .done ((DeterministicOracleAlgorithm.done true).evaluate h = true ∧ ¬G z.1.1.1 z.2 fun key q => (key.1, true) ∈ s ∧ w.Accepts key q)).run h)
      (fun h z => (((z.1.1.1.1, z.1.1.2), z.2), (opens z.1.1.1.1 z.1.1.2).evaluate h)) (fun h => ManyProofsKit.run_bind ..) (fun h => ?_) (fun h => ?_) fun h z p _ => ?_).trans
    ((add_le_add (add_le_add (k m m' m'' c _ _ (a.bind fun x => .done ((x.1.1, ()), x.2)) b d (qb_bind (n := 0) ha fun _ => trivial) hb hd)
      ((binds m (a.bind fun x => .done (x.1.1.1, x.1.2)) (qb_bind (n := 0) ha fun _ => trivial)).trans (up (by omega)))) (le_of_eq (b := 0) (by simp [Prob, eventProbability]))).trans_eq (add_zero _))
  · simp only [bind, pure, log_map, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  · simp only [log_map, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]; rfl
  simp only [bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ManyProofsKit.run_done]
  exact Bond.ep_bind_le fun y => Bond.ep_bind_le fun w => ep_pure_le fun ⟨ok, no⟩ => ⟨rfl, fun g => no ⟨not_not.1 fun x => p ⟨ok, x⟩, g⟩⟩
theorem AlwaysInTurns.imp {G G'} (k : AlwaysInTurns V twinTest variants G ε) (imp : ∀ t l a, G t l a → G' t l a) : AlwaysInTurns V twinTest variants G' ε := fun a b c _ t u v w => by
  refine le_trans (lintegral_mono fun h => ?_) (k a b c _ t u v w)
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done]
  exact Bond.ep_bind_le fun _ => Bond.ep_bind_le fun _ => ep_pure_le (mt (imp _ _ _))
/-- Each site has a family for its proofs and one for its twin. -/
theorem inTurns {last : ℕ} {V : Fin (last + 1) → Verifier} {twinTest : Fin (last + 1) → Commitment → Commitment → F → Test} {W G : Fin (last + 1) → Type} {e : ∀ i, Reader (W i)} {g : ∀ i, Reader (G i)}
    {Same : ∀ i, R → W i → Prop} {H : ∀ i, (V i).Key → W i → G i → Request → Prop}
    (twins : ∀ i, Bench (fun c : Ids => twinTest i c.2 c.1) fun log l => ∃ y ∈ l, Untied r (e i) (Same i) y.1 log y.2.1 y.2.2) {place : ℕ} (still : ∀ c log later, Stays [place] c log later → ∀ x ∈ r c later, x ∈ r c log)
    (desks : ∀ i, Bench ((V i).answer variants) fun log l => ∃ y ∈ l, Refuted (V i) (e i) (g i) (H i) y.1 log y.2.1 y.2.2)
    {places : Fin (last + 1) → ℕ} (steady : ∀ i c log later, Stays [places i] c log later → ∀ x ∈ g i c later, x ∈ g i c log) :
    AlwaysInTurns V twinTest variants (fun told log accepted => ∃ one : ∀ i, Commitment → Option (W i), ∀ i own, AllHoldOfRows (Same i) (H i) (r told.1 log) (one i own) (g i (told.2 i) log) (accepted i own))
      fun q n => (2 * last + 1 + 1 : ℕ) * errorInTurns q n := fun _ _ _ _ _ hc _ hp => by
  refine le_trans (le_of_eq (by rfl)) (under_le (ι := Fin (last + 1) ⊕ Fin (last + 1)) (Sent := Sum.elim (fun i => Request × (V i).Proof) fun _ => F) (Seen := Sum.elim (fun _ => List (List Token × Bool)) fun _ => Bool)
    (answer := fun | .inl i => (V i).answer variants | .inr i => fun c => twinTest i c.2 c.1)
    (Lost := fun | .inl i => fun log l => ∃ y ∈ l, Refuted (V i) (e i) (g i) (H i) y.1 log y.2.1 y.2.2 | .inr i => fun log l => ∃ y ∈ l, Untied r (e i) (Same i) y.1 log y.2.1 y.2.2) (fun | .inl i => desks i | .inr i => twins i)
    (X := Turn V F) (Sum.elim (.inl ·.1) (.inr ·.1)) (fun c : ToldFirst (last + 1) => Sum.elim (fun x => (x.2.1, c.2 x.1)) (·.2.1, c.1)) (fun | .inl x => x.2.2 | .inr x => x.2.2) (fun | .inl _ => .inl | .inr _ => .inr)
    (all := fun c => amid (fun x => twinTest x.1 c.1 x.2.1 x.2.2) fun x => (V x.1).answer variants (x.2.1, c.2 x.1) x.2.2) (by rintro h c (x | x) <;> exact evaluate_bind ..)
    (fun c => c.1 :: List.ofFn c.2) (place :: List.ofFn places) (t := last + 2) (by simp; omega) (fun _ => ⟨List.cons_ne_nil _ _, by simp⟩) (by simp; omega)
    (Won := fun c log t => ¬∃ one : ∀ i, Commitment → Option (W i), ∀ i own, AllHoldOfRows (Same i) (H i) (r c.1 log) (one i own) (g i (c.2 i) log) (AcceptedInTurns V t i own))
    (fun c log later sent seen stay fine won => won ⟨fun i c => e i c later, ?_⟩) hc hp _ fun _ _ => id)
  rintro i own _ q ⟨⟨f, a⟩, p, π, each, b, yes, rfl⟩
  obtain ⟨_, a, u⟩ := List.mem_map.1 a; obtain ⟨rfl, u⟩ := Prod.mk.inj u; obtain ⟨_, b, u'⟩ := List.mem_map.1 b; obtain ⟨rfl, u'⟩ := Prod.mk.inj u'
  obtain ⟨w, found, s, found', valid⟩ := not_not.1 fun k => fine (.inl i) [_] (List.forall_mem_singleton.2 ⟨_, b, rfl⟩) ⟨_, .head _, q.prompt, (congrArg (fun l : List (List Token × Bool) => (q.prompt, true) ∈ l) (Sum.inl.inj u')).mpr yes, k⟩
  obtain ⟨x, m, same⟩ := not_not.1 (fun k => fine (.inr i) [_] (List.forall_mem_singleton.2 ⟨_, a, rfl⟩) ⟨_, .head _, Sum.inr.inj u, k⟩) w found
  exact ⟨x, still _ _ _ ((stay c.1 (.head _)).less (by simp)) x m, w, found, same, s,
    steady i _ _ _ ((stay _ (.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩))).less (List.cons_subset.2 ⟨.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩), List.nil_subset _⟩)) s found', valid⟩
end Verifier
end KL.OnRequest
