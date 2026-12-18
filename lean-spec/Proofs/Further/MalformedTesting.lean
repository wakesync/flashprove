-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Follow
import Proofs.Extra.LiftLayer
import Proofs.Goals.ExtraTesting
import Proofs.Held.Real

/-! Provers that test each instance, and batches that are put together slot by slot. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Further.Testing
open Statements Proofs.Core.At Proofs.Held Proofs.Extra.Lift
section
variable {Keys K X Pf Note : Type} (note : K → List (X × Pf) → X → Note)

variable (Keys) in
/-- It passes on the instances with the verdict true, and remembers what was published and proved. -/
abbrev layer : Layer Keys K X Pf K (X × Bool) (Pf ⊕ Note) :=
  ⟨K × List (X × Pf), fun _ c => (c, c, []), fun _ y => if y.2 then some y.1 else none,
    fun μ y π => π.elim (.inr (note μ.1 μ.2 y.1), μ) fun π => (.inl π, μ.1, μ.2 ++ [(y.1, π)])⟩
abbrev passed (l : List (X × Bool)) : List X := l.filterMap fun (y, passed) => if passed then some y else none
def Shown (N : ℕ) (c : K) (μ : K × List (X × Pf)) (l' : List ((X × Bool) × (Pf ⊕ Note))) (l : List (X × Pf)) : Prop :=
  μ = (c, l) ∧ passed (l'.map (·.1)) = l.map (·.1) ∧ (l'.filterMap fun ((x, _), answer) => answer.getLeft?.map (x, ·)) = l ∧
    (∀ x v a, ((x, v), a) ∈ l' → a.isLeft = v) ∧ l.length ≤ N

variable (Z : StatefulProver Keys K X Pf) (N : ℕ) (x : Z.Secrets) (keys : Keys) (how : K → List (X × Pf) → X → DeterministicAlgorithm Note)
theorem fair {k' k : ℕ} (room : ∀ j < k', j < N → j < k) :
    (layer Keys note).Fair (fun _ _ u => some u) keys ((Z.testing N how).Admits x) (Z.Admits x) k' k (Shown N) where
  first _ := ⟨rfl, rfl, rfl, by simp, by simp⟩
  skip := by
    rintro c _ l' l ⟨y, _ | _⟩ u ⟨rfl, a, b, d, e⟩ - - no
    · refine ⟨rfl, by simpa [List.filterMap_append] using a, by simpa [List.filterMap_append] using b, fun x v z m => ?_, e⟩
      obtain m | m := List.mem_append.1 m; exacts [d _ _ _ m, by cases List.mem_singleton.1 m; rfl]
    · cases no
  pass := by
    rintro c _ l' l ⟨y, _ | _⟩ u z ⟨rfl, a, b, d, e⟩ le lt fine ⟨⟩
    obtain ⟨few, w⟩ : (passed (l'.map (·.1))).length < N ∧ Z.Admits x (passed (l'.map (·.1))) y u := fine.1 rfl
    rw [a] at few w; rw [List.length_map] at few
    refine ⟨room _ (by omega) few, ⟨u, rfl, w⟩, fun π => ⟨rfl, by simpa [List.filterMap_append] using a, by simpa [List.filterMap_append] using b, fun x v z m => ?_, by simpa using few⟩⟩
    obtain m | m := List.mem_append.1 m; exacts [d _ _ _ m, by cases List.mem_singleton.1 m; rfl]

theorem acts (k : ℕ) (h : Hash) : (layer Keys fun c l y => (how c l y).evaluate h).Acts (Z' := Z.testing N how) (fun _ _ u => some u) x x keys k h := by
  refine ⟨fun l p q => ∃ s c m, p = .pure (x, c, m, s) ∧ q = .pure (s, c, m) ∧ passed (l.map (·.1)) = m.map (·.1), fun _ f g next => ?_, ?_⟩
  · simp only [StatefulProver.testing, RandomizedAlgorithm.run_bind, PMF.bind_bind, RandomizedAlgorithm.run_pure, PMF.pure_bind]
    exact congrArg _ (funext fun y => (PMF.pure_bind ..).symm.trans ((next y.1 _ _ ⟨y.2, y.1, [], rfl, rfl, rfl⟩).trans (PMF.pure_bind ..)))
  rintro l _ _ ⟨y, v⟩ u ⟨s, c, m, rfl, rfl, e⟩ ⟨-, ok⟩ _ f g next
  replace ok : v ↔ (m.map (·.1)).length < N ∧ Z.Admits x (m.map (·.1)) y u := e ▸ ok
  simp only [PMF.pure_bind, StatefulProver.testing, Layer.make, Layer.route]
  obtain _ | _ := v
  · rw [if_neg fun z => nomatch ok.2 z]
    simp only [RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, RandomizedAlgorithm.run_pure, PMF.pure_bind, Bool.false_eq_true, if_false, Option.bind_none, Option.elim_none]
    exact (PMF.pure_bind ..).symm.trans ((next _ _ _ ⟨s, c, m, rfl, rfl, by simpa [List.filterMap_append] using e⟩).trans (PMF.pure_bind ..))
  · rw [if_pos (ok.1 rfl)]
    simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, if_true, Option.bind_some, Option.map_some, Option.elim_some, PMF.bind_map]
    exact congrArg _ (funext fun r => (PMF.pure_bind ..).symm.trans ((next _ _ _ ⟨r.2, c, m ++ [(y, r.1)], rfl, rfl, by simpa [List.filterMap_append] using e⟩).trans (PMF.pure_bind ..)))
end

section
variable {Keys K X W Pf Note Out State : Type} {c : ℕ}
abbrev Few (c : ℕ) (Note : Type) := {A : DeterministicAlgorithm Note // A.toRandomized.QueryBound c}
/-- The verifier makes the queries of an algorithm itself. -/
def ask {Q : Type} (f : Note → Tree X W Q Out) : DeterministicAlgorithm Note → Tree X W Q Out
  | .done a => f a
  | .query x next => .query x fun d => ask f (next d)
def tree (env : InstanceView K X (Pf ⊕ Note) → Option (X × W)) : InstanceVerifier X (Pf ⊕ Note) → ℕ → InstanceView K X (Pf ⊕ Note) → Tree X W (Pf ⊕ Few c Note) (InstanceView K X (Pf ⊕ Note))
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query x next, r, v => .query x fun a => tree env (next a) r { v with trace := v.trace ++ [(x, a)] }
  | .sample b next, r, v => .sample b fun a => tree env (next a) r { v with randomDraws := v.randomDraws ++ [a.val] }
  | .requestProof next, r + 1, v => (env v).elim (.stop v) fun y =>
    let rest π := tree env (next y.1 π) r { v with proofs := v.proofs ++ [(y.1, π)] }
    .prove y.1 y.2 fun π => π.elim (fun π => rest (.inl π)) fun A => ask (fun a => rest (.inr a)) A.1
def ev (h : Hash) (π : Pf ⊕ Few c Note) : Pf ⊕ Note := π.map id (·.1.evaluate h)

theorem ask_seen {Q : Type} (ans : State → Hash) (below) (f : Note → Tree X W Q Out) (s : State) (G : Note → PMF Out)
    (e : ∀ a (w : InstanceView K X Q), ((f a).seen (fun s q => .pure (ans s q, s)) below w s).map (·.1) = G a) (A : DeterministicAlgorithm Note) :
    ∀ w : InstanceView K X Q, ((ask f A).seen (fun s q => .pure (ans s q, s)) below w s).map (·.1) = G (A.evaluate (ans s)) := by
  induction A with
  | done a => exact e a
  | query x _ ih => intro w; simp only [ask, Tree.seen, PMF.pure_bind]; exact ih ..
theorem tree_seen (ans : State → Hash) (below : State → X → W → PMF ((Pf ⊕ Few c Note) × State)) (env : InstanceView K X (Pf ⊕ Note) → Option (X × W)) (V : InstanceVerifier X (Pf ⊕ Note)) : ∀ r v (w : InstanceView K X (Pf ⊕ Few c Note)) s,
    V.steps uniform (fun s q => .pure (ans s q, s)) (fun s x u => (below s x u).map fun y => (ev (ans y.2) y.1, y.2)) env r v s =
      ((tree env V r v).seen (fun s q => .pure (ans s q, s)) below w s).map (·.1) := by
  induction V with
  | stop => intro r v w s; simp only [InstanceVerifier.steps, tree, Tree.seen, PMF.pure_map]; rfl
  | query _ _ ih => intro r v w s; simp only [InstanceVerifier.steps, tree, Tree.seen, bind, PMF.pure_bind]; exact ih ..
  | sample _ _ ih => intro r v w s; simp only [InstanceVerifier.steps, tree, Tree.seen, bind, PMF.map_bind]; exact congrArg _ (funext fun _ => ih ..)
  | requestProof _ ih =>
    rintro (_ | r) v w s <;> simp only [InstanceVerifier.steps, tree]; · exact Eq.symm (PMF.pure_map ..)
    rcases env v with _ | ⟨y, u⟩; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, bind, Tree.seen, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext ?_)
    rintro ⟨π | A, s⟩; · exact ih ..
    exact (ask_seen ans below _ s _ (fun a w => (ih y (.inr a) r { v with proofs := v.proofs ++ [(y, .inr a)] } w s).symm) A.1 _).symm
theorem ask_fine {Q : Type} {Ok : List X → X → W → Prop} {f : Note → Tree X W Q Out} {n k l} (fine : ∀ a, ∀ m ≥ n, (f a).Fine Ok m k l) (A : DeterministicAlgorithm Note) :
    ∀ c, A.toRandomized.QueryBound c → ∀ m ≥ n + c, (ask f A).Fine Ok m k l := by
  induction A with
  | done a => exact fun c _ m le => fine a m (by omega)
  | query x _ ih => rintro (_ | c) few m le; exacts [few.elim, ⟨by omega, fun d => ih d c (few d) _ (by omega)⟩]
theorem tree_fine {Ok : List X → X → W → Prop} {env : InstanceView K X (Pf ⊕ Note) → Option (X × W)} (ok : ∀ v y u, env v = some (y, u) → Ok (v.proofs.map (·.1)) y u)
    (V : InstanceVerifier X (Pf ⊕ Note)) : ∀ n r v k, V.QueryBound n → r ≤ k → ∀ m ≥ n + c * r, (tree (c := c) env V r v).Fine Ok m k (v.proofs.map (·.1)) := by
  induction V with
  | stop => intros; trivial
  | query x _ ih => exact fun n r v k a b m le => have := a.1; ⟨by omega, fun d => ih d _ r { v with trace := v.trace ++ [(x, d)] } k (a.2 d) b _ (by omega)⟩
  | sample _ _ ih => exact fun n r v k a b m le d => ih d _ r { v with randomDraws := v.randomDraws ++ [d.val] } k (a d) b m le
  | requestProof _ ih =>
    rintro n (_ | r) v k a b m le; · trivial
    rw [tree]
    rcases d : env v with _ | ⟨y, u⟩; · trivial
    have next π m (le : m ≥ n + c * r) := ih y π n r { v with proofs := v.proofs ++ [(y, π)] } (k - 1) (a y π) (by omega) m le
    simp only [List.map_append, List.map_singleton] at next
    rw [Nat.mul_succ] at le
    refine ⟨by omega, ok _ _ _ d, ?_⟩
    rintro (π | A); exacts [next _ _ (by omega), ask_fine (fun a => next (.inr a)) A.1 c A.2 m (by omega)]

variable (how : K → List (X × Pf) → X → DeterministicAlgorithm Note)
/-- An algorithm under the answers that are set. -/
def under (set : BitString → Option Digest) : DeterministicAlgorithm Note → RandomizedAlgorithm Note
  | .done a => .done a
  | .query x next => (set x).elim (.query x fun d => under set (next d)) fun d => under set (next d)
theorem run_under (set : BitString → Option Digest) (h : Hash) (A : DeterministicAlgorithm Note) : (under set A).run h = .pure (A.evaluate fun q => (set q).getD (h q)) := by
  induction A with
  | done a => rfl
  | query x _ ih => rw [under, DeterministicAlgorithm.evaluate]; cases set x <;> exact ih _
def simulator (S : StatefulSimulator Keys K X Pf) : StatefulSimulator Keys K (X × Bool) (Pf ⊕ Note) where
  State := S.State × K × List (X × Pf)
  start keys := S.start keys >>= fun y => pure (y.1, y.2, y.1, [])
  programmed s := S.programmed s.1
  simulateProof s y := if y.2 then S.simulateProof s.1 y.1 >>= fun r => pure (.inl r.1, r.2, s.2.1, s.2.2 ++ [(y.1, r.1)])
    else under (S.programmed s.1) (how s.2.1 s.2.2 y.1) >>= fun a => pure (.inr a, s)
end

/-- Lists with a condition at each place are put together place by place. -/
theorem together {α : Type} (c : ℕ) (ok : ℕ → α → Prop) : ∀ kept : List (ℕ × α), (kept.map (·.1)).Nodup →
    (∀ item ∈ kept, ∃ l : List α, (l.length ≤ c ∧ ∀ i, ∀ r ∈ l[i]?, ok i r) ∧ l[item.1]? = some item.2) →
    ∃ l : List α, (l.length ≤ c ∧ ∀ i, ∀ r ∈ l[i]?, ok i r) ∧ ∀ item ∈ kept, l[item.1]? = some item.2
  | [], _, _ => ⟨[], ⟨c.zero_le, by simp⟩, by simp⟩
  | (i, r) :: kept, apart, each => by
    obtain ⟨new, apart⟩ := List.nodup_cons.1 apart
    obtain ⟨l, ⟨a, b⟩, d⟩ := together c ok kept apart fun item m => each item (.tail _ m)
    obtain ⟨l', ⟨a', b'⟩, d'⟩ := each _ (.head _)
    have lt : i < l'.length := (List.getElem?_eq_some_iff.1 d').1
    have look (j : ℕ) : ((l ++ l'.drop l.length).set i r)[j]? = if i = j then some r else if j < l.length then l[j]? else l'[j]? := by
      rw [List.getElem?_set, List.getElem?_append, List.getElem?_drop]
      split
      · rw [if_pos (by simp; omega)]
      · split
        · rfl
        · congr 1; omega
    refine ⟨(l ++ l'.drop l.length).set i r, ⟨by simp; omega, fun j z m => ?_⟩, fun item m => ?_⟩
    · rw [Option.mem_def, look] at m
      split at m; · subst_vars; cases m; exact b' _ _ d'
      split at m; exacts [b _ _ m, b' _ _ m]
    · obtain rfl | m := List.mem_cons.1 m; · rw [look, if_pos rfl]
      have := d item m
      rw [look, if_neg fun (e : i = item.1) => new (List.mem_map.2 ⟨item, m, e.symm⟩), if_pos (List.getElem?_eq_some_iff.1 this).1, this]

theorem noBatch {P : HolographicProtocol} {h p key a b c d e f g x} : Check.at h (P.checkBatchString p key a b c d e f g []) ≠ some x := fun k => by
  obtain ⟨_, k⟩ := Iop.reading_whole k
  obtain ⟨_, k, -⟩ := Iop.reading_bind k
  simp at k
theorem rejected (P : HolographicProtocol) (h : Hash) (r : ProofRequest) :
    (∀ C C' (proof : P.Proof) opening, proof.strings.batch = [] → (decides (P.checkAll C C' r proof opening)).evaluate h = false) ∧
    ∀ p key cm cm' (proof : RequestProof), proof.batch = [] → (P.verifyRequest p key cm cm' r proof).evaluate h = false := by
  refine ⟨?_, fun p key cm cm' π e => ?_⟩
  · rintro C C' ⟨p, key, π⟩ o (e : π.batch = [])
    rw [decides_eq, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Option.eq_none_iff_forall_ne_some]
    intro _ k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, k, -⟩ := Iop.check_bind k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    exact noBatch (e ▸ k)
  · rw [HolographicProtocol.verifyRequest, decides_eq, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Option.eq_none_iff_forall_ne_some]
    intro _ k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, -, k⟩ := Iop.check_bind k
    obtain ⟨_, k, -⟩ := Iop.check_bind k
    exact noBatch (e ▸ k)

theorem _root_.Proved.refusedRequestsGetNoProof : delta% Statements.Goal.refusedRequestsGetNoProof := by
  refine ⟨⟨fun how S => simulator how S, fun P Keys K X Pf Note Z N how c small => ⟨fun pp x l y u => ?_, fun pp => ⟨?_, fun a b few => ⟨fun _ _ => bound_bind (n := 0) (few.1 _ _) fun _ => trivial, ?_⟩⟩,
    fun index S ζ M turns most zk => ?_⟩⟩, rejected, ?_⟩
  · exact ⟨decide _, decide_eq_true_iff, fun v e => Bool.eq_iff_iff.2 (e.trans decide_eq_true_iff.symm)⟩
  · rintro h keys _ _ _ ⟨n, k, session, rfl, v, seen, ⟨⟩⟩
    obtain ⟨below, e, w, m, key, -, -, _, -, -, shown, left, few⟩ := Layer.beneath session (fair _ (Z pp) (N pp) session.secrets keys _ fun _ u _ => u) (acts ..) v seen
    exact ⟨left, ⟨n, k, below, e, w, m, Prod.ext key shown⟩, shown ▸ few⟩
  · rintro keys ⟨x, c, m, s⟩ ⟨y, v⟩ u
    simp only [StatefulProver.testing]; split
    exacts [Proofs.Keys.bound_mono (bound_bind (n := 0) (few.2 ..) fun _ => trivial) (le_max_left ..), Proofs.Keys.bound_mono (bound_bind (n := 0) (small ..) fun _ => trivial) (le_max_right ..)]
  · let note pp a l y : Few c (Note pp) := ⟨how pp a l y, small ..⟩
    have first : StatefulProver.ZeroKnowledge index (fun pp => (Z pp).testing (N pp) fun a l y => .done (note pp a l y)) (fun pp => (layer _ (note pp)).simulator (S pp)) turns fun n k => ζ n (min k M) :=
      hides_behind id (fun pp => layer _ (note pp)) zk (min · M) (fun _ _ => le_rfl) fun pp x keys k =>
        ⟨x, _, _, fair (note pp) (Z pp) (N pp) x keys _ fun j u v => lt_min (lt_min (u.trans_le (min_le_left ..)) (v.trans_le (most pp))) v, fun h _ => acts (Z pp) (N pp) x keys (fun a l y => .done (note pp a l y)) _ h⟩
    refine hides_ofPlays (fun pp => pp) first id (c * ·) (fun _ _ => le_rfl) fun pp n k session keys =>
      ⟨⟨session.secrets, fun a => tree session.environment (session.verifier a) session.proofs { key := a }, fun a =>
        tree_fine session.fair _ n _ { key := a } _ (session.bounded a) session.few _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (session.few.trans (min_le_left ..))) _)⟩, fun h _ => ⟨?_, ?_⟩⟩
    · rw [run_real, Play.real, PMF.map_bind]
      refine congrArg _ (funext fun y => .trans (congrArg (InstanceVerifier.steps _ _ · _ _ _ _ _) ?_) (tree_seen (fun _ => h) _ _ _ _ _ _ _))
      funext ⟨x, a, m, s⟩ ⟨y, v⟩ u
      simp only [StatefulProver.testing]; split <;>
        simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.map_bind, PMF.pure_map, PMF.pure_bind] <;> rfl
    · rw [run_ideal, Play.ideal, PMF.map_bind]
      refine congrArg _ (funext fun y => .trans (congrArg (InstanceVerifier.steps _ _ · _ _ _ _ _) ?_)
        (tree_seen (State := (S pp).State × K pp × List (X pp × Pf pp)) (fun s q => ((S pp).programmed s.1 q).getD (h q)) _ _ _ _ _ _ _))
      funext s ⟨y, v⟩ u
      cases v <;> simp only [simulator, Layer.simulator, Bool.false_eq_true, if_false, if_true, Option.elim_none, Option.elim_some, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_under,
        PMF.map_bind, PMF.pure_map, PMF.pure_bind] <;> rfl
  intro pp IsValid H bound secrets x earlier p kept Z room apart each
  obtain ⟨⟨place, -, -, shape⟩, -⟩ := Proved.batchesFollowShapes pp
  let B := pp.shapes.shape (pp.iop.indexOf p)
  let P := pp.translated.iop
  let ok (i : ℕ) (r : ProofRequest) : Prop :=
    (let y := request (0 :: r.prompt) r.output
      if B.track = 1 then B.WellFormedFor y else B.WellFormedFor y → (place p).start (i + (y.text.length + B.question - 1) / 32) = i) ∧
    (P.WellFormed (0 :: r.prompt) r.output → pp.onTensors.WellFormed ⟨r.prompt, r.output, 0, 0⟩ (pp.shapes.longest (pp.iop.indexOf p))) ∧
    if P.WellFormed (0 :: r.prompt) r.output then IsValid (pp.translated.weights x.val.weights) (pp.translated.safeguard x.val.safeguard) r else r.score = 0
  have reads (l : List ProofRequest) : (P.Admitted p (l.map fun r => ⟨r.prompt, r.output, 0⟩) ∧ ∀ r ∈ l, if P.WellFormed (0 :: r.prompt) r.output then
      IsValid (pp.translated.weights x.val.weights) (pp.translated.safeguard x.val.safeguard) r else r.score = 0) ↔ l.length ≤ B.usableSlots ∧ ∀ i, ∀ r ∈ l[i]?, ok i r := by
    refine (and_congr_left' ((shape p).2 _)).trans ?_
    simp only [BatchLayout.Admits, List.length_map, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, fun i r m => ⟨b i r m, c r (List.mem_of_getElem? m), d r (List.mem_of_getElem? m)⟩⟩,
      fun ⟨a, b⟩ => ⟨⟨⟨a, ?_⟩, fun r m => let ⟨i, e⟩ := List.getElem?_of_mem m; (b i r e).2.1⟩, fun r m => let ⟨i, e⟩ := List.getElem?_of_mem m; (b i r e).2.2⟩⟩
    exact fun i r m => (b i r m).1
  obtain ⟨l, fine, has⟩ := together B.usableSlots ok kept apart fun item m =>
    let ⟨l, _, _, k⟩ := each item m; let ⟨a, b, c⟩ := k p _ rfl; ⟨l, (reads l).1 ⟨a, b⟩, (c item.1 item.2 (.head _)).1⟩
  refine ⟨l, room, nofun, ?_⟩
  rintro _ _ ⟨⟩
  exact ⟨((reads l).2 fine).1, ((reads l).2 fine).2, fun i r m => ⟨has _ m, let ⟨_, _, _, k⟩ := each _ m; ((k p _ rfl).2.2 i r (.head _)).2⟩⟩
end Proofs.Further.Testing
