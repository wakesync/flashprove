-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrder.lean: an argument whose provider first tries another key, and falls back to the key that was asked. A proof shows one bit: which of the two ran. -/
import KL.PathsWrap
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof Wraps
open scoped ENNReal Classical
variable {Key Model Safeguards Request : Type} (kept : Key → Model → Safeguards → Request → Bool)
/-- The same claims under the same keys. A proof also shows this bit. -/
def Relation.showing (R : Relation Key Model Safeguards Request Unit) : Relation Key Model Safeguards Request Bool := ⟨R.holds, R.takes, kept⟩
/-- **A try**, under the prover key that is tried: any steps, with coins and hashes. On a right request that the key takes it ends as the prover does, or is dropped, and the state is then that before it.
Which of the two is the shown bit: it follows the key asked, the secrets and the request alone, not coins, oracle or state. -/
structure Try (R : Relation Key Model Safeguards Request Bool) (A : Argument 256 Key Model Safeguards Request) where
  run : Key → Model → Safeguards → A.ProverKey → A.State → Request → OracleAlgorithm 256 (Option (A.Proof × A.State))
  ends : ∀ f key model safeguards proverKey state request, R.holds key model safeguards request → R.takes key request → (run key model safeguards proverKey state request).run f =
    if R.shown key model safeguards request then ((A.prove proverKey state request).run f).map some else .pure none
variable {kept} {R : Relation Key Model Safeguards Request Bool} {A : Argument 256 Key Model Safeguards Request} (T : Try R A) (tried : Key → Key)
/-- The prover runs to its end, and a test then keeps the proof or drops it. -/
def Try.inFull (test : Key → Model → Safeguards → Request → OracleAlgorithm 256 Bool) 
    (even : ∀ f key model safeguards request, R.holds key model safeguards request → R.takes key request → (test key model safeguards request).run f = .pure (R.shown key model safeguards request)) : Try R A where
  run key model safeguards proverKey state request := (A.prove proverKey state request).bind fun made => (test key model safeguards request).bind fun keep => .pure (if keep then some made else none)
  ends _ _ _ _ _ _ _ a b := by simp only [run_bind, even _ _ _ _ _ a b, PMF.pure_bind, OracleAlgorithm.run]; split; exacts [rfl, PMF.bind_const ..]
/-- The key that a proof with this bit is checked under. -/
def ranAt (key : Key) (bit : Bool) : Key := if bit then tried key else key
/-- What steps 5 and 7 get, read at the key that ran. -/
def atRan {Proofs Link Proof : Type} (x : Key × Proofs × Request × (Link ⊕ Option Link × Bool × Proof)) : Key × Proofs × Request × (Link ⊕ Option Link × Proof) :=
  (Sum.elim (fun _ => x.1) (ranAt tried x.1 ·.2.1) x.2.2.2, x.2.1, x.2.2.1, Sum.map id (Prod.map id (·.2)) x.2.2.2)
namespace Try
/-- **The argument.** Commit keys, commitments, openings and step 5 stay. Prover and verifier key hold those of the key asked (at false) and of the key tried (at true). -/
def argument : Argument 256 Key Model Safeguards Request :=
  { A with
    ProverKey := Key × (Bool → A.ProverKey)
    VerifierKey := Bool → A.VerifierKey
    Proof := Bool × A.Proof
    ModelState := Model × A.ModelState
    State := (Model × Safeguards) × A.State
    index := A.index.bind fun keys => .pure (keys.map fun keys => (keys.1, fun key => ((key, fun bit => (keys.2 (ranAt tried key bit)).1), fun bit => (keys.2 (ranAt tried key bit)).2)))
    commitModel := fun key model => (A.commitModel key model).bind fun out => .pure (out.1, out.2.1, model, out.2.2)
    commitSafeguards := fun key st safeguards => (A.commitSafeguards key st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, safeguards), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun key st request => (T.run key.1 st.1.1 st.1.2 (key.2 true) st.2 request).bind fun
      | some made => .pure ((true, made.1), st.1, made.2)
      | none => (A.prove (key.2 false) st.2 request).bind fun made => .pure ((false, made.1), st.1, made.2)
    verify := fun key cm cm' request proof => A.verify (key proof.1) cm cm' request proof.2 }
variable (L : Linking A)
def linking : Linking (T.argument tried) :=
  { L with
    renew := fun keys st => (L.renew keys st.2).bind fun out => .pure (out.1, out.2.1, st.1, out.2.2)
    verifyOn := fun key cm cm' link request proof => L.verifyOn (key proof.1) cm cm' link request proof.2 }
def keys (below : A.Keys) : (T.argument tried).Keys := (below.1, fun key => ((key, fun bit => (below.2 (ranAt tried key bit)).1), fun bit => (below.2 (ranAt tried key bit)).2))
variable {L} in
/-- **The simulator** proves under the key that the bit names. It makes no try. -/
def simulator (S : L.Simulator Unit) : (T.linking tried L).Simulator Bool :=
  { S with
    start := S.start.map (Option.map fun started => ((T.keys tried started.1.1, started.1.2), started.2))
    prove := fun st x bit => (S.prove st (ranAt tried x.1 bit, x.2) ()).map fun out => ((bit, out.1), out.2) }
end Try
def Named.inOrder (X : Named 256 Key Model Safeguards Request Unit) (T : Try R X.argument) (tried : Key → Key) : Named 256 Key Model Safeguards Request Bool :=
  ⟨T.argument tried, T.linking tried X.linking, ⟨X.extractor.model, X.extractor.safeguards⟩, T.simulator tried X.simulator⟩

/-! ## Proofs -/

namespace Try
section
variable {I I' X P P' : Type} (up : I → I') (back : X × P → X × P') (pick : X → X)
def down : AdvVerifier 256 X P' → AdvVerifier 256 X P
  | .halt => .halt
  | .query q k => .query q fun r => down (k r)
  | .sample m k => .sample m fun r => down (k r)
  | .request k => .request fun x π => down (k (back (x, π)).1 (back (x, π)).2)
def seen (v : View 256 I X P) : View 256 I' X P' := ⟨up v.ivk, v.sessions.map back, v.trace, v.coins⟩
theorem down_bound (U : AdvVerifier 256 X P') : ∀ t, U.QueryBound t → (down back U).QueryBound t := by
  induction U with
  | halt => exact fun _ _ => bound_halt _
  | query q k ih => exact fun | 0, h => h.elim | t + 1, h => fun r => ih r t (h r)
  | sample m k ih => exact fun t h => bound_sample.2 fun r => ih r t (bound_sample.1 h r)
  | request k ih => exact fun t h => bound_request.2 fun x π => ih _ _ t (bound_request.1 h ..)
variable {back pick} {W : World X P} {W' : World X P'} (ψ : W.State → W'.State) {Z : View 256 I' X P' → Option X} {Good : X → Prop}
theorem loop_down (good : ∀ v x, Z v = some x → Good x) (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
    (prove : ∀ x, Good x → (∀ π, (back (pick x, π)).1 = x) ∧ ∀ s, W'.prove (ψ s) x = (W.prove s (pick x)).map fun o => ((back (pick x, o.1)).2, ψ o.2)) (U : AdvVerifier 256 X P') : ∀ v s,
    let run := loop W (fun v => (Z (seen up back v)).map pick) (down back U) v s
    loop W' Z U (seen up back v) (ψ s) = run.map (seen up back) ∧ ∀ w ∈ run.support, w.ivk = v.ivk ∧ ∀ y ∈ w.sessions, y ∈ v.sessions ∨ ∃ x, Good x ∧ y.1 = pick x := by
  have stop (v : View 256 I X P) : PMF.pure (seen up back v) = (PMF.pure v).map (seen up back) ∧ ∀ w ∈ (PMF.pure v).support, w.ivk = v.ivk ∧ ∀ y ∈ w.sessions, y ∈ v.sessions ∨ ∃ x, Good x ∧ y.1 = pick x :=
    ⟨(PMF.pure_map ..).symm, fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, fun _ => .inl⟩⟩
  have both {γ} (p : PMF γ) {f : γ → PMF _} {g : γ → PMF (View 256 I X P)} {Q : _ → Prop} (h : ∀ a, f a = (g a).map (seen up back) ∧ ∀ w ∈ (g a).support, Q w) : p.bind f = (p.bind g).map (seen up back) ∧ ∀ w ∈ (p.bind g).support, Q w :=
    ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
  induction U with
  | halt => exact fun _ _ => stop _
  | query q k ih => intro v s; simp only [down, loop, answer, PMF.bind_map, Function.comp_def]; exact both _ fun o => ih o.1 { v with trace := v.trace ++ [(q, o.1)] } o.2
  | sample m k ih => intro v s; simp only [down, loop]; exact both _ fun o => ih o { v with coins := v.coins ++ [o.val] } s
  | request k ih =>
    intro v s; simp only [down, loop]
    obtain e | ⟨x, e⟩ := Option.eq_none_or_eq_some (Z (seen up back v)) <;> rw [e]; · exact stop _
    obtain ⟨a, b⟩ := prove x (good _ _ e)
    simp only [Option.map_some, b, a, PMF.bind_map, Function.comp_def]
    refine both _ fun o => ?_
    obtain ⟨c, d⟩ := ih x (back (pick x, o.1)).2 { v with sessions := v.sessions ++ [(pick x, o.1)] } o.2
    refine ⟨Eq.trans (congrArg (loop W' Z _ · _) ?_) c, fun w m => ⟨(d w m).1, fun y n => ((d w m).2 y n).elim (fun z => ?_) .inr⟩⟩
    · simp only [seen, List.map_append, List.map_singleton]; rw [show back (pick x, o.1) = (x, _) from Prod.ext (a _) rfl]
    · exact (List.mem_append.1 z).imp_right fun z => ⟨x, good _ _ e, congrArg Prod.fst (List.mem_singleton.1 z)⟩
end
variable (L : Linking A) (asked : Key → Key × Bool) (model : Model) (guard : Safeguards)
def up (start : L.argument.Keys × L.argument.Published) : (T.linking tried L).argument.Keys × (T.linking tried L).argument.Published := ((T.keys tried (downKeys L start.1)).withCommitKeys, start.2)
def back (y : (Key × Option Request) × L.argument.Proof) : (Key × Option Request) × (T.linking tried L).argument.Proof :=
  ((y.1.2.elim y.1.1 fun _ => (asked y.1.1).1, y.1.2), Sum.map id (Prod.map id ((asked y.1.1).2, ·)) y.2)
variable (R) in
def pick (x : Key × Option Request) : Key × Option Request := (x.2.elim x.1 fun r => ranAt tried x.1 (R.shown x.1 model guard r), x.2)
variable (R) in
def Good (x : Key × Option Request) : Prop := ∀ r ∈ x.2, (R.holds x.1 model guard r ∧ R.takes x.1 r) ∧ asked (ranAt tried x.1 (R.shown x.1 model guard r)) = (x.1, R.shown x.1 model guard r)
variable {T tried L asked model guard}
theorem withKeys_eq {α} (rest : (T.linking tried L).argument.Keys → OracleAlgorithm 256 α) : (T.linking tried L).argument.withKeys rest = A.withKeys fun keys => rest (T.keys tried keys).withCommitKeys :=
  (withKeys_linked ..).trans ((Proof.bind_assoc A.index _ _).trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl)))
theorem cheats {E : Extractor A} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} (h : CheatsAtMost A E (fun keys => judge (T.keys tried keys).withCommitKeys) Wrong ε) :
    CheatsAtMost (T.linking tried L).argument ((T.linking tried L).extractor ⟨E.model, E.safeguards⟩) judge Wrong ε := by
  intro a b St committer prover x y
  have e : (T.argument tried).index.withTrace = _ := withTrace_map A.index _
  rw [withKeysAndTrace_linked]; unfold Argument.withKeysAndTrace; rw [e, Proof.bind_assoc]
  refine le_of_eq_of_le (congrArg (Pr · _) (congrArg A.index.withTrace.bind (funext fun o => ?_))) (h a b St (fun keys => committer (T.keys tried keys).withCommitKeys) prover (fun _ => x _) y)
  rcases o with ⟨_ | keys, first⟩ <;> rfl
theorem accepts (keys : A.Keys) (cm cm' x) : L.argument.acceptsAll keys.withCommitKeys cm cm' (atRan tried x) = (T.linking tried L).argument.acceptsAll (T.keys tried keys).withCommitKeys cm cm' x := by
  obtain ⟨key, p, _ | r, _ | ⟨_ | _, _⟩⟩ := x <;> rfl
theorem claimed {Q : Relation Key Model Safeguards Request Unit} (stands : ∀ key model guard request, Q.holds (tried key) model guard request → Q.holds key model guard request) {C D P} (x : _ × C × _ × (D ⊕ _ × _ × P)) (right : Q.withLinks.holds (atRan tried x).1 model guard x.2.2.1) :
    Q.withLinks.holds x.1 model guard x.2.2.1 := fun r y => by obtain ⟨_, _, _, _ | ⟨_, _ | _, _⟩⟩ := x; exacts [right r y, right r y, stands _ _ _ _ (right r y)]
theorem returns {x} (good : Good R tried asked model guard x) (π) : (T.back tried L asked (pick R tried model guard x, π)).1 = x := by
  obtain ⟨_, _ | r⟩ := x; · rfl
  exact congrArg (·, _) (congrArg Prod.fst (good r rfl).2)
variable {V : (T.linking tried L).argument.Watcher} {Z : (T.linking tried L).argument.Environment} (good : ∀ v x, Z v = some x → Good R tried asked model guard x)
variable (asked model guard V Z)
def watcher : L.argument.Watcher := fun start => down (T.back tried L asked) (V (T.up tried L start))
def asker : L.argument.Environment := fun v => (Z (seen (T.up tried L) (T.back tried L asked) v)).map (pick R tried model guard)
variable {asked model guard V Z}
include good
theorem real_eq (f) : let run := (realExp L.argument model guard (watcher asked V) (asker asked model guard Z)).run f
    (realExp _ model guard V Z).run f = run.map (Option.map (seen (T.up tried L) (T.back tried L asked))) ∧
    ∀ w, some w ∈ run.support → (∃ keys : A.Keys, w.ivk.1 = keys.withCommitKeys) ∧ ∀ y ∈ w.sessions, ∃ x, Good R tried asked model guard x ∧ y.1 = pick R tried model guard x := by
  have k (keys : A.Keys) (p s) := loop_down (T.up tried L) (W := honest L.argument keys.withCommitKeys f) (W' := honest (T.linking tried L).argument (T.keys tried keys).withCommitKeys f) (back := T.back tried L asked) (pick := pick R tried model guard)
    (fun s => (s.1, (model, guard), s.2)) good (fun s q => (PMF.pure_map (fun o : _ × L.argument.State => (o.1, (o.2.1, (model, guard), o.2.2))) (f q, s)).symm) (fun x ok => ⟨returns ok, fun s => by
      obtain ⟨key, _ | r⟩ := x
      · simp only [honest, Linking.argument, linking, pick, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
      have e := (ok r rfl).2
      simp only [honest, Linking.argument, argument, pick, back, run_bind, T.ends _ _ _ _ _ _ _ (ok r rfl).1.1 (ok r rfl).1.2, Try.keys, Argument.Keys.withCommitKeys, Option.elim_some, e] at e ⊢
      cases R.shown key model guard r <;> simp only [OracleAlgorithm.run, run_bind, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_map, if_true, if_false, Bool.false_eq_true, Function.comp_def] <;> rfl⟩)
    (V ((T.keys tried keys).withCommitKeys, p)) ⟨(keys.withCommitKeys, p), [], [], []⟩ s
  simp only [realExp]; rw [withKeys_eq, withKeys_linked]
  simp only [Argument.withKeys, run_bind, PMF.map_bind]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain _ | keys := o; · exact (PMF.pure_map (Option.map _) none).symm
    simp only [bind, run_bind, real_loop, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    simp only [Linking.argument, argument, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    exact (congrArg (PMF.bind · _) (k keys ((a.1, a.2.1), b.1, b.2.1) (none, b.2.2)).1).trans (PMF.bind_map ..)
  · obtain ⟨_ | keys, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    simp only [bind, run_bind, real_loop, OracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨_, ⟨a, -, b, -, m⟩, ⟨⟩⟩ := m
    obtain ⟨u, v⟩ := (k keys ((a.1, a.2.1), b.1, b.2.1) b.2.2).2 w m
    exact ⟨⟨keys, congrArg Prod.fst u⟩, fun y n => (v y n).resolve_left nofun⟩
theorem ideal_eq (R' : Relation Key Model Safeguards Request Unit) (S : L.Simulator Unit) : idealExp R.withLinks _ (T.simulator tried S).linked model guard V Z =
    (idealExp R'.withLinks _ S.linked model guard (watcher asked V) (asker asked model guard Z)).map (Option.map (seen (T.up tried L) (T.back tried L asked))) := by
  let S' := (T.simulator tried S).linked
  have k (start s) := (loop_down (T.up tried L) (W := ⟨_, S.linked.answer, fun s x => S.linked.prove s x (R'.withLinks.shown x.1 model guard x.2)⟩) (W' := ⟨_, S'.answer, fun s x => S'.prove s x (R.withLinks.shown x.1 model guard x.2)⟩)
    (back := T.back tried L asked) (pick := pick R tried model guard) id good (fun s q => (PMF.map_id _).symm) (fun x ok => ⟨returns ok, fun s => by
      obtain ⟨key, _ | r⟩ := x
      · exact Eq.symm ((PMF.map_comp ..).trans rfl)
      have e := (ok r rfl).2
      simp only [S', Linking.Simulator.linked, simulator, Relation.withLinks, pick, back, Option.map_some, Option.elim_some, PMF.map_comp, e] at e ⊢; rfl⟩)
    (V (T.up tried L start)) ⟨start, [], [], []⟩ s).1
  simp only [idealExp, ideal_loop, PMF.map_bind]
  refine ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (Eq.trans (congrArg _ (funext fun o => ?_)) (PMF.bind_map ..).symm)
  obtain _ | a := o; · exact (PMF.pure_map (Option.map _) none).symm
  exact (congrArg (PMF.map some) (k (a.1.1.withCommitKeys, a.1.2) (none, a.2))).trans ((PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans rfl)))
end Try
open Try in
/-- **All four carry over**, at the same errors, if a claim under the tried key gives that under the key asked, and the provider below serves and hides what runs, which names the key asked and the bit. -/
theorem Named.inOrder_secure {X : Named 256 Key Model Safeguards Request Unit} {R R' : Relation Key Model Safeguards Request Unit} (T : Try (R.showing kept) X.argument) {tried} {N links turns α β ε ζ} (few : N ≤ turns) (secure : X.Secure R N links turns α β ε ζ)
    (complete : Completeness R'.withLinks X.linking.argument (renewing links N turns) α) (hidden : ZeroKnowledge R'.withLinks X.linking.argument (renewing links N turns) X.simulator.linked ζ)
    (stands : ∀ key model guard request, R.holds (tried key) model guard request → R.holds key model guard request) (asked : Key → Key × Bool)
    (runs : ∀ key model guard request, R.holds key model guard request → R.takes key request → let bit := kept key model guard request; let ran := ranAt tried key bit
      (R'.holds ran model guard request ∧ R'.takes ran request) ∧ asked ran = (key, bit)) : (X.inOrder T tried).Secure (R.showing kept) N links turns α β ε ζ := by
  obtain ⟨A, L, E, S⟩ := X
  have fair {m s Z} (k : Fair (R.showing kept).withLinks (T.linking tried L).argument (renewing links N turns) m s Z) :
      (∀ v x, Z v = some x → Good (R.showing kept) tried asked m s x) ∧ Fair R'.withLinks L.argument (renewing links N turns) m s (asker asked m s Z) := by
    refine ⟨fun v x e r y => ⟨⟨(k v x e).1 r y, (k v x e).2.1 r y⟩, (runs _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2⟩, fun v _ e => ?_⟩
    obtain ⟨⟨key, request⟩, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b, c⟩ := k _ _ u
    refine ⟨by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.1, by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.2, ?_⟩
    simp only [renewing, seen, Try.back, pick, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def] at c ⊢; exact c
  obtain ⟨a, b, c, d⟩ := secure.core.binding
  refine .of_linked few ⟨⟨fun m s => ?_, fun m s V Z k f => ?_⟩, ⟨cheats a, cheats b, cheats c, cheats d⟩, cheats ?_, fun m s t V Z k bound => ?_⟩
  · refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_) (secure.core.completeness.opens m s)
    simp only [openExp]; erw [withKeys_eq]
    simp only [Argument.withKeys, run_bind]; refine congrArg _ (funext fun | none => rfl | some _ => ?_)
    simp only [Named.inOrder, Linking.argument, Try.argument, bind, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  · obtain ⟨e, u⟩ := real_eq (V := V) (fair k).1 f
    refine le_trans ?_ (complete.serves m s (watcher asked V) _ (fair k).2 f)
    unfold PrCoins; erw [e, prob_map]; refine prob_on ?_
    rintro (_ | ⟨⟨_, p⟩, ss, tr, cs⟩) y ⟨v, ⟨⟩, bad⟩
    obtain ⟨⟨keys, rfl⟩, w⟩ := u _ y
    refine ⟨_, rfl, fun g => bad ⟨g.1, List.forall_mem_map.2 fun z n => ?_⟩⟩
    obtain ⟨⟨key, request⟩, ok, e⟩ := w z n; have yes := g.2 z n; obtain ⟨_, π⟩ := z; cases e
    obtain _ | r := request; · cases π <;> exact yes
    have e := (ok r rfl).2
    simp only [Try.back, Option.elim_some, e] at e yes ⊢
    obtain _ | ⟨_ | _, _⟩ := π <;> exact yes
  · exact cheats_map (A := A) (atRan tried) accepts (fun _ _ x bad ⟨w, u, g, v, right⟩ => bad ⟨w, u, g, v, claimed stands x right⟩) (cheats_of_linked L secure.linked.soundness :)
  · obtain ⟨near, once⟩ := hidden m s t (watcher asked V) _ (fair k).2 fun _ => down_bound _ _ _ (bound _)
    erw [ideal_eq (fair k).1 R' S]
    refine ⟨le_trans (iSup_le fun B => le_iSup_of_le (Option.map (seen (T.up tried L) (T.back tried L asked)) ⁻¹' B) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
    · have : Pr (realExp _ m s V Z) (fun _ => B) = Pr (realExp L.argument m s (watcher asked V) (asker asked m s Z)) fun _ => Option.map (seen (T.up tried L) (T.back tried L asked)) ⁻¹' B := MeasureTheory.lintegral_congr fun f => by
        unfold PrCoins; erw [(real_eq (V := V) (fair k).1 f).1, prob_map]; rfl
      simp only [this]; erw [prob_map]; rfl
    · erw [prob_map]; refine prob_mono _ ?_
      rintro (_ | w) ⟨v, ⟨⟩, bad⟩; exact ⟨w, rfl, bad⟩
namespace Named
variable {X : Named 256 Key Model Safeguards Request Unit} (T : Try R X.argument) (tried : Key → Key)
theorem inOrder_givesKeys (k : X.argument.GivesKeys) : (X.inOrder T tried).argument.GivesKeys := fun f =>
  (PrCoins_map ..).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (k f))
/-- **Keys and verifier** are those below: a verifier key holds two of them, and steps 5 and 7 run at the key that the bit names. -/
theorem inOrder_reads {f keys} (made : X.linking.argument.index.run f = .pure (some keys)) : let A := (X.inOrder T tried).linking.argument
    ∃ own : A.Keys, A.index.run f = .pure (some own) ∧ ∀ key bit ran, ranAt tried key bit = ran → (own.2 key).2.2 bit = (keys.2 ran).2.2 ∧
      ∀ cm cm' proofs request link proof, A.acceptsAll own cm cm' (key, proofs, request, .inr (link, bit, proof)) = X.linking.argument.acceptsAll keys cm cm' (ran, proofs, request, .inr (link, proof)) := by
  have e : (X.argument.index.run f).map (Option.map Argument.Keys.withCommitKeys) = .pure (some keys) := (run_bind ..).symm.trans made
  obtain ⟨_ | below, -, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl : some keys ∈ PMF.support _)
  refine ⟨(T.keys tried below).withCommitKeys, ?_, by rintro _ _ _ rfl; exact ⟨rfl, fun _ _ _ _ _ _ => (Try.accepts ..).symm⟩⟩
  have := congrArg (PMF.map (Option.map fun k => (T.keys tried (downKeys X.linking k)).withCommitKeys)) e
  erw [PMF.map_comp, PMF.pure_map] at this
  refine ((run_bind ..).trans ((congrArg (PMF.bind · _) (run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun o => ?_))))).trans this
  cases o <;> exact PMF.pure_bind ..
/-- A game whose judge reads no key of the indexer's carries over. -/
theorem inOrder_underSeals {Q : Relation Key Model Safeguards Request Unit} (stands : ∀ key model guard request, Q.holds (tried key) model guard request → Q.holds key model guard request) {Seals C D P : Type} {judge ε}
    (k : CheatsAtMost X.linking.argument (X.linking.extractor X.extractor) (Answer := Seals × Key × C × Option Request × (D ⊕ Option D × P)) (fun _ => judge) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.withLinks.holds x.2.1 w s x.2.2.2.1) ε) : let own := X.inOrder T tried
    CheatsAtMost own.linking.argument (own.linking.extractor own.extractor) (fun _ cm cm' (x : Seals × _) => judge cm cm' (x.1, atRan tried x.2)) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.withLinks.holds x.2.1 w s x.2.2.2.1) ε :=
  Try.cheats (cheats_map (A := X.argument) (Prod.map id (atRan tried)) (fun _ _ _ _ => rfl) (fun _ _ x bad ⟨w, u, g, v, right⟩ => bad ⟨w, u, g, v, Try.claimed stands x.2 right⟩) (cheats_of_linked X.linking k :))
end Named
end CommitAndProve.Preprocessing
