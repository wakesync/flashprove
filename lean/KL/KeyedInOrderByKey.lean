-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderByKey.lean: KL/KeyedInOrder with links by key. -/
import KL.KeyedInOrder
import KL.KeyedGByKeyCore
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof
open Wraps (honest real_loop ideal_loop prob_on)
open scoped ENNReal Classical
variable {Key Model Safeguards Request Group : Type} {R : Relation Key Model Safeguards Request Bool} {A : Argument 256 Key Model Safeguards Request} (T : Try R A) (tried : Key → Key) (L : LinkingByKey A Group)
def Try.byKey : LinkingByKey (T.argument tried) Group :=
  { L with
    renew := fun keys group number st => (L.renew keys group number st.2).bind fun out => .pure (out.1, out.2.1, st.1, out.2.2)
    verifyOn := fun key cm cm' link request proof => L.verifyOn (key proof.1) cm cm' link request proof.2 }
variable {L} in
/-- **The simulator** proves under the key that the bit names. It makes no try. -/
def Try.simulatorByKey (S : L.Simulator Unit) : (T.byKey tried L).Simulator Bool :=
  { S with
    start := S.start.map (Option.map fun started => ((T.keys tried started.1.1, started.1.2), started.2))
    prove := fun st x bit => (S.prove st (ranAt tried x.1 bit, x.2) ()).map fun out => ((bit, out.1), out.2) }
def NamedByKey.inOrder (X : NamedByKey 256 Key Model Safeguards Request Unit Group) (T : Try R X.argument) (tried : Key → Key) : NamedByKey 256 Key Model Safeguards Request Bool Group :=
  ⟨T.argument tried, T.byKey tried X.linking, ⟨X.extractor.model, X.extractor.safeguards⟩, T.simulatorByKey tried X.simulator⟩

/-! ## Proofs -/

namespace Try.ByKey
variable (group : Key → Group) (asked : Key → Key × Bool) (model : Model) (guard : Safeguards)
def up (start : (L.argument group).Keys × (L.argument group).Published) : ((T.byKey tried L).argument group).Keys × ((T.byKey tried L).argument group).Published := (((T.keys tried (Proof.ByKey.downKeys group L start.1)).withGroups group), start.2)
def back (y : (Key × Option Request) × (L.argument group).Proof) : (Key × Option Request) × ((T.byKey tried L).argument group).Proof :=
  ((y.1.2.elim y.1.1 fun _ => (asked y.1.1).1, y.1.2), Sum.map id (Prod.map id ((asked y.1.1).2, ·)) y.2)
variable {T tried L group asked model guard} (stays : ∀ key, group (tried key) = group key)
include stays in
theorem ran_group (key bit) : group (ranAt tried key bit) = group key := by cases bit; exacts [rfl, stays _]
theorem keys_eq {α} (rest : ((T.byKey tried L).argument group).Keys → OracleAlgorithm 256 α) : ((T.byKey tried L).argument group).withKeys rest = A.withKeys fun keys => rest ((T.keys tried keys).withGroups group) :=
  (Proof.ByKey.withKeys_eq ..).trans ((Proof.bind_assoc A.index _ _).trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl)))
theorem cheats {E : Extractor A} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} (h : CheatsAtMost A E (fun keys => judge ((T.keys tried keys).withGroups group)) Wrong ε) :
    CheatsAtMost ((T.byKey tried L).argument group) ((T.byKey tried L).extractor group ⟨E.model, E.safeguards⟩) judge Wrong ε := by
  intro a b St committer prover x y
  have e : (T.argument tried).index.withTrace = _ := withTrace_map A.index _
  rw [Proof.ByKey.withKeysAndTrace_eq]; unfold Argument.withKeysAndTrace; rw [e, Proof.bind_assoc]
  refine le_of_eq_of_le (congrArg (Pr · _) (congrArg A.index.withTrace.bind (funext fun o => ?_))) (h a b St (fun keys => committer ((T.keys tried keys).withGroups group)) prover (fun _ => x _) y)
  rcases o with ⟨_ | keys, first⟩ <;> rfl
include stays in
theorem accepts (keys : A.Keys) (cm cm' x) : (L.argument group).acceptsAll (keys.withGroups group) cm cm' (atRan tried x) = ((T.byKey tried L).argument group).acceptsAll ((T.keys tried keys).withGroups group) cm cm' x := by
  obtain ⟨key, p, _ | r, _ | ⟨_ | _, _⟩⟩ := x <;> first | rfl | (simp only [Argument.acceptsAll, LinkingByKey.argument, atRan, Argument.Keys.withGroups, Sum.elim_inr, ran_group stays]; rfl)
theorem returns {x} (good : Good R tried asked model guard x) (π) : (back T tried L group asked (pick R tried model guard x, π)).1 = x := by
  obtain ⟨_, _ | r⟩ := x; · rfl
  exact congrArg (·, _) (congrArg Prod.fst (good r rfl).2)
variable {V : ((T.byKey tried L).argument group).Watcher} {Z : ((T.byKey tried L).argument group).Environment} (good : ∀ v x, Z v = some x → Good R tried asked model guard x)
variable (asked model guard V Z)
def watcher : (L.argument group).Watcher := fun start => down (back T tried L group asked) (V (up T tried L group start))
def asker : (L.argument group).Environment := fun v => (Z (seen (up T tried L group) (back T tried L group asked) v)).map (pick R tried model guard)
variable {asked model guard V Z}
include stays good
theorem real_eq (f) : let run := (realExp (L.argument group) model guard (watcher asked V) (asker asked model guard Z)).run f
    (realExp _ model guard V Z).run f = run.map (Option.map (seen (up T tried L group) (back T tried L group asked))) ∧
    ∀ w, some w ∈ run.support → (∃ keys : A.Keys, w.ivk.1 = (keys.withGroups group)) ∧ ∀ y ∈ w.sessions, ∃ x, Good R tried asked model guard x ∧ y.1 = pick R tried model guard x := by
  have k (keys : A.Keys) (p s) := loop_down (up T tried L group) (W := honest (L.argument group) (keys.withGroups group) f) (W' := honest ((T.byKey tried L).argument group) ((T.keys tried keys).withGroups group) f) (back := back T tried L group asked) (pick := pick R tried model guard)
    (fun s => (s.1, (model, guard), s.2)) good (fun s q => (PMF.pure_map (fun o : _ × (L.argument group).State => (o.1, (o.2.1, (model, guard), o.2.2))) (f q, s)).symm) (fun x ok => ⟨returns ok, fun s => by
      obtain ⟨key, _ | r⟩ := x
      · simp only [honest, LinkingByKey.argument, byKey, pick, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
      have e := (ok r rfl).2
      simp only [honest, LinkingByKey.argument, argument, pick, back, run_bind, T.ends _ _ _ _ _ _ _ (ok r rfl).1.1 (ok r rfl).1.2, Try.keys, Argument.Keys.withGroups, ran_group stays, Option.elim_some, e] at e ⊢
      cases R.shown key model guard r <;> simp only [OracleAlgorithm.run, run_bind, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_map, if_true, if_false, Bool.false_eq_true, Function.comp_def] <;> rfl⟩)
    (V (((T.keys tried keys).withGroups group), p)) ⟨((keys.withGroups group), p), [], [], []⟩ s
  simp only [realExp]; rw [keys_eq, Proof.ByKey.withKeys_eq]
  simp only [Argument.withKeys, run_bind, PMF.map_bind]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain _ | keys := o; · exact (PMF.pure_map (Option.map _) none).symm
    simp only [bind, run_bind, real_loop, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    simp only [LinkingByKey.argument, argument, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
    exact (congrArg (PMF.bind · _) (k keys ((a.1, a.2.1), b.1, b.2.1) (fun _ => [], b.2.2)).1).trans (PMF.bind_map ..)
  · obtain ⟨_ | keys, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    simp only [bind, run_bind, real_loop, OracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨_, ⟨a, -, b, -, m⟩, ⟨⟩⟩ := m
    obtain ⟨u, v⟩ := (k keys ((a.1, a.2.1), b.1, b.2.1) b.2.2).2 w m
    exact ⟨⟨keys, congrArg Prod.fst u⟩, fun y n => (v y n).resolve_left nofun⟩
theorem ideal_eq (R' : Relation Key Model Safeguards Request Unit) (S : L.Simulator Unit) : idealExp R.withLinks _ ((T.simulatorByKey tried S).linked group) model guard V Z =
    (idealExp R'.withLinks _ (S.linked group) model guard (watcher asked V) (asker asked model guard Z)).map (Option.map (seen (up T tried L group) (back T tried L group asked))) := by
  let S' := ((T.simulatorByKey tried S).linked group)
  have k (start s) := (loop_down (up T tried L group) (W := ⟨_, (S.linked group).answer, fun s x => (S.linked group).prove s x (R'.withLinks.shown x.1 model guard x.2)⟩) (W' := ⟨_, S'.answer, fun s x => S'.prove s x (R.withLinks.shown x.1 model guard x.2)⟩)
    (back := back T tried L group asked) (pick := pick R tried model guard) id good (fun s q => (PMF.map_id _).symm) (fun x ok => ⟨returns ok, fun s => by
      obtain ⟨key, _ | r⟩ := x
      · exact Eq.symm ((PMF.map_comp ..).trans rfl)
      have e := (ok r rfl).2
      simp only [S', LinkingByKey.Simulator.linked, simulatorByKey, ran_group stays, Relation.withLinks, pick, back, Option.map_some, Option.elim_some, PMF.map_comp, e] at e ⊢; rfl⟩)
    (V (up T tried L group start)) ⟨start, [], [], []⟩ s).1
  simp only [idealExp, ideal_loop, PMF.map_bind]
  refine ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (Eq.trans (congrArg _ (funext fun o => ?_)) (PMF.bind_map ..).symm)
  obtain _ | a := o; · exact (PMF.pure_map (Option.map _) none).symm
  exact (congrArg (PMF.map some) (k ((a.1.1.withGroups group), a.1.2) (fun _ => [], a.2))).trans ((PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans rfl)))
end Try.ByKey
open Try.ByKey in
open Try (seen down_bound pick Good claimed) in
/-- **All four carry over**, at the same errors, if a claim under the tried key gives that under the key asked, and the provider below serves and hides what runs, which names the key asked and the bit. A try stays in its group. -/
theorem NamedByKey.inOrder_secure {kept} {X : NamedByKey 256 Key Model Safeguards Request Unit Group} {group : Key → Group} {R R' : Relation Key Model Safeguards Request Unit} (T : Try (R.showing kept) X.argument) {tried} {N links turns α β ε ζ} (stays : ∀ key, group (tried key) = group key) (secure : X.Secure R group N links turns α β ε ζ)
    (complete : Completeness R'.withLinks (X.linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) α) (hidden : ZeroKnowledge R'.withLinks (X.linking.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (X.simulator.linked group) ζ)
    (stands : ∀ key model guard request, R.holds (tried key) model guard request → R.holds key model guard request) (asked : Key → Key × Bool) (inside : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key model guard request, R.holds key model guard request → R.takes key request → let bit := kept key model guard request; let ran := ranAt tried key bit
      (R'.holds ran model guard request ∧ R'.takes ran request) ∧ asked ran = (key, bit)) : (X.inOrder T tried).Secure (R.showing kept) group N links turns α β ε ζ := by
  obtain ⟨A, L, E, S⟩ := X
  have fair {m s Z} (k : Fair (R.showing kept).withLinks ((T.byKey tried L).argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s Z) :
      (∀ v x, Z v = some x → Good (R.showing kept) tried asked m s x) ∧ Fair R'.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s (asker asked m s Z) := by
    refine ⟨fun v x e r y => ⟨⟨(k v x e).1 r y, (k v x e).2.1 r y⟩, (runs _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2⟩, fun v _ e => ?_⟩
    obtain ⟨⟨key, request⟩, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b, c⟩ := k _ _ u
    refine ⟨by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.1, by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.2, ?_⟩
    have u (y : (Key × Option Request) × (L.argument group).Proof) : group (y.1.2.elim y.1.1 fun _ => (asked y.1.1).1) = group y.1.1 := by cases y.1.2; exacts [rfl, inside _]
    have w : group (request.elim key fun r => ranAt tried key ((R.showing kept).shown key m s r)) = group key := by cases request; exacts [rfl, ran_group stays ..]
    simp only [byGroup, List.filter_map, List.map_map, u, w, renewing, seen, Try.ByKey.back, pick, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def] at c ⊢; exact c
  obtain ⟨a, b, c, d⟩ := secure.core.binding
  refine .of_linked ⟨⟨fun m s => ?_, fun m s V Z k f => ?_⟩, ⟨cheats a, cheats b, cheats c, cheats d⟩, cheats ?_, fun m s t V Z k bound => ?_⟩
  · refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_) (secure.core.completeness.opens m s)
    simp only [openExp]; erw [keys_eq]
    simp only [Argument.withKeys, run_bind]; refine congrArg _ (funext fun | none => rfl | some _ => ?_)
    simp only [NamedByKey.inOrder, LinkingByKey.argument, Try.argument, bind, run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  · obtain ⟨e, u⟩ := real_eq (V := V) stays (fair k).1 f
    refine le_trans ?_ (complete.serves m s (watcher asked V) _ (fair k).2 f)
    unfold PrCoins; erw [e, prob_map]; refine prob_on ?_
    rintro (_ | ⟨⟨_, p⟩, ss, tr, cs⟩) y ⟨v, ⟨⟩, bad⟩
    obtain ⟨⟨keys, rfl⟩, w⟩ := u _ y
    refine ⟨_, rfl, fun g => bad ⟨g.1, List.forall_mem_map.2 fun z n => ?_⟩⟩
    obtain ⟨⟨key, request⟩, ok, e⟩ := w z n; have yes := g.2 z n; obtain ⟨_, π⟩ := z; cases e
    obtain _ | r := request; · cases π <;> exact yes
    have e := (ok r rfl).2
    simp only [Try.ByKey.back, Option.elim_some, e] at e yes ⊢
    obtain _ | ⟨_ | _, _⟩ := π; iterate 2 exact yes
    simp only [LinkingByKey.argument, Argument.Keys.withGroups, ran_group stays] at yes; exact yes
  · exact cheats_map (A := A) (atRan tried) (accepts stays) (fun _ _ x bad ⟨w, u, g, v, right⟩ => bad ⟨w, u, g, v, claimed stands x right⟩) ((Proof.ByKey.cheats_iff group L).1 secure.linked.soundness :)
  · obtain ⟨near, once⟩ := hidden m s t (watcher asked V) _ (fair k).2 fun _ => down_bound _ _ _ (bound _)
    erw [ideal_eq stays (fair k).1 R' S]
    refine ⟨le_trans (iSup_le fun B => le_iSup_of_le (Option.map (seen (up T tried L group) (back T tried L group asked)) ⁻¹' B) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
    · have : Pr (realExp _ m s V Z) (fun _ => B) = Pr (realExp (L.argument group) m s (watcher asked V) (asker asked m s Z)) fun _ => Option.map (seen (up T tried L group) (back T tried L group asked)) ⁻¹' B := MeasureTheory.lintegral_congr fun f => by
        unfold PrCoins; erw [(real_eq (V := V) stays (fair k).1 f).1, prob_map]; rfl
      simp only [this]; erw [prob_map]; rfl
    · erw [prob_map]; refine prob_mono _ ?_
      rintro (_ | w) ⟨v, ⟨⟩, bad⟩; exact ⟨w, rfl, bad⟩
namespace NamedByKey
variable {X : NamedByKey 256 Key Model Safeguards Request Unit Group} {group : Key → Group} (T : Try R X.argument) (tried : Key → Key)
theorem inOrder_givesKeys (k : X.argument.GivesKeys) : (X.inOrder T tried).argument.GivesKeys := fun f =>
  (PrCoins_map ..).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (k f))
/-- **Keys and verifier** are those below: a verifier key holds two of them, and steps 5 and 7 run at the key that the bit names. -/
theorem inOrder_reads (stays : ∀ key, group (tried key) = group key) {f keys} (made : (X.linking.argument group).index.run f = .pure (some keys)) : let A := (X.inOrder T tried).linking.argument group
    ∃ own : A.Keys, A.index.run f = .pure (some own) ∧ ∀ key bit ran, ranAt tried key bit = ran → (own.2 key).2.2 bit = (keys.2 ran).2.2 ∧
      ∀ cm cm' proofs request link proof, A.acceptsAll own cm cm' (key, proofs, request, .inr (link, bit, proof)) = (X.linking.argument group).acceptsAll keys cm cm' (ran, proofs, request, .inr (link, proof)) := by
  have e : (X.argument.index.run f).map (Option.map (Argument.Keys.withGroups group)) = .pure (some keys) := (run_bind ..).symm.trans made
  obtain ⟨_ | below, -, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl : some keys ∈ PMF.support _)
  refine ⟨((T.keys tried below).withGroups group), ?_, by rintro _ _ _ rfl; exact ⟨rfl, fun _ _ _ _ _ _ => (Try.ByKey.accepts stays ..).symm⟩⟩
  have := congrArg (PMF.map (Option.map fun k => ((T.keys tried (Proof.ByKey.downKeys group X.linking k)).withGroups group))) e
  erw [PMF.map_comp, PMF.pure_map] at this
  refine ((run_bind ..).trans ((congrArg (PMF.bind · _) (run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun o => ?_))))).trans this
  cases o <;> exact PMF.pure_bind ..
/-- A game whose judge reads no key of the indexer's carries over. -/
theorem inOrder_underSeals {Q : Relation Key Model Safeguards Request Unit} (stands : ∀ key model guard request, Q.holds (tried key) model guard request → Q.holds key model guard request) {Seals C D P : Type} {judge ε}
    (k : CheatsAtMost (X.linking.argument group) (X.linking.extractor group X.extractor) (Answer := Seals × Key × C × Option Request × (D ⊕ Option D × P)) (fun _ => judge) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.withLinks.holds x.2.1 w s x.2.2.2.1) ε) : let own := X.inOrder T tried
    CheatsAtMost (own.linking.argument group) (own.linking.extractor group own.extractor) (fun _ cm cm' (x : Seals × _) => judge cm cm' (x.1, atRan tried x.2)) (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', Q.withLinks.holds x.2.1 w s x.2.2.2.1) ε :=
  Try.ByKey.cheats (cheats_map (A := X.argument) (Prod.map id (atRan tried)) (fun _ _ _ _ => rfl) (fun _ _ x bad ⟨w, u, g, v, right⟩ => bad ⟨w, u, g, v, Try.claimed stands x.2 right⟩) ((Proof.ByKey.cheats_iff group X.linking).1 k :))
end NamedByKey
end CommitAndProve.Preprocessing
