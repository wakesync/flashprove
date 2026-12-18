-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongTries.lean: zero knowledge alone through tries, where the simulator is told the bit and what is told under the key that ran. After KL/KeyedInOrderByKey and ArchBatchTries. General steps. -/
import KL.ArchBatchWrongSteps
import KL.ArchBatchTries
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof
open Wraps (honest real_loop ideal_loop prob_on)
open scoped ENNReal Classical
variable {Key Model Safeguards Request Group U : Type}
/-- The bit, and the value under the key that ran. -/
def Relation.beside (R : Relation Key Model Safeguards Request Bool) (tried : Key → Key) (R' : Relation Key Model Safeguards Request U) : Relation Key Model Safeguards Request (Bool × U) :=
  ⟨R.holds, R.takes, fun key m g r => (R.shown key m g r, R'.shown (ranAt tried key (R.shown key m g r)) m g r)⟩
section
variable {R : Relation Key Model Safeguards Request Bool} {A : Argument 256 Key Model Safeguards Request} (T : Try R A) (tried : Key → Key) {L : LinkingByKey A Group}
def Try.telling (S : L.Simulator U) : (T.byKey tried L).Simulator (Bool × U) :=
  { S with
    start := S.start.map (Option.map fun started => ((T.keys tried started.1.1, started.1.2), started.2))
    prove := fun st x told => (S.prove st (ranAt tried x.1 told.1, x.2) told.2).map fun out => ((told.1, out.1), out.2) }
namespace Try.ByKey
variable {T tried} {group : Key → Group} {asked : Key → Key × Bool} {model : Model} {guard : Safeguards} (stays : ∀ key, group (tried key) = group key)
  {V : ((T.byKey tried L).argument group).Watcher} {Z : ((T.byKey tried L).argument group).Environment} (good : ∀ v x, Z v = some x → Good R tried asked model guard x)
include stays good
theorem ideal_told (R' : Relation Key Model Safeguards Request U) (S : L.Simulator U) : idealExp (R.beside tried R').withLinks _ ((T.telling tried S).linked group) model guard V Z =
    (idealExp R'.withLinks _ (S.linked group) model guard (watcher asked V) (asker asked model guard Z)).map (Option.map (seen (up T tried L group) (back T tried L group asked))) := by
  let S' := ((T.telling tried S).linked group)
  have k (start s) := (loop_down (up T tried L group) (W := ⟨_, (S.linked group).answer, fun s x => (S.linked group).prove s x (R'.withLinks.shown x.1 model guard x.2)⟩) (W' := ⟨_, S'.answer, fun s x => S'.prove s x ((R.beside tried R').withLinks.shown x.1 model guard x.2)⟩)
    (back := back T tried L group asked) (pick := pick R tried model guard) id good (fun s q => (PMF.map_id _).symm) (fun x ok => ⟨returns ok, fun s => by
      obtain ⟨key, _ | r⟩ := x
      · exact Eq.symm ((PMF.map_comp ..).trans rfl)
      have e := (ok r rfl).2
      simp only [S', LinkingByKey.Simulator.linked, telling, Relation.beside, ran_group stays, Relation.withLinks, pick, back, Option.map_some, Option.elim_some, PMF.map_comp, e] at e ⊢; rfl⟩)
    (V (up T tried L group start)) ⟨start, [], [], []⟩ s).1
  simp only [idealExp, ideal_loop, PMF.map_bind]
  refine ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (Eq.trans (congrArg _ (funext fun o => ?_)) (PMF.bind_map ..).symm)
  obtain _ | a := o; · exact (PMF.pure_map (Option.map _) none).symm
  exact (congrArg (PMF.map some) (k ((a.1.1.withGroups group), a.1.2) (fun _ => [], a.2))).trans ((PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans rfl)))
end Try.ByKey
open Try.ByKey in
open Try (seen down_bound pick Good claimed) in
theorem hidesThroughTries {tried} {group : Key → Group} {R' : Relation Key Model Safeguards Request U} {S : L.Simulator U} {N links : Group → ℕ} {turns ζ} (stays : ∀ key, group (tried key) = group key)
    (hidden : ZeroKnowledge R'.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (S.linked group) ζ) (asked : Key → Key × Bool) (back' : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key model guard request, R.holds key model guard request → R.takes key request → let bit := R.shown key model guard request; let ran := ranAt tried key bit
      (R'.holds ran model guard request ∧ R'.takes ran request) ∧ asked ran = (key, bit)) :
    ZeroKnowledge (R.beside tried R').withLinks ((T.byKey tried L).argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) ((T.telling tried S).linked group) ζ := by
  have fair {m s Z} (k : Fair (R.beside tried R').withLinks ((T.byKey tried L).argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s Z) :
      (∀ v x, Z v = some x → Good R tried asked m s x) ∧ Fair R'.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) m s (asker asked m s Z) := by
    refine ⟨fun v x e r y => ⟨⟨(k v x e).1 r y, (k v x e).2.1 r y⟩, (runs _ _ _ _ ((k v x e).1 r y) ((k v x e).2.1 r y)).2⟩, fun v _ e => ?_⟩
    obtain ⟨⟨key, request⟩, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b, c⟩ := k _ _ u
    refine ⟨by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.1, by rintro r ⟨⟩; exact (runs _ _ _ _ (a r rfl) (b r rfl)).1.2, ?_⟩
    have u (y : (Key × Option Request) × (L.argument group).Proof) : group (y.1.2.elim y.1.1 fun _ => (asked y.1.1).1) = group y.1.1 := by cases y.1.2; exacts [rfl, back' _]
    have w : group (request.elim key fun r => ranAt tried key (R.shown key m s r)) = group key := by cases request; exacts [rfl, ran_group stays ..]
    simp only [byGroup, List.filter_map, List.map_map, u, w, renewing, seen, Try.ByKey.back, pick, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def] at c ⊢; exact c
  intro m s t V Z k bound
  obtain ⟨near, once⟩ := hidden m s t (watcher asked V) _ (fair k).2 fun _ => down_bound _ _ _ (bound _)
  erw [ideal_told stays (fair k).1 R' S]
  refine ⟨le_trans (iSup_le fun B => le_iSup_of_le (Option.map (seen (up T tried L group) (back T tried L group asked)) ⁻¹' B) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
  · have : Pr (realExp _ m s V Z) (fun _ => B) = Pr (realExp (L.argument group) m s (watcher asked V) (asker asked m s Z)) fun _ => Option.map (seen (up T tried L group) (back T tried L group asked)) ⁻¹' B := MeasureTheory.lintegral_congr fun f => by
      unfold PrCoins; erw [(real_eq (V := V) stays (fair k).1 f).1, prob_map]
    simp only [this]; erw [prob_map]
  · erw [prob_map]; refine prob_mono _ ?_
    rintro (_ | w) ⟨v, ⟨⟩, bad⟩; exact ⟨w, rfl, bad⟩
end
namespace BatchedByKey
variable {X : BatchedByKey 256 Key Model Safeguards Request Unit Group} {R : Relation Key Model Safeguards (BatchOf Request) Bool} (T : X.batching.Try R) (tried : Key → Key)
def inOrderHearing (S : X.Hearing U) : (X.inOrder T tried).Hearing (Bool × U) := let S' := T.whole.telling tried S
  { State := S'.State, start := S'.start, answer := S'.answer, renew := S'.renew
    prove := fun st x told => (S.prove st (ranAt tried x.1 told.1, x.2) told.2).map fun out => (((told.1, out.1.1), out.1.2), out.2) }
/-- **A try isn't told the marks**, so it ends as it does where nothing is marked. -/
theorem inOrder_hides {Q : Relation Key Model Safeguards Request Unit} {room kept} (T : X.batching.Try (Q.inBatches room kept)) {tried} {group : Key → Group} {R' : Relation Key Model Safeguards (BatchOf Request) U} {S : X.Hearing U} {N links turns ζ}
    (steady : ∀ f, ∃ names, X.argument.index.run f = .pure (some names)) (stays : ∀ key, group (tried key) = group key) (k : X.Hides S R' group N links turns ζ) (asked : Key → Key × Bool) (back' : ∀ key, group (asked key).1 = group key)
    (runs : ∀ key model guard (batch : BatchOf Request), room key batch.requests → let bit := kept key model guard batch.requests; let ran := ranAt tried key bit
      (R'.holds ran model guard batch ∧ R'.takes ran batch) ∧ asked ran = (key, bit)) :
    (X.inOrder T tried).Hides (inOrderHearing T tried S) (Relation.beside ⟨fun _ _ _ _ => True, fun key batch => room key batch.requests, fun key m g batch => kept key m g batch.requests⟩ tried R') group N links turns ζ := by
  let R : Relation Key Model Safeguards (BatchOf Request) Bool := ⟨fun _ _ _ _ => True, fun key batch => room key batch.requests, fun key m g batch => kept key m g batch.requests⟩
  have plain (l : List Request) : BatchOf.requests (l.map (·, false)) = l ∧ BatchOf.marked (l.map (·, false)) = [] := by
    refine ⟨by simp [BatchOf.requests, Function.comp_def], ?_⟩
    simp only [BatchOf.marked, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m mem; obtain ⟨_, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx mem); simp [← e]
  let T' : X.batching.Try R := ⟨T.run, fun f key m g pk st batch _ t => by
    have := T.ends f key m g pk st (batch.requests.map (·, false)) (fun x y => by rw [(plain _).2] at y; cases y) (by simp only [Relation.inBatches, (plain _).1]; exact t)
    simp only [Relation.inBatches, (plain _).1] at this; exact this⟩
  have named f : ∃ names, ((X.named.inOrder T'.whole tried).linking.argument group).index.run f = .pure (some names) := let ⟨_, e⟩ := steady f
    ⟨_, by simp only [NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.argument, Try.argument, Batching.argument, run_bind, e, PMF.pure_bind, OracleAlgorithm.run]; rfl⟩
  refine ⟨Relays.zeroKnowledge (X := X.relays T' tried group) (S := (T'.whole.telling tried S).linked group) (fun f => (named f).imp fun _ => BatchedByKey.runs) ⟨fun _ => id, ?_, fun _ _ _ => (PMF.map_id _).symm, fun _ _ x shown => ?_⟩
    (hidesThroughTries T'.whole stays k.1 asked back' fun key m g batch _ t => runs key m g batch t), fun st _ _ _ _ e => congrArg (PMF.map _) (k.2 st _ _ _ _ e)⟩
  · exact Eq.symm ((congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)).trans (PMF.map_id _))
  · obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [relays, inOrder, NamedByKey.inOrder, BatchedByKey.named, LinkingByKey.Simulator.linked, inOrderHearing, Try.telling, PMF.map_comp] <;> rfl
end BatchedByKey
end CommitAndProve.Preprocessing
