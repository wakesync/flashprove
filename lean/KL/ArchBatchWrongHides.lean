-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongHides.lean: zero knowledge of batches whose marked requests may be wrong. The simulator is told, for each marked request, whether it is served and the bits at its place. After KL/ArchBatchHides. -/
import KL.ArchBatchHides
noncomputable section
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing (Argument Linking Relation renewing)
open Keyed.Proof.Hides (Coupled Link)
open AsRun.Proof (slotTurns)
open scoped ENNReal Classical
/-- For each marked request in turn: whether it is served, and the bits at its place. -/
abbrev Heard : Type := List (Bool × ℕ)
def bitsAt (marked : List (Asked × ℕ)) (heard : Heard) (place : ℕ) : List ℕ := ((marked.zip heard).find? (·.1.2 = place)).elim [] fun one => [one.2.2]
theorem bitsAt_map {served : Asked × ℕ → Bool} (bits : ℕ → ℕ) : ∀ {marked m}, m ∈ marked → bitsAt marked (marked.map fun m => (served m, bits m.2)) m.2 = [bits m.2]
  | a :: l, m, mem => by
    by_cases e : a.2 = m.2
    · simp [bitsAt, e]
    · have := bitsAt_map (served := served) bits ((List.mem_cons.1 mem).resolve_left fun y => e (y ▸ rfl))
      simpa [bitsAt, e] using this
/-- What the service tells of this batch is what is heard. -/
def Hears {Mode : Type} (tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)) (mode : Mode) (batch : BatchOf Asked) (heard : Heard) : Prop :=
  ∃ (served : Asked × ℕ → Bool) (reports : List ℕ), tells ⟨mode, batch.map (Prod.map Asked.client id)⟩ = PMF.pure ((batch.marked.map served, batch.marked.map (·.2)), reports) ∧ (∀ m ∈ batch.marked, m.2 < reports.length) ∧
    heard = batch.marked.map fun m => (served m, reports.getD m.2 0)
variable {Mode Weights Safeguard Key : Type} (modes : Modes Mode Weights Safeguard ℕ) (part : Committed modes.Name Safeguard) (Fits : Mode → List Token → List Token → Prop) (provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode)
/-- **The simulator**: as directSimulator, but it tells that of the service what it hears. -/
def hearingSimulator (inner : BySlot Mode) (turns : ℕ) : ((directBatches modes part Fits provider key).linking (directLinks modes part Fits provider key)).Simulator Heard := let S := directSimulator modes part Fits provider key inner turns
  { State := inner.State × QueryLog × ℕ, start := S.start, answer := S.answer, renew := S.renew
    prove := fun (state, log, turn) (name, batch) heard => let marked := BatchOf.marked batch
      (inner.batch state (some (key name)) (marked.map (·.1.client)) (some (heard.map (·.1), marked.map (·.2)))).bind fun (file, package, state) =>
        (openEach (fun state place _ => inner.part state turn (some place) (some (bitsAt marked heard place))) marked state).map fun (bits, state) =>
          ((sharedOf ((file.bind (·.getLeft?)).elim CodeToy.Argument.noFiles (·.1)), bits.zipIdx.map fun one => (((package one.2).bind (·.2)).getD [], one.1)), state, log, turn + 1) }
variable {modes part Fits provider key} {R : Relation Key Weights Safeguard (BatchOf Asked) Heard}
abbrev bare (R : Relation Key Weights Safeguard (BatchOf Asked) Heard) : Relation Key Weights Safeguard (BatchOf Asked) Unit := ⟨R.holds, R.takes, fun _ _ _ _ => ()⟩
namespace Proof.Hides
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Simulator idealLoop realLoop Batching)
open Keyed.Proof.Hides (honestAt realLoop_run repeating repeating_experiment idealLoop_keeps run_ruled run_pure)
open Loop
variable {budget : LinkBudget} {turns : ℕ} {w : Weights} {s : Safeguard} {T : Service (slotTurns Mode)} {hash : Hash} {inner : BySlot Mode} {tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)}
/-- One simulated turn. -/
theorem heard_turn (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (state : inner.State) (later) (log : QueryLog) (count : later.length = now.length) (heard : BatchOf Asked → Heard) (told : ∀ batch ∈ x.2, Hears tells (key x.1) batch (heard batch)) :
    let D := reads modes part key
    Coupled (Loop.turn D (repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)) now.length x ((state, later), log))
      ((hearingSimulator modes part Fits provider key inner turns).linked.prove (last now, state, log, now.length) x (x.2.map heard))
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ let next := now ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = next.length ∧ b.2 = (last next, a.2.1.1, a.2.2, next.length) := by
  intro D γ f g same
  obtain ⟨name, _ | batch⟩ := x
  · simp only [D, Loop.turn, Loop.parts, reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, slotLeak, leakWithLinks, PMF.pure_map, Linking.Simulator.linked, hearingSimulator, directSimulator,
      bind, pure, Option.elim_none, Option.map_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => same _ _ ⟨⟨rfl, rfl⟩, by simp [count], ?_⟩)
    simp; exact congrArg (·, _) (last_link ..).symm
  · obtain ⟨served, reports, tell, long, own⟩ := told batch rfl
    let W := repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)
    have asks := parts_openEach (W := W) (fun σ => ((σ, later ++ [fun ask => some (cutTo ask reports)]), log)) (opens := fun state place _ => inner.part state now.length (some place) (some (bitsAt batch.marked (heard batch) place))) (number := now.length) batch.marked fun m mem b σ => by
      have e : bitsAt batch.marked (heard batch) m.2 = reports[m.2]?.toList := by rw [own, bitsAt_map (fun i => reports.getD i 0) mem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (long m mem)]; rfl
      simp only [W, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, ← count, List.getElem?_concat_length, cutTo, Option.elim_some, e, bind, pure]
      exact PMF.map_comp ..
    dsimp only at tell
    have step : W.batch ((state, later), log) ⟨some (key name), batch.map (Prod.map Asked.client id)⟩ = (inner.batch state (some (key name)) (batch.marked.map (·.1.client)) (some ((heard batch).map (·.1), batch.marked.map (·.2)))).map fun made =>
        ((some (key name), made.1, (batch.marked.map (·.1.client)).zipIdx.map fun m => (m.1, made.2.1 m.2)), ((made.2.2, later ++ [fun ask => some (cutTo ask reports)]), log)) := by
      simp only [W, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, slotLeak, leakWithLinks, tell, PMF.pure_map, bind, pure, PMF.pure_bind, Prod.map, corrupted_eq, Option.map_some, PMF.map_bind, own, List.map_map (l := batch.marked), Function.comp_def]
      rfl
    refine Eq.trans (b := (W.batch ((state, later), log) ⟨some (key name), batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) ?_
    simp only [step, Linking.Simulator.linked, hearingSimulator, directSimulator, Option.map_some, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun made => ?_))
    refine asks made.2.2 _ _ _ ?_
    rintro ⟨ps, _⟩ ⟨_, σ⟩ ⟨long, a, b'⟩; dsimp only at a b'; subst a b'
    refine same _ _ ⟨⟨long, congrArg (fun l => Sum.inr (_, _, l)) (owns_ideal ..).symm⟩, by simp [count], ?_⟩
    simp; exact congrArg (·, _) (last_batch ..).symm
variable (V : (linked modes part Fits provider key).Watcher) (Z : (linked modes part Fits provider key).Environment)
/-- The simulator never gives two answers to one query. -/
theorem heard_consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked modes part Fits provider key)
    (hearingSimulator modes part Fits provider key inner turns).linked w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (idealLoop_keeps (hearingSimulator modes part Fits provider key inner turns).linked _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request <;> rcases t with _ | t <;> obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    on_goal 4 => obtain ⟨_, -, inward⟩ := (PMF.mem_support_bind_iff ..).1 inward
    all_goals obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward; rfl
variable (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked modes part Fits provider key) (renewing budget.links budget.batches turns) w s Z)
include fair
theorem heard_eq (told : ∀ name batch, R.holds name w s batch → R.takes name batch → Hears tells (key name) batch (R.shown name w s batch)) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked modes part Fits provider key) (hearingSimulator modes part Fits provider key inner turns).linked w s V Z =
      ((repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns)).experiment (scheduler V Z) (watching V Z) turns).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment files state => loop_eq (A := linked modes part Fits provider key) (reads modes part key) Z (repeating (inner.perAsk.world (slotLeak (leakWithLinks tells)) turns))
    (hearingSimulator modes part Fits provider key inner turns).linked (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (last now, u.1.1, u.2, now.length)) (fewer (R := bare R) Z fair)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨count, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, Linking.Simulator.linked, hearingSimulator, directSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, count, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨count, rfl⟩
      exact heard_turn v.sessions x u later log count (R.shown x.1 w s) fun batch mem => told x.1 batch ((fair v x chosen).1 batch mem) ((fair v x chosen).2.1 batch mem))
    (rebuilt V Z) (V (opening modes part Fits provider key commitment files)) ⟨opening modes part Fits provider key commitment files, [], [], []⟩ { commitment, published := files } turns ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
theorem heard_near (X : ∀ hash, Mirrors provider budget w s T hash) {admits : Mode → List ClientRequest → Prop} {slots most t : ℕ}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits (key name) (batch.requests.map Asked.client) ∧ batch.length ≤ slots) ∧ Hears tells (key name) batch (R.shown name w s batch))
    {error} (few : turns * slots ≤ most) (le : t ≤ most) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk T (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, most, most⟩) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) w s V Z) fun _ => E)
      (fun E => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked modes part Fits provider key) (hearingSimulator modes part Fits provider key inner turns).linked w s V Z) E) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads modes part key).batch = some batch from mem)
      · rfl
      · exact (congrArg _ (members_eq request)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := slots) _ Z (fun v x chosen => ⟨fewer (R := bare R) Z fair v x chosen, by
      obtain ⟨name, _ | request⟩ := x; · exact Nat.zero_le _
      exact (asks_short request).trans (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (few.trans (Nat.le_add_right ..)), le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u)) ⁻¹' E)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked modes part Fits provider key) w s V Z) (fun _ => E) =
      Prob (T.world.experiment (scheduler V Z) (watching V Z) turns) ((fun u => some (rebuilt V Z u)) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (real_eq (R := bare R) V Z fair (X hash))).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, heard_eq V Z fair fun n b x y => (asked n b x y).2, repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.Hides
open _root_.KL.Keyed.InBatches.Proof.Hides in
/-- **Zero knowledge with links**, for any relation under which what is asked is admitted and told so, from any service that mirrors the provider. -/
theorem hearingHides {budget : LinkBudget} {turns slots most} {T : Weights → Safeguard → Service (slotTurns Mode)} (mirrors : ∀ w s hash, Mirrors provider budget w s (T w s) hash)
    {admits : Weights → Safeguard → Mode → List ClientRequest → Prop} (few : turns * slots ≤ most) {inner : BySlot Mode} {tells : Weights → Safeguard → VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s (key name) (batch.requests.map Asked.client) ∧ batch.length ≤ slots) ∧ Hears (tells w s) (key name) batch (R.shown name w s batch))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (T w s) (slotLeak (leakWithLinks (tells w s))) (Limits.withLinks ⟨admits w s, turns, most, most⟩) error) :
    CommitAndProve.Preprocessing.ZeroKnowledge R.withLinks ((directBatches modes part Fits provider key).linking (directLinks modes part Fits provider key)).argument
      (renewing budget.links budget.batches turns) (hearingSimulator modes part Fits provider key inner turns).linked fun queries => if queries ≤ most then error else 1 := by
  intro w s t V Z fair bound
  refine ⟨?_, heard_consistent V Z⟩
  by_cases le : t ≤ most
  · exact (heard_near V Z fair (mirrors w s) (asked w s) few le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge

end KL.Keyed.InBatches
