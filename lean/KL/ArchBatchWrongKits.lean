-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongKits.lean: the simulators of KL/ArchBatchKits and ArchBatchKitsKeys, told what the marked clients hear, and their zero knowledge. After KL/ArchBatchKitsHides, KitsWrap, KitsOwn, KitsKeysWrap and KitsKeysHides. -/
import KL.ArchBatchWrongSteps
import KL.ArchBatchKitsKeysHides
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm BatchOf)
open CommitAndProve.Preprocessing
open CommitAndProve.Preprocessing.Wrap (on)
open Keyed.Kits (Seals Outers)
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Keyed.Kits} {Key : Type}
namespace Hear
section
variable (provider : K.Provider) (key : Key → K.Place)
def directSimulator (inner : K.BySlot) (count : ℕ) : ((directBatches provider key).linkingByKey (directLinks provider key)).Simulator Heard where
  State := inner.State × QueryLog × ℕ
  start := (inner.start count).map fun (_, published, state) => let one kit := (published kit).2.headD CodeToy.Argument.noFiles
    let model kit := cut (headLength (K.modes kit).model) ((published kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
    some (((((), ()), fun name => (zero key name, zero key name)), ((model · |>.1), (model · |>.2)), (safeguard · |>.1), (safeguard · |>.2)), state, [], 0)
  answer := fun (state, log, turn) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turn)
  prove := fun (state, log, turn) (name, batch) heard => let marked := BatchOf.marked batch
    (inner.batch state ⟨(key name).1, some (key name).2⟩ (marked.map (·.1.client)) (some (heard.map (·.1), marked.map (·.2)))).bind fun (file, package, state) =>
      (openEach (fun state place _ => inner.part state turn (some place) (some (bitsAt marked heard place))) marked state).map fun (bits, state) =>
        ((sharedOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)), bits.zipIdx.map fun one => (((package one.2).bind (·.2)).getD [], one.1)), state, log, turn + 1)
  renew := fun kit (state, log, turn) => (inner.batch state ⟨kit, none⟩ [] none).map fun (file, _, state) => (linkOf (K.modes kit) (K.part kit) ((file.bind Sum.getRight?).getD []), state, log, turn + 1)
end
section
variable (X : K.Seals) (provider : K.Provider) (key : Key → X.Place) (index : Det (Key → Paths.Indexed X.Tag)) {rule : HashRule}
def sealedSimulator (S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Heard) :
    ((sealedBatches X provider key index rule).linkingByKey (sealedLinks X provider key index rule)).Simulator Heard where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((zero key name, made name), zero key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, batch) told => (S.prove st ((name, (made name).tag), batch) told).bind fun out =>
    (on S.answer (pasted X (key name) (made name) heads out.1.1) out.2).map fun (shared, _, st) => ((shared, out.1.2), made, heads, st)
  renew := fun kit (made, heads, st) => (S.renew kit st).map fun out => (out.1, made, Seals.onLinkAt heads kit out.1.1, out.2)
end
section
variable (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
def aheadSimulator (inner : K.BySlot) (count : ℕ) : (aheadLinks Y provider key index).Simulator Heard :=
  (ahead Y provider key index).simulatorByKey Y.checkLinkAt (sealedSimulator Y.seals _ key index (directSimulator _ _ inner count))
open KL.Keyed.Kits.Outers.Own in
def ownSimulator (S : (aheadLinks Y provider key index).Simulator Heard) : ((ownBatches Y provider key index).linkingByKey (ownLinks Y provider key index)).Simulator Heard where
  State := (Files K × Files K) × S.State
  start := S.start.map (Option.map fun ((below, (c, π), c', π'), st) => let files := (Outers.Own.joined (K := K) c π, Outers.Own.joined (K := K) c' π')
    ((keys Y provider (zero key) index below, ([(c 0).1], (some <| files.1 ·)), .ofFn fun master => (c' (K.keeper master)).1, (some <| files.2 ·)), files, st))
  answer := fun (files, st) input => (S.answer st input).map fun out => (out.1, files, out.2)
  prove := fun (files, st) x shown => (S.prove st x shown).map fun out => let kit := (key x.1).1; ((((files.1 kit, files.2 kit), out.1.1), out.1.2), files, out.2)
  renew := fun kit (files, st) => (S.renew kit st).map fun out => (out.1, files, out.2)
end
section
open Keyed.Proof.Hides (Coupled honestAt repeating run_ruled run_pure)
open Keyed.Proof.ByKit (Link linksOf own_more linksOf_link linksOf_batch)
open Keyed.Proof.Dealing (low low_update link_step part_step leak)
open KL.Keyed.InBatches.Proof.Hides (Sessions asksOf owns owns_real owns_ideal members_eq marked_eq corrupted_eq parts_cut parts_openEach asks_short)
open KL.Keyed.InBatches.Loop (adversary replay bounded loop_eq)
open KL.Keyed.InBatches.Kits.Proof.Hides (linked keys reads posted opening rebuilt scheduler watching fewer)
variable {key : Key → K.Place} {w : K.Model} {s : K.Safeguards} {P : K.Provider} {inner : K.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)}
theorem ideal_turn (now : Sessions Key) (x : Key × Option (BatchOf Asked)) (state : inner.State) (later) (log : QueryLog) (long : later.length = now.length) (heard : BatchOf Asked → Heard) (told : ∀ batch ∈ x.2, Hears (tells (key x.1).1) (key x.1).2 batch (heard batch)) :
    let D := reads key; let kit name := (key name).1
    Coupled (Loop.turn D (repeating (inner.perAsk.world (leak tells) count)) now.length x ((state, later), log))
      (((directSimulator P key inner count).linked kit).prove (linksOf kit now, state, log, now.length) x (x.2.map heard))
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof now x a.1.1 a.1.2) ∧ let next := now ++ ([(x, b.1)] : Sessions Key)
        a.2.1.2.length = next.length ∧ b.2 = (linksOf kit next, a.2.1.1, a.2.2, next.length) := by
  intro D kit γ f g same
  obtain ⟨name, _ | batch⟩ := x
  · simp only [D, Loop.turn, Loop.parts, reads, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, leak, slotLeak, leakOfAll, leakWithLinks, PMF.pure_map, LinkingByKey.Simulator.linked, directSimulator,
      bind, pure, Option.elim_none, Option.map_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => same _ _ ⟨⟨rfl, rfl⟩, by simp [long], ?_⟩)
    exact Prod.ext (linksOf_link kit now (name, none) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
  · obtain ⟨served, reports, tell, within, mine⟩ := told batch rfl
    let W := repeating (inner.perAsk.world (leak tells) count)
    have asks := parts_openEach (W := W) (fun σ => ((σ, later ++ [fun ask => some (cutTo ask reports)]), log)) (opens := fun state place _ => inner.part state now.length (some place) (some (bitsAt batch.marked (heard batch) place))) (number := now.length) batch.marked fun m mem b σ => by
      have e : bitsAt batch.marked (heard batch) m.2 = reports[m.2]?.toList := by rw [mine, bitsAt_map (fun i => reports.getD i 0) mem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (within m mem)]; rfl
      simp only [W, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, ← long, List.getElem?_concat_length, cutTo, Option.elim_some, e, bind, pure]
      exact PMF.map_comp ..
    dsimp only at tell
    have step : W.batch ((state, later), log) ⟨⟨kit name, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩ =
        (inner.batch state ⟨kit name, some (key name).2⟩ (batch.marked.map (·.1.client)) (some ((heard batch).map (·.1), batch.marked.map (·.2)))).map fun made =>
        ((⟨kit name, some (key name).2⟩, made.1, (batch.marked.map (·.1.client)).zipIdx.map fun m => (m.1, made.2.1 m.2)), ((made.2.2, later ++ [fun ask => some (cutTo ask reports)]), log)) := by
      simp only [W, kit, repeating, ServiceSimulator.world, ServiceSimulator.perAsk, leak, slotLeak, leakOfAll, leakWithLinks, tell, PMF.pure_map, bind, pure, PMF.pure_bind, Prod.map, corrupted_eq, Option.map_some, PMF.map_bind, mine, List.map_map (l := batch.marked), Function.comp_def]
      rfl
    refine Eq.trans (b := (W.batch ((state, later), log) ⟨⟨kit name, some (key name).2⟩, batch.map (Prod.map Asked.client id)⟩).bind fun made => (Loop.parts W now.length (asksOf batch.marked) made.2).bind fun ps => f ((made.1, ps.1), ps.2))
      ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))) ?_
    refine (congrArg (PMF.bind · _) step).trans ((PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun made => ?_)) (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun made => PMF.bind_map ..)))))))
    simp only [Function.comp_def]
    refine asks made.2.2 _ _ _ ?_
    rintro ⟨ps, τ⟩ ⟨q, σ⟩ ⟨few, a, b⟩
    dsimp only at a b; subst a b
    refine same _ _ ⟨⟨few, congrArg (fun l => Sum.inr (_, _, l)) (owns_ideal ..).symm⟩, by simp [long], ?_⟩
    exact Prod.ext (linksOf_batch kit now (name, some batch) _).symm (Prod.ext rfl (Prod.ext rfl (by simp)))
variable (V : (linked P key).Watcher) (Z : (linked P key).Environment) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard} {most N : K.Kit → ℕ} {turns : ℕ}
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Keyed.Proof.Hides.idealLoop_keeps ((directSimulator P key inner count).linked fun name => (key name).1) _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request <;> rcases t with _ | t <;> obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    on_goal 4 => obtain ⟨_, -, inward⟩ := (PMF.mem_support_bind_iff ..).1 inward
    all_goals obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward; rfl
variable (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
include fair few
theorem ideal_eq (told : ∀ name batch, R.holds name w s batch → R.takes name batch → Hears (tells (key name).1) (key name).2 batch (R.shown name w s batch)) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z =
      ((repeating (inner.perAsk.world (leak tells) count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment published state => loop_eq (A := linked P key) (reads key) Z (repeating (inner.perAsk.world (leak tells) count))
    ((directSimulator P key inner count).linked fun name => (key name).1) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (fun name => (key name).1) now, u.1.1, u.2, now.length)) (fewer (R := bare R) Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, directSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      exact ideal_turn v.sessions x u later log long (R.shown x.1 w s) fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
theorem near {T : Service K.slotFace} {real : CommitAndProve.OracleAlgorithm 256 (Option (linked P key).View)}
    (image : ∀ hash, real.run hash = ((T.world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} {each asks parts t : ℕ} {error}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Hears (tells (key name).1) (key name).2 batch (R.shown name w s batch))
    (small : count * each ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk T (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr real fun _ => E)
      (fun E => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((directSimulator P key inner count).linked fun name => (key name).1) w s V Z) E) ≤ error := by
  let F := rebuilt V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map (reads key).batch = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (members_eq ..)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := each) _ Z (fun v x chosen => ⟨fewer (R := bare R) Z fair few v x chosen, by
      obtain ⟨name, _ | batch⟩ := x; · exact Nat.zero_le _
      exact (asks_short batch).trans (asked name batch ((fair _ _ chosen).1 batch rfl) ((fair _ _ chosen).2.1 batch rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (small.trans le_self_add), le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' E)).trans near)
  have same : CommitAndProve.Pr real (fun _ => E) = Prob (T.world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (F u)) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (image hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [same, ideal_eq V Z fair few fun n b x y => (asked n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end
theorem directHides {K : Keyed.Kits} {X Key Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    (starts : ∀ i x, Keyed.Kits.Starts (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard} {links N : K.Kit → ℕ} {turns count most parts each : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count * each ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Hears (tells w s (key name).1) (key name).2 batch (R.shown name w s batch))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk ((Keyed.Kits.slotService first p budget draw outset w s).underRule endRule) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let P := Keyed.Kits.Provider.behind first fun x => .drawn (p · x); let kit name := (key name).1
    ZeroKnowledge R.withLinks (((directBatches P key).linkingByKey (directLinks P key)).argument kit) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((directSimulator P key inner count).linked kit)
      fun queries => if queries ≤ most then error else 1 := by
  intro P _ w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 (Proof.Hides.real_eq (R := bare R) V Z fair few.1 starts within (still w s)) (asked w s) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
section
open Keyed.Proof.Sound Indexed.Proof
open Keyed.Kits.Seals.ByKit (heads heads_link)
attribute [local irreducible] endRule
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)}
section
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Kits.Proof.Brief X index rule first each) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard}
theorem carries : (Kits.Proof.wraps provider key brief turns).Carries (toldWithTags X.Tag R).withLinks R.withLinks (budgetOf (fun name => (tagged X key name).1) turns links N) (budgetOf (fun name => (key name).1) turns links N) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ r => by cases r <;> rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Kits.Proof.Brief X index plainly first each) (S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Heard) :
    (Kits.Proof.wraps provider key brief turns).Simulates (S.linked _) ((sealedSimulator X provider key index S).linked _) where
  state made files st := (st.1, made, heads files fun kit => (st.1 kit).head?, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := (S.linked fun name => (tagged X key name).1).answer) (fun _ => [], ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [LinkingByKey.Simulator.linked, sealedSimulator, Kits.Proof.wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [LinkingByKey.Simulator.linked, sealedSimulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : Det Shared) (own : List Own) (s l) := on_map (answer := S.answer) (answer' := (S.linked fun name => (tagged X key name).1).answer) (st.1, ·) (fun _ _ => rfl) (fun shared => (.inr (l, shared, own) : Link ⊕ (Option Link × Shared × List Own))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [LinkingByKey.Simulator.linked, sealedSimulator, Kits.Proof.wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 exact congrArg (PMF.map · _) (funext fun out => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (heads_link files st.1 _ out.1) rfl))))
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem ideal_same (rule rule') (S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Heard) (model guard V Z) :
    idealExp R.withLinks (sealedLinked X provider key index rule) ((sealedSimulator X provider key index S).linked _) model guard V Z =
      idealExp R.withLinks (sealedLinked X provider key index rule') ((sealedSimulator X provider key index S).linked _) model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
end
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
include short
attribute [local irreducible] realExp idealExp in
theorem sealedHides {S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Heard} {ζ}
    (below : ZeroKnowledge (toldWithTags X.Tag R).withLinks (directLinked provider (tagged X key)) (budgetOf (fun name => (tagged X key name).1) turns links N) (S.linked _) ζ) :
    ZeroKnowledge R.withLinks (sealedLinked X provider key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((sealedSimulator X provider key index S).linked _)
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := Kits.Proof.brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (Kits.Proof.wraps provider key brief turns).zeroKnowledge (carries brief) (simulates brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨InBatches.Proof.near_ruled (fun h e => Kits.Proof.real_same brief brief' e.symm model guard V Z) near, once⟩
end
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
section
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard}
theorem aheadHides {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider (zero key) index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {inner count ζ} (hidden : ZeroKnowledge (toldWithTags Y.Tag R).withLinks (directLinked (Y.serving provider) (tagged Y.seals key)) (budgetOf (fun name => (tagged Y.seals key name).1) turns links N) ((directSimulator _ _ inner count).linked _) ζ) :
    ZeroKnowledge R.withLinks (aheadLinked Y provider key index) (budgetOf (fun name => (key name).1) turns links N) ((aheadSimulator Y provider key index inner count).linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 :=
  CommitKeys.ByKey.zeroKnowledge (O := ahead Y provider key index) (fun f => ⟨_, Kits.Proof.below_run f⟩) (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedHides (X := Y.seals) (key := key) short hidden)
end
def relaySimulates (S : (aheadLinks Y provider key index).Simulator Heard) : (Kits.Proof.relays Y provider key index).Simulates (S.linked _) ((ownSimulator Y provider key index S).linked _) where
  state p s := (s.1, (Outers.Own.joined (K := K) p.1.1 p.1.2, Outers.Own.joined (K := K) p.2.1 p.2.2), s.2)
  start := by
    simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]; rfl
  prove _ _ x shown := by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp] <;> rfl
variable {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Heard)} {budget : Budget Key (Option (BatchOf Asked))}
theorem ownHides {S : (aheadLinks Y provider key index).Simulator Heard} {ζ} (below : ZeroKnowledge R (aheadLinked Y provider key index) budget (S.linked _) ζ) :
    ZeroKnowledge R (ownLinked Y provider key index) budget ((ownSimulator Y provider key index S).linked _) ζ := Relays.zeroKnowledge (fun f => ⟨_, Kits.Proof.runs f⟩) (relaySimulates S) below
theorem blind {inner count} : (ownSimulator Y provider key index (aheadSimulator Y provider key index inner count)).toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [ownSimulator, aheadSimulator, CommitKeys.simulatorByKey, sealedSimulator, directSimulator, e]
end
end Hear
namespace Steps.Hear
open Keyed.Proof.Sound Indexed.Proof
attribute [local irreducible] endRule
variable (T : Steps K)
section
variable {P : K.Provider} {key : Key → K.Place}
def under (S : ((Kits.directBatches P key).linkingByKey (Kits.directLinks P key)).Simulator Heard) : ((T.directBatches P key).linkingByKey (T.directLinks P key)).Simulator Heard := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end
section
variable {X : K.Seals} {P : K.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)} {rule : HashRule}
def atop {rule'} (S : ((Kits.sealedBatches X P key index rule').linkingByKey (Kits.sealedLinks X P key index rule')).Simulator Heard) :
    ((T.sealedBatches X P key index rule).linkingByKey (T.sealedLinks X P key index rule)).Simulator Heard := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end
section
variable {T} {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
def back (S : (T.aheadLinks Y provider key index).Simulator Heard) : (Kits.aheadLinks Y provider key index).Simulator Heard := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
def onDigests (S : (T.aheadLinks Y provider key index).Simulator Heard) : ((T.ownBatches Y provider key index).linkingByKey (T.ownLinks Y provider key index)).Simulator Heard := let S := Kits.Hear.ownSimulator Y provider key index (back S)
  ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end
section
variable (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
def aheadSimulator (inner : K.BySlot) (count : ℕ) : (T.aheadLinks Y provider key index).Simulator Heard :=
  (T.ahead Y provider key index).simulatorByKey Y.checkLinkAt (atop T (Kits.Hear.sealedSimulator (rule := endRule) Y.seals _ key index (Kits.Hear.directSimulator _ _ inner count)))
end
variable {T}
section
variable {X : K.Seals} {provider : K.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)}
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Kits.Proof.Brief X index rule first each) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard}
theorem carries : (wraps T provider key brief turns).Carries (toldWithTags X.Tag R).withLinks R.withLinks (budgetOf (fun name => (tagged X key name).1) turns links N) (budgetOf (fun name => (key name).1) turns links N) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ r => by cases r <;> rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates {rule'} (brief : Kits.Proof.Brief X index plainly first each) (S : ((Kits.directBatches provider (tagged X key)).linkingByKey (Kits.directLinks provider (tagged X key))).Simulator Heard) :
    (wraps T provider key brief turns).Simulates ((under T S).linked _) ((atop T (Kits.Hear.sealedSimulator (rule := rule') X provider key index S)).linked _) :=
  let old := Kits.Hear.simulates (turns := turns) brief S
  ⟨old.state, old.start, old.answer, fun made files st x shown => by have := old.prove made files st x shown; obtain ⟨name, _ | _⟩ := x <;> cases shown <;> exact this⟩
theorem ideal_same (rule rule') {r} (S : ((Kits.sealedBatches X provider key index r).linkingByKey (Kits.sealedLinks X provider key index r)).Simulator Heard) (model guard V Z) :
    idealExp R.withLinks (sealedLinked T X provider key index rule) ((atop T S).linked _) model guard V Z = idealExp R.withLinks (sealedLinked T X provider key index rule') ((atop T S).linked _) model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
attribute [local irreducible] realExp idealExp in
theorem sealedHides (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any) {S : ((Kits.directBatches provider (tagged X key)).linkingByKey (Kits.directLinks provider (tagged X key))).Simulator Heard} {ζ}
    (below : ZeroKnowledge (toldWithTags X.Tag R).withLinks (directLinked T provider (tagged X key)) (budgetOf (fun name => (tagged X key name).1) turns links N) ((under T S).linked _) ζ) :
    ZeroKnowledge R.withLinks (sealedLinked T X provider key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((atop T (Kits.Hear.sealedSimulator (rule := endRule) X provider key index S)).linked _)
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := Kits.Proof.brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (wraps T provider key brief turns).zeroKnowledge (carries brief) (simulates (rule' := endRule) brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨InBatches.Proof.near_ruled (fun h e => real_same brief brief' e.symm model guard V Z) near, once⟩
end
variable {Y : K.Outers} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
def relaySimulates (S : (T.aheadLinks Y provider key index).Simulator Heard) : (relays T Y provider key index).Simulates (S.linked _) ((onDigests S).linked _) := let old := Kits.Hear.relaySimulates (back S)
  ⟨old.state, old.start, old.answer, fun p s x shown => by have := old.prove p s x shown; obtain ⟨_, _ | _⟩ := x <;> cases shown <;> exact this⟩
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {inner : K.BySlot} {count : ℕ}
theorem aheadHides {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard} {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (once : FewAlg Y.make n Any)
    (pastes : ∀ made, let O := Y.ahead provider (zero key) index; (∀ c π, FewAlg (O.pasteModel (Y.keysOf made).1 c π) m Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards (Y.keysOf made).2 c π) m Any)
    {ζ} (hidden : ZeroKnowledge (toldWithTags Y.Tag R).withLinks (directLinked T (Y.serving provider) (tagged Y.seals key)) (budgetOf (fun name => (tagged Y.seals key name).1) turns links N) ((under T (Kits.Hear.directSimulator _ _ inner count)).linked _) ζ) :
    ZeroKnowledge R.withLinks (aheadLinked T Y provider key index) (budgetOf (fun name => (key name).1) turns links N) ((aheadSimulator T Y provider key index inner count).linked _)
      fun q => ζ (q + (n + 2 * m) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 :=
  have steady f : ∃ names, (T.belowBatches Y provider key index).argument.index.run f = .pure (some names) := ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_reading ..)).trans (PMF.pure_bind ..))⟩
  CommitKeys.ByKey.zeroKnowledge (O := T.ahead Y provider key index) (check := Y.checkLinkAt) (M := (T.belowBatches Y provider key index).linkingByKey (T.sealedLinks Y.seals _ key index endRule)) steady
      (FewAlg.bind once (fun x _ => pastes x) le_rfl) (sealedHides (T := T) (X := Y.seals) (provider := Y.serving provider) (key := key) (index := index) short hidden)
theorem ownHides {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Heard)} {budget} {S : (T.aheadLinks Y provider key index).Simulator Heard} {ζ} (below : ZeroKnowledge R (aheadLinked T Y provider key index) budget (S.linked _) ζ) :
    ZeroKnowledge R (ownLinked T Y provider key index) budget ((onDigests S).linked _) ζ := Relays.zeroKnowledge (X := relays T Y provider key index) (fun f => ⟨_, runs (T := T) f⟩) (relaySimulates S) below
theorem blind : (onDigests (aheadSimulator T Y provider key index inner count)).toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [onDigests, back, Kits.Hear.ownSimulator, aheadSimulator, CommitKeys.simulatorByKey, atop, Kits.Hear.sealedSimulator, Kits.Hear.directSimulator, e]
end Steps.Hear
namespace Hear
variable {X Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {key : Key → K.Place} {plan : KeyPlan K.Turn}
theorem hidesFromKeys {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (P : K.Provider)
    (begun : ∀ i x, Keyed.Kits.Begun (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Heard} {links N : K.Kit → ℕ} {turns count most parts each : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count * each ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.BySlot} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Hears (tells w s (key name).1) (key name).2 batch (R.shown name w s batch))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (Keyed.Proof.FromKeys.derived first p budget draw outset plan w s) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let T := Steps.fromKeys first p plan; let kit name := (key name).1
    ZeroKnowledge R.withLinks (T.directLinked P key) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((Steps.Hear.under T (directSimulator P key inner count)).linked kit) fun queries => if queries ≤ most then error else 1 := by
  intro T kit w s t V Z fair bound
  have ideal : CommitAndProve.Preprocessing.idealExp R.withLinks (T.directLinked P key) ((Steps.Hear.under T (directSimulator P key inner count)).linked kit) w s V Z =
      CommitAndProve.Preprocessing.idealExp R.withLinks (Proof.Hides.linked P key) ((directSimulator P key inner count).linked kit) w s V Z := by
    simp only [CommitAndProve.Preprocessing.idealExp, CommitAndProve.Preprocessing.Wraps.ideal_loop]
    exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, σ) => congrArg (PMF.map some) (congrArg (fun g => CommitAndProve.Preprocessing.Wrap.loop ⟨_, _, g⟩ Z _ _ σ) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
  rw [ideal]
  refine ⟨?_, consistent (P := P) (key := key) V Z⟩
  by_cases le : t ≤ most
  · exact (near (P := P) (key := key) V Z fair few.1 (Proof.FromKeys.real_eq (R := bare R) V Z fair few.1 begun (still w s) within) (asked w s) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end Hear
end KL.Keyed.InBatches.Kits
