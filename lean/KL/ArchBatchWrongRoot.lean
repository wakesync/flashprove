-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongRoot.lean: the simulators of KL/ArchBatchRoot, told what the marked clients hear, and their zero knowledge. After KL/ArchBatchRootHides and RootWrap. -/
import KL.ArchBatchWrongKits
import KL.ArchBatchRootHides
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Rooted.Hear
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm BatchOf)
open CommitAndProve.Preprocessing
open CommitAndProve.Preprocessing.Wrap (on)
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Root (Twinned noRoot noTwins)
local notation "Det" => DeterministicOracleAlgorithm
section
variable {K : Keyed.Kits} {R : K.Root} {Key : Type} (T : Steps R)
section
variable (P : R.Provider) (key : Key → K.Place)
def directSimulator (inner : R.BySlot) (count : ℕ) : ((directBatches T P key).linkingByKey (directLinks T P key)).Simulator Heard := let S := Kits.Hear.directSimulator P.kits key inner.without count
  { State := S.State
    start := (inner.start count).map fun (_, published, state) => let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
      let model kit := cut (headLength (K.modes kit).model) ((published.1 kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
      let root := R.laid published.2 fun kit => (one kit).names
      some (((((), ()), fun name => (Kits.zero key name, Kits.zero key name)), ((root.1, (model · |>.1)), root.2, (model · |>.2)), (noRoot, (safeguard · |>.1)), noTwins, (safeguard · |>.2)), state, [], 0)
    answer := S.answer
    prove := S.prove
    renew := S.renew }
end
section
variable (P : R.Provider) (X : K.Seals) (key : Key → X.Place) (index : Det (Key → Paths.Indexed X.Tag)) {rule : HashRule}
def sealedSimulator (S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Heard) :
    ((sealedBatches T P X key index rule).linkingByKey (sealedLinks T P X key index rule)).Simulator Heard where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((Kits.zero key name, made name), Kits.zero key name, (made name).tag, (made name).sealed)), files), made, (files.1.1.2, files.2.1.2), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, batch) told => (S.prove st ((name, (made name).tag), batch) told).bind fun out =>
    (on S.answer (Kits.pasted X (key name) (made name) heads out.1.1) out.2).map fun (shared, _, st) => ((shared, out.1.2), made, heads, st)
  renew := fun kit (made, heads, st) => (S.renew kit st).map fun out => (out.1, made, Seals.onLinkAt heads kit out.1.1, out.2)
end
variable {Y : K.Outers} (compare : Twinned Y) (P : R.Providers Y.Made) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
def aheadSimulator (inner : R.BySlot) (count : ℕ) : (aheadLinks T compare P key index).Simulator Heard :=
  (ahead T compare P key index).simulatorByKey Keyed.Kits.Root.checkLinkAt (sealedSimulator T _ Y.seals key index (directSimulator T _ _ inner count))
def ownSimulator (S : (aheadLinks T compare P key index).Simulator Heard) : ((ownBatches T compare P key index).linkingByKey (ownLinks T compare P key index)).Simulator Heard := let O := pins compare P key index
  { State := Published K × S.State
    start := S.start.map (Option.map fun a => ((O.keys a.1.1, O.published a.1.2), a.1.2, a.2))
    answer := fun st input => (S.answer st.2 input).map fun out => (out.1, st.1, out.2)
    prove := fun st x shown => (S.prove st.2 x shown).map fun out => (((O.brought x.1 st.1, out.1.1), out.1.2), st.1, out.2)
    renew := fun kit st => (S.renew kit st.2).map fun out => ((out.1, ()), st.1, out.2) }
theorem blind {inner count} : (ownSimulator T compare P key index (aheadSimulator T compare P key index inner count)).toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [ownSimulator, aheadSimulator, CommitKeys.simulatorByKey, sealedSimulator, directSimulator, Kits.Hear.directSimulator, e]
end
attribute [local irreducible] endRule
section
open Keyed.Proof.Hides (Coupled honestAt repeating run_ruled run_pure)
open Keyed.Proof.ByKit (Link linksOf linksOf_link linksOf_batch)
open Keyed.Proof.Dealing (low leak)
open KL.Keyed.InBatches.Proof.Hides (Sessions asksOf owns_real members_eq marked_eq parts_cut asks_short)
open KL.Keyed.InBatches.Kits.Proof.Hides (reads)
open KL.Keyed.InBatches.Loop (adversary replay bounded loop_eq)
open KL.Keyed.InBatches.Rooted.Proof.Hides (rooted opening rebuilt scheduler watching fewer turn_also)
section
variable {K : Keyed.Kits} {T : K.Root} {Key : Type} {key : Key → K.Place} {w : T.Rows} {s : K.Safeguards} {U : Steps T} {P : T.Provider}
variable {inner : T.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} (V : (directLinked U P key).Watcher) (Z : (directLinked U P key).Environment)
variable {R : Relation Key T.Rows K.Safeguards (BatchOf Asked) Heard} {most N : K.Kit → ℕ} {turns : ℕ}
theorem consistent : CommitAndProve.prob (idealExp R.withLinks (directLinked U P key) ((directSimulator U P key inner count).linked fun name => (key name).1) w s V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Keyed.Proof.Hides.idealLoop_keeps ((directSimulator U P key inner count).linked fun name => (key name).1) _ Z (fun log σ => σ.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, turn⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    rcases request with _ | request <;> rcases t with _ | t <;> obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    on_goal 4 => obtain ⟨_, -, inward⟩ := (PMF.mem_support_bind_iff ..).1 inward
    all_goals obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward; rfl
variable (fair : CommitAndProve.Preprocessing.Fair R.withLinks (directLinked U P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
include fair few
theorem ideal_eq (told : ∀ name batch, R.holds name w s batch → R.takes name batch → Hears (tells (key name).1) (key name).2 batch (R.shown name w s batch)) :
    idealExp R.withLinks (directLinked U P key) ((directSimulator U P key inner count).linked fun name => (key name).1) w s V Z =
      ((repeating (inner.perAsk.world (leak tells) count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment published state => loop_eq (A := directLinked U P key) (rooted T key) Z (repeating (inner.perAsk.world (leak tells) count))
    ((directSimulator U P key inner count).linked fun name => (key name).1) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (fun name => (key name).1) now, u.1.1, u.2, now.length)) (fewer (R := bare R) Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, directSimulator, Kits.Hear.directSimulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (reads key) (repeating (inner.without.perAsk.world (leak tells) count)) ..)).mpr ?_
      have := Kits.Hear.ideal_turn (P := P.kits) (inner := inner.without) (count := count) v.sessions x u later log long (R.shown x.1 w s) fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt V Z) (V (opening key U P published)) ⟨opening key U P published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
theorem near {S : Service T.slotFace} (image : ∀ hash, (realExp (directLinked U P key) w s V Z).run hash = ((S.world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop} {each asks parts t : ℕ} {error}
    (asked : ∀ name batch, R.holds name w s batch → R.takes name batch → (admits _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Hears (tells (key name).1) (key name).2 batch (R.shown name w s batch))
    (small : count * each ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner.perAsk S (leak tells) (Limits.all (fun kit move requests => move.elim (requests = []) (admits kit · requests)) count asks parts) error) :
    CommitAndProve.SD (fun E => CommitAndProve.Pr (realExp (directLinked U P key) w s V Z) fun _ => E)
      (fun E => CommitAndProve.prob (idealExp R.withLinks (directLinked U P key) ((directSimulator U P key inner count).linked fun name => (key name).1) w s V Z) E) ≤ error := by
  let F := rebuilt V Z
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map (rooted T key).batch = some batch from mem)
      · rfl
      · exact (congrArg (admits _ _) (members_eq ..)).mpr (asked name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := each) _ Z (fun v x chosen => ⟨fewer (R := bare R) Z fair few v x chosen, by
      obtain ⟨name, _ | batch⟩ := x; · exact Nat.zero_le _
      exact (asks_short batch).trans (asked name batch ((fair _ _ chosen).1 batch rfl) ((fair _ _ chosen).2.1 batch rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) le (small.trans le_self_add), le_rfl⟩
  refine iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (F u)) ⁻¹' E)).trans near)
  have same : CommitAndProve.Pr (realExp (directLinked U P key) w s V Z) (fun _ => E) = Prob (S.world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (F u)) ⁻¹' E) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · E) (image hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [same, ideal_eq V Z fair few fun n b x y => (asked n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end
variable {K : Keyed.Kits} {T : K.Root} {Key : Type} {key : Key → K.Place} {R : Relation Key T.Rows K.Safeguards (BatchOf Asked) Heard} {links N : K.Kit → ℕ} {turns count most parts each : ℕ} {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
  {tells : T.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : T.BySlot} {error}
theorem hidesBy {U : Steps T} {P : T.Provider} {S : T.Rows → K.Safeguards → Service T.slotFace} (few : turns ≤ count ∧ count * each ≤ parts)
    (image : ∀ w s V Z, CommitAndProve.Preprocessing.Fair R.withLinks (directLinked U P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (links kit) (N kit) turns) w s Z → ∀ hash,
      (realExp (directLinked U P key) w s V Z).run hash = (((S w s).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ Hears (tells w s (key name).1) (key name).2 batch (R.shown name w s batch))
    (hides : ∀ w s, ZeroKnowledgeBy inner.perAsk (S w s) (Keyed.Proof.Dealing.leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let kit name := (key name).1
    ZeroKnowledge R.withLinks (directLinked U P key) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((directSimulator U P key inner count).linked kit) fun queries => if queries ≤ most then error else 1 := by
  intro _ w s t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · exact (near V Z fair few.1 (image w s V Z fair) (asked w s) few.2 le bound (hides w s)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end
open Keyed.Proof.Sound Indexed.Proof
open Keyed.Kits.Seals.ByKit (heads heads_link)
open Keyed.Kits.Root.ByKit (kits)
open InBatches.Kits (budgetOf)
variable {K : Keyed.Kits} {R : K.Root} {Key : Type} {T : Steps R}
section
variable {X : K.Seals} {P : R.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)}
section
variable {rule : HashRule} {first each turns : ℕ} {links N : K.Kit → ℕ} (brief : Kits.Proof.Brief X index rule first each) {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Heard}
theorem carries : (Rooted.Proof.wraps T P key brief turns).Carries (toldWithTags X.Tag Q).withLinks Q.withLinks (budgetOf (fun name => (Kits.tagged X key name).1) turns links N) (budgetOf (fun name => (key name).1) turns links N) := by
  refine ⟨fun _ _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ _ r => by cases r <;> rfl, fun all served x serves => ?_⟩
  obtain ⟨_, request⟩ := x
  simp only [byGroup, renewing, List.filter_map, List.length_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, Prod.map_snd, Prod.map_fst, id] at serves ⊢
  exact ⟨serves, serves.1⟩
def simulates (brief : Kits.Proof.Brief X index plainly first each) (S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Heard) :
    (Rooted.Proof.wraps T P key brief turns).Simulates (S.linked _) ((sealedSimulator T P X key index S).linked _) where
  state made files st := (st.1, made, heads (kits files) fun kit => (st.1 kit).head?, st.2)
  start := by
    have k s := on_map (answer := S.answer) (answer' := (S.linked fun name => (Kits.tagged X key name).1).answer) (fun _ => [], ·) (fun _ _ => rfl) id index s
    simp only [id, bind_done] at k
    simp only [LinkingByKey.Simulator.linked, sealedSimulator, Rooted.Proof.wraps, plainly_eq, PMF.map_bind, PMF.bind_map, Function.comp_def] at k ⊢
    refine congrArg _ (funext fun | none => PMF.pure_map .. | some _ => ?_)
    simp only [Option.map_some, Option.elim_some, k, PMF.map_comp]; rfl
  answer _ _ _ _ := by simp only [LinkingByKey.Simulator.linked, sealedSimulator, PMF.map_comp]; rfl
  prove made files st x shown := by
    have (d : Det Shared) (own : List Own) (s l) := on_map (answer := S.answer) (answer' := (S.linked fun name => (Kits.tagged X key name).1).answer) (st.1, ·) (fun _ _ => rfl) (fun shared => (.inr (l, shared, own) : Link ⊕ (Option Link × Shared × List Own))) d s
    obtain ⟨name, _ | request⟩ := x <;> cases shown <;>
      simp only [LinkingByKey.Simulator.linked, sealedSimulator, Rooted.Proof.wraps, plainly_eq, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Wrap.on, PMF.pure_map] at this ⊢
    iterate 3 exact congrArg (PMF.map · _) (funext fun out => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (heads_link (kits files) st.1 _ out.1) rfl))))
    refine congrArg _ (funext fun o => ?_)
    erw [this, PMF.map_comp]; rfl
theorem ideal_same (rule rule') (S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Heard) (model guard V Z) :
    idealExp Q.withLinks (sealedLinked T X P key index rule) ((sealedSimulator T P X key index S).linked _) model guard V Z =
      idealExp Q.withLinks (sealedLinked T X P key index rule') ((sealedSimulator T P X key index S).linked _) model guard V Z := by
  simp only [idealExp, Wraps.ideal_loop]
  exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, s) => congrArg (PMF.map some) (congrArg (fun g => Wrap.loop ⟨_, _, g⟩ Z _ _ s) (funext₂ fun _ => fun | (_, none) => rfl | (_, some _) => rfl)))
end
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Heard} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
include short
attribute [local irreducible] realExp idealExp in
theorem sealedHides {S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Heard} {ζ}
    (below : ZeroKnowledge (toldWithTags X.Tag Q).withLinks (directLinked T P (Kits.tagged X key)) (budgetOf (fun name => (Kits.tagged X key name).1) turns links N) (S.linked _) ζ) :
    ZeroKnowledge Q.withLinks (sealedLinked T X P key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((sealedSimulator T P X key index S).linked _)
      fun queries => ζ (queries + turns * each + first) + 1 / 2 ^ 250 := by
  obtain ⟨brief, brief'⟩ := Kits.Proof.brief_of short
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := (Rooted.Proof.wraps T P key brief turns).zeroKnowledge (carries brief) (simulates brief S) below model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact ⟨InBatches.Proof.near_ruled (fun h e => Rooted.Proof.real_same brief brief' e.symm model guard V Z) near, once⟩
end
variable {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
section
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Heard}
theorem aheadHides {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
    (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {inner count ζ}
    (hidden : ZeroKnowledge (toldWithTags Y.Tag Q).withLinks (directLinked T (P.behind Y.make) (Kits.tagged Y.seals key)) (budgetOf (fun name => (Kits.tagged Y.seals key name).1) turns links N) ((directSimulator T _ _ inner count).linked _) ζ) :
    ZeroKnowledge Q.withLinks (aheadLinked T compare P key index) (budgetOf (fun name => (key name).1) turns links N) ((aheadSimulator T compare P key index inner count).linked _)
      fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 := by
  let O := ahead T compare P key index
  have brief : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + (K.last + 1) * m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + (K.last + 1) * m) Any :=
    FewAlg.bind makes (fun x _ => ⟨fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).1 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..),
      fun _ _ => FewAlg.bind makes (fun y _ => FewAlg.bind (Each.few fun kit => (pastes kit (x kit) (y kit)).2 ..) (fun _ _ => trivial) (by omega)) (Nat.le_add_right ..)⟩) le_rfl
  exact CommitKeys.ByKey.zeroKnowledge (O := O) (fun f => ⟨_, Rooted.Proof.below_run f⟩) brief (sealedHides (X := Y.seals) (key := key) short hidden)
end
def pinning (S : (aheadLinks T compare P key index).Simulator Heard) : (Rooted.Proof.relays T compare P key index).Simulates (S.linked _) ((ownSimulator T compare P key index S).linked _) where
  state p s := (fun g => (s.1 g).map (·, ()), p, s.2)
  start := by
    simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]; rfl
  prove _ s x shown := by
    obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]
    iterate 3 exact congrArg (PMF.map · _) (funext fun o => Prod.ext rfl (Prod.ext (by dsimp only [Function.comp]; exact Pins.ByKey.more ..) rfl))
    exact congrArg (PMF.map · _) (funext fun _ => Prod.ext (congrArg (fun l => Sum.inr (l, _)) List.head?_map) rfl)
variable {Q : Relation Key R.Rows K.Safeguards (Option (BatchOf Asked)) (Option Heard)} {budget : Budget Key (Option (BatchOf Asked))}
theorem ownHides {S ζ} (below : ZeroKnowledge Q (aheadLinked T compare P key index) budget (LinkingByKey.Simulator.linked _ S) ζ) : ZeroKnowledge Q (ownLinked T compare P key index) budget ((ownSimulator T compare P key index S).linked _) ζ :=
  Relays.zeroKnowledge (fun f => ⟨_, Rooted.Proof.runs f⟩) (pinning S) below
end KL.Keyed.InBatches.Rooted.Hear
