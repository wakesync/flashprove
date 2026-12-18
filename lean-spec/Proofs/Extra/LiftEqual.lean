-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualCosts
import Proofs.Extra.EqualRows
import Proofs.Extra.LiftEqualRuns
import Proofs.Goals.ExtraMasters
import Proofs.Pair.Given

open scoped Proofs.Conditions

/-! Specified providers of equality proofs are complete and hide, under any labels. -/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Equal
open Statements Proofs.Prover Proofs.Masters Proofs.Alone Proofs.Core.At Proofs.Under Proofs.Front HashCore.F128
open Proofs.Plans (tapesOf)
open Top (tapeOf)
section
variable {V : ParsedVerifierDescription} {X : KL.Klv.Scrolls} (E : SameWeightsProverDescription V X) (x : DomainSeparators)

def namesOf : KL.Names (spun E).Mode := ⟨x.proofLabel, x.proofLabel', x.label, x.label', fun _ => x.batchLabel 0⟩
def framesOf (g : Bool) : Bytes := bif g then (x.commitIndexLabels.map (·.2)).getD (MasterSound.papers E.sameWeights).guard.indexFrame else (x.commitIndexLabels.map (·.1)).getD (MasterSound.papers E.sameWeights).model.indexFrame
abbrev iopOf := E.sameWeights.iop.under x

theorem reformed : let S := (spun E).named (namesOf E x); let F := reformat E.sameWeights.parameters.weights x.label x.proofLabel (framesOf E x false)
    let F' := reformat E.sameWeights.parameters.safeguard x.label' x.proofLabel' (framesOf E x true)
    (Iop.Side F S (framesOf E x) false (modelPart S) (modelLink S) ∧ Iop.Side F' S (framesOf E x) true (guardPart S) (guardLink S)) ∧ (iopOf E x).weights = F.encoding ∧ (iopOf E x).safeguard = F'.encoding :=
  ⟨sides_named (kernel_ok (setup := V.rooms.setup 0) E.sameWeights.accepted).1 rfl (formed E) (namesOf E x) (framesOf E x) (MasterSound.weights_eq E.sameWeights _) (MasterSound.safeguard_eq E.sameWeights _),
    (congrArg (fun index => ({ (iopOf E x).weights with index } : Encoding _)) (frame_eq _ _ fun _ k => by
      obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨_, -, v⟩ := Option.map_eq_some_iff.1 u; exact v.symm)).trans (reformat_eq E.sameWeights.parameters.weights ..),
    (congrArg (fun index => ({ (iopOf E x).safeguard with index } : Encoding _)) (frame_eq _ _ fun _ k => by
      obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨_, -, v⟩ := Option.map_eq_some_iff.1 u; exact v.symm)).trans (reformat_eq E.sameWeights.parameters.safeguard ..)⟩

variable (h : Hash)
abbrev madeAt := (((spun E).named (namesOf E x)).makeOnce (framesOf E x)).evaluate (ruledHash h)
abbrev keysAt := (iopOf E x).commitKeys (ruledHash h)
abbrev kernelAt := stamped (namesOf E x) (madeAt E x h)

theorem sidesAt : Sides (iopOf E x) ((spun E).named (namesOf E x)) (ruledHash h) (madeAt E x h) := by
  obtain ⟨k, a, b⟩ := reformed E x
  exact sides_of (P := iopOf E x) (h := ruledHash h) (KL.Spun.formedOnceNamed _ (formed E)) k.1 k.2
    ⟨congrArg Encoding.indexer a, fun s => by rw [a]; exact s⟩ ⟨congrArg Encoding.indexer b, fun s => by rw [b]; exact s⟩ rfl

theorem sameAt : let U := kernelAt E x h
    ((iopOf E x).direct (keysAt E x h)).Matches () (FlashProve.Iop.Family.linked (T := U.kinds U.bareKinds id) U.strings U.spun ()) :=
  have m := (sidesAt E x h).matches
  let M := E.sameWeights.contents.meant (V.contents 0).schedules false (V.rooms.setup 0).meaning.Format ⊤
  have b : ((iopOf E x).direct (keysAt E x h)).BatchMatches () { (MasterSound.modes E.sameWeights M).batch () with configuration := x.batchLabel 0 } Iop.outcomeOf :=
    { MasterSound.batchMatches E.sameWeights M with noIndex := rfl, configuration := by show _ = x.batchLabel 0 ++ ([] ++ []) ++ []; simp }
  byKernel% (HolographicProtocol.Matches.mk (P := (iopOf E x).direct (keysAt E x h)) (p := ()) E.sameWeights.iop.randomString _ _ _ _ _ _ rfl rfl m.1.1 m.1.2 m.2.1 m.2.2 b)

variable {E} {T : Tables V} {weights : E.sameWeights.iop.Weights → V.iop.Weights} {σ : E.sameWeights.iop.Secrets → Arrays Scalar} {σ' : E.sameWeights.iop.Secrets → List Bytes → Arrays Scalar} {y : E.sameWeights.iop.Secrets} {g W z} (A : Stands E T (weights y.1, g) y.2.1 (σ y, σ' y) W z) (same : arrayOf (weights y.1).1 = arrayOf y.1.1)
include A same
set_option maxHeartbeats 2000000 in
theorem realizesAt : let U := kernelAt E x h
    Realizes (T := U.dressedTypes (plansOf E)) (((E.provers T weights σ σ').under x).direct (keysAt E x h)) y (fun _ => ()) (fun _ texts => texts = [E.text]) z
      (U.dressed (plansOf E) (W.named _) () (2 ^ 26)).toStrategies (U.dressed (plansOf E) (W.named _) () (2 ^ 26)).sample := by
  intro U
  have has g (a : (format E g).index.isSome) : ((spun E).named (namesOf E x)).hasIndex g := by
    cases g <;> obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 a <;> obtain ⟨_, k, -⟩ := Option.map_eq_some_iff.1 k <;> exact Option.isSome_of_eq_some (Option.filter_eq_some_iff.1 k).1
  have k := hands_at A (y := (namesOf E x).stamped ((spun E).tagsOf (madeAt E x h))) (keys := keysAt E x h) ((sidesAt E x h).pointed (g := false) (has false) _) ((sidesAt E x h).pointed (g := true) (has true) _)
  have e : pair E (weights y.1, g) y.2.1 = y := Prod.ext (Subtype.ext (funext₂ fun r c => (congrFun same _).trans (Setup.arrayOf_apply y.1.1 r c))) (Subtype.ext (funext₂ (Setup.arrayOf_apply y.2.1)))
  rw [e] at k
  have fits : Batch.SpunFits (P := (iopOf E x).direct (keysAt E x h)) U (2 ^ 26) fun _ => () := ⟨⟨()⟩, fun _ => sameAt E x h, fun _ => rfl, Batch.enough_page _⟩
  have hands : Batch.Hands (((E.provers T weights σ σ').under x).direct (keysAt E x h)) y U (plansOf E) (W.named _) z (2 ^ 26) tapesOf tapeOf :=
    ⟨k.begins, byKernel% k.sample, byKernel% k.sampleBatch, fun d s => ⟨byKernel% (k.model d s).1, byKernel% (k.model d s).2, byKernel% (k.model d s).3, byKernel% (k.model d s).4⟩,
      fun d s => ⟨byKernel% (k.guard d s).1, byKernel% (k.guard d s).2, byKernel% (k.guard d s).3, byKernel% (k.guard d s).4⟩⟩
  have := Batch.spun_dressed (Good := fun _ texts => texts = [E.text]) fits hands (fun drawn => byKernel% (batches A drawn)) ()
  exact this

attribute [local irreducible] drawSalts RandomTape.sample in
theorem passesAt {a τ} : let H := (E.provers T weights σ σ').under x; a ∈ (salted H.sampleTape 32 h).support → τ ∈ (salted (H.sampleBatchTape ()) 40 h).support →
    let r := (H.commitOutputs y a.1 none a.2 a.2).evaluate (ruledHash h); let made := ((iopOf E x).proveBatch () {} r [E.text] (H.onlineProver () y a.1 none τ.1 [E.text]) τ.2).evaluate (ruledHash h)
    ((iopOf E x).checkEquality () r.2.commitment r.1.commitment ⟨E.text.1, E.text.2, { publishedStrings none r with batch := made.1, slotString := (made.2 0).1 }, [(made.2 0).2]⟩).evaluate h = true := by
  intro H ma mτ
  let U := kernelAt E x h
  have k := accepted (T := U.dressedTypes (plansOf E)) (honest := U.dressed (plansOf E) (W.named _) () (2 ^ 26))
    (later := U.later (plansOf E) (W.named _) (E.joint.links E.sameWeights.joint.schedules.pair) () (2 ^ 26)) (sameAt E x h) (slots E) (realizesAt x h A same)
    (writes_named (setup := V.rooms.setup 0) E.sameWeights.accepted E.passes.1 A.meets A.valid (rfl : _ = plansOf E) _ _)
    ((A.admits _ _).2 (one_slot E).ge) (related E z.1) ma mτ
  obtain ⟨_, -, s⟩ := (realizesAt x h A same h).left ma
  have := lifted («H» := H) ((sidesAt E x h).pasting (fun _ => []) 0 []) (salted_full ma) s k
  exact (evaluate_checkEquality ..).trans (decide_eq_true ⟨rfl, this⟩)
end

variable {d : VerifierDescription} {e : SameWeightsDescription} {V : ParsedVerifierDescription} {E : SameWeightsVerifierDescription V} (x : DomainSeparators) (compared : Compared) (test : DeterministicAlgorithm Bool) (data : ProverDescription × KL.Klv.Scrolls)
local notation "I" => KeyedIOP.under (interp d e V E) x
local notation "Arg" => arg (I) ⊤ ⊤ sameWeightsRelation.IsValid compared test emptyRequest
local notation "Prov" => prov (I) ⊤ ⊤ sameWeightsRelation.IsValid compared test emptyRequest

theorem single {X} (own passes T weights σ σ') : Single («I» := I) emptyRequest ((SameWeightsProverDescription.provers (data := X) ⟨E, own, (.replicate 11 0, [0]), passes⟩ T weights σ σ').under x)
    fun ρ ρ' second => if second then ρ' second else ρ second := by
  refine ⟨rfl, fun _ => slots ⟨E, own, _, passes⟩, fun _ _ _ => trivial, fun _ => rfl, fun h => ?_, fun _ _ _ => rfl⟩
  have (x y : PMF RandomTape) : let z := x.bind fun a => y.bind fun b => PMF.pure fun g : Bool => if g then b else a
      (z.bind fun ρ => z.map fun ρ' b => if b then ρ' b else ρ b) = z := by
    simp +contextual only [PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, if_true, Bool.false_eq_true, if_false, PMF.bind_const]
  simp only [HonestProvers.under, SameWeightsProverDescription.provers, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure]
  exact this ..

theorem stands_at {held} (setup : ProverSetup V held) {X} (same : setup.description 0 = X) {F : SameWeightsProverDescription V X} {s matrix σ} (m : s ∈ held) (tied : F.sameWeights.Matches s.1 (arrayOf matrix)) :
    ∃ W z, Stands F setup.tables s matrix σ W z :=
  let plans : ProverSetup V {s} := { setup with areWitnesses := fun _ e => e ▸ setup.areWitnesses _ m }
  have := setup.faithful
  stands_of_own plans same tied

attribute [local irreducible] drawSalts RandomTape.sample salted HolographicProtocol.checkAll HolographicProtocol.checkEquality HolographicProtocol.proveBatch HonestProvers.commitOutputs in
set_option maxHeartbeats 1000000 in
theorem interp_complete (bits : E.parameters.bitsBound = 1) (secrets) : ∀ y ∈ (I).provers data secrets, (Prov y.1 y.2 secrets).Complete := by
  rintro _ ⟨_, ⟨held, setup, passes, weights, σ, σ', -, each, rfl⟩, rfl⟩
  refine (single x _ passes _ weights σ σ').complete () fun y m h p t mt τ mτ => ?_
  obtain ⟨⟨g, own⟩, same, tied⟩ := each y m
  let F : SameWeightsProverDescription V (setup.description 0) := ⟨E, data.2, (.replicate 11 0, [0]), passes⟩
  obtain ⟨W, z, A⟩ := stands_at setup rfl (F := F) (matrix := y.2.1) (σ := (σ y, σ' y)) own tied
  refine (checkAll_iff (P := iopOf F x) (fun _ => trivial) (slots F) fun s o i m b k => ?_).2 ⟨rfl, byKernel% (passesAt (E := F) x h A same mt mτ)⟩
  exact Nat.lt_one_iff.1 ((List.mem_range.1 (List.mem_of_find?_eq_some k)).trans_eq bits)

attribute [local irreducible] Near Plan.Plays Under in
set_option maxHeartbeats 1000000 in
theorem interp_hides : ∃ S, ∀ secrets, ∀ y ∈ (I).provers data secrets, ∀ N ≤ (KL.Bond.scrolls false (used d data.1 V 0) data.2).serves E.joint.schedules.pair,
    HidesAfter (Prov y.1 y.2 secrets).stateful S 1 (Arg).index N fun n m k => bound (n + m) (min k N) := by
  generalize described : used d data.1 V 0 = X
  by_cases some : ∃ _ : E.Passes X data.2 (.replicate 11 0, [0]), ∃ W₀, Meets (V.rooms.setup 0) E.contents false X data.2 W₀
  swap
  · refine ⟨⟨Unit, fun _ => pure (shows (I) default .empty, ()), fun _ _ => none, fun _ _ => pure (proofIn .empty [], ())⟩, ?_⟩
    rintro _ _ ⟨_, ⟨held, setup, passes, weights, σ, σ', same, each, rfl⟩, rfl⟩ _ _ _ _ _ session
    obtain ⟨⟨g, own⟩, -, tied⟩ := each _ session.secrets.2
    obtain rfl := (same 0).trans described
    exact (some ⟨passes, (stands_at setup rfl (F := ⟨E, data.2, _, passes⟩) (σ := 0) own tied).imp fun _ ⟨_, A⟩ => A.meets⟩).elim
  obtain ⟨passes, W₀, m₀⟩ := some
  let F : SameWeightsProverDescription V X := ⟨E, data.2, (.replicate 11 0, [0]), passes⟩
  let L := F.joint.links E.joint.schedules.pair
  refine ⟨Extra.Plain.simulator _ (plan (I) emptyRequest) () (sets (S := spun F) (namesOf F x) (plansOf F) W₀ () (framesOf F x) L), ?_⟩
  rintro secrets _ ⟨_, ⟨held, setup, _, weights, σ, σ', same, each, rfl⟩, rfl⟩ N few n m k session keys Q short made
  obtain rfl := (same 0).trans described
  let y : E.iop.Secrets := session.secrets.1
  obtain ⟨⟨g, own⟩, alike, tied⟩ := each y session.secrets.2
  obtain ⟨W, z, A⟩ := stands_at setup rfl (F := F) (matrix := y.2.1) (σ := (σ y, σ' y)) own tied
  have near := near_bond (setup := V.rooms.setup 0) E.accepted passes.1 A.meets A.valid (formed F) (rfl : _ = plansOf F) m₀ (one_slot F) ((min_le_right k N).trans few) (namesOf F x) (framesOf F x) L n (min k N) short
  have one := single (d := d) (e := e) x _ passes setup.tables weights σ σ'
  rw [Nat.cast_one, one_mul]
  refine Extra.Plain.hides () (plan (I) emptyRequest) session keys near le_rfl le_rfl le_rfl (fun _ _ _ _ => ?_) fun f => ?_
  · refine ⟨(A.admits _ _).2 (one_slot F).ge, rfl, rfl, congrArg PMF.pure (Prod.ext (Prod.ext (congrArg ([·]) (decide_eq_true (related F z.1))) rfl) ?_)⟩
    show List.map _ (List.range (spun F).slots) = _
    rw [one_slot]; exact congrArg ([·]) (A.verdict ..)
  replace made := made f
  generalize HashCore.ZK.ovr _ f = h at made ⊢
  let U := kernelAt F x h
  have scored : ((F.provers setup.tables weights σ σ').under x).scored y.1 [rq emptyRequest] = [F.text] := one.scored _
  have c := Alone.Plain.couples (P := iopOf F x) (H := (F.provers setup.tables weights σ σ').under x) (secrets := y) (μ := fun _ => ()) («T» := U.dressedTypes (plansOf F))
    (honest := U.dressed (plansOf F) (W.named _) () (2 ^ 26)) (fun _ _ _ => rfl) rfl ((sidesAt F x h).pasting (framesOf F x) 0 []) (realizesAt x h A alike) (limits := ⟨fun _ l => l = [rq emptyRequest], min k N, 0, 0⟩)
    (by rintro p _ rfl; exact ⟨scored, (slots F).ge, (slots F).ge, rfl, fun t m => by
      rw [scored, List.mem_singleton] at m; subst m; exact iff_of_true (related F z.1) trivial⟩)
  exact one.plays made rfl (byKernel% c)

theorem providers_complete (pp : ProverParams) (secrets) : ∀ provider ∈ pp.oldProviders secrets, provider.Complete := by
  obtain ⟨V, E, k, -⟩ := reads pp.toSameWeightsParameters
  rintro _ ⟨y, m, rfl⟩
  have : ∀ secrets, ∀ y ∈ pp.translatedComparison.provers pp.proverDescription secrets, (prov pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest y.1 y.2 secrets).Complete := by
    rw [k.comparison]; exact interp_complete _ _ _ _ k.bits
  exact this _ y m

open Proofs.Keys Proofs.Core.Honest in
theorem index_few (pp : Params) : (oldSameWeightsArgument pp).index.toRandomized.QueryBound (2 ^ 54) := by
  obtain ⟨V, E, k, -⟩ := reads pp
  have test : DB pp.allSeparatorsPass (2 ^ 13) Any := by
    show DB (checkSameWeightsSeparators ..) _ _
    unfold checkSameWeightsSeparators; dsimp only
    cases chosen _; · trivial
    rename_i b
    refine (db_of ((RandomizedAlgorithm.queryBound_toSrc ..).1 ?_)).mono (show 193 ≤ _ by norm_num) fun _ => id
    rw [DeterministicAlgorithm.toSrc_toRandomized, Option.elim_some, Picked.run_toSrc]
    exact FlashProve.Compiler.FewAlg.queryBound (FlashProve.Compiler.Counted.step (KL.Final.Proof.tie_few _) (fun _ _ => FlashProve.Compiler.Counted.step
      (KL.Bridge.Tie.onceTest_few (KL.Final.Once.Brought.briefOf b.plan false :)) (fun _ _ => FlashProve.Compiler.Counted.done trivial) le_rfl) (by omega) : FlashProve.Compiler.Counted.Few b.tieOnce 193 FlashProve.Compiler.Any)
  show (arg pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest).index.toRandomized.QueryBound _
  rw [k.comparison]
  let S := kernel (V.rooms.setup 0) E.contents false
  have yes := (kernel_ok (setup := V.rooms.setup 0) E.accepted).1
  have formed : S.FormedOnce := MasterSound.formed E _
  obtain ⟨-, calls, -⟩ := KL.Bond.Root.vouched (KL.Final.Proof.owed (V.rooms.setup 0)) E.accepted
  refine arg_few test rfl ?_ ⟨fun _ m => ?_, fun _ m => ?_⟩
  · have : S.asks + 2 * S.index.counts.sum ≤ _ := calls
    show S.index.pieces.length ≤ _
    rw [KL.Index.length_pieces]; omega
  all_goals obtain ⟨J, u, rfl⟩ := Option.map_eq_some_iff.1 m
  exacts [(light_side (Iop.side_model (frames := frames (V.rooms.setup 0) E.contents false) yes rfl formed (MasterSound.weights_eq E _)) J u :),
    (light_side (Iop.side_safe (frames := frames (V.rooms.setup 0) E.contents false) yes rfl formed (MasterSound.safeguard_eq E _)) J u :)]

theorem proofs_eq (pp : ProverParams) {V E} (k : Reads pp.description pp.sameWeights V E) :
    pp.proofs = (KL.Bond.scrolls false (used pp.description pp.proverDescription.1 V 0) pp.proverDescription.2).serves E.joint.schedules.pair := by
  have c : checkSameWeightsProver .. = _ := pp.proverPasses
  unfold checkSameWeightsProver at c
  rw [parsed_eq k.chose.is, k.parsed] at c
  rw [Option.bind_some, Option.bind_some, Option.ite_none_right_eq_some] at c
  rw [← Option.some.inj c.2, used]
  split <;> rfl

theorem index_new (pp : Params) : (sameWeightsArgument pp).index = (oldSameWeightsArgument pp).index >>= fun o => pure (o.map (Pair.upAt (M := ⊤) (C := ⊤) (V := sameWeightsRelation.IsValid) (flashProveSameWeightsTranslator.translate pp.description pp.sameWeights) pp.compared pp.jointSeparators (pure none) fun _ r => r = emptyRequest)) :=
  Pair.index_at («I» := flashProveSameWeightsTranslator.translate pp.description pp.sameWeights) (M := ⊤) (C := ⊤) (V := sameWeightsRelation.IsValid) (x := pp.jointSeparators) (test := pp.allSeparatorsPass) (S := fun _ r => r = emptyRequest) rfl
theorem new_index_few (pp : Params) : (sameWeightsArgument pp).index.toRandomized.QueryBound (2 ^ 54) := by
  rw [index_new, Pair.lift_map]
  exact (Games.queryBound_map ..).2 (index_few pp)
theorem to_old {pp : ProverParams} {secrets y} (m : y ∈ (flashProveSameWeightsTranslator.translate pp.description pp.sameWeights).provers pp.proverDescription secrets) :
    Pair.oldBy _ pp.compared pp.jointSeparators pp.allSeparatorsPass (fun _ r => r = emptyRequest) y.1 y.2 secrets ∈ pp.oldProviders secrets := ⟨_, ⟨y, m, rfl⟩, rfl⟩

theorem providers_hide : let A (pp : ProverParams) := sameWeightsArgument pp.toSameWeightsParameters
    ∃ simulator : ∀ pp, StatefulSimulator (A pp).Keys (A pp).Published ((A pp).KeyName × ProofRequest) (A pp).Proof,
      ∀ (ι : Type) (pp : ι → ProverParams) (provider : ∀ i, (A (pp i)).Provider), (∀ i, ∃ secrets, provider i ∈ (pp i).providers secrets) →
      StatefulProver.ZeroKnowledge (fun i => (A (pp i)).index) (provider · |>.stateful) (simulator <| pp ·) (fun i => min (pp i).proofs (2 ^ 15))
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1 := by
  have each (pp : ProverParams) : ∃ S, ∀ secrets, ∀ y ∈ pp.translatedComparison.provers pp.proverDescription secrets, ∀ N ≤ pp.proofs,
      HidesAfter (prov pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest y.1 y.2 secrets).stateful S 1
        (arg pp.translatedComparison ⊤ ⊤ sameWeightsRelation.IsValid pp.compared pp.allSeparatorsPass emptyRequest).index N fun n m k => bound (n + m) (min k N) := by
    obtain ⟨V, E, k, -⟩ := reads pp.toSameWeightsParameters
    rw [k.comparison, proofs_eq pp k]
    exact interp_hides ..
  choose S each using each
  refine ⟨fun pp => Pair.named id (fun _ => id) id (fun _ => S pp) (Pair.downAt _ pp.compared _ fun _ r => r = emptyRequest), fun ι pp provider specified => picked 1 (ε := fun n m k => bound (n + m) (min k (2 ^ 15))) (fun i => new_index_few _) (fun i => ?_) fun n m k => ?_⟩
  · obtain ⟨own, y, m, e⟩ := specified i
    rw [e]
    exact fun n u k session keys Q a b => (Pair.hides_at (S := fun _ r => r = emptyRequest) rfl (each (pp i) own _ ⟨y, m, rfl⟩ _ (min_le_left ..)) n u k session keys Q a b).mono (add_le_add (bound_mono (min_le_min le_rfl (min_le_right ..))) le_rfl)
  · split; swap; · exact .inl le_rfl
    exact .inr (bound_le (min_le_right ..) (by omega))

attribute [local irreducible] drawSalts withWorkFallback in
theorem _root_.Proved.sameWeightsProofsAreCompleteAndHide : delta% Statements.Goal.sameWeightsProofsAreCompleteAndHide := by
  refine ⟨fun pp => ⟨(exist pp).1, ?_, ?_⟩, providers_hide⟩
  · obtain ⟨secrets, ⟨_, _, ⟨y, m, -⟩, -⟩, all⟩ := (exist pp).2
    exact ⟨secrets, ⟨_, y, m, rfl⟩, all⟩
  rintro secrets _ ⟨y, m, rfl⟩
  refine ⟨Pair.few_at (S := fun _ r => r = emptyRequest) (test := pure true) (any_few pp secrets y m), Pair.complete_at (S := fun _ r => r = emptyRequest) rfl (providers_complete pp secrets _ (to_old m)),
    fun w x held => ⟨held_valid pp secrets _ (to_old m) w x held, fun h key key' named made C π state mz => ?_⟩⟩
  rw [index_new, DeterministicAlgorithm.evaluate_bind] at made
  obtain ⟨k, -, e⟩ := Option.map_eq_some_iff.1 made.symm
  obtain rfl : (pp.separators.commitKeys k.1).1 = key := congrArg (·.1.1) e
  obtain ⟨o, yes⟩ := opens_there pp secrets _ (to_old m) w x held h ((C, π), state) mz
  exact ⟨o, yes⟩

end Proofs.Extra.Equal
