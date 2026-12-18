-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedLate.lean: KL/ArchBatchPickedAhead for the batches of KL/ArchBatchAnyLate, whose prover indexes for each batch. No line-up is named. After KL/PickedLater. -/
import KL.ArchBatchPickedAhead
import KL.ArchBatchAnyLate
import KL.PickedLater
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Late
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve (OracleAlgorithm BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open KL.Picked (Forged Falls Pays)
open KL.Keyed.InBatches.Late.Proof
variable {l : QueryLog} {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {key : Key → Mode} {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
open Indexed.Proof in
attribute [local irreducible] endRule realExp idealExp in
theorem hidesAt {X : Sealing (Indexed.paired modes place)} {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} (tag : Tag)
    (short : (∀ mode, FewAlg (X.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any)
    {S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit} {ζ} (below : HidesAt l (withTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) S.linked ζ) :
    HidesAt l R.withLinks (linkedBy X part Fits provider key endRule).argument (renewing links N turns) (simulator X part Fits provider key S).linked fun queries => ζ (queries + turns * (each + first)) + stuckAt l := by
  have brief := (Late.Proof.brief_of short).1
  intro model guard t V Z fair bound
  rw [Late.Proof.ideal_same endRule plainly]
  exact Under.ruled (fun h e => Late.Proof.real_same plainly endRule e.symm model guard V Z) (HidesAt.lazily (X := Late.Proof.lazily Fits provider key tag brief turns) (Late.Proof.carries brief) (Late.Proof.simulates brief S) below model guard t V Z fair bound)
variable (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop) (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode)
  (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) (inner : Trace 256 → BySlot M) (turns : ℕ)
/-- **Late.batched**, with the simulator of a service for each list of earlier queries. -/
def madeAfter : BatchedAfter 256 Key Weights Safeguard Asked Unit Unit := let X l := batched Y part Fits provider key model safeguard (inner l) turns
  .ofLinks (X []).linking (X []).batching (X []).extractor fun l => (X l).simulator
variable {Y part Fits provider key model safeguard inner turns}
theorem keysAfter : (madeAfter Y part Fits provider key model safeguard inner turns).argument.GivesKeys := CommitKeys.givesKeys fun _ => ⟨_, rfl⟩
theorem blindAfter : (madeAfter Y part Fits provider key model safeguard inner turns).Blind := fun l => blind (model := model) (safeguard := safeguard) (inner := inner l)
theorem apartAfter {n} (slotted : ∀ mode, Slotted (modes.at (place mode))) (few : ∀ mode sealed cs files kept, Few ((Y.inner.key mode sealed).batch cs files kept) n Any) (small : n ≤ 2 ^ 50) :
    (madeAfter Y part Fits provider key model safeguard inner turns).Apart Asked.Same (2 ^ 51) := by
  rintro vk cm cm' (_ | link) ⟨own, shared⟩ one other same unlike
  · exact (forged (Fits := Fits) slotted few small (vk, own.1) own.2 cm cm' shared same unlike).imp fun _ k hash a b => k hash (check_iff.1 (sure a)).2 (check_iff.1 (sure b)).2
  · exact (forged (Fits := Fits) slotted few small (vk, own.1) own.2 (cm.1, link.1) (cm'.1, link.2) shared same unlike).imp fun _ k hash a b => k hash (check_iff.1 (sure a)).2 (check_iff.1 (sure b)).2
variable {n m : ℕ} {takes : (Bool → Paths.Indexed Tag) → Check Unit} (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
include has honest
theorem hidesAfter (tag : Tag) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
    (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (Once.pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
    (short : (∀ mode, FewAlg (Y.inner.make mode) first Any) ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (short' : ∀ x mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h mode, Y.inner.Honest h ((Y.inner.make mode).evaluate h) mode) (opened : ∀ x, Opens (provider x))
    (below : ∀ x, Completeness (withTags Tag R).withLinks (heldLinked Y part Fits provider key place x).argument (renewing links N turns) 0) {all few most ε a} (brief : n ≤ all) (fits : few + (n + 2 * (n + m)) + turns * (each + first) ≤ most)
    (hidden : ∀ l, l.length ≤ few + 2 * all → let P := Once.serving Y part provider; HidesAt l (withTags Tag R).withLinks (directLinked modes part Fits P (tagged place key)).argument (renewing links N turns)
      (directSimulator modes part Fits P (tagged place key) (inner l) turns).linked fun q => if q ≤ most then a + stuckAt l else 1) (small : ∀ ρ, a + ρ + ρ + ρ ≤ ε + 3 * ρ) :
    (madeAfter Y part Fits provider key model safeguard inner turns).named.Hides R (fun _ => ()) (fun _ => N) (fun _ => links) turns all few ε 3 := by
  let O := atop Y part Fits provider key; let named := lateNames Y.inner part Fits (Once.serving Y part provider) key endRule
  have e l := CommitKeys.batched_named (late Y part Fits provider key) (batchesBy Y.inner part Fits (Once.serving Y part provider) key endRule) ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    (simulator Y.inner part Fits (Once.serving Y part provider) key (directSimulator modes part Fits _ (tagged place key) (inner l) turns))
  have light : FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
    FewAlg.bind once.1 (fun x _ => ⟨fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
  refine BatchedAfter.hides_ofLinks (Once.Coinless.more (Once.plainKeys (O := late Y part Fits provider key) (a := 0) (P := Any) ⟨trivial, fun _ => ⟨_, rfl⟩⟩ ((Once.Proof.ruled_bind ..).trans (by rw [once.2]; rfl)) (Indexed.Proof.few_map _ once.1)) (by omega))
    ((congrArg (fun X : Named .. => Completeness R.withLinks X.linking.argument (renewing links N turns) 0) (e [])).mpr (complete has honest tag (fun x => ⟨short.1, short' x⟩) indexed opened below)) fun l le => ?_
  refine (congrArg (fun X : Named .. => HidesAt l R.withLinks X.linking.argument (renewing links N turns) X.simulator.linked _) (e l)).mpr (HidesAt.upTo
    (CommitKeys.hidesAt (O := O) (fun f => ⟨named, rfl⟩) light (hidesAt tag short (hidden l le))) fun q u => ?_)
  rw [if_pos (by omega)]; exact small _
/-- Picked.fallsLate, with the score from the request. -/
theorem fallsAfter {Valid IsVerdict Admits X W W' most loud all} {Ok : Hash → Prop} {Bad Other Other'} {room shown} (pays : Pays (Indexed.reading endRule Y.make) loud all) (two : 2 ≤ most)
    (wrap : Commitment × Commitment → _ → Option X) (wins : ∀ h, Ok h → ∀ c log m, Y.Wrong takes part model safeguard Valid IsVerdict (endRule.on h) c log m → ∃ y ∈ wrap c m, Bad h [c.1, c.2] log y)
    (open₁ : _ → _ → Option W) (other : ∀ h, Ok h → ∀ c' log w r, let c := (modes.model.commit modes.randomString w r).evaluate (endRule.on h); model c log ≠ some w → ∃ y ∈ open₁ w r, Other h [c, c'] log y)
    (open₂ : _ → _ → Option W') (other' : ∀ h, Ok h → ∀ c log s r, let c' := (part.commit modes.randomString s r).evaluate (endRule.on h); safeguard c' log ≠ some s → ∃ y ∈ open₂ s r, Other' h [c, c'] log y) :
    KL.Picked.FallsByKey (madeAfter Y part Fits provider key model safeguard inner turns).named ((relation key Valid IsVerdict Admits).inBatches room shown) (fun _ => ()) most loud all Ok Bad Other Other' Bad := by
  let X := batched Y part Fits provider key model safeguard (inner []) turns; let key' (x : Key × ℕ) := (key x.1, x.2)
  have index := KL.Picked.index_madeLate (Y := Y) (Fits := Fits) (provider := provider) (key := key') (model := model) (safeguard := safeguard) fun _ => ⟨⟨Empty, .pure none, nofun, nofun⟩, nofun⟩
  obtain ⟨Held, step, keysOf, named, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := KL.Picked.fallsLate (Fits := Fits) (provider := provider) (key := key') (Admits := Admits) (S := fun _ => ⟨⟨Empty, .pure none, nofun, nofun⟩, nofun⟩) has honest pays two wrap wins open₁ other open₂ other'
  refine BatchedAfter.falls_inBatches (Sh := Unit) (Falls.ofLinks (A := X.argument) (S' := fun _ => ⟨⟨Empty, .pure none, nofun, nofun⟩, nofun⟩) ⟨Held, step, fun made => (keysOf made).map fun keys => (keys.1, fun name => (key name, key name)), ?_, pays, name, few,
    ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, e, ?_⟩, fun made cm cm' log x => f made cm cm' log ((x.1, x.2.2.1.elim 0 (·.score)), x.2.1, x.2.2.1.map Asked.request, x.2.2.2), ?_⟩)
  · refine Eq.trans ?_ ((congrArg (OracleAlgorithm.bind · fun o => .pure (Option.map _ o)) named).trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..))
    simp only [X, batched, CommitKeys.batched, KL.Picked.madeLate, CommitKeys.argument, argumentBy, Keyed.Late.argumentBy, late, Once.late, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
  all_goals intro hash ok made m keys n; obtain ⟨own, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m own u, kb hash ok made m own u, kc hash ok made m own u, ke hash ok made m own u, fun cm cm' log ⟨name, π, request, proof⟩ yes no => by
    have mem : some own ∈ ((step.bind fun made => .pure (keysOf made)).run hash).support := by rw [CommitAndProve.run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨made, m, (PMF.mem_support_pure_iff ..).2 u.symm⟩
    rw [← named] at mem; erw [index, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind] at mem
    obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff ..).1 mem)
    refine kf hash ok made m _ u cm cm' log _ ?_ fun ⟨w, i, s, j, right⟩ => no ⟨w, i, s, j, by rintro r ⟨⟩; exact right _ rfl⟩
    obtain _ | ⟨_ | _, _⟩ := proof <;> cases request <;> exact yes]
end KL.Keyed.InBatches.Late
