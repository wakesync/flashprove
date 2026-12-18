-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetKits.lean: zero knowledge of the single theorems for kits and for keys that share a commitment, with picks after queries, by simulators that ask the oracle and set answers. After KL/PickedKits. -/
import KL.PickedSetters
import KL.PickedSetWide
import KL.PickedKits
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function
open Given (Close)
variable {Report : Type} {most : ℕ} {l : QueryLog} {J : Interface} [Inhabited J.Package] {X : Type} {Tail : X → Type} [∀ x, Fintype (Tail x)] [∀ x, Nonempty (Tail x)] {first : RandomizedOracleAlgorithm X} (S : ∀ x, Kits.Sites Report (Tail x))
theorem kitsBy (k : ℕ) (small : ∀ x e m, (((S x).life e).Q m).slots ≤ most) {all some : X → Program J (Option (List Bool × List ℕ)) (Option (List Report))} {trim : J.Part → J.Part}
    (same : ∀ x, (⟨J, all x, some x, trim⟩ : Σ J : Interface, Program J _ _ × Program J _ _ × (J.Part → J.Part)) = ⟨nodes (S x).node, (S x).program, (S x).programSome k, firstSlots k⟩)
    {s leak limits ε} (zk : Close l ((Program.behind first all).simulatorFrom (l.lookup ·)) s leak limits ε) :
    Close l ((Program.behind first some).simulatorFrom (l.lookup ·)) (s.trimming trim) (trimmedLeak (Option.map (·.take k)) leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have one {x} (S : Kits.Sites Report (Tail x)) [Inhabited (nodes S.node).Package] (small : ∀ e m, ((S.life e).Q m).slots ≤ most) L leak n all (le : n * most ≤ all) : Nonempty (Shut (cutWorld (firstSlots k) (((S.program.simulatorFrom L).extend (Star.same _).forgetting).world leak n))
      ((((S.programSome k).simulatorFrom L).extend (Star.same _).forgetting).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n all) := by
    let g := Trim.before S.turns (Trim.all (I := Ride.Linked Unit Report) (fun e => life (S.life e) k (S.life e).any (small e)) S.toKits.program.start)
    refine ⟨g.bare ?_ L leak n _ le⟩
    refine Ends.bind (P := fun s => ∀ e, (s.2.2.1 e).2.2.2.2 = []) ((Ends.any _).bind fun μ _ => (Ends.each (Q := fun e y => y.2.2.2.2.2.2 = []) fun e => (Ends.any _).bind fun _ _ => .done rfl).bind fun _ u => .done u) fun s u => ?_
    refine (Ends.any _).bind fun y _ => .done ⟨⟨rfl, rfl, fun e => ⟨rfl, fun _ _ => rfl, ?_⟩⟩, ?_⟩
    · exact congrArg (_, _, ·) (by rw [u e]; rfl)
    · show ∑ e, Node.shut (s.2.2.1 e).2.2 = 0
      exact Finset.sum_eq_zero fun e _ => congrArg (List.countP _) (u e)
  have each x L n (le : n ≤ limits.batches) : Nonempty (Shut (cutWorld trim ((((all x).simulatorFrom L).extend (Star.same _).forgetting).world leak n)) ((((some x).simulatorFrom L).extend (Star.same _).forgetting).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n (limits.batches * most)) := by
    have e := same x; replace le := Nat.mul_le_mul_right most le; clear same zk
    generalize all x = a, some x = b, limits.batches * most = c at e le ⊢
    cases e
    exact one (S x) (small x) L leak n c le
  exact Given.Close.trimmed hit_rare _ (Given.ideal_same (Given.ideal_behind _)) (Given.ideal_same (Given.ideal_behind _)) zk fun x L n le => (each x _ n le).some
attribute [local irreducible] Close in
theorem askedKitsBy (small : ∀ x e m, (((S x).life e).Q m).slots ≤ most) (pos : 0 < most) {all : X → Program J (Option (List Bool × List ℕ)) (Option (List Report))} {some : X → Program (J.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report))} {ask : J.Ask} {cut : Option ℕ → J.Part → J.Part}
    (same : ∀ x, (⟨J, all x, some x, ask, cut⟩ : Σ J : Interface, Program J _ _ × Program (J.asking (Option ℕ)) _ _ × J.Ask × (Option ℕ → J.Part → J.Part)) = ⟨nodes (S x).node, (S x).program, (S x).slotsProgram, (), slotPart⟩)
    {s leak parts ε} {limits : Limits J.Mode} (still : Service.Still s) (paired : Paired leak) (zk : Close l ((Program.behind first all).simulatorFrom (l.lookup ·)) s leak { limits with parts := parts + limits.batches } ε) :
    Close l ((Program.behind first some).perAsk.simulatorFrom (l.lookup ·)) (s.asking ask cut) (slotLeak leak) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have each x : ∃ g : Lazy (all x) (some x).perAsk ask cut (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most, g.Starts := by
    have e := same x; clear same zk still
    generalize all x = a, some x = b at e ⊢
    cases e
    exact ⟨sitesLazy (S x) (small x) pos, sitesStart (S x) (small x) pos⟩
  have k := lazyClose (Q := fun x => (some x).perAsk) (limits := limits) (fun x => (each x).choose) (fun x => (each x).choose_spec) still paired zk
  exact k
end FlashProve.Compiler.OwnSlot
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
variable {J : Final.Beside} {l : QueryLog} {X : Type} (standIn : J.StandIn) (first : DeterministicOracleAlgorithm X) (bytes : X → J.Seal)
def wholeProgram : Star.Program (tagged J).wholeFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := .behind first.asExperimentStep fun x => (sitesAt standIn bytes x).program
/-- The service's simulator as a program, which opens the first slot alone. -/
def firstProgram : Star.Program (tagged J).wholeFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := .behind first.asExperimentStep fun x => (sitesAt standIn bytes x).programSome 1
/-- The same, which opens each slot at its ask. -/
def slotsProgram : Star.Program (tagged J).slotFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := .behind first.asExperimentStep fun x => (sitesAt standIn bytes x).slotsProgram
instance : Inhabited (tagged J).wholeFace.Package := ⟨none⟩
variable [Lifetime]
namespace Proof
variable {standIn first bytes} (rule : Rule J) (w : J.Weights) (s : Safeguards J) (formed : J.Formed) (room : J.HasRoom) {n} (few : first.asExperimentStep.QueryBound n) (le : l.length + n ≤ 2 ^ 67) {t : Service (tagged J).wholeFace}
  (real : Mix.Real first.asExperimentStep t fun x => Final.Beside.taggedBesideUnder (tables rule w s) (bytes x) (Final.Beside.secrets s.1 w))
include formed room few le real
attribute [local irreducible] Given.Close After.Bare in
set_option maxHeartbeats 800000 in
theorem wholeBy : Given.Close (I := (tagged J).wholeFace) l ((wholeProgram standIn first bytes).simulatorFrom (l.lookup ·)) t
    (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))) (Final.Beside.Proof.taggedLimits (tables rule w s) (Final.Beside.secrets s.1 w) Indexed.Proof.most) (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + 2 * stuckAt l) := by
  have := Lifetime.least
  have k x := Final.Beside.Proof.acrossBare formed (others := fun kit => ⟨(J.site kit).provider, rfl, rfl⟩) (bytes x) room standIn (Final.Beside.Proof.tiedAdopting _ (rule.fit w s)) (q := Indexed.Proof.most) (n := 2 ^ 67) (by unfold Indexed.Proof.most; omega)
  exact Given.Close.behind (I := (tagged J).wholeFace) (S := fun x => (sitesAt standIn bytes x).program.simulatorFrom) few real (Given.ideal_behind (I := (tagged J).wholeFace) fun x => (sitesAt standIn bytes x).program) fun x l' u => (k x).close (u.trans le)
attribute [local irreducible] Given.Close in
set_option maxHeartbeats 800000 in
theorem firstBy : Given.Close (I := (tagged J).wholeFace) l ((firstProgram standIn first bytes).simulatorFrom (l.lookup ·)) ((t.underRule endRule).trimming (firstSlots 1))
    (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit)))) (Final.Beside.Proof.taggedLimits (tables rule w s) (Final.Beside.secrets s.1 w) Indexed.Proof.most) (plainError J + 3 * stuckAt l) := by
  have k := OwnSlot.kitsBy (J := (tagged J).wholeFace) (sitesAt standIn bytes) 1 (fun x => onceSlots standIn (bytes x)) (all := fun x => (sitesAt standIn bytes x).program) (some := fun x => (sitesAt standIn bytes x).programSome 1) (trim := firstSlots 1) (fun _ => by computes) (wholeBy (standIn := standIn) rule w s formed room few le real).underRule
  refine Given.Close.mono k (le_of_le_of_eq (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (show Indexed.Proof.most ≤ Indexed.Proof.most + Lifetime.turns * 2 ^ 24 from le_self_add)) _)) ?_)
  rw [plainError, show (Final.Beside.Proof.taggedLimits (tables rule w s) (Final.Beside.secrets s.1 w) Indexed.Proof.most).batches = Lifetime.turns from rfl]; ring
attribute [local irreducible] Given.Close in
set_option maxHeartbeats 800000 in
theorem slotsBy (still : t.Still) : Given.Close (I := (tagged J).slotFace) l ((slotsProgram standIn first bytes).perAsk.simulatorFrom (l.lookup ·)) (t.asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff rule w s kit).tagged.best.tells (w.1 kit, s.1 kit))))
    (Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most Lifetime.turns) (plainError J + 2 * stuckAt l) := by
  have := Lifetime.most
  let L : Limits (tagged J).wholeFace.Mode := Limits.all (fun kit move requests => move.elim (requests = []) ((staff rule w s kit).tagged.Fits (w.1 kit, s.1 kit) · requests)) Lifetime.turns Indexed.Proof.most Lifetime.turns
  have k := OwnSlot.fewerClose (wholeBy (standIn := standIn) rule w s formed room few le real) (limits' := { L with parts := Lifetime.turns + L.batches }) (fun _ _ => id) le_rfl le_rfl (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by omega)
  have k := OwnSlot.askedKitsBy (J := (tagged J).wholeFace) (sitesAt standIn bytes) (fun x => onceSlots standIn (bytes x)) (by norm_num) (all := fun x => (sitesAt standIn bytes x).program) (some := fun x => (sitesAt standIn bytes x).slotsProgram) (ask := ()) (cut := slotPart) (fun _ => by computes) (limits := L) still (fun b => OwnSlot.Paired.withLinks _ _) k
  exact Given.Close.mono k (le_of_eq (add_right_comm ..))
end Proof
end KL.Keyed.Beside
namespace CommitAndProve.Preprocessing
open Setting
variable {Key Model Safeguards Request Shown Group : Type} {Passes : Prop}
theorem Setting.HidesBy.within {R : Relation Key Model Safeguards Request Shown} {A budget S l most} {a b : ℝ≥0∞} (k : HidesBy l R A budget S fun t => if t ≤ most then a else 1) (le : a ≤ b) : HidesBy l R A budget S fun t => if t ≤ most then b else 1 :=
  HidesBy.upTo k fun _ u => (if_pos u).trans_le le
section
variable {keyed : Passes → Named 256 Key Model Safeguards Request Shown} (S : ∀ passes, (keyed passes).linking.Setter Shown)
/-- The simulator where the check passes. -/
def Named.setterIf : (Named.ifPasses Passes keyed).linking.Setter Shown := if passes : Passes then cast (by rw [Named.ifPasses, dif_pos passes]) (S passes) else .none _
theorem Named.setter_cases (P : ∀ X : Named 256 Key Model Safeguards Request Shown, X.linking.Setter Shown → Prop) (yes : ∀ passes, P _ (S passes)) (no : P .refusing (.none _)) : P _ (Named.setterIf S) := by
  have move {X Y : Named 256 Key Model Safeguards Request Shown} (e : X = Y) {a b} (u : a ≍ b) (k : P X a) : P Y b := by cases e; cases u; exact k
  by_cases passes : Passes
  · exact move (dif_pos passes).symm ((heq_of_eq (dif_pos passes : Named.setterIf S = _)).trans (cast_heq ..)).symm (yes passes)
  · exact move (dif_neg passes).symm ((heq_of_eq (dif_neg passes : Named.setterIf S = _)).trans (by rw [Named.ifPasses, dif_neg passes])).symm no
end
section
variable {keyed : Passes → NamedByKey 256 Key Model Safeguards Request Shown Group} (S : ∀ passes, (keyed passes).linking.Setter Shown)
def NamedByKey.setterIf : (NamedByKey.ifPasses Passes keyed).linking.Setter Shown := if passes : Passes then cast (by rw [NamedByKey.ifPasses, dif_pos passes]) (S passes) else .none _
theorem NamedByKey.setter_cases (P : ∀ X : NamedByKey 256 Key Model Safeguards Request Shown Group, X.linking.Setter Shown → Prop) (yes : ∀ passes, P _ (S passes)) (no : P .refusing (.none _)) : P _ (NamedByKey.setterIf S) := by
  have move {X Y : NamedByKey 256 Key Model Safeguards Request Shown Group} (e : X = Y) {a b} (u : a ≍ b) (k : P X a) : P Y b := by cases e; cases u; exact k
  by_cases passes : Passes
  · exact move (dif_pos passes).symm ((heq_of_eq (dif_pos passes : NamedByKey.setterIf S = _)).trans (cast_heq ..)).symm (yes passes)
  · exact move (dif_neg passes).symm ((heq_of_eq (dif_neg passes : NamedByKey.setterIf S = _)).trans (by rw [NamedByKey.ifPasses, dif_neg passes])).symm no
end
open VerifiableInference.Given in
theorem Named.hidesBySetting {C : Claims} {derive requests links turns} {Passes : C.PublicParameters → Prop} {keyed : ∀ pp, Passes pp → Named 256 (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp)} {S : ∀ pp passes, (keyed pp passes).linking.Setter (C.Shown pp)} {n most} {ε ζ c : ℝ≥0∞}
    (small : ε + c * (1 / 2 ^ 250) ≤ ζ) (each : ∀ spec par (passes : Passes (derive spec par)), let X := keyed _ passes; (Coinless n X.argument.index ∧ requests par ≤ turns par) ∧ ∀ l, l.length ≤ most + 2 * n →
      HidesBy l (C.relation _).withLinks X.linking.argument (renewing (links par) (requests par) (turns par)) (fun f => ((S _ passes).at f).linked) fun t => if t ≤ most then ε + c * stuckAt l else 1) :
    (Named.scheme derive (fun pp => .ifPasses (Passes pp) (keyed pp)) requests links turns).hashed.HidesBySetting (fun pp _ => Named.setterIf (S pp)) fun t => if t ≤ most then ζ else 1 :=
  HashedScheme.hidesBySetting small (fun _ => trivial) fun spec par _ => Named.setter_cases (S _) (fun X S => Coinless n X.argument.index ∧ ∀ l, l.length ≤ most + 2 * n → let ζ t := if t ≤ most then ε + c * stuckAt l else 1
      HidesBy l (C.relation _) X.argument (upTo (requests par)) (fun f => (S.at f).toSimulator) ζ ∧ HidesBy l (C.relation _).withLinks X.linking.argument (renewing (links par) (requests par) (turns par)) (fun f => (S.at f).linked) ζ)
    (fun p => let k := each spec par p; ⟨k.1.1, fun l le => ⟨HidesBy.core k.1.2 (k.2 l le), k.2 l le⟩⟩) ⟨⟨trivial, fun _ => ⟨_, rfl⟩⟩, fun _ _ => ⟨HidesBy.refused rfl fun _ => rfl, HidesBy.refused rfl fun _ => PMF.pure_map ..⟩⟩
end CommitAndProve.Preprocessing
