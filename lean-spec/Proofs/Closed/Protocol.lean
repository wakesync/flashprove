-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProvePartialCheck
import Proofs.Extra.SharpFixed
import Proofs.Family.Maps
import Proofs.Pair.Headline

/-! A description that is given as a term, with proofs in the place of the checks on files. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest KL.Final

structure Closed where
  spec : Spec
  parameters : ProtocolParameters
  V : ParsedVerifierDescription
  statement : Fin (V.last + 1) → String
  key : Fin (V.last + 1) → KL.Dsl.Value
  indexCommitments : Fin (V.last + 1) → ByteArray
  prover : ProverDescription
  oneBlock : spec.blocks.length ≤ 1
  plain : readsPlainly spec ∧ spec.judging = none
  keys : ∀ k, k ∈ (parameters.value.field "keys").items ↔ ∃ i, key i = k
  ties : ∀ i, KL.Dsl.Inputs.Ties ⟨spec.toSpec, parameters.value, key i, [], spec.contents⟩ (V.contents i).schedules (V.contents i).layout (statement i)
  stated : ∀ i, let T := (V.contents i).schedules; let L := (V.contents i).layout
    if KL.Entry.stated (statement i) T L then V.settings i = none else V.settings i ≠ none ∧
      V.settings i = KL.Entry.further (statement i) (KL.Dsl.Inputs.tokens ⟨spec.toSpec, parameters.value, key i, [], spec.contents⟩) T L
  kind : ∀ i : Fin (V.last + 1), V.sharedSlots i = !(V.contents i).schedules.lists.isEmpty

namespace Closed
/-- The plans serve all secrets and requests. -/
class Whole (c : Closed) : Prop where
  free : (c.V.settings 0).all (·.1.fixes.idle) ∧ hasFreeTensor (c.V.variant 0)
  shown : ParsedProverDescription.Shown (V := c.V) fun i => if c.V.last = 0 then c.prover.programs i else withCommonTape (c.prover.programs i)
variable (c : Closed) (all : ℕ → Closed) (k : ℕ)

def texts (k i : ℕ) : KL.Main.Sources := fun name => some ⟨.replicate (if name = "" then k else i) 0⟩
abbrev files (k := 0) : VerifierDescription := ⟨"", c.V.last, fun i => let F := c.V.contents i
  ⟨texts k i, hashOfStrings (texts k i), c.statement i, KL.Dsl.Inputs.tokens ⟨c.spec.toSpec, c.parameters.value, c.key i, [], c.spec.contents⟩, F.certificates, F.oneTimeNames, F.batchNames, c.indexCommitments i⟩, []⟩
/-- One door for a list of closed descriptions. -/
@[reducible] def intake : Intake := ⟨.opened, fun t => let n name := (t name).elim 0 (·.size); let F := (all (n "")).V.contents (.ofNat _ (n " ")); some (F.schedules, F.layout),
  fun k => absurd (KL.Door.opened_lets.2 trivial) k⟩
def bound : ProofBound := let S := (c.V.contents 0).schedules.pair; let X := used c.files c.prover c.V 0
  ⟨X.serves S, min (X.spare S / KL.Klv.Scrolls.reads S) (2 ^ 15)⟩

/-- **The protocol**: the description's IOP, with its own labels as constants. -/
def protocol : InferenceProtocol ProverDescription where
  toKeyed := bare c.files c.V
  spec := c.spec
  parameters := c.parameters
  read := tensorReaders
  shapes := parOf c.V
  makeSeparators := pure (ownLabels c.V)
  checkSeparators x _ := pure (x = ownLabels c.V)
  publishedSeparators := ownLabels c.V
  proofBound d := if d = c.prover then some c.bound else none

abbrev separated := c.protocol.toKeyed.under c.protocol.publishedSeparators
abbrev onTensors := c.protocol.spec.onTensors c.protocol.read

theorem opens : (intake all).door.lets True := KL.Door.opened_lets.2 trivial
theorem parse (i : Fin ((all k).V.last + 1)) : (intake all).parse (texts k i) = some (((all k).V.contents i).schedules, ((all k).V.contents i).layout) := by
  have e (a b : ℕ) (x : a = k) (y : b = i) : (all a).V.contents (.ofNat _ b) = (all k).V.contents i := by subst x y; rw [Fin.ofNat_val_eq_self]
  exact congrArg (fun F : Files => some (F.schedules, F.layout)) (e _ _ Array.size_replicate Array.size_replicate)
theorem read (i : Fin ((all k).V.last + 1)) : @RawVerifierDescription.ReadAs (intake all) (((all k).files k).raw i) ((all k).V.variant i) := by
  letI := intake all
  exact ⟨⟨by rw [← Surface.hashOfStrings_eq], parse all k i, .inl (opens all), (all k).stated i, (all k).kind i⟩, rfl, rfl, rfl, rfl⟩
theorem is : @Is (intake all) ((all k).files k) (all k).V := ⟨rfl, fun i => by simpa only [Fin.ofNat_val_eq_self] using read all k i⟩
theorem unique [Intake] {files V V'} (a : Is files V) (b : Is files V') : V = V' := by
  obtain ⟨version, last, raw, data⟩ := files
  obtain ⟨M, n, _, F, X, s, _, _, _, g, y⟩ := V
  obtain ⟨M', n', _, F', X', s', _, _, _, g', y'⟩ := V'
  obtain rfl : n = last := a.1
  obtain rfl : n' = n := b.1
  have e i := read_unique (Is.read a i) (Is.read b i)
  obtain rfl : F = F' := funext fun i => congrArg (·.toFiles) (e i)
  obtain rfl : X = X' := funext fun i => congrArg (·.further) (e i)
  obtain rfl : s = s' := funext fun k => (y k).trans ((congrArg (·.shared) (e (.ofNat _ k))).trans (y' k).symm)
  obtain rfl : M = M' := Option.some.inj (g.symm.trans g')
  rfl
theorem chosen : @Chosen (intake all) ((all k).files k) (all k).V := letI := intake all
  let ⟨_, e⟩ := chosen_some (c := Is ((all k).files k)) ⟨_, is all k⟩; unique (chosen_spec e) (is all k) ▸ e
theorem tied (i) : @tiesKey (intake all) (all k).spec (all k).parameters ((all k).files k) i ((all k).key i) := by
  unfold tiesKey; rw [opens]
  exact decide_eq_true ⟨rfl, KL.Door.or_iff.2 (.inl ⟨opens all, fun _ m => by cases (parse all k i).symm.trans m; exact (all k).ties i⟩)⟩
theorem passes : @checkVerifierDescription (intake all) (all k).spec (all k).parameters ((all k).files k) :=
  KL.Door.or_iff.2 (.inl ⟨opens all, decide_eq_true ⟨⟨KL.Door.or_iff.2 (.inl ⟨opens all, (all k).oneBlock⟩), (all k).plain.1⟩, (all k).plain.2,
    List.all_eq_true.2 fun i _ => List.any_eq_true.2 ⟨_, ((all k).keys _).2 ⟨i, rfl⟩, tied all k i⟩⟩, _, is all k⟩)
theorem covers : @coversKeys (intake all) (all k).spec (all k).parameters ((all k).files k) :=
  List.all_eq_true.2 fun x m => let ⟨i, e⟩ := ((all k).keys x).1 m; List.any_eq_true.2 ⟨i, List.mem_finRange i, e ▸ tied all k i⟩
theorem parsed : @VerifierDescription.parsed (intake all) ((all k).files k) = some fun i => ((all k).V.variant i).toPublicFiles := letI := intake all; parsed_of (read all k)
theorem hasBound [whole : (all k).Whole] : @checkProverDescription (intake all) ((all k).files k) (all k).prover = some (all k).bound := by
  letI := intake all
  rw [checkProverDescription, parsed]
  refine (if_neg (not_not.2 (Bool.and_eq_true_iff.2 whole.free))).trans ((if_pos (opens all)).trans (congrArg (Option.map _) (if_pos (KL.Door.opened_lets.2 fun V y => ?_))))
  cases unique y (is all k); exact whole.shown

/-- The same with restricted length variants. -/
theorem hasBoundPartly {marks} (several : (all k).V.last ≠ 0) (shown : ParsedProverDescription.ShownPartly (V := (all k).V) (withCommonTape <| (all k).prover.programs ·) marks) :
    @flashProveExtendedProverCheck (intake all) ((all k).files k) (all k).prover marks = some (all k).bound := by
  letI := intake all
  unfold flashProveExtendedProverCheck bound used
  rw [opens, parsed, if_neg several]
  refine congrArg (Option.map _) (if_pos (KL.Door.opened_lets.2 fun V y => ?_))
  cases unique y (is all k); exact shown

def checked : PublicParameters (@flashProveChecker (intake all)) := ⟨(all k).spec, (all k).parameters, (all k).files k, passes all k⟩
def proving [(all k).Whole] : ProverParameters (@flashProveChecker (intake all)) := ⟨checked all k, (all k).prover, (all k).bound, hasBound all k⟩
theorem keyed : @Statements.translate (intake all) ((all k).files k) = (all k).protocol.toKeyed := letI := intake all; (chosen all k).bare
theorem published : @publishedSeparators (intake all) ((all k).files k) = ownLabels (all k).V := letI := intake all; stored_eq (read all k)
/-- It is a protocol of the family behind the door, so that the theorems on such families speak of it. -/
theorem protocol_eq : (all k).protocol = { (@flashProveTranslator (intake all)).family.protocol (checked all k) with proofBound := (all k).protocol.proofBound } := by
  letI := intake all
  have a : makeSeparators ((all k).files k) = pure (ownLabels (all k).V) := by rw [makeSeparators, opens, published]; rfl
  have b : checkSeparators ((all k).files k) = fun x _ => pure (decide (x = ownLabels (all k).V)) := by funext x i; rw [checkSeparators, opens, published]; rfl
  dsimp only [checked]
  rw [a, b, keyed, published, par_eq (is all k)]; rfl

/-- What the check of sets on one commitment reads. -/
def line : KL.Klp.Rooms.Line := let T := (c.V.contents 0).schedules; let X := KL.Klp.Rooms.wide (c.prover.programs 0)
  ⟨[], [], [], T.terms, 0, 2 ^ 15, none, none, KL.Klp.Rooms.stack T X false, KL.Klp.Rooms.stack T X true, none, ([], false, {}), none, 0⟩
theorem shares (l : List (ℕ × ℕ)) (tails : KL.Klp.Rooms.beside (l.map fun x => ((all x.1).line, x.2)))
    (same : ∀ x ∈ l, ∀ y ∈ l, let form k := let F := (all k).V.contents 0; (writtenForm F false, partTitle F false ((all k).statement 0)); form x.1 = form y.1) :
    @checkShared (intake all) (l.map fun x => ((all x.1).files x.1, (all x.1).prover, x.2)) := by
  simp only [checkShared, checkBeside, firstSummary, writtenForms, opens, cond_true, List.mapM_map, List.all_map, Function.comp_def, parsed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨(Option.any_eq_true ..).2 ⟨_, List.mapM_pure (m := Option), tails⟩, fun x a y b => ?_⟩
  exact ⟨congrArg Prod.fst (same x a y b), congrArg (some ∘ some ∘ Prod.snd) (same x a y b)⟩

end Closed
end Proofs
