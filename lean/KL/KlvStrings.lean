-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvStrings.lean: the programs for texts with an index, and the systems whose verifiers they are. -/
import KL.KlvSpun
import KL.KlvPacked
namespace KL.Klv
open KL.File KL.Hash HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal NNRat

variable (T : Papers) (round total : ℚ≥0) (proofs : Run.Proofs) (rest : Unit → Bool)
/-- Both programs have the same data where the index reads them, whatever the layout. -/
def Papers.agreed : Bool := T.index.reads.eraseDups.all fun i => T.part.data.lookup i = T.guard.part.data.lookup i ∧ i ∉ T.lists.map (·.1) ∧ T.data.lookup i = T.guard.data.lookup i
def certifiedBy (door : Door) (kinds : Run.Kinds) (certs : List Cert) : Bool := door.or (∀ G : Ground HashCore.F128.p128, G.gen = kinds.gen _ → Certified G certs) (kinds.certified proofs certs)
theorem certifiedBy_ok {proofs door kinds certs} (G : Ground HashCore.F128.p128) (hg : G.gen = kinds.gen _) (h : certifiedBy proofs door kinds certs) : Certified G certs := Door.or_ok h (fun h G g => Run.Kinds.certified_ok G g h) G hg
/-- The checks ahead of all proofs. -/
def before (most : ℚ≥0 := strung) : Option Ready := let kinds := T.kinds; let certs := T.certs; let door := T.part.door; let a := Task.spawn fun _ => certifiedBy proofs door kinds certs; let b := Task.spawn rest
  let c : Bool := T.pair.risk ≤ most ∧ T.agreed
  told "the function" ((told "check matrices" ((told "index" ((prepared T true round total).filter fun _ => c)).filter fun _ => a.get)).filter fun _ => b.get)
theorem before_ok {T round total proofs rest R} (h : before T round total proofs rest = some R) : prepared T true round total = some R ∧ T.pair.risk ≤ strung ∧ T.agreed ∧ certifiedBy proofs T.part.door T.kinds T.certs ∧ rest () := by
  simpa [before, Task.spawn, Option.filter_eq_some_iff, and_assoc] using h
/-- Whether all slots must be opened, or some may be, as a client opens its own. -/
class SlotsRead where all : Bool
instance : SlotsRead := ⟨true⟩
def readingsBy [r : SlotsRead] (found : Option (Bytes × Tests ℕ)) (evidence : List ByteArray) : Option (List (ℕ × ℕ)) := bif r.all then readings T true found evidence else
  found.bind fun q => if evidence.length ≤ T.slots then evidence.mapM (shownBits (blake true) T.slots (16 * volume T.maskShape) q) else none
theorem readingsBy_none [r : SlotsRead] (evidence) : readingsBy T none evidence = none := by unfold readingsBy; cases r.all <;> rfl
section
variable [SlotsRead] (o : Unit → Option Ready) (log : Bool) (c c' : Commitment) (layout : ByteArray) (f : Shared) (later : Option ByteArray × Option ByteArray) (all : List Client) (evidence : List ByteArray)
/-- **The programs** behind the checks ahead: plain, with links, and with a layout. -/
def plainOn : List Bool × Option (List (ℕ × ℕ)) := let S := T.light; let found := (o ()).bind fun R => checked S true log true R c c' f
  (clients S true found all, readingsBy S found evidence)
def linkedOn : List Bool × Option (List (ℕ × ℕ)) := let S := T.light; let found := (o ()).bind fun R => checkedLinked S log true R c c' f later
  (clients S true found all, readingsBy S found evidence)
def packedOn : List Bool × Option (List (ℕ × ℕ)) := let S := (T.under layout).thin; let found := if T.Fits layout then (o ()).bind fun R => checkedLinked S log true R c c' f later else none
  (clients S true found all, readingsBy S found evidence)
end

variable (M : Meaning)
theorem Papers.agreed_ok {T : Papers} (h : T.agreed) (i) (m : i ∈ T.index.reads) : T.data.leaves T.part i = T.guard.data.leaves T.guard.part i ∧ ∀ b, (T.under b).data.leaves T.part i = T.data.leaves T.part i := by
  obtain ⟨a, b, c⟩ := of_decide_eq_true (List.all_eq_true.1 h i (List.mem_eraseDups.2 m))
  refine ⟨by simp only [Data.leaves, Data.rep, a, c], fun x => ?_⟩
  have (g : ℕ × Bool × Array ℕ → Datum) : (T.lists.map fun q => (q.1, g q)).lookup i = none := List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q k => by simpa using fun e : i = q.1 => b (e ▸ List.mem_map_of_mem k))
  simp only [Data.leaves, Data.rep, Papers.under, List.lookup_append, this]; rfl
/-- What the checks ahead give, beside the function's debts and the granted facts. -/
theorem vouched {T round total proofs rest R} (h : before T round total proofs rest = some R) : let S := T.guarded M; let P := T.packed M
    (S.passes ∧ S.bounded round total ∧ S.risk ≤ strung) ∧ ({ S with index := {} }.Grounded ∧ ∀ mode, ∀ i ∈ S.index.reads, S.batchData mode i = S.guardData i) ∧
      { P with index := {} }.Grounded ∧ ∀ mode, ∀ i ∈ P.index.reads, P.batchData mode i = P.guardData i :=
  have ⟨h, r, a, k, _⟩ := before_ok h
  ⟨⟨(prepared_safe h).1, (prepared_safe h).2.1, r⟩,
    ⟨grounded (T := { T with index := {} }) rfl (certifiedBy_ok _ rfl k) rfl 1 (fun _ => #[]) (fun _ => funext₂ fun _ _ => (Ends.Terms.packed_one ..).symm) fun _ => rfl, fun _ i m => (T.agreed_ok a i m).1⟩,
    grounded (T := { T with index := {} }) rfl (certifiedBy_ok _ rfl k) rfl T.spans (fun m => (T.under m.1).room) (fun _ => rfl) fun _ => rfl, fun b i m => ((T.agreed_ok a i m).2 b.1).trans (T.agreed_ok a i m).1⟩

variable (U : ServiceTypes) (proof : U.Package → ProofFiles) {Secrets : Type} {Tape : Unit → Type}
  (provers : Iop.Provers (T := (T.guarded M).kinds U proof) (T.guarded M).strings Secrets Tape) (draws nextToken claims)
  (other : OtherFiles (Iop.laidOut (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun provers draws) Tape) (provider : U.Provider)
  (bitChecking : BitChecking (provers.laidOut (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun draws) other)
noncomputable abbrev spunSystem := (gate (before T round total proofs rest).isSome ((Iop.compile (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun provers draws nextToken claims other).system provider ())).underRule endRule
noncomputable abbrev spunBitCheck := (gateBitCheck (before T round total proofs rest).isSome (((Iop.compileBitChecked (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun provers draws nextToken claims other bitChecking).bitCheck () false).trying ([·]))).underRule endRule
noncomputable abbrev relinkedSystem := (gate (before T round total proofs rest).isSome (Iop.withLinks ((Iop.compile (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun provers draws nextToken claims other).system provider ())
  (Iop.Family.verifyWithLinks (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun ()))).underRule endRule
noncomputable abbrev relinkedBitCheck := (gateBitCheck (before T round total proofs rest).isSome
  ((Iop.Family.bitCheckWithLinks (T := (T.guarded M).kinds U proof) (T.guarded M).strings (T.guarded M).spun () false).trying ([·]))).underRule endRule
theorem plainOn_eq (log c c' f all evidence x) : let said := plainOn T (fun _ => before T round total proofs rest) log c c' f all evidence
    said.1 = all.map (fun x => ((spunSystem T round total proofs rest M U proof provers draws nextToken claims other provider).verify c x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    let A := spunBitCheck T round total proofs rest M U proof provers draws nextToken claims other bitChecking
    said.1 = all.map (fun x => (A.check (c, c') x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    (fun slot => said.2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x)) (evidence.map L)).evaluate blake2b := by
  simp only [plainOn, show T.light = Papers.thin { T with spans := 1, room := #[] } from rfl, light_eq, ArgumentSystem.underRule, BitCheck.underRule, Hash.under]
  cases h : before T round total proofs rest with
  | none => exact ⟨List.map_map, List.map_map, rfl⟩
  | some R =>
    have := spun_eq U proof (T := { T with spans := 1, room := #[] }) (M := M) one_span log true c c' f (before_ok h).1 all evidence .empty
    refine ⟨this.1, this.1.trans (List.map_congr_left fun x _ => ?_), (congrArg (fun v slot => Option.bind v (·.lookup slot)) this.2).trans ?_⟩
    · exact (check_eq (spun U proof (T.guarded M) ()) _ _ _ _ _ _ rfl).symm
    · exact (read_eq (spun U proof (T.guarded M) ()) ..).symm
theorem linkedOn_eq (log c c' f later all evidence x) : let said := linkedOn T (fun _ => before T round total proofs rest) log c c' f later all evidence; let links := (later.1.map L, later.2.map L)
    let A := relinkedBitCheck T round total proofs rest M U proof
    said.1 = all.map (fun x => ((relinkedSystem T round total proofs rest M U proof provers draws nextToken claims other provider).verify c x.1 x.2.1 (f.files c' x.2.2, links)).evaluate blake2b) ∧
    said.1 = all.map (fun x => (A.check (c, c') x.1 x.2.1 (f.files c' x.2.2, links)).evaluate blake2b) ∧
    (fun slot => said.2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x, links)) (evidence.map L)).evaluate blake2b := by
  simp only [linkedOn, show T.light = Papers.thin { T with spans := 1, room := #[] } from rfl, linked_light, ArgumentSystem.underRule, BitCheck.underRule, Hash.under]
  cases h : before T round total proofs rest with
  | none => exact ⟨List.map_map, List.map_map, rfl⟩
  | some R =>
    obtain ⟨a, b⟩ := relinked_eq U proof (T := { T with spans := 1, room := #[] }) (M := M) one_span log true c c' f (before_ok h).1 later
    exact ⟨List.map_map.trans (List.map_congr_left fun x _ => ((some_eq ..).trans (congrArg Option.isSome (a x))).symm),
      List.map_map.trans (List.map_congr_left fun x _ => ((check_linked _ _ _ _ _ _ _ rfl).trans (congrArg Option.isSome (a x))).symm),
      ((read_linked ..).trans (congrArg (fun v slot => Option.bind v (·.lookup slot)) (b evidence .empty))).symm⟩
theorem packedOn_eq (log c c' layout f later all evidence x) :
    let said := packedOn T (fun _ => before T round total proofs rest) log c c' layout f later all evidence; let links := (later.1.map L, later.2.map L); let S := T.packed M
    let ok := (before T round total proofs rest).isSome; let A := (Iop.Family.modes (T := S.kinds U proof) S.strings S.spun).bitCheckLinked false
    said.1 = all.map (fun x => ok && (T.pick layout).any fun m => (Iop.Family.verifyWithLinks (T := S.kinds U proof) S.strings S.spun m c x.1 x.2.1 (f.files c' x.2.2, links)).evaluate (endRule.on blake2b)) ∧
    said.1 = all.map (fun x => ok && (T.pick layout).any fun m => (A.check (c, c') x.1 x.2.1 (m, f.files c' x.2.2, links)).evaluate (endRule.on blake2b)) ∧
    ∀ m ∈ T.pick layout, ok → (fun slot => (said.2.bind (·.lookup slot)).map (m, ·)) = (A.read (c, c') (A.shared (m, f.files c' x, links)) (evidence.map L)).evaluate (endRule.on blake2b) := by
  simp only [packedOn, linked_light, Papers.pick]
  by_cases g : T.Fits layout <;> simp only [g, dif_pos, dif_neg, if_true, if_false, not_false_eq_true]
  swap; · exact ⟨List.map_map.trans (List.map_congr_left fun _ _ => (Bool.and_false _).symm), List.map_map.trans (List.map_congr_left fun _ _ => (Bool.and_false _).symm), nofun⟩
  cases h : before T round total proofs rest with
  | none => exact ⟨List.map_map, List.map_map, fun _ _ => nofun⟩
  | some R =>
    obtain ⟨a, b⟩ := relinked_eq U proof (T := T.under layout) (M := M) rfl log true c c' f (before_ok h).1 later
    refine ⟨List.map_map.trans (List.map_congr_left fun x _ => ((some_eq ..).trans (congrArg Option.isSome (a x))).symm), List.map_map.trans (List.map_congr_left fun x _ => Eq.symm ?_), ?_⟩
    · refine (evaluate_bind ..).trans (Eq.trans ?_ (congrArg Option.isSome (a x)))
      exact (Bool.decide_and ..).trans ((congrArg₂ _ (Bool.decide_eq_true ..) (decide_eq_true rfl)).trans (Bool.and_true _))
    · rintro _ ⟨⟩ -
      have := (read_linked (Iop.Family.linked (T := (T.packed M).kinds U proof) (T.packed M).strings (T.packed M).spun ⟨layout, g⟩) (hashBy true) (c, c') (f.files c' .empty, later.1.map L, later.2.map L) (evidence.map L)).trans
        (congrArg (fun v slot => Option.bind v (·.lookup slot)) (b evidence .empty))
      refine Eq.symm ((evaluate_bind ..).trans ?_)
      exact (congrArg (fun (r : ℕ → Option ℕ) slot => (r slot).map ((⟨layout, g⟩ : (T.packed M).Mode), ·)) this)
end KL.Klv
