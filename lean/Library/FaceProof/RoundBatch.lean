-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundBatch.lean: the family of a protocol's three proofs, and what an accepted batch shows in a good log.
-/
import FaceProof.RoundSeal

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {goal : protocol.Goal} {error : Errors} {h : Hash} {L H : Log}

theorem chance_and {Label : Type} {names : List Label} {A B C : List Bytes → Prop} (imp : ∀ c, A c → B c → C c) {e : ℝ≥0∞}
    (a : chance names (¬ A ·) ≤ 0) (b : chance names (¬ B ·) ≤ e) : chance names (¬ C ·) ≤ e := by
  refine le_trans ?_ ((add_le_add a b).trans (zero_add e).le)
  unfold chance eventProbability
  refine le_trans (MeasureTheory.measure_mono fun v m => ?_) (MeasureTheory.measure_union_le _ _)
  by_contra n
  exact m (imp _ (not_not.1 fun x => n (.inl x)) (not_not.1 fun x => n (.inr x)))

theorem enforces_and {Name α : Type} [DecidableEq Name] {A B : α → Prop} : ∀ (r : Rounds Name α) o e, r.Enforces A o [] →
    r.Enforces B o e → r.Enforces (fun x => A x ∧ B x) o e
  | .accept _, _, _, a, b => ⟨a, b⟩
  | .reject, _, _, _, _ => trivial
  | .message _ k, _, _, a, b => fun m l => enforces_and (k m) _ _ (a m l) (b m l)
  | .oracle _ _ k, _, _, a, b => fun m l => enforces_and k _ _ (a m l) (b m l)
  | .coins _ k, _, _, a, b => chance_and (fun c => enforces_and (k c) _ _) a b
  | .draw _ k, _, _, a, b => chance_and (fun c => enforces_and (k c) _ _) a b
  | .query _ _ _ k, _, _, a, b => fun m l => enforces_and (k m) _ _ (a m l) (b m l)
  | .work _ k, _, _, a, b => enforces_and k _ _ a b

/-- Where the model's commitment stands in the first step of a batch. -/
def Protocol.at (protocol : Protocol Weights Safeguard Verdict) : ℕ :=
  36 + (labelBytes protocol.label).length + (protocol.configuration.length + 32 * protocol.model.publicFiles.length)

/-- What the extractor finds in the oracle under the commitment. -/
def Committed.Under {Name Secret : Type} (part : Committed Name Secret) (H : Log) (c : Commitment) (extract : Oracle → Option Secret)
    (found : Option Secret) : Prop :=
  ∃ y, (y, digOfDigest c) ∈ H ∧ use y = 7 ∧ extract (part.openAt H (digAt y part.rootAt)) = found

/-- The check of a batch behind the two secrets'. -/
def Protocol.batchRest (protocol : Protocol Weights Safeguard Verdict) (string : List Bytes) (file : Bytes)
    (model safeguard : Link protocol.Name) : Check (Bytes × protocol.Outcome) :=
  Reading.whole file do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let statement := protocol.configuration ++ (← protocol.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++
      safeguard.statement
    let rounds := protocol.rounds string options model.data safeguard.data
    pure (slotsRoot, ← rounds.start protocol.label statement (model.roots ++ safeguard.roots))

/-- Linked.form. -/
def LinkForm {Name Secret : Type} [DecidableEq Name] (Z : Family Name) (h : Hash) (H : Log) (part : Committed Name Secret) (tied : Oracle → Bytes × Bytes → Oracle → Prop)
    (c : Commitment) (link : Link Name) : Prop :=
  ∃ (head names : Dig) (root y : Bytes), link.statement = digestBytes c ++ head.bytes ++ names.bytes ∧
    link.roots = [(part.copy.1, part.copy.2, root)] ∧ link.data = dataAt H head names ∧
    oracleAt H part.copy.2 (Dig.ofBytes root) = part.namedAt H names ∧ (y, digOfDigest c) ∈ H ∧ use y = 7 ∧
    ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → tied (part.openAt H (digAt y part.rootAt)) link.data (part.namedAt H names))

namespace Protocol.RoundByRound.Regular
variable {S : protocol.RoundByRound extract extract' goal error} (K : S.Regular)

def maskLength (options : Bytes) : ℕ := (K.masks.choose_spec.choose_spec options).choose

def places (x : Bytes) : List Dig :=
  if use x = 7 then [digAt x protocol.model.rootAt, digAt x (protocol.safeguard.elim 0 (·.rootAt))]
  else if use x = 9 then [digAt x 4]
  else if use x = 6 then [replyAt protocol.prompts K.words.choose K.masks.choose x, replyAt protocol.prompts K.words.choose K.masks.choose_spec.choose x]
  else if Starts protocol.model.label x then [digAt x (protocol.model.at + 2), digAt x (protocol.model.at + 34)]
  else if Starts protocol.label x then [digAt x (protocol.at + 32), digAt x (protocol.at + 64), digAt x (protocol.at + 98),
    digAt x (protocol.at + 194), digAt x (protocol.at + 226)]
  else if Starts protocol.model.sampleLabel x then [digAt x protocol.model.pointAt]
  else protocol.safeguard.elim [] fun part => [digAt x (part.at + 2), digAt x (part.at + 34), digAt x part.pointAt]

theorem few (x : Bytes) : (K.places x).length ≤ 5 := by
  unfold places; split_ifs <;> try simp
  cases protocol.safeguard <;> simp

def tied (_ : S.Regular) (string : List Bytes) (anchor : Oracle) (data : Bytes × Bytes) (copy : Oracle) : Prop :=
  ∃ weights ∈ extract anchor, S.Fixes string data copy weights

def outcomeClaim (string : List Bytes) (options : Bytes) (data data' : Bytes × Bytes) (copy copy' : Oracle) (slots : ℕ → Sealed)
    (outcome : protocol.Outcome) : Prop :=
  protocol.maskLength outcome = K.maskLength options ∧ ∀ weights found, S.Fixes string data copy weights →
    (protocol.safeguard.isSome → S.FixesSafeguard string data' copy' found) →
    ∀ slot < protocol.slots, goal weights found outcome slot (slots slot)

def batchAt (string : List Bytes) (options : Bytes) (data data' : Bytes × Bytes) (copy copy' : Oracle) (slots : ℕ → Sealed) :
    Spot protocol.Name :=
  ⟨_, K.outcomeClaim string options data data' copy copy' slots, protocol.rounds string options data data',
    (protocol.model.copy.1, copy) :: protocol.safeguard.toList.map fun part => (part.copy.1, copy'), S.batchErrors options⟩

def batchSpot (string : List Bytes) (L : Log) (x : Bytes) : Spot protocol.Name :=
  K.batchAt string ((x.drop (protocol.at + 96)).take 2) (dataAt L (digAt x (protocol.at + 32)) (digAt x (protocol.at + 64)))
    (protocol.safeguard.elim ([], []) fun _ => dataAt L (digAt x (protocol.at + 194)) (digAt x (protocol.at + 226)))
    (protocol.model.namedAt L (digAt x (protocol.at + 64)))
    (protocol.safeguard.elim [] fun part => part.namedAt L (digAt x (protocol.at + 226)))
    (sealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength ((x.drop (protocol.at + 96)).take 2)) L (digAt x (protocol.at + 98)))

def spot (string : List Bytes) (L : Log) (x : Bytes) : Spot protocol.Name :=
  if Starts protocol.model.label x then protocol.model.spot string S.modelErrors (K.tied string) L x
  else if Starts protocol.label x then K.batchSpot string L x
  else if Starts protocol.model.sampleLabel x then protocol.model.sampleSpot string S.sampleError S.modelErrors (K.tied string) L x
  else protocol.safeguard.elim (K.batchSpot string L x) fun part =>
    if Starts part.label x then
      part.spot string S.safeguardErrors (fun anchor data copy => S.FixesSafeguard string data copy (extract' anchor)) L x
    else part.sampleSpot string S.sampleError S.safeguardErrors
      (fun anchor data copy => S.FixesSafeguard string data copy (extract' anchor)) L x

def family : Family protocol.Name where
  X := K.places
  bound := error.round
  start g τ := K.spot (stringAt g protocol.randomString) τ (site τ)
  string g g' e := by
    have : stringAt g protocol.randomString = stringAt g' protocol.randomString :=
      List.map_congr_left fun piece _ => by rw [e _ (use_tagged (by omega) _)]
    simp only [this]

theorem nine (y : Bytes) (u : use y = 9) : digAt y 4 ∈ K.places y := by simp [places, u]
theorem seven (y : Bytes) (u : use y = 7) : digAt y protocol.model.rootAt ∈ K.places y := by simp [places, u]
theorem seven' {part} (e : part ∈ protocol.safeguard) (y : Bytes) (u : use y = 7) : digAt y part.rootAt ∈ K.places y := by
  simp [places, u, show protocol.safeguard = some part from e]
theorem six (options y : Bytes) (u : use y = 6) : replyAt protocol.prompts K.words.choose (K.maskLength options) y ∈ K.places y := by
  have m : K.maskLength options ∈ _ := (K.masks.choose_spec.choose_spec options).choose_spec.1
  rcases List.mem_pair.1 m with e | e <;> simp [places, u, e]

include K in
theorem shortBatch : ShortLabel protocol.label := K.label
include K in
theorem shortModel : ShortLabel protocol.model.label := K.model.2.2.2 _ (by simp)
include K in
theorem shortSample : ShortLabel protocol.model.sampleLabel := K.model.2.2.2 _ (by simp)
include K in
theorem batch_not_model (st : Bytes) : ¬ Starts protocol.model.label (firstInput protocol.label st) := fun s => by
  have := K.labels
  rw [eq_of_starts K.shortModel K.shortBatch s] at this
  simp at this
include K in
theorem sample_not (st : Bytes) : ¬ Starts protocol.model.label (firstInput protocol.model.sampleLabel st) ∧
    ¬ Starts protocol.label (firstInput protocol.model.sampleLabel st) := by
  have l := K.labels
  simp only [List.nodup_cons, List.mem_cons, not_or] at l
  exact ⟨fun q => l.2.1.1 (eq_of_starts K.shortModel K.shortSample q), fun q => l.1.2.1 (eq_of_starts K.shortBatch K.shortSample q)⟩
include K in
theorem safeguard_not' {part} (e : protocol.safeguard = some part) {label} (m : label ∈ [part.label, part.sampleLabel]) (st : Bytes) :
    ¬ Starts protocol.model.label (firstInput label st) ∧ ¬ Starts protocol.label (firstInput label st) ∧
      ¬ Starts protocol.model.sampleLabel (firstInput label st) := by
  have l := K.labels
  have s : ShortLabel label := (K.safeguard part e).2.2.2 _ m
  simp only [e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at l
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at l
  exact ⟨fun q => l.2.1 (eq_of_starts K.shortModel s q ▸ List.mem_cons_of_mem _ m),
    fun q => l.1 (eq_of_starts K.shortBatch s q ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)),
    fun q => l.2.2.1 (eq_of_starts K.shortSample s q ▸ m)⟩
include K in
theorem guardSample_not {part} (e : protocol.safeguard = some part) (st : Bytes) : ¬ Starts part.label (firstInput part.sampleLabel st) := fun q => by
  have l := K.labels
  simp only [e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons, List.mem_cons, not_or] at l
  exact l.2.2.2.1.1 (eq_of_starts ((K.safeguard part e).2.2.2 _ (by simp)) ((K.safeguard part e).2.2.2 _ (by simp)) q)

/-- The places and starts of the model's two first steps. -/
theorem model_places (st : Bytes) : digAt (firstInput protocol.model.label st) (protocol.model.at + 2) ∈ K.places (firstInput protocol.model.label st) ∧
    digAt (firstInput protocol.model.label st) (protocol.model.at + 34) ∈ K.places (firstInput protocol.model.label st) := by
  rw [places, use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (starts_first _ _)]
  simp

theorem model_pointPlace (st : Bytes) :
    digAt (firstInput protocol.model.sampleLabel st) protocol.model.pointAt ∈ K.places (firstInput protocol.model.sampleLabel st) := by
  rw [places, use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (K.sample_not st).1,
    if_neg (K.sample_not st).2, if_pos (starts_first _ _)]
  simp

theorem model_sampleSpot (string L st) : K.spot string L (firstInput protocol.model.sampleLabel st) =
    protocol.model.sampleSpot string S.sampleError S.modelErrors (K.tied string) L (firstInput protocol.model.sampleLabel st) := by
  rw [spot, if_neg (K.sample_not st).1, if_neg (K.sample_not st).2, if_pos (starts_first _ _)]

/-- The same for the safeguard. -/
theorem guard_places {part} (e : protocol.safeguard = some part) {label} (m : label ∈ [part.label, part.sampleLabel]) (st : Bytes) :
    K.places (firstInput label st) =
      [digAt (firstInput label st) (part.at + 2), digAt (firstInput label st) (part.at + 34), digAt (firstInput label st) part.pointAt] := by
  have n := K.safeguard_not' e m st
  rw [places, use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg n.1, if_neg n.2.1, if_neg n.2.2, e]
  rfl

theorem guard_spot {part} (e : protocol.safeguard = some part) (string L st) : K.spot string L (firstInput part.label st) =
    part.spot string S.safeguardErrors (fun anchor data copy => S.FixesSafeguard string data copy (extract' anchor)) L (firstInput part.label st) := by
  have n := K.safeguard_not' e (label := part.label) (by simp) st
  rw [spot, if_neg n.1, if_neg n.2.1, if_neg n.2.2, e, Option.elim_some, if_pos (starts_first _ _)]

theorem guard_sampleSpot {part} (e : protocol.safeguard = some part) (string L st) : K.spot string L (firstInput part.sampleLabel st) =
    part.sampleSpot string S.sampleError S.safeguardErrors (fun anchor data copy => S.FixesSafeguard string data copy (extract' anchor)) L
      (firstInput part.sampleLabel st) := by
  have n := K.safeguard_not' e (label := part.sampleLabel) (by simp) st
  rw [spot, if_neg n.1, if_neg n.2.1, if_neg n.2.2, e, Option.elim_some, if_neg (K.guardSample_not e st)]

theorem batchSpot_stable {string} {st : Bytes} {d : Dig} (good : Game.Good K.places H)
    (s : (firstInput protocol.label st, d) :: L <:+ H) :
    K.batchSpot string ((firstInput protocol.label st, d) :: L) (firstInput protocol.label st) = K.batchSpot string H (firstInput protocol.label st) := by
  have m : ∀ o ∈ [32, 64, 98, 194, 226], digAt (firstInput protocol.label st) (protocol.at + o) ∈
      seen K.places ((firstInput protocol.label st, d) :: L) := fun o mo => seen_place List.mem_cons_self (extra_mem (by
    rw [places, use_firstInput, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (K.batch_not_model st),
      if_pos (starts_first _ _)]
    exact List.mem_map_of_mem (f := fun o => digAt (firstInput protocol.label st) (protocol.at + o)) mo))
  rw [batchSpot, batchSpot, dataAt_stable good s (m 32 (by simp)) (m 64 (by simp)),
    dataAt_stable good s (m 194 (by simp)) (m 226 (by simp)), namedAt_stable good s (m 64 (by simp)) K.model.2.1 K.nine,
    sealed_stable good s (m 98 (by simp)) (K.six _)]
  cases e : protocol.safeguard with
  | none => rfl
  | some part => simp only [Option.elim_some, namedAt_stable good s (m 226 (by simp)) (K.safeguard part e).2.1 K.nine]

include K in
theorem string_eq : (drawString protocol.randomString).evaluate h = stringAt (short (fn h)) protocol.randomString := by
  rw [drawString, evaluate_mapM]
  refine List.map_congr_left fun piece m => ?_
  have := K.pieces piece m
  have := length_hInput 11 piece
  rw [evaluate_hash, short_eq (by rw [tagged_eq]; omega)]
  rfl

theorem silent_string : Silent (asks h (drawString protocol.randomString)) := fun y m => by
  simp only [drawString, asks_mapM, asks_hash, List.mem_flatMap, List.mem_singleton] at m
  obtain ⟨a, -, rfl⟩ := m
  rw [use_tagged (by omega)]; omega

/-- What an accepted batch shows in the log H. -/
def Shows (H : Log) (c c' : Commitment) (root : Bytes) (outcome : protocol.Outcome) : Prop :=
  ∃ weights found options, protocol.model.Under H c extract (some weights) ∧
        (∀ part ∈ protocol.safeguard, part.Under H c' extract' found) ∧
        protocol.maskLength outcome = K.maskLength options ∧ ∀ slot < protocol.slots, ∀ e,
          SealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root) slot e →
          goal weights found outcome slot e

/-- **The batch's own proof**, at any family that starts it as K's does, behind the two secrets' checks. -/
theorem batch_rest (Z : Family protocol.Name) (goodZ : Game.Good Z.X H) (good : Game.Good K.places H) (bound : Z.bound = error.round) {string : List Bytes}
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput protocol.label st, d) :: L) = K.batchSpot string ((firstInput protocol.label st, d) :: L) (firstInput protocol.label st))
    (of : Of (fn h) H) (fine : S.Good string) {c c' : Commitment} {model guard : Link protocol.Name}
    (k1 : LinkForm Z h H protocol.model (K.tied string) c model)
    (k2 : ∀ part ∈ protocol.safeguard, LinkForm Z h H part (fun anchor data copy => S.FixesSafeguard string data copy (extract' anchor)) c' guard)
    (k0 : protocol.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) })
    {file root : Bytes} {outcome : protocol.Outcome} {qs : List Bytes}
    (run : Check.Does h (protocol.batchRest string file model guard) (root, outcome) qs) (logged : Logged h H qs) :
    (∃ options, (qs.map (Z.weight (short (fn h)) H)).sum ≤ (S.batchErrors options).sum) ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → K.Shows H c c' root outcome) := by
  unfold Protocol.batchRest at run
  rw [Reading.does_whole] at run
  rw [Reading.read_bind] at run
  obtain ⟨options, _, lo, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slots, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨free, file, lf, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  simp only [] at run
  rw [Reading.does_bind] at run
  obtain ⟨found, _, q3, _, r3, run, rfl⟩ := run
  rw [Reading.does_pure] at run
  obtain ⟨e, rfl, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp only [logged_append] at logged
  obtain ⟨-, l3, -⟩ := logged
  have k2 : ∃ (head names : Dig),
      (∃ a : Bytes, a.length = 32 ∧ guard.statement = a ++ head.bytes ++ names.bytes) ∧
      guard.data = (protocol.safeguard.elim ([], []) fun _ => dataAt H head names) ∧ (∀ e ∈ guard.roots, e.2.1.Regular) ∧
      oraclesAt H guard.roots = (protocol.safeguard.toList.map fun part =>
        (part.copy.1, protocol.safeguard.elim [] fun part => part.namedAt H names)) ∧
      ∃ found, (∀ part ∈ protocol.safeguard, part.Under H c' extract' found) ∧
        ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → protocol.safeguard.isSome →
        S.FixesSafeguard string guard.data (protocol.safeguard.elim [] fun part => part.namedAt H names) found) := by
    cases es : protocol.safeguard with
    | none =>
      obtain rfl := k0 es
      exact ⟨0, 0, ⟨List.replicate 32 0, rfl, (by decide +kernel : List.replicate 96 (0 : UInt8) =
        List.replicate 32 0 ++ Dig.bytes 0 ++ Dig.bytes 0)⟩, rfl, by simp, rfl, none, by simp, by simp⟩
    | some part =>
      obtain ⟨head, names, root, y, e1, e2, e3, e4, my, uy, e5⟩ := k2 part es
      exact ⟨head, names, ⟨_, length_littleEndian _ _, e1⟩, e3, by simpa [e2] using (K.safeguard part es).2.1,
        by simp [e2, oraclesAt, e4], _, fun _ q => Option.some.inj q ▸ ⟨y, my, uy, rfl⟩, fun nb _ => e5 nb⟩
  obtain ⟨head, names, copy, y, e1, e2, e3, e4, my, uy, e5⟩ := k1
  obtain ⟨head', names', ⟨a, la, g1⟩, g3, g2, g4, found, g6, g5⟩ := k2
  have lh : (protocol.model.fileHashes.evaluate h).length = _ := fileHashes_length protocol.model
  generalize protocol.model.fileHashes.evaluate h = fh at lh r3
  rw [e1, g1] at r3
  have lc : (digestBytes c).length = 32 := length_littleEndian _ _
  set st := protocol.configuration ++ fh ++ (digestBytes c ++ head.bytes ++ names.bytes) ++ options ++ root ++ free ++
    (a ++ head'.bytes ++ names'.bytes) with hst
  have ld := Dig.length_bytes
  have x0 : ((firstInput protocol.label st).drop (protocol.at + 96)).take 2 = options := by
    rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes) ++ (options ++ (root ++ free ++
      (a ++ head'.bytes ++ names'.bytes))) by simp [hst]]
    exact first_take _ _ _ _ (by simp [Protocol.at, *]; omega) lo
  have x1 : digAt (firstInput protocol.label st) (protocol.at + 32) = head := by
    rw [show st = (protocol.configuration ++ fh ++ digestBytes c) ++ (head.bytes ++ (names.bytes ++ options ++ root ++ free ++
      (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
      Dig.ofBytes_bytes]
  have x2 : digAt (firstInput protocol.label st) (protocol.at + 64) = names := by
    rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes) ++ (names.bytes ++ (options ++ root ++ free ++
      (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
      Dig.ofBytes_bytes]
  have x3 : digAt (firstInput protocol.label st) (protocol.at + 98) = Dig.ofBytes root := by
    rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options) ++ (root ++ (free ++
      (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) ls]
  have x4 : digAt (firstInput protocol.label st) (protocol.at + 194) = head' := by
    rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ a) ++
      (head'.bytes ++ names'.bytes) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _), Dig.ofBytes_bytes]
  have x5 : digAt (firstInput protocol.label st) (protocol.at + 226) = names' := by
    rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options ++ root ++ free ++ a ++
      head'.bytes) ++ (names'.bytes ++ []) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
      Dig.ofBytes_bytes]
  have eo : oraclesAt H (model.roots ++ guard.roots) = (protocol.model.copy.1, protocol.model.namedAt H names) ::
      protocol.safeguard.toList.map fun part => (part.copy.1, protocol.safeguard.elim [] fun part => part.namedAt H names') := by
    rw [← g4, e2, ← e4]; rfl
  have enf := S.batch _ fine options model.data guard.data
  obtain ⟨cost3, sound⟩ := Z.start_sound goodZ of (errors := S.batchErrors options)
    (claim := K.outcomeClaim _ options model.data guard.data (protocol.model.namedAt H names)
      (protocol.safeguard.elim [] fun part => part.namedAt H names')
      (sealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root))) r3 l3
    (by
      rw [e2]
      exact List.forall_mem_append.2 ⟨by simpa using K.model.2.1, g2⟩) (bound ▸ K.batch _ _ _ _) fun d L s => by
    rw [start, K.batchSpot_stable good s, batchSpot, x0, x1, x2, x3,
      x4, x5, eo, ← e3, ← g3]
    rfl
  refine ⟨⟨options, ?_⟩, fun nb => ?_⟩
  · rw [List.map_append, List.sum_append, Z.weight_silent _ H (silent_fileHashes _), zero_add]
    simpa using cost3
  · obtain ⟨w, ew, fw⟩ := e5 nb
    rw [eo] at sound
    obtain ⟨m, all⟩ := sound nb (enforces_and _ _ _ ((K.masks.choose_spec.choose_spec options).choose_spec.2 _ _ _ _)
      (enf _ _ _ (oracleAt_holds _ _ _) fun part es => by
      rw [show protocol.safeguard = some part from es]; exact oracleAt_holds _ _ _))
    refine ⟨w, found, options, ⟨y, my, uy, ew⟩, g6, m, fun slot lt e se => ?_⟩
    have := all w found fw (g5 nb) slot lt
    rwa [se.eq] at this

theorem batch_sound (good : Game.Good K.places H) (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) protocol.randomString))
    {c c' : Commitment} {files : ProofFiles} {root : Bytes} {outcome : protocol.Outcome} {qs : List Bytes}
    (run : Check.Does h (protocol.checkBatch (c, c') files (none, none)) (root, outcome) qs) (logged : Logged h H qs) :
    (qs.map (K.family.weight (short (fn h)) H)).sum ≤ error.total ∧ ((∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) →
      ∃ weights found options, protocol.model.Under H c extract (some weights) ∧
        (∀ part ∈ protocol.safeguard, part.Under H c' extract' found) ∧
        protocol.maskLength outcome = K.maskLength options ∧ ∀ slot < protocol.slots, ∀ e,
          SealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root) slot e →
          goal weights found outcome slot e) := by
  unfold Protocol.checkBatch at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [K.string_eq] at run
  rw [Check.does_bind] at run
  obtain ⟨model, q1, _, r1, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, q2, _, r2, run, rfl⟩ := run
  simp only [] at r1 r2
  simp only [logged_append] at logged
  obtain ⟨-, l1, l2, l3⟩ := logged
  have k1 := check_linked K.family good of (tied := K.tied _) K.model K.sample (S.ties_model _ fine) (fun st d L => if_pos (starts_first _ _))
    K.model_places (fun st d L => K.model_sampleSpot _ _ st) K.model_pointPlace r1 l1
  have k2 : ∀ part ∈ protocol.safeguard, Linked K.family h H part S.sampleError S.safeguardErrors
      (fun anchor data copy => S.FixesSafeguard _ data copy (extract' anchor)) c' guard q2 := fun part es => by
    rw [show protocol.safeguard = some part from es] at r2
    exact check_linked K.family good of (K.safeguard part es) K.sample (S.ties_safeguard _ fine part es) (fun st d L => K.guard_spot es _ _ st)
      (fun st => by
        show _ ∈ K.places _ ∧ _ ∈ K.places _
        rw [K.guard_places es (by simp)]; simp)
      (fun st d L => K.guard_sampleSpot es _ _ st)
      (fun st => by
        show _ ∈ K.places _
        rw [K.guard_places es (by simp)]; simp) r2 l2
  have k0 : protocol.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) } ∧ q2 = [] := fun es => by
    rw [es] at r2
    exact Check.does_pure.1 r2
  obtain ⟨⟨o3, cost3⟩, sound⟩ := K.batch_rest K.family good good rfl (fun st d L => by
    show K.spot _ _ (firstInput _ _) = _
    rw [spot, if_neg (K.batch_not_model st), if_pos (starts_first _ _)]) of fine k1.form (fun part es => (k2 part es).form) (fun es => (k0 es).1) run l3
  obtain ⟨o1, cost1⟩ := k1.cost
  obtain ⟨o2, cost2⟩ : ∃ o, (q2.map (K.family.weight (short (fn h)) H)).sum ≤ S.sampleError + (S.safeguardErrors o).sum := by
    cases es : protocol.safeguard with
    | none => exact ⟨[], by simp [(k0 es).2]⟩
    | some part => exact (k2 part es).cost
  refine ⟨le_trans ?_ (S.total o1 o2 o3), sound⟩
  simp only [List.map_append, List.sum_append]
  rw [K.family.weight_silent _ H silent_string, zero_add, add_assoc]
  exact add_le_add cost1 (add_le_add cost2 cost3)

end Protocol.RoundByRound.Regular

end FlashProve.Compiler
