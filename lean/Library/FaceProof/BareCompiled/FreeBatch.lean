-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/BareCompiled/FreeBatch.lean: the check of a batch WITH its work, accounted at the family of the marked protocol, which has none. RoundLink's first_sound and check_linked, CostCheck's check_costs,
RoundBatch's batch_rest and batch_sound and RoundMany's batch_costs again, proofs copied; the rounds that run are given apart (Works) from those of the places.
-/
import FaceProof.BareCompiled.FreeRun
import FaceProof.RoundMany

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

section part
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {h : Hash} {H : Log}

/-- Committed.first with other rounds. -/
def Committed.firstWith (part : Committed Name Secret) (T : Bytes → DeterministicOracleAlgorithm Bytes) (R : List Bytes → Bytes → Rounds Name Bytes) (string : List Bytes) (commitment : Commitment) (weightsFile : Bytes)
    (kept : Option Digest) : Check (Bytes × Bytes × Bytes) :=
  Reading.whole weightsFile do
    let options ← read 2
    let sealRoot ← read 32
    let copiesRoot ← read 32
    let index ← read part.indexLength
    guard (options.all (·.toNat ≤ 1) ∧ (← part.commitment sealRoot) = commitment)
    let statement := part.configuration ++ (← part.fileHashes) ++ options ++ sealRoot ++ copiesRoot
    (if kept = none then do
        let anchorRoot ← part.unseal sealRoot
        guard ((← (R string options).startT T part.label statement
          [(part.anchor.1, part.anchor.2, anchorRoot), (part.sealName, part.sealShape, sealRoot)]) = index)
      else do
        guard (kept = some (← part.keep commitment weightsFile))
        set ([] : Bytes))
    pure (options ++ sealRoot ++ copiesRoot ++ index, copiesRoot, index)

def Committed.checkWith (part : Committed Name Secret) (T : Bytes → DeterministicOracleAlgorithm Bytes) (R : List Bytes → Bytes → Rounds Name Bytes) (string : List Bytes) (c : Commitment) (file names : Bytes) : Check (Link Name) :=
  part.firstWith T R string c file none >>= part.second c names

theorem first_free (Z : Family Name) (free : Z.Workless) {T : Bytes → DeterministicOracleAlgorithm Bytes} (tests : Tests T) {R : List Bytes → Bytes → Rounds Name Bytes} (hR : ∀ s o, part.rounds s o = (R s o).marked)
    (good : Good Z.X H) (of : Of (fn h) H) {string : List Bytes} {sampleError : ℝ≥0∞}
    {errors : Bytes → List ℝ≥0∞} {Sep : Oracle → Bytes → Prop} {claim : Oracle → (ℕ → Oracle) → Bytes → Prop} (regular : part.Regular Z.bound errors)
    (small : sampleError ≤ Z.bound) (sample : part.Samples Sep sampleError)
    (enforces : ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Sep anchor point → ∀ options root answer (copies : ℕ → Oracle), root.length = 32 →
      answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) → (part.rounds string options).Enforces
        (claim (sampled (point ++ answer) anchor) copies) [(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] (errors options))
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
      part.spotOf string errors claim ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      ⟨Bytes, Sep (oracleAt ((firstInput part.sampleLabel st, d) :: L) part.anchor.2 (digAt (firstInput part.sampleLabel st) part.pointAt)), sampling Name, [], [sampleError]⟩)
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    {c : Commitment} {weights : Bytes} {r : Bytes × Bytes × Bytes} {qs : List Bytes}
    (r1 : Check.Does h (part.firstWith T R string c weights none) r qs) (logged : Logged h H qs) :
    (∃ options, (qs.map (Z.weight (short (fn h)) H)).sum ≤ sampleError + (errors options).sum) ∧
      (∃ a : Bytes, a.length = 66 ∧ r.1 = a ++ r.2.2) ∧ r.2.2.length = part.indexLength ∧ ∃ y, (y, digOfDigest c) ∈ H ∧ use y = 7 ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → claim (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes r.2.1)) r.2.2) := by
  obtain ⟨head, root', index'⟩ := r
  unfold Committed.firstWith at r1
  rw [Reading.does_whole] at r1
  rw [Reading.read_bind] at r1
  obtain ⟨options, _, lo, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨anchor, _, la, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨copies, _, lc, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨index, _, li, rfl, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.guard_bind] at r1
  obtain ⟨⟨-, ec⟩, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  simp only [if_true] at r1
  rw [Reading.does_bind] at r1
  obtain ⟨_, _, q3, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_pure] at r3
  obtain ⟨e, rfl, rfl⟩ := r3
  obtain ⟨rfl, rfl, rfl⟩ : head = _ ∧ root' = _ ∧ index' = _ := by simpa only [Prod.mk.injEq] using e
  rw [Reading.does_bind] at r1
  obtain ⟨tree, _, _, _, r0, r1, rfl⟩ := r1
  obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, rfl⟩ := does_unseal.1 r0
  rw [Reading.does_bind] at r1
  obtain ⟨found, _, q4, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_guard] at r3
  obtain ⟨rfl, rfl, rfl⟩ := r3
  simp only [Committed.commitment, asks_bind, asks_digestOf, asks_hash, logged_append, logged_cons, logged_nil, evaluate_bind,
    evaluate_digestOf, evaluate_hash, and_true, List.append_nil] at logged ec ⊢
  obtain ⟨⟨-, l7⟩, -, ⟨l1, l0⟩, l4⟩ := logged
  have lsample : ((part.point tree).evaluate h ++ answer).length = 32 + part.answerLength := by
    rw [List.length_append, point_length, lans]
  have opened := openAt_seal good l1 ltree lsample
  have sealed := oracleAt_seal good l1 (by rw [List.length_append, ltree, lsample]; omega)
  rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened sealed
  clear ea
  generalize hfh : part.fileHashes.evaluate h = fh at *
  have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
  set st := part.configuration ++ fh ++ options ++ anchor ++ root' with hst
  have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
    rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ root')) by simp [hst]]
    exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
  have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
    rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ root') by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
  have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes root' := by
    rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (root' ++ []) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
  obtain ⟨okA, okC, reg, -⟩ := regular
  obtain ⟨cost0, sound0⟩ := Z.start_sound good of (errors := [sampleError])
    (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (does_sampling (part := part) tree []) l0 (by simp)
    ⟨by decide, by simpa using small, fun _ => trivial⟩ fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree :=
        first_digAt _ [] _ _ rfl ltree
      rw [start', ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (place' _))) okA, xt]
      rfl
  obtain ⟨cost, sound⟩ := Z.start_free free tests good (errors := errors options) r1 l4 (by simpa [seal_regular] using okA) (hR _ _ ▸ reg _ _) fun d L s => by
    have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem (places st).1)
    rw [start, Committed.spotOf, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
      ← copyAt_stable good s (seen_place List.mem_cons_self (extra_mem (places st).2)) okC, xo, xa, xc, opened, hR]
    rfl
  subst ec
  refine ⟨⟨options, le_trans (le_of_eq ?_) (add_le_add (by simpa using cost0) cost)⟩, ⟨_, by simp [lo, la, lc], rfl⟩, li, _, l7,
    use_tagged (by omega) _, fun nb => ?_⟩
  · have z : ∀ {q : List Bytes}, Silent q → (q.map (Z.weight (short (fn h)) H)).sum = 0 := Z.weight_silent _ H
    rw [show ∀ a, a :: asks h (part.point tree) = [a] ++ asks h (part.point tree) from fun _ => rfl]
    simp only [List.map_append, List.sum_append]
    rw [z (silent_fileHashes part), z (q := [_]), z (q := [_])] <;> simp [use_tagged, use_sealInput]
  · have ya : digAt (tagged 7 (part.frame ++ fh ++ anchor)) part.rootAt = Dig.ofBytes anchor := by
      rw [← List.append_nil anchor, tagged_digAt 7 _ _ _ (by simp [Committed.rootAt, lf]) la, List.append_nil]
    have enf := enforces _ _ (oracleAt_holds _ _ _) (point_length part tree) (sound0 nb (sample _ (oracleAt_holds _ _ _))) options tree answer
      (part.copyAt H (Dig.ofBytes root')) ltree lans fun _ => oracleAt_holds _ _ _
    rw [ya, opened]
    rw [hR] at enf
    exact sound nb (by simpa only [oraclesAt, List.map_cons, List.map_nil, sealed] using enf)

theorem check_free (Z : Family Name) (free : Z.Workless) {T : Bytes → DeterministicOracleAlgorithm Bytes} (tests : Tests T) {R : List Bytes → Bytes → Rounds Name Bytes} (hR : ∀ s o, part.rounds s o = (R s o).marked)
    (good : Good Z.X H) (of : Of (fn h) H) {string : List Bytes} {sampleError : ℝ≥0∞}
    {errors : Bytes → List ℝ≥0∞} {tied : Oracle → Bytes × Bytes → Oracle → Prop} (regular : part.Regular Z.bound errors)
    (small : sampleError ≤ Z.bound) (ties : part.Ties string sampleError errors tied)
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
      part.spot string errors tied ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      part.sampleSpot string sampleError errors tied ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    {c : Commitment} {weights names : Bytes} {link : Link Name} {qs : List Bytes}
    (run : Check.Does h (part.checkWith T R string c weights names) link qs) (logged : Logged h H qs) :
    Linked Z h H part sampleError errors tied c link qs := by
  rw [Committed.checkWith, Check.does_bind] at run
  obtain ⟨⟨head, root, index⟩, q1, q2, r1, r2, rfl⟩ := run
  obtain ⟨l1, l2⟩ := logged_append.1 logged
  obtain ⟨⟨o, cost⟩, ⟨a, la, e⟩, li, y, my, uy, sound⟩ := first_free Z free tests hR good of (Sep := part.TiesAt string errors tied)
    (claim := fun anchor copies index => index.length = part.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ part.copies → part.linked index copy values →
      tied anchor (index, values) (copies copy)) regular small ties (fun _ _ _ _ t => t) start places start' place' r1 l1
  obtain rfl : head = a ++ index := e
  obtain ⟨quiet, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named good la r2 l2
  refine ⟨⟨o, by rwa [List.map_append, List.sum_append, Z.weight_silent _ H quiet, add_zero]⟩, hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => ?_⟩
  rw [e5, ← e6]
  exact sound nb li copy values one le linked

theorem check_freeCosts (Z : Family Name) (free : Z.Workless) {T : Bytes → DeterministicOracleAlgorithm Bytes} (tests : Tests T) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) {R : List Bytes → Bytes → Rounds Name Bytes} (hR : ∀ s o, part.rounds s o = (R s o).marked) {B : ℝ≥0∞}
    {string : List Bytes} {sampleError : ℝ≥0∞} {errors : Bytes → List ℝ≥0∞} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
    (regular : part.Regular Z.bound errors) (small : sampleError ≤ Z.bound)
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
      part.spot string errors tied ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      part.sampleSpot string sampleError errors tied ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    (c : Commitment) (weights names : Bytes) (most : ∀ o, (errors o).sum ≤ B) :
    Check.Costs h H (Family.weight (short (fn h)) Z H) (part.checkWith T R string c weights names) (sampleError + B) := by
  have quiet : ∀ qs, Silent qs → (qs.map (Family.weight (short (fn h)) Z H)).sum = 0 := fun _ => Family.weight_silent _ Z H
  unfold Committed.checkWith Committed.firstWith Committed.second
  refine Check.costs_last (Check.costs_whole ?_) fun r _ => Check.costs_whole ?_
  · refine Reading.costs_read fun options _ lo _ => Reading.costs_read fun anchor _ la _ => Reading.costs_read fun copies _ lc _ =>
      Reading.costs_read fun index _ li _ => ?_
    refine Reading.costs_silent quiet ?_ fun _ => Reading.costs_guard fun _ => Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_
    · rw [asks_commitment]
      exact silent_append.2 ⟨silent_fileHashes part, silent_cons.2 ⟨by rw [Committed.input, use_tagged (by omega)]; omega, silent_nil⟩⟩
    simp only [if_true]
    refine Reading.costs_last (Reading.costs_bind (unseal_costs Z good bad regular.1 small start' place' anchor) fun tree _ l0 r0 => ?_)
      fun _ _ _ => Reading.costs_pure
    obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, eq⟩ := does_unseal.1 r0
    rw [eq] at l0
    have opened := openAt_seal good (logged_cons.1 l0).1 ltree (by rw [List.length_append, point_length, lans])
    rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened
    clear ea eq r0
    refine Reading.costs_last ?_ fun _ _ _ => ?_
    · generalize hfh : part.fileHashes.evaluate h = fh
      have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
      set st := part.configuration ++ fh ++ options ++ anchor ++ copies with hst
      have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
        rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ copies)) by simp [hst]]
        exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
      have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
        rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ copies) by simp [hst]]
        exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
      have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes copies := by
        rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (copies ++ []) by simp [hst]]
        exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
      obtain ⟨okA, okC, reg, -⟩ := regular
      refine (Z.start_freeCosts free tests good bad [] (claim := fun index => index.length = part.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ part.copies →
        part.linked index copy values → tied (part.openAt H (Dig.ofBytes anchor)) (index, values)
          (part.copyAt H (Dig.ofBytes copies) copy)) (by simpa [seal_regular] using okA) (hR _ _ ▸ reg _ _) fun d L s => ?_).mono (most options)
      rw [start, spot_stable good s okA okC (seen_place List.mem_cons_self (extra_mem (places st).1))
        (seen_place List.mem_cons_self (extra_mem (places st).2)), Committed.spot, xo, xa, xc, opened, hR]
      rfl
    · exact Reading.costs_hush (HushR.guard' _) quiet
  · refine Reading.costs_hush (Q := fun _ => True) ?_ quiet
    refine HushR.bind' (HushR.read' _) fun copy _ => HushR.bind' (HushR.read' _) fun root _ => HushR.bind' (HushR.guard' _) fun _ _ => ?_
    refine HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun d hd => ?_
    refine HushR.bind' (HushR.paths' (by simpa using hd)) fun _ _ => HushR.bind' (HushR.read' _) fun values _ =>
      HushR.bind' (HushR.guard' _) fun _ _ => ?_
    refine HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun _ _ => ?_
    exact HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun _ _ => HushR.pure' trivial

end part

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {goal : protocol.Goal} {error : Errors} {h : Hash} {L H : Log}

/-- Rounds with work whose marked forms are the protocol's. -/
structure Protocol.Works (protocol : Protocol Weights Safeguard Verdict) where
  (model safeguard : List Bytes → Bytes → Rounds protocol.Name Bytes)
  batch : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds protocol.Name protocol.Outcome
  isModel : ∀ s o, protocol.model.rounds s o = (model s o).marked
  isSafeguard : ∀ part, protocol.safeguard = some part → ∀ s o, part.rounds s o = (safeguard s o).marked
  isBatch : ∀ s o d d', protocol.rounds s o d d' = (batch s o d d').marked

def Protocol.batchRestWith (protocol : Protocol Weights Safeguard Verdict) (T : Bytes → DeterministicOracleAlgorithm Bytes) (R : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds protocol.Name protocol.Outcome)
    (string : List Bytes) (file : Bytes) (model safeguard : Link protocol.Name) : Check (Bytes × protocol.Outcome) :=
  Reading.whole file do
    let options ← read 2
    let slotsRoot ← read 32
    let free ← read 32
    let statement := protocol.configuration ++ (← protocol.model.fileHashes) ++ model.statement ++ options ++ slotsRoot ++ free ++
      safeguard.statement
    let rounds := R string options model.data safeguard.data
    pure (slotsRoot, ← rounds.startT T protocol.label statement (model.roots ++ safeguard.roots))

def Protocol.Works.checkBatch (W : protocol.Works) (T : Bytes → DeterministicOracleAlgorithm Bytes) (commitments : Commitment × Commitment) (files : ProofFiles) : Check (Bytes × protocol.Outcome) := do
  let string ← drawString protocol.randomString
  let model ← protocol.model.checkWith T W.model string commitments.1 files.weights files.names
  let safeguard ← (match protocol.safeguard with
    | some part => part.checkWith T W.safeguard string commitments.2 files.safeguardWeights files.safeguardNames
    | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) })
  protocol.batchRestWith T W.batch string files.batch model safeguard

namespace Protocol.RoundByRound.Regular
variable {S : protocol.RoundByRound extract extract' goal error} (K : S.Regular)

theorem batch_restFree (Z : Family protocol.Name) (free' : Z.Workless) {T : Bytes → DeterministicOracleAlgorithm Bytes} (tests : Tests T)
    {R : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds protocol.Name protocol.Outcome} (hR : ∀ s o d d', protocol.rounds s o d d' = (R s o d d').marked)
    (goodZ : Game.Good Z.X H) (good : Game.Good K.places H) (bound : Z.bound = error.round) {string : List Bytes}
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput protocol.label st, d) :: L) = K.batchSpot string ((firstInput protocol.label st, d) :: L) (firstInput protocol.label st))
    (fine : S.Good string) {c c' : Commitment} {model guard : Link protocol.Name}
    (k1 : LinkForm Z h H protocol.model (K.tied string) c model)
    (k2 : ∀ part ∈ protocol.safeguard, LinkForm Z h H part (fun anchor data copy => S.FixesSafeguard string data copy (extract' anchor)) c' guard)
    (k0 : protocol.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) })
    {file root : Bytes} {outcome : protocol.Outcome} {qs : List Bytes}
    (run : Check.Does h (protocol.batchRestWith T R string file model guard) (root, outcome) qs) (logged : Logged h H qs) :
    (∃ options, (qs.map (Z.weight (short (fn h)) H)).sum ≤ (S.batchErrors options).sum) ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → K.Shows H c c' root outcome) := by
  unfold Protocol.batchRestWith at run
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
  obtain ⟨cost3, sound⟩ := Z.start_free free' tests goodZ (errors := S.batchErrors options)
    (claim := K.outcomeClaim _ options model.data guard.data (protocol.model.namedAt H names)
      (protocol.safeguard.elim [] fun part => part.namedAt H names')
      (sealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root))) r3 l3
    (by
      rw [e2]
      exact List.forall_mem_append.2 ⟨by simpa using K.model.2.1, g2⟩) (bound ▸ hR _ _ _ _ ▸ K.batch _ _ _ _) fun d L s => by
    rw [start, K.batchSpot_stable good s, batchSpot, x0, x1, x2, x3,
      x4, x5, eo, ← e3, ← g3, batchAt, hR]
  refine ⟨⟨options, ?_⟩, fun nb => ?_⟩
  · rw [List.map_append, List.sum_append, Z.weight_silent _ H (silent_fileHashes _), zero_add]
    simpa using cost3
  · obtain ⟨w, ew, fw⟩ := e5 nb
    rw [eo, ← hR] at sound
    obtain ⟨m, all⟩ := sound nb (enforces_and _ _ _ ((K.masks.choose_spec.choose_spec options).choose_spec.2 _ _ _ _)
      (enf _ _ _ (oracleAt_holds _ _ _) fun part es => by
      rw [show protocol.safeguard = some part from es]; exact oracleAt_holds _ _ _))
    refine ⟨w, found, options, ⟨y, my, uy, ew⟩, g6, m, fun slot lt e se => ?_⟩
    have := all w found fw (g5 nb) slot lt
    rwa [se.eq] at this

theorem batch_free {W : protocol.Works} (free : K.family.Workless) {T : Bytes → DeterministicOracleAlgorithm Bytes} (tests : Tests T) (good : Game.Good K.places H) (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) protocol.randomString))
    {c c' : Commitment} {files : ProofFiles} {root : Bytes} {outcome : protocol.Outcome} {qs : List Bytes}
    (run : Check.Does h (W.checkBatch T (c, c') files) (root, outcome) qs) (logged : Logged h H qs) :
    (qs.map (K.family.weight (short (fn h)) H)).sum ≤ error.total ∧ ((∀ τ, τ <:+ H → ¬ K.family.Bad (short (fn h)) τ) →
      ∃ weights found options, protocol.model.Under H c extract (some weights) ∧
        (∀ part ∈ protocol.safeguard, part.Under H c' extract' found) ∧
        protocol.maskLength outcome = K.maskLength options ∧ ∀ slot < protocol.slots, ∀ e,
          SealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root) slot e →
          goal weights found outcome slot e) := by
  unfold Protocol.Works.checkBatch at run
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
  have k1 := check_free K.family free tests W.isModel good of (tied := K.tied _) K.model K.sample (S.ties_model _ fine) (fun st d L => if_pos (starts_first _ _))
    K.model_places (fun st d L => K.model_sampleSpot _ _ st) K.model_pointPlace r1 l1
  have k2 : ∀ part ∈ protocol.safeguard, Linked K.family h H part S.sampleError S.safeguardErrors
      (fun anchor data copy => S.FixesSafeguard _ data copy (extract' anchor)) c' guard q2 := fun part es => by
    rw [show protocol.safeguard = some part from es] at r2
    exact check_free K.family free tests (W.isSafeguard part es) good of (K.safeguard part es) K.sample (S.ties_safeguard _ fine part es) (fun st d L => K.guard_spot es _ _ st)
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
  obtain ⟨⟨o3, cost3⟩, sound⟩ := K.batch_restFree K.family free tests W.isBatch good good rfl (fun st d L => by
    show K.spot _ _ (firstInput _ _) = _
    rw [spot, if_neg (K.batch_not_model st), if_pos (starts_first _ _)]) fine k1.form (fun part es => (k2 part es).form) (fun es => (k0 es).1) run l3
  obtain ⟨o1, cost1⟩ := k1.cost
  obtain ⟨o2, cost2⟩ : ∃ o, (q2.map (K.family.weight (short (fn h)) H)).sum ≤ S.sampleError + (S.safeguardErrors o).sum := by
    cases es : protocol.safeguard with
    | none => exact ⟨[], by simp [(k0 es).2]⟩
    | some part => exact (k2 part es).cost
  refine ⟨le_trans ?_ (S.total o1 o2 o3), sound⟩
  simp only [List.map_append, List.sum_append]
  rw [K.family.weight_silent _ H silent_string, zero_add, add_assoc]
  exact add_le_add cost1 (add_le_add cost2 cost3)

theorem batch_freeCosts {W : protocol.Works} (free : K.family.Workless) {T : Bytes → DeterministicOracleAlgorithm Bytes} (tests : Tests T) (good : Game.Good K.places H) (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) protocol.randomString))
    (bad : ¬ K.family.Clean (short (fn h)) H) (a₀ : protocol.Outcome) (c c' : Commitment) (files : ProofFiles) :
    Check.Costs h H (K.family.weight (short (fn h)) H) (W.checkBatch T (c, c') files) error.total := by
  have quiet : ∀ qs, Silent qs → (qs.map (K.family.weight (short (fn h)) H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  have startM : ∀ st d L, K.family.start (short (fn h)) ((firstInput protocol.model.label st, d) :: L) =
      protocol.model.spot (stringAt (short (fn h)) protocol.randomString) S.modelErrors (K.tied _) ((firstInput protocol.model.label st, d) :: L)
        (firstInput protocol.model.label st) := fun st d L => if_pos (starts_first _ _)
  have startG := fun part (es : protocol.safeguard = some part) st (d : Dig) (L : Log) =>
    K.guard_spot es (stringAt (short (fn h)) protocol.randomString) ((firstInput part.label st, d) :: L) st
  have placesG : ∀ part, protocol.safeguard = some part → ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ K.family.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ K.family.X (firstInput part.label st) := fun part es st => by
    show _ ∈ K.places _ ∧ _ ∈ K.places _
    rw [K.guard_places es (by simp)]; simp
  have pointG : ∀ part, protocol.safeguard = some part → ∀ st,
      digAt (firstInput part.sampleLabel st) part.pointAt ∈ K.family.X (firstInput part.sampleLabel st) := fun part es st => by
    show _ ∈ K.places _
    rw [K.guard_places es (by simp)]; simp
  have sampleM := fun st (d : Dig) (L : Log) =>
    K.model_sampleSpot (stringAt (short (fn h)) protocol.randomString) ((firstInput protocol.model.sampleLabel st, d) :: L) st
  have sampleG := fun part (es : protocol.safeguard = some part) st (d : Dig) (L : Log) =>
    K.guard_sampleSpot es (stringAt (short (fn h)) protocol.randomString) ((firstInput part.sampleLabel st, d) :: L) st
  have total : (S.sampleError + ⨆ o, (S.modelErrors o).sum) + ((S.sampleError + ⨆ o, (S.safeguardErrors o).sum) + ⨆ o, (S.batchErrors o).sum) ≤
      error.total := by
    rw [ENNReal.add_iSup (fun o => (S.modelErrors o).sum), ENNReal.add_iSup (fun o => (S.safeguardErrors o).sum), ENNReal.iSup_add]
    refine iSup_le fun o1 => ?_
    rw [ENNReal.iSup_add, ENNReal.add_iSup]
    refine iSup_le fun o2 => ?_
    rw [ENNReal.add_iSup, ENNReal.add_iSup]
    refine iSup_le fun o3 => ?_
    rw [← add_assoc]
    exact S.total o1 o2 o3
  refine Check.Costs.mono ?_ total
  unfold Protocol.Works.checkBatch Protocol.batchRestWith
  refine Check.costs_silent quiet silent_string ?_
  rw [K.string_eq]
  refine Check.costs_bind (check_freeCosts K.family free tests good bad W.isModel (tied := K.tied _) K.model K.sample startM K.model_places sampleM K.model_pointPlace c files.weights files.names
    fun o => le_iSup (fun o => (S.modelErrors o).sum) o) fun model l1 r1 => ?_
  refine Check.costs_bind (B := S.sampleError + ⨆ o, (S.safeguardErrors o).sum) (B' := ⨆ o, (S.batchErrors o).sum) ?_ fun guard l2 r2 => Check.costs_whole ?_
  · cases es : protocol.safeguard with
    | none =>
      intro _
      show (([] : List Bytes).map _).sum ≤ _
      simp
    | some part =>
      exact check_freeCosts K.family free tests good bad (W.isSafeguard part es) (K.safeguard part es) K.sample (startG part es) (placesG part es)
        (sampleG part es) (pointG part es) c' files.safeguardWeights
        files.safeguardNames fun o => le_iSup (fun o => (S.safeguardErrors o).sum) o
  · have k1 := check_free K.family free tests W.isModel good of (tied := K.tied _) K.model K.sample (S.ties_model _ fine) startM K.model_places sampleM K.model_pointPlace r1 l1
    have k2 : ∃ (head names : Dig),
        (∃ a : Bytes, a.length = 32 ∧ guard.statement = a ++ head.bytes ++ names.bytes) ∧
        guard.data = (protocol.safeguard.elim ([], []) fun _ => dataAt H head names) ∧ (∀ e ∈ guard.roots, e.2.1.Regular) ∧
        oraclesAt H guard.roots = (protocol.safeguard.toList.map fun part =>
          (part.copy.1, protocol.safeguard.elim [] fun part => part.namedAt H names)) := by
      cases es : protocol.safeguard with
      | none =>
        rw [es] at r2
        rw [Check.does_pure] at r2
        obtain ⟨rfl, -⟩ := r2
        exact ⟨0, 0, ⟨List.replicate 32 0, rfl, (by decide +kernel : List.replicate 96 (0 : UInt8) =
          List.replicate 32 0 ++ Dig.bytes 0 ++ Dig.bytes 0)⟩, rfl, by simp, rfl⟩
      | some part =>
        rw [es] at r2 l2
        obtain ⟨-, head, names, root, y, e1, e2, e3, e4, -, -, -⟩ := check_free K.family free tests (W.isSafeguard part es) good of
          (K.safeguard part es) K.sample (S.ties_safeguard _ fine part es) (startG part es) (placesG part es) (sampleG part es) (pointG part es) r2 l2
        exact ⟨head, names, ⟨_, length_littleEndian _ _, e1⟩, e3, by simpa [e2] using (K.safeguard part es).2.1,
          by simp [e2, oraclesAt, e4]⟩
    obtain ⟨-, head, names, copy, y, e1, e2, e3, e4, -, -, -⟩ := k1
    obtain ⟨head', names', ⟨a, la, g1⟩, g3, g2, g4⟩ := k2
    refine Reading.costs_read fun options _ lo _ => Reading.costs_read fun root _ ls _ => Reading.costs_read fun spare _ lf _ => ?_
    refine Reading.costs_silent quiet (silent_fileHashes _) fun _ => ?_
    refine Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure
    have lh : (protocol.model.fileHashes.evaluate h).length = _ := fileHashes_length protocol.model
    generalize protocol.model.fileHashes.evaluate h = fh at lh
    rw [e1, g1]
    have lc : (digestBytes c).length = 32 := length_littleEndian _ _
    set st := protocol.configuration ++ fh ++ (digestBytes c ++ head.bytes ++ names.bytes) ++ options ++ root ++ spare ++
      (a ++ head'.bytes ++ names'.bytes) with hst
    have ld := Dig.length_bytes
    have x0 : ((firstInput protocol.label st).drop (protocol.at + 96)).take 2 = options := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes) ++ (options ++ (root ++ spare ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst]]
      exact first_take _ _ _ _ (by simp [Protocol.at, *]; omega) lo
    have x1 : digAt (firstInput protocol.label st) (protocol.at + 32) = head := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c) ++ (head.bytes ++ (names.bytes ++ options ++ root ++ spare ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
        Dig.ofBytes_bytes]
    have x2 : digAt (firstInput protocol.label st) (protocol.at + 64) = names := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes) ++ (names.bytes ++ (options ++ root ++ spare ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
        Dig.ofBytes_bytes]
    have x3 : digAt (firstInput protocol.label st) (protocol.at + 98) = Dig.ofBytes root := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options) ++ (root ++ (spare ++
        (a ++ head'.bytes ++ names'.bytes))) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) ls]
    have x4 : digAt (firstInput protocol.label st) (protocol.at + 194) = head' := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options ++ root ++ spare ++ a) ++
        (head'.bytes ++ names'.bytes) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _), Dig.ofBytes_bytes]
    have x5 : digAt (firstInput protocol.label st) (protocol.at + 226) = names' := by
      rw [show st = (protocol.configuration ++ fh ++ digestBytes c ++ head.bytes ++ names.bytes ++ options ++ root ++ spare ++ a ++
        head'.bytes) ++ (names'.bytes ++ []) by simp [hst], first_digAt _ _ _ _ (by simp [Protocol.at, *]; omega) (ld _),
        Dig.ofBytes_bytes]
    have eo : oraclesAt H (model.roots ++ guard.roots) = (protocol.model.copy.1, protocol.model.namedAt H names) ::
        protocol.safeguard.toList.map fun part => (part.copy.1, protocol.safeguard.elim [] fun part => part.namedAt H names') := by
      rw [← g4, e2, ← e4]; rfl
    refine (K.family.start_freeCosts free tests good bad a₀ (errors := S.batchErrors options)
      (claim := K.outcomeClaim (stringAt (short (fn h)) protocol.randomString) options model.data guard.data (protocol.model.namedAt H names)
        (protocol.safeguard.elim [] fun part => part.namedAt H names')
        (sealedAt protocol.prompts K.words.choose protocol.slots (K.maskLength options) H (Dig.ofBytes root)))
      (by
        rw [e2]
        exact List.forall_mem_append.2 ⟨by simpa using K.model.2.1, g2⟩) (W.isBatch _ _ _ _ ▸ K.batch _ _ _ _) fun d L s => ?_).mono
      (le_iSup (fun o => (S.batchErrors o).sum) options)
    show K.spot _ _ (firstInput _ _) = _
    rw [spot, if_neg (K.batch_not_model st), if_pos (starts_first _ _), K.batchSpot_stable good s, batchSpot,
      x0, x1, x2, x3, x4, x5, eo, ← e3, ← g3, batchAt, W.isBatch]

theorem workless (W : protocol.Works) : K.family.Workless := fun g τ => by
  have batch : ∀ s L x, (K.batchSpot s L x).rounds.WorkAtMost 0 := fun s L x => by
    show (protocol.rounds _ _ _ _).WorkAtMost 0
    rw [W.isBatch]; exact marked_none _
  have either : ∀ {c : Prop} [Decidable c] {a b : Spot protocol.Name}, a.rounds.WorkAtMost 0 → b.rounds.WorkAtMost 0 → (if c then a else b).rounds.WorkAtMost 0 :=
    fun {c} _ _ _ x y => by
      by_cases z : c
      · rw [if_pos z]; exact x
      · rw [if_neg z]; exact y
  refine either ?_ (either (batch _ _ _) (either (fun _ => trivial) ?_))
  · show (protocol.model.rounds _ _).WorkAtMost 0
    rw [W.isModel]; exact marked_none _
  cases e : protocol.safeguard with
  | none => exact batch _ _ _
  | some part =>
    refine either ?_ fun _ => trivial
    show (part.rounds _ _).WorkAtMost 0
    rw [W.isSafeguard part e]; exact marked_none _

end Protocol.RoundByRound.Regular

/-! ## The marked protocol -/

def Committed.marked {Name Secret : Type} (part : Committed Name Secret) : Committed Name Secret :=
  { part with rounds := fun string options => (part.rounds string options).marked }

def Protocol.marked (p : Protocol Weights Safeguard Verdict) : Protocol Weights Safeguard Verdict :=
  { p with
    model := p.model.marked
    safeguard := p.safeguard.map (·.marked)
    rounds := fun string options data data' => (p.rounds string options data data').marked }

variable {p : Protocol Weights Safeguard Verdict}

theorem forall_marked {P : Committed p.Name Safeguard → Prop} : (∀ part ∈ p.marked.safeguard, P part) ↔ ∀ part ∈ p.safeguard, P part.marked := by
  show (∀ part ∈ p.safeguard.map (·.marked), P part) ↔ _
  cases p.safeguard <;> simp

theorem toList_marked {α : Type} (f : Committed p.marked.Name Safeguard → α) :
    p.marked.safeguard.toList.map f = p.safeguard.toList.map fun part => f part.marked := by
  show (p.safeguard.map (·.marked)).toList.map f = _
  cases p.safeguard <;> rfl

def Protocol.works (p : Protocol Weights Safeguard Verdict) : p.marked.Works where
  model := p.model.rounds
  safeguard := p.safeguard.elim (fun _ _ => .reject) (·.rounds)
  batch := p.rounds
  isModel _ _ := rfl
  isSafeguard part e s o := by
    obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.1 (show p.safeguard.map (·.marked) = some part from e)
    rw [eq]; rfl
  isBatch _ _ _ _ := rfl

theorem works_checkBatch (p : Protocol Weights Safeguard Verdict) (c files) : p.works.checkBatch asked c files = p.checkBatch c files (none, none) := by
  unfold Protocol.Works.checkBatch Committed.checkWith Committed.firstWith Protocol.batchRestWith
  simp only [startT_asked]
  obtain ⟨_, _, _, _, _, _, safeguard⟩ := p
  cases safeguard <;> rfl

variable {goal : p.Goal}

/-- The record of the protocol without work is one of the marked protocol. -/
def Protocol.RoundByRound.marked (r : p.withoutWork.RoundByRound extract extract' goal error) : p.marked.RoundByRound extract extract' goal error where
  Good := r.Good
  Fixes := r.Fixes
  FixesSafeguard := r.FixesSafeguard
  Separates := r.Separates
  SeparatesSafeguard := r.SeparatesSafeguard
  sampleError := r.sampleError
  sample := ⟨r.sample.1, forall_marked.2 (forall_withoutWork.1 r.sample.2)⟩
  modelErrors := r.modelErrors
  safeguardErrors := r.safeguardErrors
  batchErrors := r.batchErrors
  string := r.string
  total := r.total
  model s good anchor point h l apart options root answer copies a b c := (marked_enforces _ _ _).2 (r.model s good anchor point h l apart options root answer copies a b c)
  safeguard s good := forall_marked.2 fun part m anchor point h l apart options root answer copies a b c =>
    (marked_enforces _ _ _).2 (forall_withoutWork.1 (r.safeguard s good) part m anchor point h l apart options root answer copies a b c)
  batch s good options data data' copy copy' slots h h' := by
    rw [show p.marked.safeguard.isSome = p.safeguard.isSome from Option.isSome_map, toList_marked (p := p)]
    exact (marked_enforces _ _ _).2 (batch_withoutWork r s good options data data' copy copy' slots h (forall_marked.1 h'))

theorem Committed.marked_regular {Name Secret : Type} {part : Committed Name Secret} {bound errors} (k : part.withoutWork.Regular bound errors) : part.marked.Regular bound errors :=
  ⟨k.1, k.2.1, fun s o => Compiler.marked_regular _ (k.2.2.1 s o) le_rfl le_rfl, k.2.2.2⟩

theorem Protocol.RoundByRound.Regular.marked {r : p.withoutWork.RoundByRound extract extract' goal error} (k : r.Regular) : (Protocol.RoundByRound.marked r).Regular where
  model := Committed.marked_regular k.model
  safeguard := forall_marked.2 fun part m => Committed.marked_regular (forall_withoutWork.1 k.safeguard part m)
  sample := k.sample
  batch s o d d' := marked_regular _ (k.batch s o d d') le_rfl le_rfl
  masks := k.masks.imp fun _ => Exists.imp fun _ h options => (h options).imp fun _ q => ⟨q.1, fun s d d' o => (marked_enforces _ _ _).2 (q.2 s d d' o)⟩
  words := k.words
  labels := by
    have := k.labels
    rw [List.flatMap_def] at this ⊢
    rw [toList_withoutWork (p := p)] at this
    rw [toList_marked (p := p)]
    exact this
  label := k.label
  pieces := k.pieces

end FlashProve.Compiler
