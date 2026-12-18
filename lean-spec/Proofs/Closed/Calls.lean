-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Executable
import Proofs.Extra.ArgumentCalls
import Proofs.Extra.Calls

/-! The program's further calls on a closed protocol, and its keys. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Closed
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Picked Proofs.Steps Proofs.Calls KL.Entry
open KL.Klv hiding fits checked
open KL.Hash (blake)
open Quick.Run (L)
variable (c : Closed)

theorem separated_eq : c.separated = interp c.files c.V (ownLabels c.V) := letI := intake fun _ => c
  (congrArg (KeyedIOP.under · _) (keyed (fun _ => c) 0)).symm.trans ((chosen (fun _ => c) 0).interpret (ownLabels c.V))
/-- The three published keys pass. -/
def _root_.Statements.KeyedIOP.KeysPass {D} (I : KeyedIOP D) (p : I.iop.BatchLayout) : Prop :=
  ∀ check ∈ [I.iop.keyPasses p (I.key p), I.iop.weights.keyPasses (I.commitKey p false), I.iop.safeguard.keyPasses (I.commitKey p true)], check.evaluate blake2bHash = true
/-- A fact on the IOP, its layouts and keys is one on the description's. -/
theorem at_own {φ : ∀ P : HolographicProtocol, (P.BatchLayout → IndexKey) → (P.BatchLayout → Bool → IndexKey) → Prop}
    (k : φ c.V.iop (fun p => (c.files.raw p.1).key p) fun p => (c.files.raw p.1).commitKey p) : φ c.separated.iop c.separated.key c.separated.commitKey := by
  rw [separated_eq]; simp only [interp, Fin.ofNat_val_eq_self]
  have move {P Q} (e : P = Q) {a b a' b'} (x : a ≍ a') (y : b ≍ b') (k : φ Q a' b') : φ P a b := by subst e; cases x; cases y; exact k
  exact move (own_iop c.V) .rfl .rfl k

variable {c} {i : Fin (c.V.last + 1)} {K : Kept}
/-- The program. -/
def run (K : Kept) (key : ByteArray) (log : Bool) (bytes : Option Bytes) (C : Commitment) (proof : ProofStrings) (requests : List (ProofRequest × Bytes × Bytes)) (bySlot : List SlotRequest) : List Bool × List Bool :=
  let b := List.toByteArray
  verifyClosed K key log C proof.safeguardCommitment proof.shared (bytes.map b) proof.links
    (requests.map fun (r, client, opening) => ⟨(r.score :: r.prompt, r.output, b client), r.bits, b opening⟩) (bySlot.map fun x => ⟨x.slot, x.bits, b x.opening⟩)

theorem takes_of_read {P : HolographicProtocol} {p key files cs l all h slot v I} (index : P.index p = some I) (y : (P.readOpenings cs (p, key, files) l all).evaluate h slot = some v) :
    P.Takes (ruledHash h) p key files.weights.key files.safeguard.key := by
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at y
  change (Check.at _ _).bind _ = _ at y
  simp only [Check.at_bind, HolographicProtocol.checkBatch_split _ index, Option.bind_eq_some_iff] at y
  obtain ⟨_, ⟨_, ⟨_, a, _, b, _, d, -⟩, -⟩, -⟩ := y
  exact ⟨by rw [index]; exact a, b, d⟩

theorem Runs.passes (runs : c.Runs i K) {q} (t : let raw := c.files.raw i; c.V.iop.Takes (ruledHash blake2bHash) ⟨i, q⟩ (raw.key (P := c.V.iop) ⟨i, q⟩) (raw.commitKey (P := c.V.iop) ⟨i, q⟩ false) (raw.commitKey (P := c.V.iop) ⟨i, q⟩ true)) :
    ∃ k ∈ K.sealedAll (L (c.indexCommitments i)), sealsPass K (c.indexCommitments i) := by
  obtain ⟨⟨R, ready, rfl⟩, ⟨form, once, apart⟩, key⟩ := runs
  rw [Proofs.Hash.blake2bHash_eq] at t
  replace t := ((c.V.outers_room ⟨i, q⟩).takes_iff _ _ _ _).1 t
  rw [key q] at t
  obtain ⟨_, form⟩ := Option.isSome_iff_exists.1 form
  exact KL.Final.Once.Proof.takes (setup := c.V.rooms.setup i) ready (c.V.formedOnce i) (c.V.formed i).2.1 form once apart t

attribute [local irreducible] sealsPass Kept.sealedAll HolographicProtocol.readOpenings DeterministicAlgorithm.evaluate HolographicProtocol.Takes RawVerifierDescription.key RawVerifierDescription.commitKey in
theorem Runs.lean (runs : c.Runs i K) (log C) (layout : Option Bytes) (π : ProofStrings) (a b) :
    verifyClosed K (c.indexCommitments i) log C π.safeguardCommitment π.shared (layout.map List.toByteArray) π.links a b = leanVerifier c.V i (c.files.raw i) ⟨"", C, layout, π, a, b⟩ := by
  by_cases pass : ∃ k ∈ K.sealedAll (L (c.indexCommitments i)), sealsPass K (c.indexCommitments i)
  · obtain ⟨R, ready, rfl⟩ := runs.kept; obtain ⟨k, s, yes⟩ := pass
    exact closed_eq c.V i (raw := c.files.raw i) ready (c.kind i) s yes ..
  unfold verifyClosed
  rw [Option.filter_eq_none_iff.2 fun k s y => pass ⟨k, s, y⟩]
  refine (verdicts_none ..).trans ?_
  unfold leanVerifier; split; · rfl
  rename_i p m
  obtain ⟨j, q⟩ := p
  obtain rfl : j = i := by
    have own := (placements c.V).1 i layout ⟨j, q⟩
    simp only [layoutOf, Fin.ofNat_val_eq_self, Nat.le_of_lt_succ i.2, true_and] at own
    exact Fin.ext (own m)
  refine Eq.symm ((decisions_eq ..).trans ?_)
  have no cs l x v : (c.V.iop.readOpenings cs ((c.files.raw j).proof (P := c.V.iop) ⟨j, q⟩ π) l false).evaluate blake2bHash x ≠ some v := fun y => pass (runs.passes (takes_of_read (c.V.index_eq ⟨j, q⟩) y))
  simp only [no, and_false, decide_false]; rfl

/-- **Requests by slot too.** -/
theorem checksSlots (runs : c.Runs i K) (log bytes C proof requests bySlot) : run K (c.indexCommitments i) log bytes C proof requests bySlot = c.separated.answerWithSlots i bytes C proof requests bySlot := by
  rw [separated_eq]; exact (runs.lean ..).trans (lean_eq "" i bytes C proof requests bySlot)
variable (c) in
theorem slotQueries (C C' x proof) : (c.separated.iop.checkWithoutMessages C C' x proof).run.toRandomized.QueryBound (2 ^ 49) := by
  letI := intake fun _ => c
  revert proof; rw [separated, ← keyed (fun _ => c) 0]
  exact fun π => (Opened.fewQueries ⟨checked (fun _ => c) 0, ownLabels c.V⟩).2 C C' ⟨[], [], 0, 0⟩ π [] x _ (.tail _ (.head _))

attribute [local irreducible] run KeyedIOP.answer VerifierInputs.Accepted KeyedIOP.inputsOfCall in
/-- **Without links the program checks the keys and runs the verifiers of the argument.** -/
theorem runsArgument (runs : c.Runs i K) (log bytes) : let P := c.protocol; ∀ p ∈ P.batchLayout i bytes, ∀ C (strings : ProofStrings), strings.links = (none, none) → ∀ r opening,
    let inputs : VerifierInputs P.argument := P.toKeyed.inputsOfCall _ _ _ P.publishedSeparators p C strings opening
    (run K (c.indexCommitments i) log bytes C strings [(encode P.spec.resolvedText r, strings.slotString, opening)] []).1 = [true] ↔ c.separated.KeysPass p ∧ inputs.Accepted r blake2bHash := by
  intro P p m C π e r opening inputs
  rw [checksSlots runs]
  refine (answer_iff (R := specRelation) (I := P.toKeyed) (x := P.publishedSeparators) (read := ⟨_, fun G => ⟨P.read.constraints P.spec.resolvedText G, []⟩, encode P.spec.resolvedText⟩) m e r).trans (and_congr_left' ?_)
  simp only [KeyedIOP.KeysPass, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl

/-- The published keys are these. -/
def _root_.Statements.KeyedIOP.Publishes {D} (I : KeyedIOP D) (keys : I.iop.Keys) : Prop := ∀ p, I.key p = keys.indexKey p ∧ (I.commitKey p false, I.commitKey p true) = keys.commitKeys

theorem disclosed_pass {D} {I : KeyedIOP D} {keys : I.iop.Keys} (same : I.Publishes keys) {x view} (pass : I.iop.DisclosedPass x blake2bHash keys.commitKeys keys.indexKey view)
    {p shown strings own} (m : (some (p, shown), strings, own) ∈ view.proofs) {i bytes} (read : I.batchLayout i bytes = some p) :
    I.answer i bytes view.key.commitment strings (shown.zipWith (fun (_, r) pair => (r, pair)) own) = shown.map fun _ => true := by
  obtain ⟨held, named, each⟩ := pass.2 _ _ _ m
  obtain ⟨a, b⟩ := Prod.mk.inj ((same p).2.trans held.symm)
  have all {α β γ} {R : α → β → Prop} {l l'} (k : List.Forall₂ R l l') {f : α → β → γ} {t : γ → Bool} (yes : ∀ x y, R x y → t (f x y) = true) : (l.zipWith f l').map t = l.map fun _ => true := by
    induction k <;> simp_all
  rw [KeyedIOP.answer]
  simp only [KeyedIOP.passes, read, Option.any_some, a, b, (same p).1, named]
  exact all each fun ⟨_, _⟩ ⟨_, _⟩ ok => named ▸ ok.2

/-- **Under the indexer's keys the program accepts honest proofs.** -/
theorem acceptsHonest [c.Whole] (runs : c.Runs i K) {chosen} (covered : c.bound.Covers chosen ∧ chosen.batches ≤ 2 ^ 15) : let I := c.separated
    ∀ secrets, ∀ x ∈ I.provers c.prover secrets, ∀ keys ∈ I.iop.generateKeys.evaluate blake2bHash, I.Publishes keys →
    let Z := I.batchProver (c.spec.onTensors tensorReaders).IsValid x.provers chosen secrets
    ∀ n k (session : Z.Session n k), ∀ view ∈ ((session.real keys).run blake2bHash).support, ∀ p disclosed strings own, (some (p, disclosed), strings, own) ∈ view.proofs →
    ∀ log bytes, I.batchLayout i bytes = some p →
      (run K (c.indexCommitments i) log bytes view.key.commitment strings (disclosed.zipWith (fun (_, r) pair => (r, pair)) own) []).1 = disclosed.map fun _ => true := by
  letI := intake fun _ => c
  simp only [checksSlots runs]
  rw [separated, ← keyed (fun _ => c) 0]
  exact fun secrets x u keys made same n k session view v _ _ _ _ m _ _ read => disclosed_pass same
    ((Proved.batchProversAreComplete { proving (fun _ => c) 0 with separators := ownLabels c.V, chosen, covered }).2 secrets x u _ keys made n k session view v) m read

variable (c) in
/-- **The indexer's keys pass**, each layout has an index, and commit proofs don't read the string. -/
theorem makesKeys : let P := c.separated.iop
    (∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash, ∀ p, ∀ check ∈ [P.keyPasses p (keys.indexKey p), P.weights.keyPasses keys.commitKeys.weights, P.safeguard.keyPasses keys.commitKeys.safeguard], check.evaluate hash = true) ∧
    (∀ p, (P.index p).isSome) ∧ ∀ linking draw draw' key cm π hash,
      (P.weights.verify false linking draw key cm π).evaluate hash = (P.weights.verify false linking draw' key cm π).evaluate hash ∧
      (P.safeguard.verify true linking draw key cm π).evaluate hash = (P.safeguard.verify true linking draw' key cm π).evaluate hash := by
  have e : c.separated.iop = c.V.iop := (congrArg (·.iop) c.separated_eq).trans (own_iop c.V)
  have alone := schemes_alone (V := c.V) (ownLabels c.V)
  rw [Honest.own_iop] at alone; rw [e]
  refine ⟨fun h keys m p => ?_, fun p => congrArg Option.isSome (c.V.index_eq p), fun _ _ _ _ _ _ _ => alone ..⟩
  cases (DeterministicAlgorithm.evaluate_bind ..).symm.trans m
  have k := (Proved.indexerKeysPass c.V).2 h
  exact List.forall_mem_cons.2 ⟨(k.2.2 p).2, List.forall_mem_cons.2 ⟨k.1, List.forall_mem_singleton.2 k.2.1⟩⟩

theorem packed_back {P : HolographicProtocol} {p : P.BatchLayout} {M W G} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {Y : KL.Paths.Outer modes} (k : P.Outers p m modes Y)
    {key a b} (t : P.Takes (ruledHash FlashProve.blake2b) p key a b) {raw : RawVerifierDescription} (e : L raw.indexCommitments = P.packed p key a b) :
    (raw.key p, raw.commitKey p false, raw.commitKey p true) = (key, a, b) := by
  have u := (k.takes_iff _ _ _ _).1 t; rw [← e] at u
  have v := (raw_src raw k (tag := key.tag) u).2 ⟨⟨[], [], none, {}⟩, ⟨[], [], none, {}⟩, default, [], []⟩
  obtain ⟨_, _, _, _, _, _, Y, _, I, B, -, unpack⟩ := k
  have ne := (unpack _ _ _ u.1 u.2).2.2.2
  have back {key a b} (e : L raw.indexCommitments = P.packed p key a b) := HolographicProtocol.unpacked_packed B.index (by_contra fun f => ne (e.trans (if_neg f)))
  have w : L raw.indexCommitments = P.packed p (raw.key p) (raw.commitKey p false) (raw.commitKey p true) := (congrArg (·.2.1) v).symm
  rw [← back w, ← back e, ← w, ← e, show (raw.key p).tag = key.tag from congrArg (·.1.2) v]

variable (c) in
/-- **The indexer's keys under BLAKE2b can be published**, in the form that the program reads. -/
theorem honestKeys : ∃ bytes, let c' : Closed := { c with indexCommitments := bytes }
    (∀ keys ∈ c'.separated.iop.generateKeys.evaluate blake2bHash, c'.separated.Publishes keys) ∧
    ∀ i K, (∃ R ∈ (c.V.variant i).ahead (), K = keptOf (c.V.contents i).schedules R) → (K.sealed []).isSome ∧ K.formedOnce ∧ (c.V.variant i).RowsApart → c'.Runs i K := by
  let P := c.V.iop; let x := P.makeKeys.evaluate blake2bHash
  let f (p : P.BatchLayout) := P.packed p (x.2 p).key x.1.1 x.1.2
  have one i q q' : f ⟨i, q⟩ = f ⟨i, q'⟩ := by
    simp only [f, x, keys_eval, HolographicProtocol.indexer, DeterministicAlgorithm.evaluate_bind]; rfl
  choose q _ using Front.served c.V
  refine ⟨fun i => (f ⟨i, q i⟩).toByteArray, ?_⟩
  intro c'
  have e (p : P.BatchLayout) : L (c'.files.raw p.1).indexCommitments = f p := (Quick.Run.L_toByteArray _).trans (one ..)
  have back (p : P.BatchLayout) := packed_back (c.V.outers_room p) (by
    obtain ⟨v, w, u⟩ := (Proved.indexerKeysPass c.V).2 blake2bHash; replace u := (decides_iff _).1 (u p).2
    rw [Check.at_bind, Check.at_liftM, Option.bind_some] at u; rw [← Proofs.Hash.blake2bHash_eq]
    exact ⟨Option.eq_some_of_isSome u, takes_iff.1 v, takes_iff.1 w⟩) (e p)
  refine ⟨c'.at_own (φ := fun P a b => ∀ keys ∈ P.generateKeys.evaluate blake2bHash, ∀ p, a p = keys.indexKey p ∧ (b p false, b p true) = keys.commitKeys) fun keys m p => ?_, fun i K a b => ⟨a, b, fun q => ?_⟩⟩
  · cases (DeterministicAlgorithm.evaluate_bind ..).symm.trans m; exact Prod.mk.inj (back p)
  · exact (congrArg (fun y : _ × _ × _ => P.packed ⟨i, q⟩ y.1 y.2.1 y.2.2) (back ⟨i, q⟩)).trans (e ⟨i, q⟩).symm

/-- **Keys that klv seal takes pass.** -/
theorem sealedKeysPass {first v out} (holds : Holds c.V i first) (seals : sealingAll v (blake false first) first (c.indexCommitments i) = some out) :
    ∀ p, c.separated.iop.indexOf p = i → c.separated.KeysPass p := by
  refine c.at_own (φ := fun P a b => ∀ p, P.indexOf p = i → ∀ check ∈ [P.keyPasses p (a p), P.weights.keyPasses (b p false), P.safeguard.keyPasses (b p true)], check.evaluate blake2bHash = true) fun p e => ?_
  obtain rfl : p.1 = i := Fin.ext e
  obtain ⟨R, ready, r⟩ := holds
  obtain ⟨-, _, r', k, s, -, y, -⟩ := sealingAll_some seals; cases r.symm.trans r'
  obtain ⟨tag, tags⟩ := KL.Final.Once.Proof.tagged (files := c.V.rooms.setup p.1) ready s y
  exact takes_of (raw_src _ (c.V.outers_room p) (taken_of (raw := c.files.raw p.1) (S := c.V.rooms.setup p.1) ready s y tags _)).1

end Proofs.Closed
