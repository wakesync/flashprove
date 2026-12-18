-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveEqualityInterpreter
import Proofs.Core.Many
import Proofs.Earlier.OldEquality
import Proofs.Extra.EqualStamps
import Proofs.MasterPicked.Check

/-! Parameters of equality proofs are read as a verifier description with an equality description. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound KL.Bond KL.Klv KL.Main

abbrev Params := SameWeightsParameters flashProveTranslator flashProveSameWeightsTranslator

/-- What a master format compares. -/
def comparedBy (V : ParsedVerifierDescription) (E : MasterComparison V) : Compared :=
  if E.Full then none else some (E.master.layout.map fun x => (x.n.layer, x.n.key))

/-- What the checks give. -/
structure Reads (d : VerifierDescription) (e : SameWeightsDescription) (V : ParsedVerifierDescription) (E : SameWeightsVerifierDescription V) : Prop where
  chose : Chosen d V
  picked : chosen (e.ReadAs d) = some ⟨V, E⟩
  parsed : e.parsed = some E.contents
  papers : papers e.raw.texts = .ok (E.contents.papers, true)
  read : (d.raw 0).ReadAs (V.variant 0)
  taken : ∃ said ∈ statement (d.raw 0).statement (d.raw 0).tokens (V.contents 0).schedules (V.contents 0).layout, Speaks false E.contents said ∧
    KL.Listed.listed (E.contents.on (V.contents 0).schedules false) E.contents.proofs ∧ hashed false e.raw.texts (V.contents 0).schedules E.contents
  slots : E.iop.maxBatchSize () = 1
  bits : E.parameters.bitsBound = 1
  kept : ∃ kept file, keepTold (d.raw 0).statement (d.raw 0).tokens e.raw.certificates (d.raw 0).pin e.raw.pin (d.raw 0).texts e.raw.texts e.note = some kept ∧
    sealing (KL.Hash.blake false kept) kept e.raw.indexCommitments = some file ∧ e.cached d = some file ∧ (KL.Entry.noteOf file).endsWith ". " = !E.contents.alone ∧
    ∃ K ∈ E.contents.ahead (V.contents 0).schedules (V.contents 0).layout false (), readKept kept = some (keptOf (E.contents.on (V.contents 0).schedules false) K)

attribute [local irreducible] readKept writeKept KL.Entry.noteOf KL.Hash.blake in
theorem reads_of {d e V x} (c : Chosen d V) (passes : checkSameWeights d e = some x) : ∃ E, Reads d e V E ∧ x = comparedBy V (some E) := by
  obtain ⟨R, parsed, k⟩ := Option.bind_eq_some_iff.1 passes
  obtain ⟨⟨stored, slots, bits⟩, k⟩ := Option.ite_none_right_eq_some.1 k
  obtain ⟨file, stored⟩ := Option.isSome_iff_exists.1 stored
  obtain ⟨kept, m, seals⟩ := Option.bind_eq_some_iff.1 stored
  have read : (d.raw 0).ReadAs (V.variant 0) := c.is.2 0
  obtain ⟨_, -, -, _, -, -, -, note⟩ := sealing_some seals
  obtain ⟨keeps, B, b0, -, named, -, bare, form⟩ := keepTold_eq _ _ _ _ _ _ _ m
  unfold KL.Bond.keep at keeps
  obtain u | ⟨-, p, T, B', b, d', q, stated, taken, u⟩ := onTexts_eq false (d.raw 0).statement (d.raw 0).tokens e.raw.certificates (d.raw 0).pin e.raw.pin (d.raw 0).texts e.raw.texts none _ <;> rw [u] at keeps; · cases keeps
  cases b0.symm.trans d'; cases read.1.read.1.symm.trans b; rw [read.1.read.2] at keeps stated
  simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at keeps
  obtain ⟨K, ahead, r, back⟩ := keeps
  rw [back] at r
  obtain rfl : rootOf B (laidOf e.raw.texts).1 e.raw.certificates = R := by
    unfold SameWeightsDescription.parsed at parsed; rw [b0] at parsed; exact Option.some.inj parsed
  let R := rootOf B (laidOf e.raw.texts).1 e.raw.certificates
  have plain : R.papers.index = {} := (of_decide_eq_true (Bool.and_eq_true_iff.1 taken.2.2).2).2.2.2 rfl
  have formed := KL.Final.Proof.twinFormed (setup := V.rooms.setup 0) (root := R) (V.formedOnce 0) (Option.isSome_of_mem ahead) ⟨bare, by rw [plain]⟩
  let E : SameWeightsVerifierDescription V := ⟨R, Option.isSome_of_mem ahead, formed⟩
  obtain ⟨⟨V', E'⟩, y⟩ := chosen_some (c := e.ReadAs d) ⟨⟨V, E⟩, c, parsed⟩
  obtain ⟨a, a'⟩ := chosen_spec y
  obtain rfl : V' = V := Option.some.inj (a.symm.trans c)
  obtain rfl : E' = E := by
    obtain ⟨_, _, _⟩ := E'; cases Option.some.inj (a'.symm.trans parsed); rfl
  refine ⟨E, ⟨c, y, parsed, b0, read, ⟨q, stated, taken⟩, slots, bits, kept, file, m, seals, stored, note ▸ named, K, ahead, r⟩, ?_⟩
  rw [← Option.some.inj k, comparedBy]
  have := Proofs.Surface.full_iff E
  cases h : R.alone
  · rw [if_neg Bool.false_ne_true, if_pos (this.2 (by rw [h]; rfl))]
  · rw [if_pos rfl, if_neg fun f => by have := this.1 f; rw [h] at this; cases this]; rfl

theorem reads (pp : Params) : ∃ V E, Reads pp.description pp.sameWeights V E ∧ Says pp.onTensors pp.shapes V ∧ pp.compared = comparedBy V (some E) :=
  let ⟨V, c, s⟩ := Core.reads pp.toSeparatedParameters; let ⟨E, r, x⟩ := reads_of c pp.sameWeightsPasses; ⟨V, E, r, s, x⟩

/-- The interpretation, written out. -/
def interp (d : VerifierDescription) (e : SameWeightsDescription) (V : ParsedVerifierDescription) (E : SameWeightsVerifierDescription V) : KeyedIOP (ProverDescription × Scrolls) :=
  { iop := E.iop
    batchLayout i bytes := if i = 0 ∧ bytes = none then some () else none
    key _ := {}
    commitKey _ second := if second then {} else EqualStamps.keyIn e.raw.indexCommitments
    weights w := tensorsOf ((V.contents 0).layout.laid.headD []) (arrayOf w.1)
    safeguard m := tensorsOf E.reference.layout (arrayOf m.1)
    provers := fun (data, own) secrets => {x | ∃ (held : Set V.iop.Secrets) (setup : ProverSetup V held) (passes : _) (weights σ σ' : _),
      (∀ i, setup.description i = used d data V i) ∧
      (∀ y ∈ secrets, (∃ g, (weights y.1, g) ∈ held) ∧ arrayOf (weights y.1).1 = arrayOf y.1.1 ∧ E.Matches (weights y.1) (arrayOf y.2.1)) ∧
      x = ⟨SameWeightsProverDescription.provers ⟨E, own, (.replicate 11 0, [0]), passes⟩ (data := setup.description 0) setup.tables weights σ σ',
        fun ρ ρ' second => if second then ρ' second else ρ second⟩} }

theorem Reads.interpret {d e V E} (k : Reads d e V E) : translateSameWeights d e = interp d e V E := by
  unfold translateSameWeights; rw [k.picked]; rfl

/-- The labels of the equality protocol. -/
abbrev joined (x : DomainSeparators) (y : Bytes × Bytes × Bytes) : DomainSeparators := { x with label' := y.1, proofLabel' := y.2.1, batchLabel _ := y.2.2 }

theorem Reads.comparison {pp : Params} {V E} (k : Reads pp.description pp.sameWeights V E) :
    pp.translatedComparison = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators) :=
  congrArg (KeyedIOP.under · _) k.interpret

/-- The record of both descriptions with their labels. -/
def Reads.record {d e V E} (k : Reads d e V E) (x : DomainSeparators) (y : Bytes × Bytes × Bytes) (alone : "root: rows alone".toUTF8.toList <+: y.1 ↔ E.contents.alone) : KL.Final.Bonded false :=
  ⟨⟨V.rooms.setup 0, (d.raw 0).texts, (d.raw 0).statement, ⟨_, _, k.read.1⟩, x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel 0, x.specDigest 0, x.indexLabel 0, x.commitIndexLabels⟩,
    E.contents, e.raw.texts, k.papers, ⟨E.accepted, k.taken.choose_spec.2.2⟩, k.taken.choose, ⟨_, _, k.read.1, k.taken.choose_spec.1⟩, y.1, y.2.1, y.2.2, fun _ => alone, nofun, nofun⟩

/-- The check of labels is the record's. -/
theorem Reads.labels {d e V E} (k : Reads d e V E) (x y h) : (checkSameWeightsSeparators d x e y).evaluate h = true ↔
    ∃ alone, (k.record x y alone).tieOnce.evaluate h = true := by
  unfold checkSameWeightsSeparators
  dsimp only
  generalize hc : chosen _ = c
  obtain _ | R := c
  · refine iff_of_false nofun fun ⟨alone, _⟩ => ?_
    unfold chosen at hc
    rw [dif_pos ⟨k.record x y alone, ⟨_, k.picked, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hc
    cases hc
  obtain ⟨⟨z, m, setup, root⟩, a, b, c, f, g, l⟩ := chosen_spec hc
  cases k.picked.symm.trans m
  rw [Option.elim_some, MasterPicked.evaluate_run]
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, alone, _, _⟩ := R
  simp only [List.cons.injEq, and_true] at l
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := l
  dsimp only at setup root a b c f g l1 l2 l3 l4 l5 l6 l7
  subst setup root a b c f g l1 l2 l3 l4 l5 l6 l7
  exact ⟨fun t => ⟨alone rfl, t⟩, fun ⟨_, t⟩ => t⟩

/-- With one slot and the bits 0 alone, all checks of a request are the check of an equality proof. -/
theorem checkAll_iff {P : HolographicProtocol} {p} (allows : ∀ x, P.Allows p x) (one : P.maxBatchSize p = 1) (zero : ∀ s o i m, ∀ b ∈ P.readBits p s o i m, b = 0) {h C M r π opening} :
    (decides (P.checkAll C M r (p, {}, π) opening)).evaluate h = true ↔ r.bits = 0 ∧ (P.checkEquality p M C ⟨r.score :: r.prompt, r.output, π, [opening]⟩).evaluate h = true := by
  rw [checkAll_reads, evaluate_checkEquality, decide_eq_true_iff]
  have key (slot v) : (P.readOpenings (C, M) (p, {}, π) [opening] false).evaluate h slot = some v ↔ v = 0 ∧ ((P.readOpenings (C, M) (p, {}, π) [opening]).evaluate h slot).isSome := by
    simp only [HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    change (Check.at _ _).bind _ = _ ↔ _ ∧ ((Check.at _ _).bind _).isSome
    simp only [HolographicProtocol.checkOpenings, List.mapM_cons, List.mapM_nil, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_some, one]
    rcases Check.at _ (P.checkBatch ..) with _ | z; · simp
    simp only [Option.bind_some]
    rcases e : Check.at _ (P.readOpening ..) with _ | ⟨s, b⟩; · simp
    obtain rfl : s = 0 := Nat.lt_one_iff.1 (one ▸ readOpening_lt e)
    obtain rfl : b = 0 := by
      simp only [HolographicProtocol.readOpening, Reading.at_whole, FlashProve.Compiler.finished, Reading.at_bind, Reading.at_read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
      obtain ⟨_, ⟨_, ⟨-, rfl⟩, _, -, _, -, _, -, _, -, _, -, _, -, k⟩, -, u⟩ := e
      split at k
      · rename_i q; cases k; exact (congrArg Prod.snd u).symm.trans (zero _ _ _ _ _ q)
      · cases k
    by_cases k : slot = 0 <;> simp [List.lookup, k, beq_false_of_ne, eq_comm]
  rw [key]
  exact ⟨fun ⟨_, a, b, c, d⟩ => ⟨c, a, b, d⟩, fun ⟨c, a, b, d⟩ => ⟨allows _, a, b, c, d⟩⟩

end Proofs.Extra.Equal
