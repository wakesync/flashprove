-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Writer.Release

/-! `proveBatch` gives the files of the implementation's `Protocol.prove`. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover Proofs.Compiler
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Coins SearchesFind Committed)
open DeterministicAlgorithm (evaluate_bind evaluate_pure)
variable {T : ServiceTypes} (Z : Source T) {P : HolographicProtocol} {h : Hash}

/-- What the writer uses of `HolographicProtocol.Matches`. -/
structure Source.Laid (P : HolographicProtocol) (p : P.BatchLayout) (m : T.Mode) : Prop where
  string : Z.layout.randomString = P.randomString
  weights : P.weights.Matches false (Z.model.dress Z.layout.model).salted
  weightsLink : P.weights.LinkMatches false ⟨Z.layout.model.linkLabel, Z.model.rounds Z.layout.model true⟩
  safeguard : P.safeguard.Matches true (Z.guard.dress Z.layout.safeguard).salted
  safeguardLink : P.safeguard.LinkMatches true ⟨Z.layout.safeguard.linkLabel, Z.guard.rounds Z.layout.safeguard true⟩
  configuration : (Z.layout.batch m).configuration = (P.describe p).1 ++ (P.describe p).2
  label : (Z.layout.batch m).label = "batch"
  slots : (Z.batch m).slots = P.maxBatchSize p
  head : (Z.layout.batch m).head = fun _ => []
  text : (Z.layout.batch m).text = List.tail
  rounds : ∃ out : Bool → P.BatchResult → (Z.batch m).Outcome, ∀ string options data data',
    ((Z.batch m).online string options data data').dress ((Z.layout.batch m).online options) 0 0 0 =
      (P.onlineBatch p (FlashProve.Iop.isSecond options) string data.1 data'.1 []).toRounds (out (FlashProve.Iop.isSecond options))

theorem Source.laid_of {p m} (same : P.Matches p ((Z.iop m).laidOutWithLinks (Z.laid m))) : Z.Laid P p m := by
  obtain ⟨string, model, guard, link, link', batch, out, parts, rfl, a, a', b, b', online⟩ := same
  have e := eq_of_heq (Sigma.mk.inj (congrArg (fun Q : FlashProve.Compiler.LinkedProtocol T.Weights Z.G ℕ =>
    (⟨Q.Name, Q.model, Q.safeguard, Q.links.model, Q.links.safeguard, Q.Outcome, Q.rounds⟩ : Σ N : Type, Committed N T.Weights ×
      Option (Committed N Z.G) × FlashProve.Compiler.LinkProof N × FlashProve.Compiler.LinkProof N ×
      Σ O : Type, List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → FlashProve.Compiler.Rounds N O)) parts)).2
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, g, rfl, rfl, r⟩ := e
  obtain rfl := Option.some.inj g
  refine ⟨congrArg (·.randomString) parts, a, a', b, b', (congrArg (·.configuration) parts).trans (online.configuration.trans (by simp [HolographicProtocol.batchHeader])),
    (congrArg (·.label) parts).trans online.label, (congrArg (·.slots) parts).trans online.slots,
    (congrArg (·.prompts.head) parts).trans online.head, (congrArg (·.prompts.text) parts).trans online.text, ?_⟩
  exact (congrArg (fun z : Σ O : Type, List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → FlashProve.Compiler.Rounds ℕ O =>
    ∃ out : Bool → P.BatchResult → z.1, ∀ string options data data', z.2 string options data data' =
      (P.onlineBatch p (FlashProve.Iop.isSecond options) string data.1 data'.1 []).toRounds (out (FlashProve.Iop.isSecond options))) r).mpr
    ⟨out, online.rounds⟩

/-- The compiler's protocol at a mode, over any two commitments. -/
abbrev Source.protocol (model : Committed ℕ T.Weights) (guard : Committed ℕ Z.G) (m : T.Mode) :
    FlashProve.Compiler.Protocol T.Weights Z.G ℕ :=
  { (Z.iop m).dress (Z.laid m) with Name := ℕ, model, safeguard := some guard }

/-- An online prover as the compiler sees it. -/
def Source.onlineOf (model : Committed ℕ T.Weights) (guard : Committed ℕ Z.G) {m} (prover : (Z.iop m).Prover) (salts : Salts) :
    (Z.protocol model guard m).Prover :=
  ⟨prover.copy, littleEndian 32 0, fun slot => ⟨(prover.entry slot).prompt, (prover.entry slot).output, salts (0, slot, 0),
      (prover.entry slot).masks, salts (0, slot, 1), (prover.entry slot).replyMask, salts (1, slot, 0),
      (prover.entry slot).verdictMasks, salts (1, slot, 1)⟩,
    fun string data data' second => ((prover.attempt string data data' second).1,
      ((prover.attempt string data data' second).2.dress ((Z.layout.batch m).online (prover.attempt string data data' second).1)
        0 0 0 true).salted (salts ⟨2 + second.toNat, ·⟩))⟩

theorem string_eq : (FlashProve.Compiler.drawString P.randomString).evaluate h = P.drawString.evaluate h := by
  simp only [HolographicProtocol.drawString, FlashProve.Compiler.drawString, DeterministicAlgorithm.evaluate_mapM,
    FlashProve.Compiler.evaluate_mapM]; rfl

theorem coins_string : Coins P.randomString.length (P.drawString.evaluate h) := by
  simp only [HolographicProtocol.drawString, DeterministicAlgorithm.evaluate_mapM]
  exact ⟨by simp, fun c m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; exact length_hash _⟩

/-- One batch, from given releases. -/
theorem Source.proveBatch_eq (finds : SearchesFind h) {p m} (laid : Z.Laid P p m)
    (light : ∀ options j, ((Z.layout.batch m).online options).work j ≤ 32)
    {model : Committed ℕ T.Weights} {guard : Committed ℕ Z.G} (bare : model.publicFiles = [])
    (committers : (Z.protocol model guard m).Committers) {r : CommitOutput × CommitOutput} {size size' : FlashProve.Iop.Size} {symbols symbols'}
    (first : SameRelease h 1 size.symbols r.1 (((Z.protocol model guard m).release committers).evaluate h).1)
    (second : SameRelease h 8 size'.symbols r.2 (((Z.protocol model guard m).release committers).evaluate h).2)
    (sent : ∀ p < size.symbols, r.1.sent.1 p = symbols p) (sent' : ∀ p < size'.symbols, r.2.sent.1 p = symbols' p)
    {texts : Texts} {online : OnlineProver} {prover : (Z.iop m).Prover} (copy : prover.copy = 1)
    (entry : ∀ slot < (Z.batch m).slots, prover.entry slot = ⟨(online.masks [] slot).1, List.replicate 20 0,
      (online.masks [] slot).2, (texts.getD slot ([], [])).1, (texts.getD slot ([], [])).2⟩) {trees}
    (attempts : ∀ second : Bool, let string := P.drawString.evaluate h
      let attempt := prover.attempt string (r.1.sample, []) (r.2.sample, []) second
      attempt.1 = [0, second.toUInt8] ∧ Plays trees (online.prover second string r.1.sample r.2.sample []) attempt.2 ∧
        ((Z.batch m).online string attempt.1 (r.1.sample, []) (r.2.sample, [])).Accepts (¬second) (fun _ _ => True) attempt.2
          [(1, size, symbols), (8, size', symbols')])
    (few : P.maxBatchSize p ≤ trees ∨ trees = 2 ^ 26) {salts salts'} (near : Near trees salts salts') :
    let made := (P.proveBatch p {} r texts online salts).evaluate h
    ∀ slot < P.maxBatchSize p, ((Z.protocol model guard m).prove committers (Z.onlineOf model guard prover salts')
        fun _ => FlashProve.Compiler.littleEndian 32 0).evaluate h slot =
      ({ srcFiles r with batch := made.1, client := (made.2 slot).1 }, (made.2 slot).2) := by
  obtain ⟨r, r'⟩ := r
  have seat (slot) (lt : slot < P.maxBatchSize p) : (Z.onlineOf model guard prover salts').seat slot =
      ⟨(texts.getD slot ([], [])).1, (texts.getD slot ([], [])).2, salts (0, slot, 0), (online.masks [] slot).1, salts (0, slot, 1),
        littleEndian 20 0, salts (1, slot, 0), (online.masks [] slot).2, salts (1, slot, 1)⟩ := by
    have n (a b) := near (a, slot, b) (few.imp lt.trans_le id)
    simp only [Source.onlineOf, entry slot (laid.slots ▸ lt), n]; rfl
  let sealsOf (slot : ℕ) : Bytes × Bytes × Bytes :=
    ((Statements.hash (tagged 6 (salts (0, slot, 0) ++ (online.masks [] slot).1 ++
        (Statements.hash (tagged 23 (salts (0, slot, 1) ++ littleEndian 20 0))).evaluate h ++
        wordBytes (texts.getD slot ([], [])).1.tail ++ wordBytes (texts.getD slot ([], [])).2))).evaluate h,
      (Statements.hash (tagged 26 (salts (1, slot, 1) ++ littleEndian 32 0))).evaluate h,
      (Statements.hash (tagged 24 (salts (1, slot, 0) ++ (online.masks [] slot).2))).evaluate h)
  have seals : ((List.range (Z.batch m).slots).map fun slot => ((Z.protocol model guard m).seals
      ((Z.onlineOf model guard prover salts').seat slot) (FlashProve.Compiler.littleEndian 32 0)).evaluate h) =
      (List.range (P.maxBatchSize p)).map sealsOf := by
    rw [laid.slots]
    refine List.map_congr_left fun slot lt => ?_
    simp only [seat slot (List.mem_range.1 lt), FlashProve.Compiler.Protocol.seals, laid.head, laid.text, Src.evaluate_bind,
      Src.evaluate_pure, Option.isSome_some, if_true, List.append_nil, ← evaluate_hash, sealsOf,
      show FlashProve.Compiler.tagged = tagged from rfl, show FlashProve.Compiler.wordBytes = wordBytes from rfl,
      show FlashProve.Compiler.littleEndian = littleEndian from rfl]
  generalize hs : (List.range (P.maxBatchSize p)).map sealsOf = sealed at seals
  generalize hl : (FlashProve.Compiler.levels (sealed.map fun x =>
    (Statements.hash (tagged 22 (x.1 ++ x.2.1 ++ x.2.2))).evaluate h)).evaluate h = levels
  have hl' : (FlashProve.Compiler.levels (sealed.map fun x =>
    (FlashProve.Compiler.hash (FlashProve.Compiler.tagged 22 (x.1 ++ x.2.1 ++ x.2.2))).evaluate h)).evaluate h = levels := hl
  obtain ⟨tree, e, t⟩ := first.trees
  obtain ⟨tree', e', t'⟩ := second.trees
  obtain ⟨out, rounds⟩ := laid.rounds
  obtain ⟨retry, file, a, b, kept, ours, theirs, -⟩ := twoAttempts_eq (h := h) (agree := fun (_ : (Z.batch m).Outcome) (_ : P.BatchResult) => True)
    (attempt := fun second => do
      (P.onlineBatch p second (P.drawString.evaluate h) r.sample r'.sample []).write (fun index => salts (2 + second.toNat, index))
        (online.prover second (P.drawString.evaluate h) r.sample r'.sample []) 0
        (← chain (littleEndian 32 0) "batch" ((P.describe p).1 ++ (P.describe p).2 ++ r.statement ++
          ([0, second.toUInt8] ++ FlashProve.Compiler.top levels ++ littleEndian 32 0) ++ r'.statement))
        [(1, r.sent), (8, r'.sent)] [])
    (attempts := (Z.onlineOf model guard prover salts').attempts (P.drawString.evaluate h) (r.sample, []) (r'.sample, []))
    (label := "batch") (statement := ((P.describe p).1 ++ (P.describe p).2 ++ r.statement ++ · ++ (FlashProve.Compiler.top levels ++ littleEndian 32 0 ++ r'.statement)))
    (trees := [(1, tree)] ++ [(8, tree')]) fun retry => by
      obtain ⟨options, plays, accepts⟩ := attempts retry
      have s : FlashProve.Iop.isSecond [0, retry.toUInt8] = retry := by cases retry <;> rfl
      have dressed := rounds (P.drawString.evaluate h) [0, retry.toUInt8] (r.sample, []) (r'.sample, [])
      dsimp only at options plays accepts
      rw [s] at dressed
      rw [options] at accepts
      simp only [Source.onlineOf, options, evaluate_bind, chain_eq, List.append_assoc, plays.same]
      exact write_ends finds (light _) _ _ _ _ 0 0 0 _ _ _ _ _ _ dressed.symm accepts plays.robust plays.sends
        (fun n place o => near (2 + retry.toNat, n, place) o) (length_chain ..) ((Holds.nil.cons 8 sent' t').cons 1 sent t)
  have options : ((Z.onlineOf model guard prover salts').attempts (P.drawString.evaluate h) (r.sample, []) (r'.sample, []) retry).1 =
    [0, retry.toUInt8] := (attempts retry).1
  have files : model.fileHashes.evaluate h = [] := by simp only [Committed.fileHashes, bare]; rfl
  have own : (Z.onlineOf model guard prover salts').copy = 1 ∧ (Z.onlineOf model guard prover salts').free = littleEndian 32 0 := ⟨copy, rfl⟩
  intro made slot lt
  simp only [sealsOf] at hs
  simp only [made, HolographicProtocol.proveBatch, HolographicProtocol.batchHeader, IndexKey.tagBytes, IndexKey.sample, List.drop_nil, List.take_nil, List.append_nil, evaluate_bind, evaluate_pure, DeterministicAlgorithm.evaluate_mapM, hs, over_eq, hl,
    toUInt8_eq, ours]
  simp only [FlashProve.Compiler.Protocol.prove, Src.evaluate_bind, Src.evaluate_pure, FlashProve.Compiler.evaluate_mapM, seals]
  simp only [FlashProve.Compiler.Protocol.writeBatch, Src.evaluate_bind, Src.evaluate_pure, FlashProve.Compiler.evaluate_mapM,
    List.map_map, Function.comp_def, hl', own, files, first.statement, second.statement, first.data, second.data, e, e',
    laid.configuration, laid.label, laid.string, string_eq, List.append_nil, theirs, options, seat slot lt,
    first.proof, first.copy, second.proof, second.copy, second.commitment]
  rfl

theorem Source.steady (finds : SearchesFind h) {p m} (laid : Z.Laid P p m) (light : ∀ options j, ((Z.layout.batch m).online options).work j ≤ 32)
    {r : CommitOutput × CommitOutput} {symbols symbols'} (sent : ∀ p < P.weights.copy.symbols, r.1.sent.1 p = symbols p) (sent' : ∀ p < P.safeguard.copy.symbols, r.2.sent.1 p = symbols' p)
    {online : OnlineProver} {prover : (Z.iop m).Prover} {trees}
    (attempts : ∀ second : Bool, let string := P.drawString.evaluate h
      let attempt := prover.attempt string (r.1.sample, []) (r.2.sample, []) second
      attempt.1 = [0, second.toUInt8] ∧ Plays trees (online.prover second string r.1.sample r.2.sample []) attempt.2 ∧
        ((Z.batch m).online string attempt.1 (r.1.sample, []) (r.2.sample, [])).Accepts (¬second) (fun _ _ => True) attempt.2
          [(1, Z.model.copy.2, symbols), (8, Z.guard.copy.2, symbols')])
    {salts} (full : FlashProve.Compiler.Salts.Full salts 40) : Steady P h p r online salts := by
  intro a b retry t len
  obtain ⟨out, rounds⟩ := laid.rounds
  obtain ⟨options, plays, accepts⟩ := attempts retry
  have s : FlashProve.Iop.isSecond [0, retry.toUInt8] = retry := by cases retry <;> rfl
  have dressed := rounds (P.drawString.evaluate h) [0, retry.toUInt8] (r.1.sample, []) (r.2.sample, [])
  dsimp only at options plays accepts ⊢
  rw [s] at dressed
  rw [options] at accepts
  rw [plays.same]
  refine write_steady finds (light _) (fun x => (full _).trans (by cases retry <;> rfl)) _ _ _ 0 0 0 _ _ _ _ dressed.symm accepts plays.robust len
    ((Reads.nil.cons 8 ?_ ?_ sent' b).cons 1 ?_ ?_ sent a)
  exacts [congrArg (·.2.leaves) laid.safeguard.copy, congrArg (·.2.leafLength) laid.safeguard.copy,
    congrArg (·.2.leaves) laid.weights.copy, congrArg (·.2.leafLength) laid.weights.copy]

end Proofs.Writer
