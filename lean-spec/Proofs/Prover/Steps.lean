-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Serving
import Proofs.Writer.Salts

/-! Each step of the page's service is the implementation's step, followed by a public rewriting of the files. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Prover
open Statements
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Protocol Strategies LinkStrategies Honest bitsOf besideSetup endRule)

export Keyed (SrcFiles Setups setupsOf pageFiles)
abbrev SrcBatchFile : Type := SrcFiles × Bytes × (ℕ → Digest × Digest × Digest)
abbrev KeyedFile : Type := (KL.Tag × Bytes) × SrcBatchFile

/-- A batch's file with what is added. -/
def added {P : HolographicProtocol} {M : Type} (A : Keyed.Adding P M) (p : P.BatchLayout) (file : SrcBatchFile) : KeyedFile :=
  (A.own p, { file.1 with batch := A.file p file.1 }, file.2)

def srcRequest (r : ClientRequest) : VerifiableInference.ClientRequest := ⟨r.nonce, r.prompt, r.output⟩

/-- A client's package, from the implementation's batch file and package and the digest of the proof. -/
def pagePackage (setup : Setups) (file : SrcBatchFile) (digest : Digest) (own : ℕ × Option Bytes) : ProofStrings :=
  own.2.elim { ProofStrings.empty with
      slotString := digestBytes digest ++ file.2.1 ++ (littleEndian 4 own.1 ++ digestBytes (file.2.2 own.1).2.1) }
    fun client => { pageFiles setup file.1 with slotString := client }

def pageEvidence {Report : Type} (setup : Setups) (e : SrcFiles × List Bytes × Report) : ProofStrings × List Bytes :=
  (pageFiles setup e.1, e.2.1)

theorem pageFiles_batch (setup f b) : pageFiles setup { f with batch := b } = { pageFiles setup f with batch := b } := rfl

theorem ruledHash_nine (h : Hash) (file : Bytes) : ruledHash h (bitsOf (tagged 9 file)) = h (bitsOf (tagged 9 file)) := by
  have odd : (bitsOf (tagged 9 file)).reverse[7]? = some true := by
    unfold tagged bitsOf; split <;> simp only [List.flatMap_append, List.reverse_append] <;> rfl
  have even : ∀ y, (bitsOf (FlashProve.Compiler.tagged 44 y)).reverse[7]? = some false := fun y => by
    unfold FlashProve.Compiler.tagged bitsOf; split <;> simp only [List.flatMap_append, List.reverse_append] <;> rfl
  generalize bitsOf (tagged 9 file) = i at odd
  unfold ruledHash endRule
  rw [List.find?_eq_none.2]
  · rfl
  · intro b _ e
    rw [of_decide_eq_true e, even] at odd
    cases odd

theorem run_ruled {α : Type} (h : Hash) (a : DeterministicAlgorithm α) : (withWorkFallback a).run h = PMF.pure (a.evaluate (ruledHash h)) := by
  rw [withWorkFallback, DeterministicAlgorithm.run_toRandomized, evaluate_workRuled]

theorem run_endRuled {α : Type} (h : Hash) (a : RandomizedOracleAlgorithm α) : (a.underRule endRule).run h = a.run (ruledHash h) :=
  VerifiableInference.run_underRule _ _

theorem release_head {Secret : Type} (S : Encoding Secret) (g linking string secret committer salts fresh h) :
    ((S.commitOutput g linking string secret committer salts fresh).evaluate h).proof.head? = some (if linking then 1 else 0) := by
  cases linking <;> simp only [Encoding.commitOutput, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] <;> rfl

variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets}

theorem releases_head (ρ ρ' salts fresh h) :
    ((H.commitOutputs secrets ρ ρ' salts fresh).evaluate h).1.proof.head? = some (if ρ'.isSome then 1 else 0) := by
  simp only [HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  exact release_head ..

theorem salted_bind {α β : Type} (tape : RandomizedAlgorithm α) (n h) (f : α → Salts → β) :
    ((tape.run h).bind fun ρ => ((drawSalts n).run h).bind fun s => PMF.pure (f ρ s)) = (salted tape n h).map fun a => f a.1 a.2 := by
  rw [salted]
  generalize (drawSalts n).run h = d
  simp only [PMF.map_bind, PMF.map_comp]; rfl

variable (H secrets) in
/-- The state in which the page's service starts. -/
def startState (h : Hash) (a : H.Tape × Salts) : H.State :=
  let releases := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h)
  ⟨a.1, a.2, none, releases, publishedStrings none releases, []⟩

theorem run_start (h : Hash) : (H.service secrets).start.run h = (salted H.sampleTape 32 h).map fun a =>
    ((startState H secrets h a).releases.1.commitment, (startState H secrets h a).published, startState H secrets h a) := by
  simp only [HonestProvers.service, RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  exact salted_bind ..

variable (H secrets) in
/-- What the page's service hands out for a batch whose proof is `made`. -/
def handedOut (h : Hash) (state : H.State) (p : P.BatchLayout) (texts : Texts) (key : IndexKey) (made : Bytes × (ℕ → Bytes × Bytes)) :
    (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State :=
  let files := { state.published with batch := made.1 }
  ((key, made.1), fun i => if ∃ text ∈ texts[i]?, P.ValidOutput secrets.1 text.1 text.2 then { files with slotString := (made.2 i).1 }
    else { ProofStrings.empty with
      slotString := digestBytes (ruledHash h (bitsOf (tagged 9 made.1))) ++ (made.1.drop 2).take 32 ++ ((made.2 i).1.drop 1).take 36 },
    { state with openings := state.openings ++ [(files, (List.range (P.maxBatchSize p)).map fun slot => (made.2 slot).2)] })

theorem run_batch (h : Hash) (state : H.State) (p requests) : ((H.service secrets).batch state p requests).run h =
    (salted (H.sampleBatchTape p) 40 h).map fun τ => let texts := H.scored secrets.1 requests
      handedOut H secrets h state p texts (P.indexer.evaluate (ruledHash h) p).key
        ((P.proveBatch p (P.indexer.evaluate (ruledHash h) p) state.releases texts (H.onlineProver p secrets state.ρ state.ρ' τ.1 texts) τ.2).evaluate (ruledHash h)) := by
  simp only [HonestProvers.service, RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  exact salted_bind ..

theorem salted_full {α : Type} {tape : RandomizedAlgorithm α} {n h a} (m : a ∈ (salted tape n h).support) : FlashProve.Compiler.Salts.Full a.2 n := by
  have full := fun s => Proofs.Writer.drawSalts_full (first := n) (h := h) (s := s)
  rw [salted] at m
  generalize (drawSalts n).run h = d at m full
  obtain ⟨_, -, k⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨s, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 k
  exact full s drawn

variable (H secrets) in
/-- The bit check's masks have the length that the protocol says. -/
def Masked : Prop := ∀ p ρ ρ' τ texts point slot, ((H.onlineProver p secrets ρ ρ' τ texts).masks point slot).2.length = P.maskLength p

theorem length_bytesOf (width shape a) : (bytesOf width shape a).length = width * (shape.map (· + 1)).prod := by
  have : (indicesWithin shape).length = (shape.map (· + 1)).prod := by
    induction shape with
    | nil => rfl
    | cons n l ih => simp [indicesWithin, List.length_flatMap, ih]
  simp [bytesOf, List.length_flatMap, littleEndian, this, mul_comm]

/-- A slot's three seals, as the page finds them in its evidence. -/
def sealsIn (h : Hash) (n : ℕ) (own : Bytes) : Bytes :=
  (own.drop 4).take 64 ++ (Statements.hash (tagged 24 ((own.drop 68).take (32 + n)))).evaluate h

def sealBytes (seals : Digest × Digest × Digest) : Bytes := digestBytes seals.1 ++ digestBytes seals.2.1 ++ digestBytes seals.2.2

open FlashProve.Compiler (digestIn) in
theorem seals_cut (h : Hash) {a salt mask path rest : Bytes} {n} (d e f : Digest) (four : a.length = 4) (long : salt.length = 32)
    (masked : mask.length = n) (hashed : (Statements.hash (tagged 24 (salt ++ mask))).evaluate h = digestBytes f) {own client}
    (evidence : own = a ++ (digestBytes d ++ (digestBytes e ++ (salt ++ (mask ++ path)))))
    (file : client = [0] ++ (a ++ (digestBytes e ++ (digestBytes f ++ rest)))) :
    sealsIn h n own = sealBytes (digestIn own 4, digestIn own 36, digestIn client 37) := by
  have len (d : Digest) : (digestBytes d).length = 32 := by simp [digestBytes, littleEndian]
  have cut {file} (before after : Bytes) (d : Digest) {k} (e : file = before ++ digestBytes d ++ after) (l : before.length = k) :
      digestBytes (digestIn file k) = digestBytes d := e ▸ FlashProve.Compiler.digestBytes_digestIn before after d l
  have part {file} (before mid after : Bytes) {k m} (e : file = before ++ (mid ++ after)) (l : before.length = k) (l' : mid.length = m) :
      (file.drop k).take m = mid := by rw [e, List.drop_left' l, List.take_left' l']
  simp only [sealsIn, sealBytes]
  rw [cut a (digestBytes e ++ (salt ++ (mask ++ path))) d (by simp [evidence]) four,
    cut (a ++ digestBytes d) (salt ++ (mask ++ path)) e (k := 36) (by simp [evidence]) (by simp [four, len]),
    cut ([0] ++ a ++ digestBytes e) rest f (k := 37) (by simp [file]) (by simp [four, len]),
    part a (digestBytes d ++ digestBytes e) (salt ++ (mask ++ path)) (m := 64) (by simp [evidence]) four (by simp [len]),
    part (a ++ digestBytes d ++ digestBytes e) (salt ++ mask) path (k := 68) (by simp [evidence]) (by simp [four, len]) (by simp [long, masked]), hashed]

open FlashProve.Compiler (digestIn) in
theorem proveBatch_seals (h : Hash) (p : P.BatchLayout) (index releases texts) (online : OnlineProver) (salts : Salts) {slot} (lt : slot < P.maxBatchSize p)
    (long : (salts (1, slot, 0)).length = 32) (masked : ∀ point, (online.masks point slot).2.length = P.maskLength p) :
    let own := ((P.proveBatch p index releases texts online salts).evaluate h).2 slot
    sealsIn h (P.maskLength p) own.2 = sealBytes (digestIn own.2 4, digestIn own.2 36, digestIn own.1 37) := by
  have hashed (y) : (Statements.hash y).evaluate h = digestBytes (h (bitsOf y)) := rfl
  simp only [HolographicProtocol.proveBatch, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure,
    DeterministicAlgorithm.evaluate_mapM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some,
    Option.getD_some, List.append_assoc, hashed]
  exact seals_cut h _ _ _ (a := littleEndian 4 slot) rfl long (masked _) (hashed _) rfl rfl

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {A : Keyed.Adding P T.Mode} {Good : P.BatchLayout → Texts → Prop} {x : Secrets}

variable (H secrets Good) in
/-- What the comparison needs of one batch, where the implementation has this relation and number of slots. -/
structure Suits (relation : List Token → List Token → Prop) (slots : ℕ) (p : P.BatchLayout) (requests : List ClientRequest) : Prop where
  good : Good p (H.scored secrets.1 requests)
  few : requests.length ≤ P.maxBatchSize p
  some : 0 < P.maxBatchSize p
  slots : slots = P.maxBatchSize p
  relation : ∀ text ∈ H.scored secrets.1 requests, relation text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2

theorem Suits.iff {relation slots p requests} (k : Suits H secrets Good relation slots p requests) (i : ℕ) :
    (∃ text ∈ (H.scored secrets.1 requests)[i]?, relation text.1 text.2) ↔
      ∃ text ∈ (H.scored secrets.1 requests)[i]?, P.ValidOutput secrets.1 text.1 text.2 :=
  exists_congr fun text => and_congr_right fun m => k.relation text (List.mem_of_getElem? m)

theorem batch_coupled (honest : Honest protocol Secrets Tape Report) (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i)
    {h : Hash} {state : H.State} {r setup p requests l}
    (serving : Keyed.ServingBy H secrets Good x A honest.toStrategies h state.ρ state.ρ' state.releases r l)
    (published : state.published = pageFiles setup l)
    (suits : Suits H secrets Good (honest.relation x (A.mode p)) (protocol (A.mode p)).slots p requests)
    (theirs : List VerifiableInference.ClientRequest)
    (texts : (theirs.map fun q => (q.prompt, q.output)) = H.scored secrets.1 requests) (bitChecks) :
    Coupled (fun (a : (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State)
        (b : SrcBatchFile × (ℕ → ℕ × Option Bytes) × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      let z := added A p b.1
      a.1 = (.of z.1, z.2.1.batch) ∧
      (∀ i < requests.length, a.2.1 i = pagePackage setup z.2 (h (bitsOf (tagged 9 z.2.1.batch))) (b.2.1 i)) ∧
      ∃ e, a.2.2 = { state with openings := state.openings ++ [pageEvidence setup (z.2.1, e.2)] } ∧ b.2.2 = (r, bitChecks ++ [e]) ∧
        (Masked H secrets → e.2.1.map (sealsIn (ruledHash h) (P.maskLength p)) = (List.range (P.maxBatchSize p)).map fun i => sealBytes (b.1.2.2 i)))
      (((H.service secrets).batch state p requests).run h)
      (((honest.service x).batch (r, bitChecks) (A.mode p) theirs).run (ruledHash h)) := by
  refine (congrArg (Coupled _ · _) (run_batch (secrets := secrets) h state p requests)).mpr ?_
  simp only [Honest.service, Src.run_bind, Src.run_step, PMF.pure_bind, Src.run_pure, texts, slot]
  refine (serving.batch p _ suits.good).map fun τ drawn t _ same => ?_
  have full : FlashProve.Compiler.Salts.Full τ.2 40 := salted_full drawn
  have seals (masked : Masked H secrets) (i) (lt) := proveBatch_seals (ruledHash h) p (P.indexer.evaluate (ruledHash h) p) state.releases (H.scored secrets.1 requests)
    (H.onlineProver p secrets state.ρ state.ρ' τ.1 (H.scored secrets.1 requests)) τ.2 (slot := i) lt (full _) (masked _ _ _ _ _ · _)
  dsimp only at same seals ⊢
  have name := fun i lt => Protocol.proved_name (protocol (A.mode p)) (honest.committers (A.mode p) x r)
    (honest.strategy (A.mode p) x r t (H.scored secrets.1 requests)) (fun _ => FlashProve.Compiler.littleEndian 32 0) (ruledHash h) (slot := i) lt
  unfold Strategies.prove at same ⊢
  generalize ((protocol (A.mode p)).prove _ _ _).evaluate (ruledHash h) = files at same name ⊢
  generalize (P.proveBatch p _ _ _ _ _).evaluate (ruledHash h) = made at same seals ⊢
  obtain ⟨file, head, same⟩ := same
  rw [serving.key p _ suits.good]
  dsimp only [added]
  erw [← file]
  have shared : pageFiles setup { (files 0).1 with client := [], batch := made.1 } = { state.published with batch := made.1 } := by
    rw [same 0 suits.some, published, ← serving.bare]; rfl
  have root : (made.1.drop 2).take 32 = ((files 0).1.batch.drop 2).take 32 := by
    have cut (l : Bytes) : (l.drop 2).take 32 = ((l.take 66).drop 2).take 32 := by rw [List.drop_take, List.take_take]; rfl
    rw [cut, head, ← cut]
  refine ⟨rfl, fun i lt => ?_, _, ?_, rfl, fun masked => ?_⟩
  · have lt := lt.trans_le suits.few
    simp only [handedOut, pagePackage, suits.iff]
    split
    · rw [Option.elim_some]; erw [shared]; rw [same i lt]
    · rw [Option.elim_none, if_pos (suits.slots ▸ lt), root, ruledHash_nine]
      erw [← name i (suits.slots ▸ lt)]
      rw [same i lt]
  · simp only [handedOut, pageEvidence]
    erw [shared]
    rw [List.map_congr_left (g := fun slot => (files slot).2) fun i m => by rw [same i (List.mem_range.1 m)], suits.slots]
  · dsimp only
    rw [List.map_map, suits.slots]
    refine List.map_congr_left fun i m => ?_
    have lt := List.mem_range.1 m
    rw [if_pos lt, Function.comp_apply, same i lt]; exact seals masked i lt

end Proofs.Prover
