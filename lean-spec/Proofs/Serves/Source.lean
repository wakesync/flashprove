-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Agree
import Proofs.Serves.Page
import Proofs.Serves.Written

/-! For any protocol: if the page's provers are the implementation's, whose batches are complete, then each batch passes. -/

noncomputable section
namespace Proofs.Serves
open Statements Proofs.Prover
open VerifiableInference (ServiceTypes)
open FlashProve.Compiler (Protocol Honest LinkStrategies LinkedProtocol besideSetup)
variable {P : HolographicProtocol}

/-- The implementation's requests for a batch of texts. -/
abbrev requestsFor (texts : Texts) : List VerifiableInference.ClientRequest := texts.map fun t => ⟨0, t.1, t.2⟩

theorem texts_requestsFor (texts : Texts) : KL.System.texts (requestsFor texts) = texts := by
  simp [KL.System.texts, Function.comp_def]

theorem of_matches {W G : Type} {Q : LinkedProtocol W G ℕ} {p} (m : P.Matches p Q) (hash : Hash) : Q.slots = P.maxBatchSize p ∧
    (∀ C prompt output (f : ProofStrings), f.Bare → (P.verify C prompt output (p, {}, f)).evaluate hash = (FlashProve.Compiler.Check.at (ruledHash hash)
      (Q.checkLinked Q.links false C prompt output (ProofStrings.src f).1 (ProofStrings.src f).2)).isSome) ∧
    ∀ C (f : ProofStrings), f.Bare → ∀ evidence, (P.readOpenings C (p, {}, f) evidence).evaluate hash = fun slot => (FlashProve.Compiler.Check.at (ruledHash hash)
      (Q.bitCheckLinked Q.links C (ProofStrings.src f).1 (ProofStrings.src f).2 evidence)).bind (·.lookup slot) := by
  refine ⟨?_, fun C prompt output f bare => ?_, fun C f bare evidence => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, -, online⟩ := m
    exact online.slots
  · rw [HolographicProtocol.verify, evaluate_workRuled, m.check_eq _ _ _ _ _ bare]
    obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, -, online⟩ := id m
    exact congrArg (fun files => (FlashProve.Compiler.Check.at (ruledHash hash)
      (Protocol.checkLinked _ _ false C prompt output files (ProofStrings.src f).2)).isSome) (congrFun online.files _)
  · rw [m.readEvidence_eq hash C f bare evidence f.slotString, Src.evaluate_endRuled]
    exact Src.evaluate_bind ..

theorem indexer_none {p} (none : P.index p = none) (h : Hash) : P.indexer.evaluate h p = {} := by
  simp only [HolographicProtocol.indexer, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, DeterministicAlgorithm.evaluate_mapM,
    List.getD_eq_getElem?_getD, List.getElem?_map, show P.indices[P.indexOf p]? = _ from none]; rfl

theorem indexer_of_matches {W G : Type} {Q : LinkedProtocol W G ℕ} {p} (m : P.Matches p Q) (h : Hash) : P.indexer.evaluate h p = {} := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, online⟩ := m
  exact indexer_none online.noIndex h

theorem release_mark (H : HonestProvers P) (secrets ρ ρ' salts fresh) (h : Hash) :
    ((H.commitOutputs secrets ρ ρ' salts fresh).evaluate h).1.proof.head? = some (if ρ'.isSome then 1 else 0) := by
  simp only [HonestProvers.commitOutputs, Encoding.commitOutput, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure,
    List.cons_append, List.head?_cons]

theorem release_bare {W G : Type} {Q : LinkedProtocol W G ℕ} {p} (m : P.Matches p Q) (H : HonestProvers P) (secrets ρ ρ' salts fresh) (h : Hash) :
    (publishedStrings none ((H.commitOutputs secrets ρ ρ' salts fresh).evaluate h)).Bare := by
  obtain ⟨_, _, _, _, _, _, _, -, -, w, -, g, -⟩ := m
  simp only [ProofStrings.Bare, publishedStrings, HonestProvers.commitOutputs, Encoding.commitOutput, Encoding.indexer, w.noIndex, g.noIndex, Option.map_none, Option.elim_none,
    DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, and_self]

theorem bare_later {a b} (k : (publishedStrings none a).Bare) : (publishedStrings (some (publishedStrings none a)) b).Bare := k

theorem number_four {n : ℕ} (lt : n < 2 ^ 32) : number (littleEndian 4 n) = n := by
  simp [number, Nat.ofDigits, littleEndian, List.range_succ, Nat.shiftRight_eq_div_pow]
  omega

theorem lookup_range (v : ℕ → ℕ) {slot n} (lt : slot < n) : ((List.range n).map fun i => (i, v i)).lookup slot = some (v slot) :=
  List.lookup_graph v (List.mem_range.2 lt)

variable (secrets : P.Secrets) {T : ServiceTypes} {G X R : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ}
  (μ : P.BatchLayout → T.Mode) (Good : P.BatchLayout → Texts → Prop)
  (honest : Honest protocol X Tape R) (later : LinkStrategies protocol X Tape) (x : X)
  (right : T.Mode → List Token → List Token → ℕ → Prop) (admits : T.Mode → List VerifiableInference.ClientRequest → Prop)

/-- The page's protocol is the implementation's, and on good batches so are its claims. -/
structure Agrees : Prop where
  protocols : ∀ p, P.Matches p ⟨protocol (μ p), later.links (μ p)⟩
  some : ∀ p, 0 < P.maxBatchSize p
  few : ∀ p texts, Good p texts → texts.length ≤ P.maxBatchSize p
  admitted : ∀ p texts, Good p texts → admits (μ p) (requestsFor texts)
  valid : ∀ p texts, Good p texts → ∀ t ∈ texts, P.ValidOutput secrets.1 t.1 t.2 →
    honest.relation x (μ p) t.1 t.2 ∧ ∀ v, right (μ p) t.1 t.2 v → v = P.bits p secrets.1 secrets.2 t.1 t.2

/-- The same without the protocols. -/
structure Claims : Prop where
  some : ∀ p, 0 < P.maxBatchSize p
  few : ∀ p texts, Good p texts → texts.length ≤ P.maxBatchSize p
  admitted : ∀ p texts, Good p texts → admits (μ p) (requestsFor texts)
  valid : ∀ p texts, Good p texts → ∀ t ∈ texts, P.ValidOutput secrets.1 t.1 t.2 →
    honest.relation x (μ p) t.1 t.2 ∧ ∀ v, right (μ p) t.1 t.2 v → v = P.bits p secrets.1 secrets.2 t.1 t.2

variable {secrets μ Good honest later x right admits} (A : Agrees secrets μ Good honest later x right admits)
include A

theorem Agrees.passes {hash c setup p texts files} {own : FlashProve.Compiler.ProofFiles} {published : ProofStrings}
    {made : Bytes × (ℕ → Bytes × Bytes)} (good : Good p texts)
    (written : KL.Written honest later x right (ruledHash hash) c setup (μ p) (requestsFor texts) id files)
    (same : ∀ slot < P.maxBatchSize p, files slot = ({ own with batch := made.1, client := (made.2 slot).1 }, (made.2 slot).2))
    (named : ∀ slot, ((made.2 slot).1.drop 1).take 4 = littleEndian 4 slot)
    (held : ∀ batch client, besideSetup (setup.weights, setup.safeguardWeights) { own with batch, client } =
      ProofStrings.src { published with batch, slotString := client })
    (empty : published.slotString = []) (guard : published.safeguardCommitment = own.safeguardCommitment) (bare : published.Bare) :
    Passes secrets hash (c, setup.safeguardCommitment) published p texts made := by
  obtain ⟨slots, verify, read⟩ := of_matches (A.protocols p) hash
  obtain ⟨commitment, v, bitCheck, each⟩ := written
  dsimp only at slots verify read
  rw [same 0 (A.some p)] at commitment bitCheck
  dsimp only at commitment bitCheck
  rw [held, slots, List.map_congr_left (g := fun slot => (made.2 slot).2) fun i m => by rw [same i (List.mem_range.1 m)], ← empty] at bitCheck
  have reads {slot} (lt : slot < P.maxBatchSize p) : reading hash (c, setup.safeguardCommitment) published p made slot = .some (v slot) := by
    rw [reading, indexer_of_matches (A.protocols p), read _ _ (by exact bare)]; dsimp only; rw [bitCheck]; exact lookup_range v lt
  have one (i t) (e : texts[i]? = .some t) (valid : P.ValidOutput secrets.1 t.1 t.2) :=
    each i ⟨0, t.1, t.2⟩ (by rw [List.getElem?_map, e]; rfl) (A.valid p texts good t (List.mem_of_getElem? e) valid).1
  simp only [id, slots] at one
  refine ⟨A.few p texts good, guard.trans commitment, fun slot lt => by rw [reads lt]; rfl, fun i t e valid => ?_, fun i t e valid => ?_⟩ <;>
    obtain ⟨lt, ⟨small, -⟩, ok, yes⟩ := one i t e valid
  · rw [same i lt] at yes
    dsimp only at yes ⊢
    rw [held] at yes
    rw [indexer_of_matches (A.protocols p), verify _ _ _ _ (by exact bare), yes]; rfl
  · rw [named, number_four small, reads lt, (A.valid p texts good t (List.mem_of_getElem? e) valid).2 _ ok]

variable {H : HonestProvers P}

theorem Agrees.honours (writes : WritesFirst honest later x right admits) {hash ρ salts r} (mr : r ∈ (honest.sample.run (ruledHash hash)).support) :
    let first := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash)
    Serving H secrets μ Good x honest.toStrategies hash ρ none first r →
    Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings none first) ρ none first := by
  have mark := release_mark H secrets ρ none salts salts (ruledHash hash)
  have bare p := release_bare (A.protocols p) H secrets ρ none salts salts (ruledHash hash)
  generalize (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = first at mark bare ⊢
  intro _ serving p texts good τ mτ
  obtain ⟨t, mt, same⟩ := (serving.batch p texts good).left mτ
  have written := writes (ruledHash hash) (FlashProve.Compiler.searchesFind_on hash) r mr _ _ (serving.release _) (μ p) t mt _ (A.admitted p texts good)
  rw [texts_requestsFor] at written
  rw [indexer_of_matches (A.protocols p)]
  exact A.passes (own := srcFiles first) good written same (proveBatch_slot _ _ _ _ _ _ _) (fun _ _ => KL.Spun.beside_zero mark) rfl rfl (bare p)

theorem Agrees.honoursLater (writes : WritesAfter honest later x right admits) {hash ρ ρ' salts new r n fresh} (mr : r ∈ (honest.sample.run (ruledHash hash)).support)
    (mf : fresh ∈ (later.draw.run (ruledHash hash)).support) :
    let first := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash); let next := (H.commitOutputs secrets ρ (.some ρ') salts new).evaluate (ruledHash hash)
    Serving H secrets μ Good x honest.toStrategies hash ρ none first r → Serving H secrets μ Good x (honest.toStrategies.afterLink later n fresh) hash ρ (.some ρ') next r →
    Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings (.some (publishedStrings none first)) next) ρ (.some ρ') next := by
  have mark := release_mark H secrets ρ (.some ρ') salts new (ruledHash hash)
  have bare p := release_bare (A.protocols p) H secrets ρ none salts salts (ruledHash hash)
  generalize (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = first at bare ⊢
  generalize (H.commitOutputs secrets ρ (.some ρ') salts new).evaluate (ruledHash hash) = next at mark ⊢
  intro _ _ start serving p texts good τ mτ
  obtain ⟨t, mt, same⟩ := (serving.batch p texts good).left mτ
  have written := writes (ruledHash hash) (FlashProve.Compiler.searchesFind_on hash) r mr _ _ (start.release _) n fresh mf (μ p) t mt _
    (A.admitted p texts good)
  rw [texts_requestsFor] at written
  rw [indexer_of_matches (A.protocols p)]
  exact A.passes (own := srcFiles next) good written same (proveBatch_slot _ _ _ _ _ _ _) (fun _ _ => KL.Spun.beside_one mark) rfl rfl (bare_later (bare p))

theorem Agrees.batchesPass (real : Realizes H secrets μ Good x honest.toStrategies honest.sample)
    (writes : WritesFirst honest later x right admits) : BatchesPass H secrets Good := fun hash _ ma =>
  have ⟨_, mr, serving⟩ := (real hash).left ma
  A.honours writes mr serving

theorem Agrees.renewalsPass (real : RealizesLinks H secrets μ Good x honest.toStrategies honest.sample later)
    (writes : WritesAfter honest later x right admits) : RenewalsPass H secrets Good := fun hash _ ma _ mb =>
  have ⟨_, mr, start, renewing⟩ := (real hash).left ma
  have ⟨_, mf, serving⟩ := (renewing 1).left mb
  A.honoursLater writes mr mf start serving

end Proofs.Serves
