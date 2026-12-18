-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Direct
import Proofs.Keyed.Serving
import Proofs.Serves.Source

/-! From the held provers to the provers under the indexer's keys. -/

noncomputable section
namespace Proofs.Keyed
open Statements Proofs.Prover Proofs.Serves KL.Paths
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
open FlashProve.Compiler (Protocol Strategies LinkStrategies Honest Modes LinkedProtocol besideSetup)

variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets}
  {T : ServiceTypes} {G Secrets Mode R : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ}
  {W' G' : Type} {modes : Modes (Mode × KL.Tag) W' G' ℕ} (X : Sealing modes) (N : Indexing Mode KL.Tag) (named : T.Mode ≃ Mode × KL.Tag)
  (μ : P.BatchLayout → Mode) {Good : P.BatchLayout → Texts → Prop} {x : Secrets}

/-- The sealing and the indexing are the page's. -/
structure Sealed : Prop where
  seals : ∀ p, P.Seals p (μ p) modes X
  indexes : ∀ h p, P.Indexes p (μ p) X h (N.at (N.run.evaluate h) (μ p))
  some : ∀ p, 0 < P.maxBatchSize p

/-- The modes of the held protocol. -/
abbrev heldModes (m : P.held.BatchLayout) : T.Mode := named.symm (μ m.1, m.2)

variable {X N named μ}

/-- From the held provers, if the published files pass whenever there is a good batch. -/
theorem batch_of_held (S : Sealed X N μ) {side : Strategies protocol Secrets Tape} {hash c first published ρ ρ' releases r} (more)
    (k : Prover.Serving H.held secrets (heldModes named μ) (fun m => Good m.1) x side hash ρ ρ' releases r)
    (front : ∀ p texts, Good p texts → Front P (ruledHash hash) c first published releases) (p texts) (good : Good p texts) :
    let A := adding X N named μ more (ruledHash hash) c first
    Coupled (fun (τ : H.BatchTape × Salts) t =>
      let made := (P.proveBatch p (P.indexer.evaluate (ruledHash hash) p) releases texts (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2).evaluate (ruledHash hash)
      let files := (side.prove (A.mode p) x r t texts fun _ => FlashProve.Compiler.littleEndian 32 0).evaluate (ruledHash hash)
      made.1 = A.file p { (files 0).1 with client := [] } ∧ made.1.take 66 = (files 0).1.batch.take 66 ∧
      ∀ slot < P.maxBatchSize p, files slot = ({ srcFiles releases with batch := (files 0).1.batch, client := (made.2 slot).1 }, (made.2 slot).2))
    (salted (H.sampleBatchTape p) 40 hash) ((side.seededTape (A.mode p)).run (ruledHash hash)) := by
  refine (k.batch (p, _) texts good).mono fun τ m t _ same => ?_
  obtain ⟨⟨a, b, c⟩, -⟩ := pasted (S.seals p) N _ (S.indexes _ p) (front p texts good) k.shaped (k.steady (p, _) texts good τ m) texts
  dsimp only [adding] at same a b c ⊢
  rw [same 0 (S.some p)]
  exact ⟨a, b, fun slot lt => (same slot lt).trans (by rw [c])⟩

theorem honours_of_held (S : Sealed X N μ) {M} {side : Strategies protocol Secrets Tape} {hash c first published ρ ρ' releases r}
    (k : Prover.Serving H.held secrets M (fun m => Good m.1) x side hash ρ ρ' releases r)
    (front : ∀ p texts, Good p texts → Front P (ruledHash hash) c first published releases)
    (held : Honours H.held secrets (fun m => Good m.1) hash (c, first.safeguardCommitment) published ρ ρ' releases) :
    Honours H secrets Good hash (c, first.safeguardCommitment) published ρ ρ' releases := by
  intro p texts good τ m
  obtain ⟨⟨-, -, readers⟩, same⟩ := pasted (S.seals p) N _ (S.indexes _ p) (front p texts good) k.shaped (k.steady (p, _) texts good τ m) texts
  have pass := held (p, (N.at (N.run.evaluate (ruledHash hash)) (μ p)).tag) texts good τ m
  rw [indexer_none rfl] at pass
  dsimp only at readers same
  generalize (P.proveBatch _ _ _ _ _ _).evaluate _ = made at readers same ⊢
  generalize (P.held.proveBatch _ _ _ _ _ _).evaluate _ = made' at readers same pass
  have read : reading hash (c, first.safeguardCommitment) published p made = reading (P := P.held) hash (c, first.safeguardCommitment) published (p, (N.at (N.run.evaluate (ruledHash hash)) (μ p)).tag) made' := by
    simp only [reading, HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, indexer_none (P := P.held) rfl, readers]
    exact congrArg (fun (x : Option (List (ℕ × ℕ))) slot => x.bind (·.lookup slot)) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (same _)).trans (Check.at_bind ..).symm))
  refine ⟨pass.few, pass.same, read ▸ pass.reads, fun i t e v => .trans ?_ (pass.accepts i t e v), by rw [read, readers]; exact pass.verdict⟩
  simp only [HolographicProtocol.verify, HolographicProtocol.check, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, indexer_none (P := P.held) rfl, readers,
    show published.safeguardCommitment = _ from pass.same]
  exact congrArg Option.isSome ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (by simpa only [show published.safeguardCommitment = _ from pass.same] using same _)).trans (Check.at_bind ..).symm))

/-- A batch that passes shows that the published files do. -/
theorem files_pass {hash C published ρ ρ' releases p texts} (some : 0 < P.maxBatchSize p) (good : Good p texts) (k : Honours H secrets Good hash C published ρ ρ' releases) :
    let h := ruledHash hash; (Check.at h (P.weights.checkStrings false (P.drawString.evaluate h) C.1 published.weights)).isSome ∧
      (Check.at h (P.safeguard.checkStrings true (P.drawString.evaluate h) C.2 published.safeguard)).isSome := by
  obtain ⟨τ, m⟩ := (salted (H.sampleBatchTape p) 40 hash).support_nonempty
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 ((k p texts good τ m).reads 0 some)
  simp only [reading, HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at e
  obtain ⟨l, e, -⟩ := Option.bind_eq_some_iff.1 e
  replace e : Check.at _ _ = _ := e
  simp only [HolographicProtocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff] at e
  obtain ⟨_, ⟨_, -, _, a, _, b, -⟩, -⟩ := e
  exact ⟨Option.isSome_of_eq_some a, Option.isSome_of_eq_some b⟩

theorem releases_opened (h ρ ρ' salts) {fresh} (full : FlashProve.Compiler.Salts.Full fresh 32) : let r := (H.commitOutputs secrets ρ ρ' salts fresh).evaluate h
    Opened h P.weights.copy r.1.sent ∧ Opened h P.safeguard.copy r.2.sent := by
  simp only [HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  exact ⟨Writer.opened_release _ _ _ _ _ _ _ fun _ => full _, Writer.opened_release _ _ _ _ _ _ _ fun _ => full _⟩

theorem same_commitment {M} {side : Strategies protocol Secrets Tape} {later n fresh hash ρ ρ' a b r} (k : Prover.Serving H secrets M Good x side hash ρ none a r)
    (k' : Prover.Serving H secrets M Good x (side.afterLink later n fresh) hash ρ ρ' b r) (m : T.Mode) : b.1.commitment = a.1.commitment := by
  refine (congrArg Prod.fst (k'.release m)).symm.trans (.trans ?_ (congrArg Prod.fst (k.release m)))
  simp only [Strategies.release, Protocol.release, FlashProve.Compiler.Committed.release, Src.evaluate_bind, Src.evaluate_pure]
  rfl

theorem front_first (S : Sealed (P := P) X N μ) {hash ρ salts} (full : FlashProve.Compiler.Salts.Full salts 32) :
    let r := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash)
    Honours H.held secrets (fun m => Good m.1) hash (r.1.commitment, r.2.commitment) (publishedStrings none r) ρ none r →
    ∀ p texts, Good p texts → Front P (ruledHash hash) r.1.commitment (srcFiles r) (publishedStrings none r) r := by
  have mark := release_mark H secrets ρ none salts salts (ruledHash hash)
  have opened := releases_opened (H := H) (secrets := secrets) (ruledHash hash) ρ none salts full
  have bare p := release_bare ((S.seals p).held (IndexKey.tag {})) H.held secrets ρ none salts salts (ruledHash hash)
  change ∀ _, (publishedStrings none ((H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash))).Bare at bare
  generalize (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = r at mark opened bare ⊢
  intro _ k p _ good
  have := files_pass (H := H.held) (Good := fun m => Good m.1) (p := (p, IndexKey.tag {})) (S.some p) good k
  exact ⟨⟨rfl, rfl⟩, fun _ => KL.Spun.beside_zero mark, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, this, opened, bare p⟩

theorem front_later (S : Sealed (P := P) X N μ) {hash ρ ρ' salts fresh} (full : FlashProve.Compiler.Salts.Full fresh 32) :
    let r := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash); let r' := (H.commitOutputs secrets ρ (.some ρ') salts fresh).evaluate (ruledHash hash)
    let published := publishedStrings (.some (publishedStrings none r)) r'
    r'.1.commitment = r.1.commitment → Honours H.held secrets (fun m => Good m.1) hash (r.1.commitment, r.2.commitment) published ρ (.some ρ') r' →
    ∀ p texts, Good p texts → Front P (ruledHash hash) r.1.commitment (srcFiles r) published r' := by
  have mark := release_mark H secrets ρ (.some ρ') salts fresh (ruledHash hash)
  have opened := releases_opened (H := H) (secrets := secrets) (ruledHash hash) ρ (.some ρ') salts full
  have bare p := release_bare ((S.seals p).held (IndexKey.tag {})) H.held secrets ρ none salts salts (ruledHash hash)
  change ∀ _, (publishedStrings none ((H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash))).Bare at bare
  generalize (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = r at bare ⊢
  generalize (H.commitOutputs secrets ρ (.some ρ') salts fresh).evaluate (ruledHash hash) = r' at mark opened ⊢
  intro _ _ _ e k p texts good
  obtain ⟨τ, m⟩ := (salted (H.sampleBatchTape p) 40 hash).support_nonempty
  have := files_pass (H := H.held) (Good := fun m => Good m.1) (p := (p, IndexKey.tag {})) (S.some p) good k
  exact ⟨⟨e, (k (p, IndexKey.tag {}) texts good τ m).same⟩, fun _ => KL.Spun.beside_one mark, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, this, opened, bare_later (bare p)⟩

/-- Both commit proofs have the indexers' keys, and the program adds the openings of their indices. -/
def Pasting (P : HolographicProtocol) (more : More) (h : Hash) : Prop :=
  ∃ (W G : Type) (a : FlashProve.Compiler.Committed ℕ W) (b : FlashProve.Compiler.Committed ℕ G), ∃ la lb K D w t K' D' w' t',
    P.weights.Stamped false a la h K D w t ∧ P.safeguard.Stamped true b lb h K' D' w' t' ∧ ∀ c l, let s := P.drawString.evaluate h
      (more c l).evaluate h = (((K.elim (pure l.weights) fun K => K.paste a s c l.weights w t).evaluate h,
        (K'.elim (pure l.safeguardWeights) fun K => K.paste b s l.safeguardCommitment l.safeguardWeights w' t').evaluate h), P.commitKeys h)

/-- The releases with these first proofs, or with their own, and these keys. -/
def lifted (s : Setups) (first : Bool) (r : CommitOutput × CommitOutput) : CommitOutput × CommitOutput :=
  ({ r.1 with proof := if first then s.1.1 else r.1.proof, key := s.2.1 }, { r.2 with proof := if first then s.1.2 else r.2.proof, key := s.2.2 })

/-- What passes without the index passes with these first proofs under these keys. -/
def Lifts (P : HolographicProtocol) (h : Hash) (s : Setups) (C : Commitment × Commitment) (a b : Bytes) : Prop := let string := P.drawString.evaluate h
  (Check.at h (P.weights.checkKey s.2.1) = some () ∧ ∀ q, Check.at h ((P.weights.direct s.2.1).checkString false false string {} C.1 a) = some q →
    Check.at h (P.weights.checkString false false string s.2.1 C.1 s.1.1) = some q) ∧
  Check.at h (P.safeguard.checkKey s.2.2) = some () ∧ ∀ q, Check.at h ((P.safeguard.direct s.2.2).checkString true false string {} C.2 b) = some q →
    Check.at h (P.safeguard.checkString true false string s.2.2 C.2 s.1.2) = some q

theorem release_eq (H : HonestProvers P) (ρ ρ' salts fresh) (h : Hash) : (H.commitOutputs secrets ρ ρ' salts fresh).evaluate h =
    ((P.weights.commitOutput false ρ'.isSome (P.drawString.evaluate h) secrets.1 (H.committers secrets ρ ρ').1 salts fresh).evaluate h,
      (P.safeguard.commitOutput true ρ'.isSome (P.drawString.evaluate h) secrets.2 (H.committers secrets ρ ρ').2 (KL.upper salts) (KL.upper fresh)).evaluate h) := by
  simp only [HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]; rfl

theorem later_lifted {s : Setups} {h} (keys : s.2 = P.commitKeys h) (ρ ρ' salts fresh) : (H.commitOutputs secrets ρ (some ρ') salts fresh).evaluate h =
    lifted s false (((H.direct (P.commitKeys h)).commitOutputs secrets ρ (some ρ') salts fresh).evaluate h) := by
  rw [release_eq, release_eq (P := P.direct _), lifted, keys]
  exact Prod.ext (release_link ..) (release_link ..)

theorem first_lifted {more hash} (k : Pasting P more (ruledHash hash)) {ρ salts} (full : FlashProve.Compiler.Salts.Full salts 32) :
    let h := ruledHash hash; let D := H.direct (P.commitKeys h); let r' := (D.commitOutputs secrets ρ none salts salts).evaluate h; let s := (more r'.1.commitment (srcFiles r')).evaluate h
    Shaped (P.direct (P.commitKeys h)).weights h r'.1 ∧ Shaped (P.direct (P.commitKeys h)).safeguard h r'.2 →
    ((none : Option H.LinkTape) = none → let string := P.drawString.evaluate h; let c := D.committers secrets ρ none
      SteadyOnce (P.direct (P.commitKeys h)).weights h string secrets.1 c.1 ∧ SteadyOnce (P.direct (P.commitKeys h)).safeguard h string secrets.2 c.2) →
    (H.commitOutputs secrets ρ none salts salts).evaluate h = lifted s true r' ∧ s.2 = P.commitKeys h ∧
      Lifts P h s (r'.1.commitment, r'.2.commitment) r'.1.proof r'.2.proof := by
  obtain ⟨_, _, _, _, _, _, K, _, _, _, K', _, _, _, a, b, e⟩ := k
  intro h D r' s shaped once
  have all i : (salts i).length = 32 := (full i).trans (by simp [FlashProve.Compiler.zeroSalts, FlashProve.Compiler.littleEndian])
  have one := release_pasted a (c := (H.committers secrets ρ none).1) all (once rfl).1
  have two := release_pasted b (c := (H.committers secrets ρ none).2) (salts := KL.upper salts) (fun _ => all _) (once rfl).2
  have es : s = _ := e _ _
  have er : r' = _ := release_eq (P := P.direct _) D ρ none salts salts h
  rw [release_eq]
  clear_value s r'
  subst er
  replace one := one shaped.1
  replace two := two shaped.2
  subst es
  exact ⟨Prod.ext one.1 two.1, rfl, ⟨a.passes, fun q y => (congrArg (fun z : CommitOutput => Check.at _ (Encoding.checkString _ _ _ _ _ _ z.proof)) one.1).symm.trans (one.2.2 q y)⟩,
    b.passes, fun q y => (congrArg (fun z : CommitOutput => Check.at _ (Encoding.checkString _ _ _ _ _ _ z.proof)) two.1).symm.trans (two.2.2 q y)⟩

theorem files_lift {Secret} {S : Encoding Secret} {h g string key C own} {f : SecretStrings} (taken : Check.at h (S.checkKey key) = some ())
    (first : ∀ q, Check.at h ((S.direct key).checkString g false string {} C f.commitString) = some q → Check.at h (S.checkString g false string key C own) = some q) {q}
    (yes : Check.at h ((S.direct key).checkStrings g string C f) = some q) : Check.at h (S.checkStrings g string C { f with commitString := own, key }) = some q := by
  simp only [Encoding.checkStrings, Check.at_bind, Option.bind_eq_some_iff] at yes ⊢
  obtain ⟨_, bare, y, a, yes⟩ := yes
  have e : f.key = {} := by
    by_contra no
    simp only [Encoding.checkKey, Check.at_guard, if_neg no, reduceCtorEq] at bare
  rw [e] at a yes
  refine ⟨_, taken, y, first y a, ?_⟩
  cases l : f.link <;> simp only [l, Check.at_bind] at yes ⊢
  exacts [yes, by rw [checkFile_link]; exact yes]

/-- The published files with these first proofs and keys. -/
def withSetups (s : Setups) (f : ProofStrings) : ProofStrings :=
  { f with weights := { f.weights with commitString := s.1.1, key := s.2.1 }, safeguard := { f.safeguard with commitString := s.1.2, key := s.2.2 } }

theorem batch_lift {s : Setups} {h C} {f : ProofStrings} (k : Lifts P h s C f.weights.commitString f.safeguard.commitString) {p key batch client q}
    (yes : Check.at h ((P.direct s.2).checkBatch p key C { f with batch, slotString := client }) = some q) : Check.at h (P.checkBatch p key C { withSetups s f with batch, slotString := client }) = some q := by
  simp only [HolographicProtocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff] at yes ⊢
  obtain ⟨_, a, _, b, _, c, d⟩ := yes
  exact ⟨_, a, _, files_lift k.1.1 k.1.2 b, _, files_lift k.2.1 k.2.2 c, d⟩

theorem read_lift {s : Setups} {hash C} {f : ProofStrings} (k : Lifts P (ruledHash hash) s C f.weights.commitString f.safeguard.commitString) {p key batch client evidence slot v}
    (yes : ((P.direct s.2).readOpenings C (p, key, { f with batch, slotString := client }) evidence).evaluate hash slot = some v) :
    (P.readOpenings C (p, key, { withSetups s f with batch, slotString := client }) evidence).evaluate hash slot = some v := by
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at yes ⊢
  obtain ⟨l, e, yes⟩ := Option.bind_eq_some_iff.1 yes
  obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans e)
  exact Option.bind_eq_some_iff.2 ⟨l, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨q, batch_lift k a, b⟩), yes⟩

theorem verify_lift {s : Setups} {hash C} {f : ProofStrings} (k : Lifts P (ruledHash hash) s (C, f.safeguardCommitment) f.weights.commitString f.safeguard.commitString) {p key batch client a b}
    (yes : ((P.direct s.2).verify C a b (p, key, { f with batch, slotString := client })).evaluate hash = true) : (P.verify C a b (p, key, { withSetups s f with batch, slotString := client })).evaluate hash = true := by
  simp only [HolographicProtocol.verify, HolographicProtocol.check, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at yes ⊢
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans e)
  exact Option.isSome_of_eq_some ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨q, batch_lift k a, b⟩))

theorem honours_lift {s : Setups} {hash C} {f : ProofStrings} {ρ ρ' r first} (k : Lifts P (ruledHash hash) s C f.weights.commitString f.safeguard.commitString)
    (held : Honours (H.direct s.2) secrets Good hash C f ρ ρ' r) : Honours H secrets Good hash C (withSetups s f) ρ ρ' (lifted s first r) := by
  intro p texts good τ m
  have pass := held p texts good τ m
  change Passes (P := P.direct s.2) secrets hash C f p texts ((P.proveBatch p (P.indexer.evaluate _ p) (lifted s first r) texts (H.onlineProver p secrets ρ ρ' τ.1 texts) τ.2).evaluate _) at pass
  generalize (P.proveBatch _ _ _ _ _ _).evaluate _ = made at pass ⊢
  refine ⟨pass.few, pass.same, fun slot lt => ?_, fun i t e v => verify_lift (by rw [pass.same]; exact k) (pass.accepts i t e v), fun i t e v => read_lift k (pass.verdict i t e v)⟩
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (pass.reads slot lt)
  exact Option.isSome_of_eq_some (read_lift k e)

section
variable {honest : Honest protocol Secrets Tape R} {later : LinkStrategies protocol Secrets Tape} {right : T.Mode → List Token → List Token → ℕ → Prop}
  {admits : T.Mode → List VerifiableInference.ClientRequest → Prop} {more : More} {hash : Hash} (pasting : Pasting P more (ruledHash hash))
  (S : Sealed (P := P.direct (P.commitKeys (ruledHash hash))) X N μ)
  (A : Agrees (P := (P.direct (P.commitKeys (ruledHash hash))).held) secrets (heldModes named μ) (fun m => Good m.1) honest later x right admits)
include pasting S A
local notation "D" => HonestProvers.direct H (HolographicProtocol.commitKeys P (ruledHash hash))

/-- At one draw of the first tapes. -/
theorem serving_first (writes : WritesFirst honest later x right admits) {ρ salts r} (full : FlashProve.Compiler.Salts.Full salts 32)
    (drawn : r ∈ (honest.sample.run (ruledHash hash)).support) :
    let first := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash); let bare := ((D).commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash)
    Prover.Serving (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies hash ρ none bare r →
    ServingBy H secrets Good x (adding X N named μ more (ruledHash hash) first.1.commitment (srcFiles bare)) honest.toStrategies hash ρ none first r (srcFiles bare) ∧
      Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings none first) ρ none first := by
  dsimp only; intro k
  obtain ⟨e, keys, lifts⟩ := first_lifted (H := H) pasting full k.shaped k.once
  have held := A.honours (H := (D).held) writes drawn k
  have front := front_first (H := D) S full held
  have mark := release_mark (D) secrets ρ none salts salts (ruledHash hash)
  replace held := honours_of_held (H := D) S k front held
  dsimp only at e keys lifts
  rw [e]; clear e
  generalize ((D).commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = bare at *
  refine ⟨⟨k.release, rfl, fun old no _ => ?_, fun p _ _ => (S.indexes _ p).key, batch_of_held (H := D) S more k front⟩, ?_⟩
  · obtain rfl : old = none := Option.isNone_iff_eq_none.1 (by simpa using no)
    simp only [pageFiles, srcFiles, show bare.1.proof.head? = _ from mark]; rfl
  · exact honours_lift (f := publishedStrings none bare) lifts (by rw [keys]; exact held)

theorem serving_later (writes : WritesAfter honest later x right admits) {ρ salts r} (full : FlashProve.Compiler.Salts.Full salts 32)
    (drawn : r ∈ (honest.sample.run (ruledHash hash)).support) {n ρ' fresh new} (full' : FlashProve.Compiler.Salts.Full fresh 32) (m : new ∈ (later.draw.run (ruledHash hash)).support) :
    let first := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash); let bare := ((D).commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash)
    let next := (H.commitOutputs secrets ρ (some ρ') salts fresh).evaluate (ruledHash hash); let bare' := ((D).commitOutputs secrets ρ (some ρ') salts fresh).evaluate (ruledHash hash)
    Prover.Serving (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies hash ρ none bare r →
    Prover.Serving (D).held secrets (heldModes named μ) (fun m => Good m.1) x (honest.toStrategies.afterLink later n new) hash ρ (some ρ') bare' r →
    ServingBy H secrets Good x (adding X N named μ more (ruledHash hash) first.1.commitment (srcFiles bare)) (honest.toStrategies.afterLink later n new) hash ρ (some ρ') next r (srcFiles bare') ∧
      Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings (some (publishedStrings none first)) next) ρ (some ρ') next := by
  dsimp only; intro k y
  obtain ⟨e, keys, lifts⟩ := first_lifted (H := H) pasting full k.shaped k.once
  have held := A.honoursLater (H := (D).held) writes drawn m k y
  have front := front_later (H := D) S full' (same_commitment k y honest.first) held
  have mark := release_mark (D) secrets ρ (some ρ') salts fresh (ruledHash hash)
  replace held := honours_of_held (H := D) S y front held
  dsimp only at e keys lifts
  rw [e, later_lifted keys ρ ρ' salts fresh]; clear e
  generalize ((D).commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = bare at *
  generalize ((D).commitOutputs secrets ρ (some ρ') salts fresh).evaluate (ruledHash hash) = bare' at *
  refine ⟨⟨y.release, rfl, fun old yes same => ?_, fun p _ _ => (S.indexes _ p).key, batch_of_held (H := D) S more y front⟩, ?_⟩
  · obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 yes
    rw [← same o rfl]
    simp only [pageFiles, srcFiles, show bare'.1.proof.head? = _ from mark]; rfl
  · exact honours_lift (f := publishedStrings (some (publishedStrings none bare)) bare') lifts (by rw [keys]; exact held)

theorem renewing_first (writes : WritesAfter honest later x right admits) {ρ salts r} (full : FlashProve.Compiler.Salts.Full salts 32)
    (drawn : r ∈ (honest.sample.run (ruledHash hash)).support) :
    let first := (H.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash); let bare := ((D).commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash)
    Prover.Serving (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies hash ρ none bare r →
    Prover.Renewing (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies later hash ρ salts r →
    Renewing H secrets Good x (adding X N named μ more (ruledHash hash) first.1.commitment (srcFiles bare)) honest.toStrategies later hash ρ salts r :=
  fun k k' n => (k' n).mono fun _ m _ m' y => ⟨_, (serving_later pasting S A writes full drawn (Writer.full_salted m) m' k y).1⟩

theorem realizes_of_held (real : Prover.Realizes (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies honest.sample)
    (writes : WritesFirst honest later x right admits) : RealizesAt H secrets Good x (adding X N named μ more (ruledHash hash)) honest.toStrategies honest.sample hash :=
  (real hash).mono fun _ m _ m' k => ⟨_, (serving_first pasting S A writes (Writer.full_salted m) m' k).1⟩

theorem realizesLinks_of_held (real : Prover.RealizesLinks (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies honest.sample later)
    (writes : WritesFirst honest later x right admits) (writes' : WritesAfter honest later x right admits) :
    RealizesLinksAt H secrets Good x (adding X N named μ more (ruledHash hash)) honest.toStrategies honest.sample later hash :=
  (real hash).mono fun _ m _ m' k => ⟨_, (serving_first pasting S A writes (Writer.full_salted m) m' k.1).1, renewing_first pasting S A writes' (Writer.full_salted m) m' k.1 k.2⟩

/-- Each batch passes under the indexers' keys, at this hash function. -/
theorem batchesPass_of_held (real : Prover.Realizes (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies honest.sample)
    (writes : WritesFirst honest later x right admits) : ∀ a ∈ (salted H.sampleTape 32 hash).support,
    let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
    Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings none first) a.1 none first := fun _ m =>
  have ⟨_, drawn, k⟩ := (real hash).left m
  (serving_first pasting S A writes (Writer.full_salted m) drawn k).2

theorem renewalsPass_of_held (real : Prover.RealizesLinks (D).held secrets (heldModes named μ) (fun m => Good m.1) x honest.toStrategies honest.sample later)
    (writes : WritesAfter honest later x right admits) : ∀ a ∈ (salted H.sampleTape 32 hash).support, ∀ b ∈ (salted H.sampleLinkTape 32 hash).support,
    let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash); let next := (H.commitOutputs secrets a.1 (some b.1) a.2 b.2).evaluate (ruledHash hash)
    Honours H secrets Good hash (first.1.commitment, first.2.commitment) (publishedStrings (some (publishedStrings none first)) next) a.1 (some b.1) next := fun _ m _ n =>
  have ⟨_, drawn, k, k'⟩ := (real hash).left m
  have ⟨_, n', y⟩ := (k' 1).left n
  (serving_later pasting S A writes (Writer.full_salted m) drawn (Writer.full_salted n) n' k y).2
end

end Proofs.Keyed
