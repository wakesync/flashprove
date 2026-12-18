-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Alone.Bundle
import Proofs.Alone.Provers
import Proofs.Goals.EqualityService
import Proofs.Serves.Runs

open scoped Proofs.Conditions

/-! The service of equality proofs is complete and zero knowledge. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Alone
open Statements Proofs.Prover Proofs.Masters Proofs.Wrapper HashCore.F128

section
open Proofs.Serves
open VerifiableInference (ServiceTypes)
open FlashProve.Compiler (Protocol Honest LinkStrategies)
variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets} {T : ServiceTypes} {G X R : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights G ℕ} {μ : P.BatchLayout → T.Mode} {honest : Honest protocol X Tape R} {later : LinkStrategies protocol X Tape} {x : X}

/-- A batch with one slot is accepted, and its slot is read. -/
theorem accepted {p t right admits} (same : P.Matches p ⟨protocol (μ p), later.links (μ p)⟩) (one : P.maxBatchSize p = 1)
    (real : Realizes H secrets μ (fun _ texts => texts = [t]) x honest.toStrategies honest.sample) (writes : WritesFirst honest later x right admits)
    (admitted : admits (μ p) [⟨0, t.1, t.2⟩]) (related : honest.relation x (μ p) t.1 t.2) {hash a τ}
    (ma : a ∈ (salted H.sampleTape 32 hash).support) (mτ : τ ∈ (salted (H.sampleBatchTape p) 40 hash).support) :
    let r := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)
    let made := (P.proveBatch p {} r [t] (H.onlineProver p secrets a.1 none τ.1 [t]) τ.2).evaluate (ruledHash hash)
    let f := { publishedStrings none r with batch := made.1, slotString := (made.2 0).1 }
    (P.verify r.1.commitment t.1 t.2 (p, {}, f)).evaluate hash = true ∧
      ((P.readOpenings (r.1.commitment, r.2.commitment) (p, {}, f) [(made.2 0).2]).evaluate hash (number (((made.2 0).1.drop 1).take 4))).isSome := by
  obtain ⟨r, mr, serving⟩ := (real hash).left ma
  have mark := release_mark H secrets a.1 none a.2 a.2 (ruledHash hash)
  have bare := release_bare same H secrets a.1 none a.2 a.2 (ruledHash hash)
  intro first made f
  obtain ⟨u, mu, files⟩ := (serving.batch p [t] rfl).left mτ
  obtain ⟨-, v, bitCheck, each⟩ := writes (ruledHash hash) (FlashProve.Compiler.searchesFind_on hash) r mr _ _ (serving.release _) (μ p) u mu _ admitted
  obtain ⟨slots, verify, read⟩ := of_matches same hash
  obtain ⟨-, -, -, yes⟩ := each 0 _ rfl related
  replace files := files 0 one.ge
  have held (batch client) : FlashProve.Compiler.besideSetup ((srcFiles first).weights, (srcFiles first).safeguardWeights) { srcFiles first with batch, client } =
    ProofStrings.src { publishedStrings none first with batch, slotString := client } := KL.Spun.beside_zero mark
  dsimp only at slots verify read
  rw [slots, one, List.range_one, List.map_singleton] at bitCheck
  erw [files] at bitCheck yes
  dsimp only at bitCheck yes
  erw [held] at bitCheck yes
  refine ⟨by rw [verify _ _ _ _ (by exact bare)]; exact congrArg Option.isSome yes, ?_⟩
  rw [proveBatch_slot, number_four (by norm_num), show P.readOpenings _ (p, {}, f) _ = P.readOpenings _ (p, {}, { f with slotString := [] }) _ from rfl, read _ _ (by exact bare)]
  exact congrArg (fun l => (Option.bind l (List.lookup 0)).isSome) bitCheck

theorem lifted {more hash} (pasting : Keyed.Pasting P more (ruledHash hash)) {ρ salts} (full : FlashProve.Compiler.Salts.Full salts 32) {Good side r p} {t : List Token × List Token} {τ : H.BatchTape × Salts} :
    let D := H.direct (P.commitKeys (ruledHash hash)); let Is {Q : HolographicProtocol} (K : HonestProvers Q) (y : Q.Secrets) (a : K.Tape) (q : Q.BatchLayout) (b : K.BatchTape) :=
      let r := (K.commitOutputs y a none salts salts).evaluate (ruledHash hash); let made := (Q.proveBatch q {} r [t] (K.onlineProver q y a none b [t]) τ.2).evaluate (ruledHash hash)
      let f := { publishedStrings none r with batch := made.1, slotString := (made.2 0).1 }
      (Q.verify r.1.commitment t.1 t.2 (q, {}, f)).evaluate hash = true ∧ ((Q.readOpenings (r.1.commitment, r.2.commitment) (q, {}, f) [(made.2 0).2]).evaluate hash (number (((made.2 0).1.drop 1).take 4))).isSome
    Serving (protocol := protocol) (Tape := Tape) D secrets μ Good x side hash ρ none ((D.commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash)) r → Is D secrets ρ p τ.1 → Is H secrets ρ p τ.1 := by
  dsimp only; intro s k
  obtain ⟨e, keys, lifts⟩ := Keyed.first_lifted (H := H) pasting full s.shaped s.once
  dsimp only at e keys lifts
  rw [e]; clear e s
  generalize ((H.direct (P.commitKeys (ruledHash hash))).commitOutputs secrets ρ none salts salts).evaluate (ruledHash hash) = bare at *
  generalize (more _ _).evaluate _ = s at keys lifts ⊢
  obtain ⟨v, read⟩ := Option.isSome_iff_exists.1 k.2
  exact ⟨Keyed.verify_lift (f := publishedStrings none bare) lifts (by rw [keys]; exact k.1), Option.isSome_of_eq_some (Keyed.read_lift (f := publishedStrings none bare) lifts (by rw [keys]; exact read))⟩
end

variable {files : ParsedVerifierDescription} {X : KL.Klv.Scrolls} (E : SameWeightsProverDescription files X) (T : Tables files)
  (secrets : files.iop.Secrets) (matrix : E.sameWeights.reference.Secret) (σ : Fill)
attribute [local irreducible] drawSalts RandomTape.sample
local notation "H" => provers E T secrets matrix σ
local notation "Y" => pair E secrets matrix
local notation "Z" => SameWeightsProverDescription.service E T (Prod.fst secrets) matrix (Prod.fst σ) (Prod.snd σ)

def request : ClientRequest := ⟨E.text.1.tail, E.text.2, 0⟩
def only : Batch E.sameWeights.iop.interface.Mode := ⟨(), [(request E, true)]⟩
def proofOf (shown : Shown E.sameWeights.iop.interface) (evidence : Option (ProofStrings × List Bytes)) : EqualityProof :=
  ⟨E.text.1, E.text.2, (shown.2.2.map (·.2)).headD .empty, evidence.elim [] (·.2)⟩
def kept (releases : CommitOutput × CommitOutput) (ρ : Bool → RandomTape) : Bool → CommitOutput × RandomTape
  | false => (releases.1, ρ false)
  | true => (releases.2, ρ true)
def written (releases : CommitOutput × CommitOutput) (made : Bytes × (ℕ → Bytes × Bytes)) : EqualityProof :=
  ⟨E.text.1, E.text.2, { publishedStrings none releases with batch := made.1, slotString := (made.2 0).1 }, [(made.2 0).2]⟩

theorem score_eq (w r) : (H).score w r = some (E.text.1.headD 0) := List.find?_cons_of_pos (decide_eq_true trivial)

theorem scored_eq (w) : (H).scored w [request E] = [E.text] := by
  have : E.text.1 ≠ [] := (of_decide_eq_true E.passes.2).1.2.1.1
  simp only [HonestProvers.scored, List.map_singleton, score_eq, Option.getD_some, request]
  generalize E.text = t at this
  obtain ⟨_ | _, _⟩ := t
  exacts [(this rfl).elim, rfl]

theorem slots : E.sameWeights.iop.maxBatchSize () = 1 := one_slot E

theorem run_start' (h) : (Z).start.run h = (salted (H).sampleTape 32 h).map fun a =>
    let s := startState (H) (Y) h a; (s.releases.1.commitment, s.published, kept s.releases s.ρ) := by
  rw [← salted_bind (f := fun ρ salts => let s := startState (H) (Y) h (ρ, salts); (s.releases.1.commitment, s.published, kept s.releases s.ρ))]
  simp only [SameWeightsProverDescription.service, provers, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_ruled, PMF.pure_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun ρ' => congrArg _ (funext fun salts => ?_)))
  simp only [startState, HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, pair,
    ← secretAt_eq E secrets matrix _ (E.sameWeights.iop.drawString.evaluate (ruledHash h))]
  rfl

theorem run_batch' (h releases ρ requests) : ((Z).batch (kept releases ρ) () requests).run h = (salted ((H).sampleBatchTape ()) 40 h).map fun τ =>
    (written E releases ((E.sameWeights.iop.proveBatch () {} releases [E.text] ((H).onlineProver () (Y) ρ none τ.1 [E.text]) τ.2).evaluate (ruledHash h)),
      fun _ => (), kept releases ρ) := by
  rw [← salted_bind (f := fun τ salts => (written E releases ((E.sameWeights.iop.proveBatch () {} releases [E.text]
    ((H).onlineProver () (Y) ρ none τ [E.text]) salts).evaluate (ruledHash h)), fun _ : ℕ => (), kept releases ρ))]
  simp only [SameWeightsProverDescription.service, SameWeightsProverDescription.prove, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_ruled, PMF.pure_bind, PMF.bind_bind]
  rfl

theorem lift_of {α β : Type} {R : α → β → Prop} {μ μ' ν ν'} (a : μ = μ') (b : ν = ν') (k : Lift R μ' ν') : Lift R μ ν := a ▸ b ▸ k

theorem worlds (h k q) : Worlds (atHash (Z) h) (bundle (only E) (proofOf E) (atHash ((H).service (Y)) h)) (outerLimits k q) fun _ s s' =>
    s = kept s'.1.releases s'.1.ρ ∧ s'.1.ρ' = none ∧ s'.1.published = publishedStrings none s'.1.releases ∧ s'.1.openings.length = s'.2 where
  start := by
    refine lift_of (run_start' E T secrets matrix σ h) ((congrArg (PMF.map _) (run_start h)).trans (PMF.map_comp ..)) ?_
    exact Lift.maps fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  draw := rfl
  query := fun _ _ _ _ r => by simp only [PMF.pure_map]; exact Lift.pure ⟨rfl, r⟩
  batch := by
    rintro _ _ ⟨⟨ρ, salts, _, releases, _, bitChecks⟩, _⟩ ⟨⟨⟩, members⟩ r - none
    dsimp only at r ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := r
    obtain rfl := List.map_eq_nil_iff.1 none
    refine lift_of (congrArg (PMF.map _) (run_batch' E T secrets matrix σ h releases ρ _)) (congrArg (fun μ => PMF.bind (PMF.map _ μ) _) (run_batch (secrets := Y) h _ () _)) ?_
    simp only [Plain.indexer_eq (P := E.sameWeights.iop) rfl, PMF.map_comp, PMF.bind_map, only, List.map_singleton, scored_eq]
    refine Lift.same fun τ => ?_
    simp only [Function.comp, HonestProvers.service, RandomizedAlgorithm.run_pure, PMF.pure_map]
    refine Lift.pure ⟨?_, rfl, rfl, rfl, List.length_append⟩
    simp only [handedOut, List.getElem?_concat_length, slots, proofOf, written]
    refine congrArg (fun f => ((), EqualityProof.mk _ _ f _, [])) ?_
    exact (if_pos ⟨_, rfl, trivial⟩).symm
  bitCheck := fun _ _ _ _ _ r _ => Lift.pure ⟨rfl, r⟩

theorem opens (hash) (r r' : Padding × Salts) :
    ((E.sameWeights.iop.commit (Y).1 r).evaluate hash, (E.sameWeights.iop.commitSafeguard (Y).2 r').evaluate hash) =
      ((files.iop.commit secrets.1 (fun _ => r.1 [], r.2)).evaluate hash, (E.sameWeights.commit matrix r').evaluate hash) := by
  simp only [HolographicProtocol.commit, HolographicProtocol.commitSafeguard, SameWeightsVerifierDescription.commit, evaluate_workRuled,
    DeterministicAlgorithm.evaluate_bind]
  have u : (pair E secrets matrix).1 = ⟨secrets.1.1, trivial⟩ := Subtype.ext (funext₂ (Setup.arrayOf_apply secrets.1.1))
  have v : (pair E secrets matrix).2 = ⟨matrix, trivial⟩ := Subtype.ext (funext₂ (Setup.arrayOf_apply matrix))
  have empty : E.sameWeights.iop.drawString.evaluate (ruledHash hash) = [] := by
    have : E.sameWeights.iop.randomString = [] := congrArg (fun i : KL.Index => i.pieces) (index_empty E)
    rw [HolographicProtocol.drawString, this]; rfl
  rw [u, v, empty]
  exact Prod.ext rfl rfl

theorem commits : ∃ μ : PMF ((Padding × Salts) × Padding × Salts), ∀ hash,
    ((Z).start.run hash).map (fun s => (s.1, s.2.1.safeguardCommitment)) = μ.map fun x =>
      ((files.iop.commit secrets.1 x.1).evaluate hash, (E.sameWeights.commit matrix x.2).evaluate hash) := by
  have free (h h') : salted (H).sampleTape 32 h = salted (H).sampleTape 32 h' := by
    simp only [salted, provers, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, Plans.run_sample, Writer.run_drawSalts]
  refine ⟨(salted (H).sampleTape 32 default).map fun a =>
    let c := (H).committers (Y) a.1 none
    ((fun _ => c.1.randomness [], a.2), c.2.randomness, fun index => a.2 (4 + index.1, index.2)), fun hash => ?_⟩
  rw [run_start', free hash default, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun a => .trans ?_ (opens E secrets matrix hash (_, _) _))
  have c := Serves.release_commitments (H) (Y) hash a.1 none a.2 a.2
  exact Prod.ext c.1 c.2

variable {E T secrets matrix σ} {W x} (A : Stands E T secrets matrix σ W x)
include A

theorem passes {hash a τ} (ma : a ∈ (salted (H).sampleTape 32 hash).support) (mτ : τ ∈ (salted ((H).sampleBatchTape ()) 40 hash).support) :
    let r := ((H).commitOutputs (Y) a.1 none a.2 a.2).evaluate (ruledHash hash); let C := commitmentIn (r.1.commitment, publishedStrings none r)
    (E.sameWeights.iop.checkEquality () (C true) (C false) (written E r ((E.sameWeights.iop.proveBatch () {} r [E.text]
      ((H).onlineProver () (Y) a.1 none τ.1 [E.text]) τ.2).evaluate (ruledHash hash)))).evaluate hash = true := by
  have k := accepted (T := (tagged E hash).dressedTypes (plansOf E)) (honest := (tagged E hash).dressed (plansOf E) (W.named _) () (2 ^ 26))
    (later := (tagged E hash).later (plansOf E) (W.named _) (E.joint.links E.sameWeights.joint.schedules.pair) () (2 ^ 26)) (same_protocol E hash) (slots E) (realizes hash A)
    (writesFirst (setup := files.rooms.setup 0) E.sameWeights.accepted E.passes.1 A.meets A.valid (rfl : _ = plansOf E) _ _)
    ((A.admits _ _).2 (one_slot E).ge) (related E x.1) ma mτ
  obtain ⟨_, -, s⟩ := (realizes hash A hash).left ma
  have := lifted («H» := H) ((sides E hash).pasting (fun _ => []) 0 []) (salted_full ma) s k
  exact (evaluate_checkEquality ..).trans (decide_eq_true ⟨rfl, this⟩)

theorem serves (limits) : HoldsInEveryRun (Z) limits fun hash view =>
    let C := commitmentIn (view.commitment, view.published)
    ∀ batch ∈ view.batches, (E.sameWeights.iop.checkEquality () (C true) (C false) batch.2.1).evaluate hash = true := by
  refine Serves.holds_of_keeps (Inv := fun hash c published batches _ state => ∃ a ∈ (salted (H).sampleTape 32 hash).support,
    let s := startState (H) (Y) hash a; (c, published, state) = (s.releases.1.commitment, s.published, kept s.releases s.ρ) ∧
    let C := commitmentIn (c, published); ∀ batch ∈ batches, (E.sameWeights.iop.checkEquality () (C true) (C false) batch.2.1).evaluate hash = true)
    (fun hash => ⟨fun s m => ?_, ?_, ?_⟩) ?_
  · rw [run_start'] at m
    obtain ⟨a, ma, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨a, ma, rfl, nofun⟩
  · rintro _ _ batches _ _ b ⟨a, ma, ⟨⟩, all⟩ - r m
    rw [run_batch'] at m
    obtain ⟨τ, mτ, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨a, ma, rfl, List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2 (passes A ma mτ)⟩⟩
  · rintro _ _ _ _ _ _ _ inv - r m
    obtain rfl := Serves.mem_pure.1 m
    exact inv
  · rintro hash ⟨_, _⟩ _ ⟨a, -, ⟨⟩, all⟩
    exact all

theorem inner_hides {W₀} (m₀ : Meets (files.rooms.setup 0) E.sameWeights.contents false X E.own W₀) {n}
    (few : n ≤ min (batchesPerCopy E.sameWeights.joint.schedules E.joint) (2 ^ 15)) :
    ZeroKnowledgeBy (Plain.plainSimulator (P := E.sameWeights.iop) (fun _ => ()) (Alone.simulator (files.rooms.setup 0) E.sameWeights.contents false (plansOf E) W₀)) ((H).service (Y))
      ((H).leakWithBits (Y)) ⟨fun _ r => r = [request E], n, 2 ^ 64, 2 ^ 64⟩ (1 / 2 ^ 146) := by
  rw [Counts.serves_eq] at few
  have z := service_cross (setup := files.rooms.setup 0) E.sameWeights.accepted E.passes.1 A.meets A.valid (formed E) (rfl : _ = plansOf E) m₀ few (2 ^ 64)
  have related (t) (m : t ∈ (H).scored (Y).1 [request E]) : (spun E).relation x.1 () t.1 t.2 ↔ True := by
    rw [scored_eq, List.mem_singleton] at m; exact iff_of_true (m ▸ related E _) trivial
  exact Plain.hides_plain (secrets := Y) (μ := fun _ => ()) (admits := fun _ r => r = [request E]) (reports := (spun E).reports W x) (admits' := W.admits)
    (by rintro p _ rfl; exact related) (by rintro p _ rfl; exact (A.admits _ _).2 (one_slot E).ge)
    (fun p l _ => by exact List.map_congr_left fun i _ => A.verdict ..) (fun _ _ _ => trivial) (y := made E) (fun h => by rw [Src.run_step, Src.evaluate_endRuled])
    (fun h => Plain.couples («T» := (tagged E h).dressedTypes (plansOf E)) (honest := (tagged E h).dressed (plansOf E) (W.named _) () (2 ^ 26)) (fun _ _ _ => rfl) rfl
      ((sides E h).pasting _ 0 []) (realizes h A) (by rintro p _ rfl; exact ⟨scored_eq .., (slots E).ge, (slots E).ge, rfl, related⟩)) z

end Proofs.Alone

