-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.CardsThinHide
import KL.IndexTwoRuns
import Proofs.Base.Algorithms

/-! The implementation's completeness of one batch, in one form for a kernel and for a troupe of rooms. -/

noncomputable section
namespace Proofs.Serves
open KL FlashProve FlashProve.Compiler VerifiableInference
open Statements (ruledHash)

section
variable {T : ServiceTypes} {G X R : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ}
  (honest : Honest protocol X Tape R) (later : LinkStrategies protocol X Tape) (x : X)
  (right : T.Mode → List Token → List Token → ℕ → Prop) (admits : T.Mode → List ClientRequest → Prop)

def WritesFirst : Prop := ∀ hash, SearchesFind hash → ∀ r ∈ (honest.sample.run hash).support, ∀ c setup,
  (honest.release honest.first x r).evaluate hash = (c, [setup]) →
  ∀ mode, ∀ tape ∈ ((honest.seededTape mode).run hash).support, ∀ requests, admits mode requests →
    Written honest later x right hash c setup mode requests id
      ((honest.prove mode x r tape (System.texts requests) fun _ => littleEndian 32 0).evaluate hash)

def WritesAfter : Prop := ∀ hash, SearchesFind hash → ∀ r ∈ (honest.sample.run hash).support, ∀ c setup,
  (honest.release honest.first x r).evaluate hash = (c, [setup]) → ∀ n, ∀ fresh ∈ (later.draw.run hash).support,
  ∀ mode, ∀ tape ∈ ((honest.seededTape mode).run hash).support, ∀ requests, admits mode requests →
    Written honest later x right hash c setup mode requests id
      (((honest.afterLink later n fresh).prove mode x r tape (System.texts requests) fun _ => littleEndian 32 0).evaluate hash)
end

theorem full {α : Type} [Fintype α] [Nonempty α] {trees leaves first h r}
    (m : r ∈ ((withSalts (CodeToy.uniform α) trees leaves first).run h).support) : r.2.Full first :=
  salts_full (x := CodeToy.uniform _) (fun _ => trivial) m

section
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} (L : PairLinks) {K : I → PairLinks} (first : C.Mode) (blank : C.Secrets)
  (V : C.Secrets → Prop) (trees : ℕ) {w b n : ℕ} {g ε : ENNReal}

theorem troupe_setup {hash x r c setup} (e : ((C.dressed first blank V trees).release first x r).evaluate hash = (c, [setup])) (mode) :
    let made := ((C.firstAt mode).release ((C.dressed first blank V trees).committers mode x r)).evaluate hash
    c = made.1.commitment ∧ setup = ⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩ := by
  have start : ((C.dressed first blank V trees).release first x r).evaluate hash = _ := evaluate_bind ..
  rw [Troupe.started C first blank V trees hash x mode r]
  generalize DeterministicOracleAlgorithm.evaluate hash ((C.firstAt first).release _) = made at start
  have : (c, [setup]) = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) :=
    e.symm.trans start
  simpa only [Prod.mk.injEq, List.cons.injEq, and_true] using this

theorem troupe_writesFirst (k : C.Steady w b n g ε) (x) :
    WritesFirst (C.dressed first blank V trees) (C.later L first blank V trees) x (C.right x) (C.Met x) := by
  intro hash finds r mr c setup e mode tape mt requests met
  obtain ⟨rfl, rfl⟩ := troupe_setup first blank V trees e mode
  rw [(release_commitments (h := hash) (c := (C.dressed first blank V trees).committers mode x r)).1]
  exact k.written_first (L := L) (V := V) first blank trees hash finds x mode r tape ⟨full mr, full mt⟩ requests met _ _
    (prove_files (h := hash) _ ((C.dressed first blank V trees).committers mode x r) _ _ 0).2.2

theorem troupe_writesAfter (k : C.Steady w b n g ε) (k' : (C.atLink L K).Steady w b n g ε) (x) :
    WritesAfter (C.dressed first blank V trees) (C.later L first blank V trees) x (C.right x) (C.Met x) := by
  intro hash finds r mr c setup e j fresh mf mode tape mt requests met
  obtain ⟨rfl, rfl⟩ := troupe_setup first blank V trees e mode
  rw [(release_commitments (h := hash) (c := (C.dressed first blank V trees).committers mode x r)).1]
  exact k.written_after (V := V) first blank trees k' hash finds x mode j r fresh tape ⟨full mr, full mf, full mt⟩ requests met _ _ rfl rfl rfl
end

section
variable {S : Spun HashCore.F128.p128} {H : PairPlans} {W : S.Witnesses} (L : PairLinks) (first : S.Mode) (trees : ℕ)

theorem spun_setup {hash x r c setup} (e : ((S.dressed H W first trees).release first x r).evaluate hash = (c, [setup])) (mode) :
    let made := ((S.firstAt H mode).release ((S.dressed H W first trees).committers mode x r)).evaluate hash
    c = made.1.commitment ∧ setup = ⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩ := by
  have start : ((S.dressed H W first trees).release first x r).evaluate hash = _ := evaluate_bind ..
  rw [Spun.started (W := W) first trees hash x mode r]
  generalize DeterministicOracleAlgorithm.evaluate hash ((S.firstAt H first).release _) = made at start
  have : (c, [setup]) = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) :=
    e.symm.trans start
  simpa only [Prod.mk.injEq, List.cons.injEq, and_true] using this

variable {round total} (c : S.Vouched round total) (plans : H.passes S.toPair) (meets : S.Meets H W) (light : ∀ second, S.toils second 32)
include c plans meets light

theorem spun_writesFirst (x) :
    WritesFirst (S.dressed H W first trees) (S.later H W L first trees) x (fun mode => S.IsRight mode x.1.1 x.2.1) W.admits := by
  intro hash finds r mr _ setup e mode tape mt requests ok
  obtain ⟨rfl, rfl⟩ := spun_setup first trees e mode
  rw [(release_commitments (h := hash) (c := (S.dressed H W first trees).committers mode x r)).1]
  exact Spun.written_first (L := L) first trees c.passes plans (Spun.settled c) meets ⟨fun s => (c.forces s).2.2, c.blind⟩ light
    hash finds x mode r tape ⟨full mr, full mt⟩ requests ok _ _
    (prove_files (h := hash) _ ((S.dressed H W first trees).committers mode x r) _ _ 0).2.2

theorem spun_writesAfter (links : L.passes S.toPair H) (light' : ∀ second, S.atLink.toils second 32) (x) :
    WritesAfter (S.dressed H W first trees) (S.later H W L first trees) x (fun mode => S.IsRight mode x.1.1 x.2.1) W.admits := by
  intro hash finds r mr _ setup e j fresh mf mode tape mt requests ok
  obtain ⟨rfl, rfl⟩ := spun_setup first trees e mode
  rw [(release_commitments (h := hash) (c := (S.dressed H W first trees).committers mode x r)).1]
  exact Spun.written_after first trees c.passes plans links (Spun.settled c) meets ⟨fun s => (c.forces s).2.2, c.blind⟩ light light'
    hash finds x mode j r fresh tape ⟨full mr, full mf, full mt⟩ requests ok _ _ rfl rfl rfl
end

end Proofs.Serves
