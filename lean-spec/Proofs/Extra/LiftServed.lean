-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftEager
import Proofs.Extra.LongServes

/-! A deployment serves if its parts start well, and hides if the services below are simulated after given answers. -/

set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Lift.Deployed
open Statements Proofs.Serves Proofs.Prover Proofs.Own Proofs.Front DeterministicAlgorithm Proofs.Core Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand
open Proofs.Core.Serve (Served real_keeps)
open Proofs.Extra.Long (Ready up)

abbrev keysAt (P : HolographicProtocol) (h : Hash) : P.Keys := (P.commitKeys (ruledHash h), fun p => let made := P.indexer.evaluate (ruledHash h) p; ((p, made), p, made.key))

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify in
theorem ready_turn {D} {I : KeyedIOP D} {IsValid} {H : HonestProvers I.iop} {secrets : Set I.iop.Secrets} {bound hash Good} {x : secrets}
    (valid : ∀ p r, IsValid (I.weights x.1.1) (I.safeguard x.1.2) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput x.1.1 (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p x.1.1 x.1.2 (r.score :: r.prompt) r.output)
    {key earlier turn} {requests : List ProofRequest} {s : H.Memory} (fair : (I.batchProver IsValid H bound secrets).Admits x earlier turn requests)
    (good : ∀ y ∈ turn, Good y.1 (requests.map fun r : ProofRequest => (r.score :: r.prompt, r.output))) (inv : Ready H x.1 hash Good key s) : let keys := keysAt I.iop hash
    ∀ r ∈ (((I.batchProver IsValid H bound secrets).prove keys s turn requests).run hash).support,
      Served I.iop hash keys.1 (fun p => (keys.2 p).2.2) key (up turn) (r.1.1, r.1.2, []) ∧ Ready H x.1 hash Good key r.2 := by
  obtain ⟨y, ⟨ρ, salts⟩, ρ', releases, published⟩ := s
  obtain rfl : y = x.1 := inv.own
  intro _ r m
  obtain _ | ⟨p, shown⟩ := turn
  · obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
    obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
    obtain ⟨later, ml, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    have k := inv.renewable (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩) later (mem_ruled.1 ml)
    refine ⟨⟨inv.keys, rfl, rfl, ?_⟩, rfl, inv.opens, inv.keys, k, inv.renewable, inv.some⟩
    obtain ⟨p, empty, some⟩ := inv.some
    obtain ⟨a, b⟩ := Keyed.files_pass (texts := []) some empty k
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    dsimp only at a b
    simp only [Steps.evaluate_decides, Check.at_bind, Check.at_liftM, Option.bind_some, a, b, Check.at_pure, Option.isSome_some]
  obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
  obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
  obtain ⟨batch, mb, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  obtain ⟨admitted, all, own⟩ := fair.2.2 p shown rfl
  have pass := inv.honours p (requests.map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (good _ rfl) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
  have named i : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
  have seat i : ((batch.2 i).1.drop 1).take 4 = littleEndian 4 i := by rw [mem_ruled.1 mb, proveBatch_slot]
  dsimp only at pass mb
  erw [← mem_ruled.1 mb] at pass
  refine ⟨⟨inv.keys, pass.same, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ⟨i, r⟩ mem => ?_), .nil⟩, inv⟩
  obtain ⟨at', formed⟩ := own i r mem
  obtain ⟨allowed, v, bits⟩ := valid p r ⟨(if_pos formed).mp (all r (List.mem_of_getElem? at')), formed⟩
  have t := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ at')
  have lt := (List.getElem?_eq_some_iff.1 t).1.trans_le pass.few
  refine ⟨Proofs.Core.Serve.seated pass lt (seat i), checkAll_reads.2 ⟨allowed, pass.same, pass.accepts i _ t v, bits ▸ ?_⟩⟩
  exact read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) (congrArg number (named i)) (pass.verdict i _ t v)

variable {z : KeyedSystem} {H : z.Provers} {secrets : Set z.Secrets} {Fits : ∀ i, (z.iop i).Provability} {run : Fin z.references → RandomizedAlgorithm (CommitOutput × H.Tape) → RandomizedAlgorithm (CommitOutput × H.Tape)}

/-- What is made at the start passes. -/
def Begins (x : z.Secrets) (hash : Hash) (key : Published z) : Prop := ∃ (C : Fin z.commitments → Commitment) (M : Fin z.references → Commitment),
  (∀ i, (key.1 (.inl i)).1 = C (z.commitmentOf i false) ∧ (key.1 (.inl i)).2.safeguardCommitment = C (z.commitmentOf i true)) ∧
  (∀ j, ∃ randomness, M j = ((z.comparison (z.committing j)).commitSafeguard (x.reference j) randomness).evaluate hash) ∧
  (∀ e, let a := key.2.1 e; a.1 = (key.1 (.inl (z.batchProverOf e))).1 ∧ ∃ client opening, a.2.2 = [(client, opening)] ∧
    ∀ p, (decides ((z.comparison e).checkAll a.1 (M (z.referenceOf e)) emptyRequest (p, {}, { a.2.1 with slotString := client }) opening)).evaluate hash = true)

theorem ready_first {P : HolographicProtocol} {H : HonestProvers P} {x hash Good key s} (inv : Ready H x hash Good key s) (e : s.2.2.2.2 = key.2) :
    (key.2.weights.key, key.2.safeguard.key) = (keysAt P hash).1 ∧ (P.checkPublished (key.1, key.2.safeguardCommitment) key.2).evaluate hash = true := by
  obtain ⟨p, empty, some⟩ := inv.some
  obtain ⟨a, b⟩ := Keyed.files_pass (texts := []) some empty (e ▸ inv.honours)
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
  refine ⟨e ▸ inv.keys, ?_⟩
  dsimp only at a b
  change (decides (_ : Check _)).evaluate hash = true
  simp only [Steps.evaluate_decides, Check.at_bind, Check.at_liftM, Option.bind_some, a, b, Option.isSome_some]

attribute [local irreducible] drawSalts withWorkFallback inOrder in
theorem start_same {x hash keys} : ∀ y ∈ (((eager H secrets Fits run).start keys x).run hash).support, ∀ i, (y.2 i).2.2.2.2 = (y.1.1 i).2 := by
  intro y m
  obtain ⟨a, -, m⟩ := mem_bind.1 m
  obtain ⟨g, mg, m⟩ := mem_bind.1 m
  iterate 3 obtain ⟨_, -, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  obtain ⟨u, mu, mg⟩ := mem_bind.1 mg
  obtain ⟨v, mv, mg⟩ := mem_bind.1 mg
  obtain rfl := mem_pure.1 mg
  have one {i s} (m : s ∈ (((H.provers i).startBatchProver (x.1.own i) (H.use a i)).run hash).support) : s.2.2.2.2.2 = s.1.2 := by
    iterate 3 obtain ⟨_, -, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m; rfl
  exact fun | .inl i => one (Sites.mem_inOrder mu i) | .inr j => one (Sites.mem_inOrder mv j)

attribute [local irreducible] drawSalts withWorkFallback Served HonestProvers.startBatchProver inOrder HolographicProtocol.checkPublished in
/-- **Completeness.** -/
theorem serves {hash n k} (session : (z.prover H secrets Fits run).Session n k) {Good : ∀ i, (z.iop i).BatchLayout → List (List Token × List Token) → Prop} : let x := session.secrets
    (∀ i p r, let I := (z.component i).translated; let y := x.1.own i; (z.component i).IsValid (I.weights y.1) (I.safeguard y.2) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output →
      I.iop.Allows p (r.score :: r.prompt) ∧ I.iop.ValidOutput y.1 (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p y.1 y.2 (r.score :: r.prompt) r.output) →
    (∀ l y (u : List ProofRequest), (eager H secrets Fits run).Admits x l y u → ∀ b ∈ y.2, Good y.1 b.1 (u.map fun r => (r.score :: r.prompt, r.output))) →
    (∀ y ∈ (((eager H secrets Fits run).start (fun i => keysAt (z.iop i) hash) x).run hash).support, Begins x.1 hash y.1 ∧ ∀ i, Ready (H.provers i) (x.1.own i) hash (Good i) (y.1.1 i) (y.2 i)) →
    let keys i := keysAt (z.iop i) hash; ∀ view ∈ ((session.real keys).run hash).support, z.AllPass x.1 hash keys view.proofs := by
  intro x valid good start keys view seen
  obtain ⟨below, e, w, seen, starts, fronts, ties, turns⟩ := beneath H secrets Fits session keys hash view seen
  obtain ⟨⟨_, ⟨⟨C, M, a, b, c⟩, first⟩, inv⟩, each⟩ := real_keeps below (Inv := fun key s => (Begins x.1 hash key ∧ ∀ i, ((key.1 i).2.weights.key, (key.1 i).2.safeguard.key) = (keys i).1 ∧
      ((z.iop i).checkPublished ((key.1 i).1, (key.1 i).2.safeguardCommitment) (key.1 i).2).evaluate hash = true) ∧ ∀ i, Ready (H.provers i) (x.1.own i) hash (Good i) (key.1 i) (s i))
    (Good := fun key y π => Served (z.iop y.1) hash (keys y.1).1 (fun p => ((keys y.1).2 p).2.2) (key.1 y.1) (up y.2) (π.1, π.2, [])) (e ▸ fun y m => ⟨⟨(start y m).1, fun i => ready_first ((start y m).2 i) (start_same y m i)⟩, (start y m).2⟩) (by
      rintro key earlier ⟨i, turn⟩ u s fair ⟨one, inv⟩ r mr
      rw [e] at fair
      obtain ⟨y, my, mr⟩ := mem_bind.1 mr
      obtain rfl := mem_pure.1 mr
      obtain ⟨a, b⟩ := ready_turn (secrets := .univ) (x := ⟨x.1.own i, trivial⟩) (valid i) fair.1 (good _ _ _ fair) (inv i) y my
      refine ⟨a, one, fun j => ?_⟩
      by_cases e : j = i
      · subst e; dsimp only; rw [Function.update_self]; exact b
      · dsimp only; rw [Function.update_of_ne e]; exact inv j) w seen
  refine ⟨w.key.1, C, M, fun i => ⟨starts i, fronts i, (first i).1, (first i).2, (inv i).opens, fun turn strings own m => ?_⟩, a, b, fun e _ m => ties e _ m ▸ c e⟩
  obtain ⟨⟨⟨j, t⟩, π⟩, m, e⟩ := List.mem_filterMap.1 (turns i ▸ m :)
  dsimp only at e
  split at e; swap; · cases e
  subst j; cases e
  have k := each _ _ m
  unfold Served at k
  obtain _ | ⟨_, _⟩ := t; exacts [k, ⟨k.1, k.2.1, k.2.2.1⟩]

variable {E : Type} {see : (jointInterface z.iop).Published → E → (Fin z.comparisons → Answer) × (Fin z.searches → Answer)}
theorem eager_serves {x : z.Secrets} (classes : ∀ i, Scores (H.provers i)) {leak} (told : ∀ b, leak b = (H.provers b.mode.1).renewingLeak (x.own _) ⟨b.mode.2, b.members⟩) {y u}
    (fair : ∀ p s, y.2 = some (p, s) → Fair (x.own y.1) p (s, []) u) : (front see).Serves (fun m => (H.provers m.1).score (x.own m.1).1) (fun m => m.2.map (z.iop m.1).maxBatchSize) leak y u := by
  refine ⟨_, { H.provers y.1 with scoresToTry := classesOf }, x.own y.1, up y.2, rfl, ?_, congrFun (classes _) _, ?_, (told _).trans (((classes _).leak _).trans ?_), fun p s e => ?_⟩
  iterate 3 obtain ⟨_, _ | _⟩ := y <;> rfl
  obtain ⟨b, d, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  exact fair _ _ d

end Proofs.Extra.Lift.Deployed
