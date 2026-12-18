-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LaterServe
import Proofs.Extra.LiftCounting
import Proofs.Extra.ShowServices
import Proofs.Goals.ExtraCountingLong

/-! Counting services with partial length variants. -/

set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Extra.Long
open Statements Proofs.Serves Proofs.Prover Proofs.Own Proofs.Front Proofs.Core Proofs.Keys DeterministicAlgorithm Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand Proofs.Blind.Kernel
open Proofs.Core.Serve (Served)
open Proofs.Later hiding Inv Inv.turn inv_start kept_turn inv_step

section
variable {P : HolographicProtocol} (G : P.BatchLayout → List (List Token × List Token) → Prop) (x : P.Secrets) (hash : Hash) (key : Commitment × ProofStrings) {H : HonestProvers P} (bound : ChosenProofBound)
structure Inv (named : ℕ → List ProofRequest) (calls : List (Call P)) (τ : (ℕ → List ProofRequest) × H.Memory × List (Option (Option P.BatchLayout × StepAnswer))) : Prop where
  same : τ.1 = named
  ready : Ready H x hash G key τ.2.1
  log : ∃ l : List (Option (P.BatchLayout × ℕ) × Option StepAnswer), turnsOf calls = l.map (Prod.map id (Option.map (·.1))) ∧ τ.2.2 = l.map (fun z => z.2.map (z.1.map (·.1), ·)) ∧
    ∀ z ∈ l, ∀ a ∈ z.2, Kept x hash key named z.1 a
  counts : ∀ i turn strings, (turnsOf calls)[i]? = some (turn, strings) → (strings.isSome ↔ bound.Admits ((((turnsOf calls).take i).filter (·.2.isSome)).map (·.1)) turn)
  shows : ∀ i shown answer, (.inr (i, shown), answer) ∈ calls → (turnsOf calls)[i]?.map (·.2) = some (answer.map (·.1.1))
  good : ∀ y ∈ calls, Later.Good hash key y

variable {G x hash key bound}
theorem Inv.turn {named calls memory memory' log y} {a : Option StepAnswer} {answer : Option (StepAnswer × Bytes)} (k : Inv G x hash key (H := H) bound named calls (named, memory, log))
    (ready : Ready H x hash G key memory') (some : answer.map (·.1.1) = a.map (·.1)) (allowed : a.isSome ↔ bound.Admits (log.reduceOption.map (·.1)) (y.map (·.1)))
    (kept : ∀ b ∈ a, Kept x hash key named y b) (good : Later.Good hash key (.inl y, answer)) :
    Inv G x hash key bound named (calls ++ [(.inl y, answer)]) (named, memory', log ++ [a.map (y.map (·.1), ·)]) := by
  obtain ⟨l, turns, ⟨⟩, each⟩ := k.log
  have e : turnsOf (calls ++ [(.inl y, answer)]) = turnsOf calls ++ [(y, a.map (·.1))] := by simp [turnsOf, some]
  refine ⟨rfl, ready, ⟨l ++ [(y, a)], by simp [e, turns], by simp, List.forall_mem_append.2 ⟨each, List.forall_mem_singleton.2 kept⟩⟩, fun i turn b m => ?_, fun i shown b m => ?_,
    List.forall_mem_append.2 ⟨k.good, List.forall_mem_singleton.2 good⟩⟩ <;> rw [e] at *
  · obtain lt | ge := lt_or_ge i (turnsOf calls).length
    · rw [List.getElem?_append_left lt] at m
      rw [List.take_append_of_le_length lt.le]; exact k.counts _ _ _ m
    · obtain rfl : i = (turnsOf calls).length := by have := (List.getElem?_eq_some_iff.1 m).1; simp at this; omega
      rw [List.getElem?_concat_length] at m; cases m
      rw [List.take_left', Option.isSome_map, allowed, served_eq, admits_map, turns]; rfl
  · have := k.shows i shown b ((List.mem_append.1 m).resolve_right (by simp))
    obtain ⟨_, u, -⟩ := Option.map_eq_some_iff.1 this
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1]
end

section
variable {I : KeyedIOP ProverDescription} {IsValid} {H : HonestProvers I.iop} {bound own t hash G}

attribute [local irreducible] drawSalts withWorkFallback HonestProvers.startBatchProver in
theorem inv_start {keys} {x : (I.boundEnforcingProver IsValid H bound own t).Secrets} (ready : ∀ s ∈ ((H.startBatchProver x.1.1).run hash).support, Ready H x.1.1 hash G s.1 s.2) :
    ∀ s ∈ (((I.boundEnforcingProver IsValid H bound own t).start keys x).run hash).support, Inv G x.1.1 hash s.1 bound x.2 [] s.2 := by
  intro s m
  obtain ⟨a, u, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  exact ⟨rfl, ready a u, ⟨[], rfl, rfl, nofun⟩, nofun, nofun, nofun⟩

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify in
theorem kept_turn (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32) {x : I.iop.Secrets} {named : ℕ → List ProofRequest} {y : Option (I.iop.BatchLayout × ℕ)} {keys : I.iop.Keys} {key b s blank} (made : ∀ p, (keys.2 p).1.2 = I.iop.indexer.evaluate (ruledHash hash) p)
    (admitted : ∀ p name, y = some (p, name) → G p ((named name).map fun r : ProofRequest => (r.score :: r.prompt, r.output))) (inv : Ready H x hash G key s) :
    ∀ r ∈ (((I.batchProver IsValid H b own).prove keys s ((y.map (·.1)).map fun p => (p, (List.range (I.iop.maxBatchSize p)).map (·, blank))) (y.elim [] (named ·.2) :)).run hash).support,
      Kept x hash key named y r.1 ∧ Ready H x hash G key r.2 := by
  obtain ⟨z, ⟨ρ, salts⟩, ρ', releases, published⟩ := s
  obtain rfl : z = x := inv.own
  intro r m
  obtain _ | ⟨p, name⟩ := y
  · obtain ⟨τ, mτ, m⟩ := mem_bind.1 m
    obtain ⟨fresh, mf, m⟩ := mem_bind.1 m
    obtain ⟨later, ml, m⟩ := mem_bind.1 m
    obtain rfl := mem_pure.1 m
    have k := inv.renewable (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩) later (mem_ruled.1 ml)
    refine ⟨⟨⟨inv.keys, rfl, rfl, ?_⟩, nofun⟩, rfl, inv.opens, inv.keys, k, inv.renewable, inv.some⟩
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
  have pass := inv.honours p ((named name).map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (admitted _ _ rfl) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
  have named' i : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
  have seat i : ((batch.2 i).1.drop 1).take 4 = littleEndian 4 i := by rw [mem_ruled.1 mb, proveBatch_slot]
  dsimp only [Option.elim, HolographicProtocol.Keys.index] at pass mb
  rw [made] at mb
  rw [← mem_ruled.1 mb] at pass
  refine ⟨⟨⟨inv.keys, pass.same, .nil, .nil⟩, ?_⟩, inv⟩
  rintro _ _ ⟨⟩ i r at' v bits
  have t := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ at')
  have lt := (List.getElem?_eq_some_iff.1 t).1.trans_le pass.few
  have one := read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) (congrArg number (named' i)) (pass.verdict i _ t v)
  refine ⟨batch.2 i, by simp [lt], Statements.checkWithoutTexts_iff.2 ?_, Proofs.Core.Serve.seated pass lt (seat i), lax_all pass.same (pass.accepts i _ t v) (bits ▸ one)⟩
  rw [seat, number_four (lt.trans_le (slots p))] at one
  exact bits ▸ one

attribute [local irreducible] withWorkFallback Served in
theorem inv_step (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32) {x : (I.boundEnforcingProver IsValid H bound own t).Secrets} {keys : I.iop.Keys} (made : ∀ p, (keys.2 p).1.2 = I.iop.indexer.evaluate (ruledHash hash) p)
    (valid : ∀ p r, I.iop.WellFormed (0 :: r.prompt) r.output → IsValid (I.weights x.1.1.1) (I.safeguard x.1.1.2) r →
      I.iop.ValidOutput x.1.1.1 (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p x.1.1.1 x.1.1.2 (r.score :: r.prompt) r.output)
    (key) (l : List (Call I.iop)) (y u s) (ok : (I.boundEnforcingProver IsValid H bound own t).Admits x (l.map (·.1)) y u)
    (fits : ∀ p name, y = .inl (some (p, name)) → G p ((x.2 name).map fun r : ProofRequest => (r.score :: r.prompt, r.output))) (inv : Inv G x.1.1 hash key bound x.2 l s) :
    ∀ r ∈ (((I.boundEnforcingProver IsValid H bound own t).prove keys s y u).run hash).support, Inv G x.1.1 hash key bound x.2 (l ++ [(y, r.1)]) r.2 := by
  obtain ⟨x, named⟩ := x
  obtain ⟨_, memory, log⟩ := s
  obtain ⟨⟩ := inv.same
  intro r m
  obtain y | ⟨n, p, slot, q⟩ := y
  · by_cases allowed : bound.Admits (log.reduceOption.map (·.1)) (y.map (·.1))
    · simp only [KeyedIOP.boundEnforcingProver, if_pos allowed] at m
      obtain ⟨a, ma, m⟩ := mem_bind.1 m
      obtain ⟨e, -, m⟩ := mem_bind.1 m
      obtain rfl := mem_pure.1 m
      obtain ⟨kept, ready⟩ := kept_turn slots made (fun p name e => fits p name (congrArg _ e)) inv.ready a ma
      exact inv.turn (a := some a.1) ready rfl (iff_of_true rfl allowed) (by rintro _ ⟨⟩; exact kept) kept.1
    · simp only [KeyedIOP.boundEnforcingProver, if_neg allowed] at m
      obtain rfl := mem_pure.1 m
      exact inv.turn (a := none) inv.ready rfl (iff_of_false nofun allowed) nofun trivial
  obtain rfl := mem_pure.1 m
  obtain ⟨name, at', ok⟩ := ok
  obtain ⟨-, all, here⟩ := ok.2.2 p _ rfl
  obtain ⟨placed, formed⟩ := here _ _ (.head _)
  obtain ⟨v, bits⟩ := valid p q formed ((if_pos formed).mp (all q (List.mem_of_getElem? placed)))
  obtain ⟨L, turns, ⟨⟩, each⟩ := inv.log
  have e answer : turnsOf (l ++ [(.inr (n, p, slot, q), answer)]) = turnsOf l := by simp [turnsOf]
  have left : (l.map (·.1)).filterMap Sum.getLeft? = L.map (·.1) := by
    have := congrArg (List.map (·.1)) turns
    rw [List.map_map, turnsOf, List.map_filterMap] at this
    rw [List.filterMap_map]
    exact (List.filterMap_congr fun | (.inl _, _), _ => rfl | (.inr _, _), _ => rfl).trans this
  rw [left, List.getElem?_map] at at'
  obtain ⟨⟨_, a⟩, z, ⟨⟩⟩ := Option.map_eq_some_iff.1 at'
  refine ⟨rfl, inv.ready, ⟨L, (e _).trans turns, rfl, each⟩, e _ ▸ inv.counts, fun i shown b m => ?_, List.forall_mem_append.2 ⟨inv.good, List.forall_mem_singleton.2 ?_⟩⟩
  · rw [e]
    obtain m | m := List.mem_append.1 m; · exact inv.shows _ _ _ m
    cases List.mem_singleton.1 m
    simp [turns, z, Function.comp_def]
  · simp only [List.getElem?_map, z, Option.map_some, Option.join_some]
    obtain _ | a := a; · trivial
    obtain ⟨first, more⟩ := each _ (List.mem_of_getElem? z) a rfl
    obtain ⟨o, u, bare, pass⟩ := more p name rfl slot q placed v bits
    refine ⟨?_, o, congrArg Option.toList u, bare⟩
    unfold Served at first ⊢
    rw [show a.2[slot]? = some o from u]
    exact ⟨first.1, first.2.1, .cons pass .nil, .nil⟩

theorem Inv.serves {x named published calls s spec test keys} (made : keys ∈ (I.forSpec spec test).index.evaluate hash) (inv : Inv G x hash published (H := H) bound named calls s) :
    I.iop.InstructionsPass bound x hash keys published calls := by
  obtain ⟨-, rfl⟩ := Honest.keys_eq made
  refine ⟨inv.counts, inv.shows, inv.ready.opens, fun turn strings mine u => ?_⟩
  obtain ⟨⟨call, _ | ⟨a, _⟩⟩, v, e⟩ := List.mem_filterMap.1 u
  · cases call <;> cases e
  have good := inv.good _ v
  obtain (_ | ⟨p, name⟩) | ⟨n, p, slot, r⟩ := call
  · cases e; exact good
  · cases e; exact ⟨good.1, good.2.1, List.forall₂_nil_left_iff.2 (List.forall₂_nil_left_iff.1 good.2.2.1)⟩
  · cases e; exact ⟨good.1.1, good.1.2.1, good.1.2.2.1⟩
end

def counted (I : KeyedIOP ProverDescription) (spec : SpecOnTensors) (H : HonestProvers I.iop) (bound own) (marks : ℕ → Bool) (Fits : I.iop.Provability) (t) := let Z := I.boundEnforcingProver spec.IsCorrectlyScored H bound own t
  { Z with Admits x earlier call u := Z.Admits x earlier call u ∧ ∀ p name, Sum.inl (some (p, name)) ∈ call :: earlier → marks (I.iop.indexOf p) → Fits x.1.1 p (x.2 name) }

variable [KL.Final.Intake] {files data marks A} {V : ParsedVerifierDescription} {s par} (is : Is files V) (passes : flashProveExtendedProverCheck files data marks = some A) (meant : Says s par V) (x : DomainSeparators) (test) {bound : ChosenProofBound}
include is passes meant

omit meant in
theorem fits_named {Fits : (interp files V x).iop.Provability} {y p} {u : List ProofRequest} (a : (V.iopWith x).Admitted p (u.map fun r => ⟨r.prompt, r.output, 0⟩)) (b : marks ((interp files V x).iop.indexOf p) → Fits y p u) :
    (plansOf (gives is passes).1 Fits).Fits y p (u.map fun r => (r.score :: r.prompt, r.output)) :=
  ⟨by rw [withoutScores, List.map_map]; exact a, fun k => ⟨u, b k, rfl⟩⟩

theorem counted_serves {own Fits H} (m : Spec'd V data marks own Fits H) (t hash) : let I := interp files V x
    ∀ keys ∈ (I.forSpec s test).index.evaluate hash, ∀ held named published calls, (published, calls) ∈ (counted I s (H.labelled x) bound own marks Fits t).possibleRuns hash keys (held, named) →
      I.iop.InstructionsPass bound held.1 hash keys published calls := by
  obtain ⟨T, alone, classes, rfl, right⟩ := m
  intro I keys made held named published calls out
  let D := plansOf (gives is passes).1 Fits
  have := D.faithful
  have pass := passing x D T alone classes held.1 (right _ held.2)
  obtain ⟨p, -⟩ := served V 0
  let H := (T.provers (wide data V) alone classes).labelled x
  have key' p : (keys.2 p).1.2 = I.iop.indexer.evaluate (ruledHash hash) p := by obtain ⟨-, rfl⟩ := Honest.keys_eq made; rfl
  obtain ⟨_, inv⟩ := outcome_keeps (Z := counted I s H bound own marks Fits t) (x := (held, named)) (keys := keys) (hash := hash) (Inv := fun key l σ => Inv (P := I.iop) (D.Fits held.1) held.1 hash key bound named l σ)
    (inv_start (I := I) (H := H) (IsValid := s.IsCorrectlyScored) (t := t) (x := (held, named)) (ready_start (f := id) pass.1 pass.2 ⟨⟨0, p⟩, Long.fits_nil D _ p, some_slots ((Witnesses.accepted_of_rooms D.accepted).sane _)⟩ fun _ => id))
    (fun key l y u σ a => inv_step (I := I) (H := H) (t := t) (x := (held, named)) (fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le) key'
      (fun p r f => (true_iff meant p _ _ f)) key l y u σ a.1 (by rintro p name rfl; exact fits_named is passes x (a.1.2.2.2 p [] rfl).1 (a.2 p name (.head _)))) out
  exact inv.serves made

theorem counted_hides (covered : A.Covers bound) : let I := interp files V x; ∃ S, (calls I.iop).Blind S ∧ ∀ own Fits H, Spec'd V data marks own Fits H → ∀ t N,
    HidesAfter (counted I s (H.labelled x) bound own marks Fits t) S 1 (I.forSpec s test).index N fun n m _ => lateBound bound.links n m t := by
  intro I
  obtain ⟨D, backs⟩ := late_backed (files := V) x bound (wide data V)
  let S (D : Option (LateStand _ ProofStrings (Option.map I.iop.maxBatchSize))) : StatefulSimulator (I.forSpec s test).Keys _ _ _ :=
    D.elim ⟨Unit, fun _ => pure ((default, .empty), ()), fun _ _ => none, fun _ _ => pure (none, ())⟩ ((calls I.iop).simulator _)
  refine ⟨S D, by cases D; exacts [fun _ _ _ _ _ _ => rfl, Calls.blind _ _], ?_⟩
  rintro own Fits _ ⟨T, al, classes, rfl, right⟩ t N
  let plans := plansOf (gives is passes).1 Fits
  have := plans.faithful
  let H := (T.provers (wide data V) al classesOf).labelled x
  let Z := counted I s H bound own marks Fits t
  suffices main : HidesAfter Z (S D) 1 (I.forSpec s test).index N fun n m _ => lateBound bound.links n m t from same% main
  intro n m k session keys Q short made
  let z := session.secrets
  obtain ⟨d, ⟨⟩, near⟩ := backs plans T al classesOf z.1.1 rfl (right _ z.1.2) (renews is passes covered.1 covered.2) (n + t) m t Q short
  refine (Calls.hides (Z := Z) (calls I.iop) (Later.requestsOf z.2) d (bits := turnBits H z.1.1) near session keys (fun μ l a => ⟨?_, leak_all H z.1.1 μ l (by rintro rfl; exact a)⟩) (fun f => ?_) fun l y u a => ?_).mono
    (le_of_eq (by simp only [lateBound, handBound]; ring))
  · obtain _ | p := μ; exacts [(congrArg List.length a).trans_le (Nat.zero_le _), Late.few_fitting (H := T.provers (wide data V) al classesOf) a]
  · obtain ⟨All, a, b⟩ := acts (I := I) (H := H) (bound := bound) (t := t) (x := z) rfl (fun _ _ _ => fair_true meant) (keys_eq (made f))
    exact ⟨All, a, fun l g y u s t c ok => b l g y u s t c ok.1⟩
  have c := fair_calls (I := I) (H := H) (x := z) rfl (fun _ _ _ => fair_true meant) a.1
  have fit p name shown (m : Sum.inl (some (p, name)) ∈ y :: l) (ok : (I.batchProver s.IsCorrectlyScored H ⟨1, 1⟩ own).Admits z.1 [] (some (p, shown)) (z.2 name)) : plans.Fits z.1.1 p (H.scored z.1.1.1 ((z.2 name).zipIdx.map Hand.ask)) :=
    (congrArg (plans.Fits z.1.1 p) ((fair_true meant ok).scored (H := H) rfl)).mpr (fits_named is passes x (ok.2.2 _ _ rfl).1 (a.2 p name m))
  obtain (_ | ⟨p, name⟩) | ⟨j, p, slot, r⟩ := y
  · exact c
  · exact ⟨c.1, fit p name _ (.head _) a.1.2⟩
  obtain ⟨name, at', ok⟩ := a.1
  obtain ⟨b, e, -, c⟩ := c
  refine ⟨b, e, ?_, c⟩
  rw [Later.turns_eq] at e
  cases ((List.getElem?_map ..).trans (congrArg _ at')).symm.trans e
  obtain ⟨w, m, e⟩ := List.mem_filterMap.1 (List.mem_of_getElem? at')
  exact fit p name _ (.tail _ (Sum.getLeft?_eq_some_iff.1 e ▸ m)) ok

omit is passes meant in
theorem _root_.Proved.extendedBoundEnforcingProversAreCompleteAndHide : delta% Statements.Goal.extendedBoundEnforcingProversAreCompleteAndHide := by
  intro Parameters X
  let checked := false
  refine ⟨fun pp => ?_, ?_⟩
  · obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    refine at_chosen chose pp.proverDescription pp.isRestricted (φ := fun I₀ X => let I := I₀.under pp.separators; ∀ own Fits, ∀ H ∈ (HonestProvers.under · pp.separators) '' X own Fits, ∀ t,
      (counted I pp.onTensors H pp.chosen own pp.isRestricted Fits t).QueryBound (2 ^ 66) (2 ^ 55) ∧ ∀ hash, ∀ keys ∈ (I.forSpec pp.onTensors (if checked then pp.separatorsPass else pure true)).index.evaluate hash, ∀ held named published calls,
        (published, calls) ∈ (counted I pp.onTensors H pp.chosen own pp.isRestricted Fits t).possibleRuns hash keys (held, named) → I.iop.InstructionsPass pp.chosen held.1 hash keys published calls) ?_
    rintro _ own Fits _ ⟨H, m, rfl⟩ t
    exact ⟨by
      obtain ⟨T, a, c, rfl, -⟩ := m
      exact same% (counting_bound (I := interp pp.description V pp.separators) (IsValid := pp.onTensors.IsCorrectlyScored) (bound := pp.chosen) (own := own) (t := t)
        (Framing.cheap_framed T (.inr (gives chose.is pp.proverPasses).1) a c pp.separators) (renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).1),
      same% (counted_serves chose.is pp.proverPasses meant pp.separators (if checked then pp.separatorsPass else pure true) (bound := pp.chosen) m t)⟩
  have each (pp : Parameters) : pp.chosen.links ≤ 2 ^ 15 ∧ ∃ S, (calls pp.iop).Blind S ∧ ∀ own Fits, ∀ H ∈ pp.provers X own Fits, ∀ t N,
      HidesAfter (pp.boundEnforcingProver H own Fits t) S 1 (pp.indexer checked) N fun n m _ => lateBound pp.chosen.links n m t := by
    obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    refine ⟨(renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).2.1.1, at_chosen chose pp.proverDescription pp.isRestricted (φ := fun I₀ X => let I := I₀.under pp.separators
      ∃ S, (calls I.iop).Blind S ∧ ∀ own Fits, ∀ H ∈ (HonestProvers.under · pp.separators) '' X own Fits, ∀ t N, HidesAfter (counted I pp.onTensors H pp.chosen own pp.isRestricted Fits t) S 1
        (I.forSpec pp.onTensors (if checked then pp.separatorsPass else pure true)).index N fun n m _ => lateBound pp.chosen.links n m t) ?_⟩
    obtain ⟨S, blind, k⟩ := counted_hides chose.is pp.proverPasses meant pp.separators (if checked then pp.separatorsPass else pure true) pp.covered.1
    refine ⟨S, blind, ?_⟩
    rintro own Fits _ ⟨H, m, rfl⟩
    exact same% (k own Fits H m)
  choose few S blind each using each
  refine ⟨S, fun pp _ _ _ _ => blind pp _ _ _ rfl rfl rfl, fun ι pp H own Fits specified => ?_⟩
  intro Hides
  have all (links t ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : lateBound links (2 ^ 64) (2 ^ 54) t + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides t ε := fun calls => by
    refine picked 1 (ε := fun n m _ => lateBound links n m t) (fun i => (either_few (pp i).toSeparatedParameters checked).bound) (fun i n u k session keys Q a b => ?_) fun n m _ => ?_
    · exact (each (pp i) _ _ _ (specified i) t _ n u k session keys Q a b).mono (add_le_add (lateBound_mono (le i) le_rfl le_rfl) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (lateBound_mono le_rfl (by omega) (by omega)) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ (fun i => few _) (lateBound_links t), fun none => all 0 _ _ (fun i => (none i).le) lateBound_copy⟩

end Proofs.Extra.Long
