-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.CanHold
import Proofs.Extra.Either
import Proofs.Extra.LongBacks
import Proofs.Extra.LongFiles
import Proofs.Goals.ExtraLong

open scoped Proofs.Conditions

/-! Services with partial length variants serve and hide. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Long
open Statements Proofs.Serves Proofs.Prover Proofs.Own Proofs.Front DeterministicAlgorithm Proofs.Core Proofs.Core.At Proofs.Core.Shared Proofs.Core.Hand Proofs.Blind.Kernel
open Proofs.Core.Serve (Served serves real_keeps)

section
variable {P : HolographicProtocol} {H : HonestProvers P} {x : P.Secrets} {hash : Hash} {Good : P.BatchLayout → List (List Token × List Token) → Prop}

variable (H x hash Good) in
/-- What a service remembers lets each admitted turn pass. -/
structure Ready (key : Commitment × ProofStrings) (s : H.Memory) : Prop where
  own : s.1 = x
  opens : P.Opens x hash (key.1, key.2.safeguardCommitment)
  keys : (s.2.2.2.2.weights.key, s.2.2.2.2.safeguard.key) = P.commitKeys (ruledHash hash)
  honours : Honours H x Good hash (key.1, key.2.safeguardCommitment) s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1
  renewable : Renewable H x Good hash (key.1, key.2.safeguardCommitment) s.2.2.2.2 s.2.1.1 s.2.1.2
  some : ∃ p, Good p [] ∧ 0 < P.maxBatchSize p

attribute [local irreducible] drawSalts withWorkFallback

/-- The start, with any function that keeps tape and salts among those that can be drawn. -/
theorem ready_start (pass : BatchesPass H x Good) (anew : RenewalsPass H x Good) (some : ∃ p, Good p [] ∧ 0 < P.maxBatchSize p) {f}
    (drawn : ∀ a ∈ (salted H.sampleTape 32 hash).support, f a ∈ (salted H.sampleTape 32 hash).support) :
    ∀ s ∈ ((H.startBatchProver x f).run hash).support, Ready H x hash Good s.1 s.2 := by
  intro s m
  obtain ⟨ρ, mρ, m⟩ := mem_bind.1 m
  obtain ⟨salts, ms, m⟩ := mem_bind.1 m
  obtain ⟨first, mf, m⟩ := mem_bind.1 m
  obtain rfl := mem_ruled.1 mf
  obtain rfl := mem_pure.1 m
  have ma := drawn (ρ, salts) (mem_salted.2 ⟨mρ, ms⟩)
  generalize f (ρ, salts) = a at ma
  have c := release_commitments H x hash a.1 none a.2 a.2
  have k := release_keys (H := H) x a.1 none a.2 a.2 (ruledHash hash)
  exact ⟨rfl, ⟨⟨_, c.1⟩, _, c.2⟩, Prod.ext k.1 k.2, pass hash a ma, by rintro b mb _ rfl; exact anew hash a ma b mb, some⟩
end

attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verify in
/-- **One turn.** -/
theorem ready_turn {I : KeyedIOP ProverDescription} {spec : SpecOnTensors} {test} {H : HonestProvers I.iop} {secrets : Set I.iop.Secrets} {bound hash keys Good} (made : keys ∈ (I.forSpec spec test).index.evaluate hash)
    (valid : ∀ p w g r, spec.IsValid (I.weights w) (I.safeguard g) r ∧ I.iop.WellFormed (0 :: r.prompt) r.output → I.iop.Allows p (r.score :: r.prompt) ∧
      I.iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = I.iop.bits p w g (r.score :: r.prompt) r.output) (slots : ∀ p, I.iop.maxBatchSize p ≤ 2 ^ 32)
    {x : secrets} {key earlier turn} {requests : List ProofRequest} {s : H.Memory} (fair : (I.openService spec test H bound secrets).Admits x earlier turn requests) 
    (good : ∀ y ∈ turn, Good y.1 (requests.map fun r : ProofRequest => (r.score :: r.prompt, r.output))) (inv : Ready H x.1 hash Good key s) :
    ∀ r ∈ (((I.openService spec test H bound secrets).prove keys s turn requests).run hash).support,
      Served I.iop hash keys.1 (fun p => (keys.2 p).2.2) key turn r.1 ∧ Ready H x.1 hash Good key r.2 := by
  obtain ⟨-, rfl⟩ := Honest.keys_eq made
  obtain ⟨y, ⟨ρ, salts⟩, ρ', releases, published⟩ := s
  obtain rfl : y = x.1 := inv.own
  intro r m
  obtain _ | ⟨p, shown, opened⟩ := turn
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
  obtain ⟨admitted, all, own, more⟩ := fair.2 p shown opened rfl
  have pass := inv.honours p (requests.map fun r : ProofRequest => (r.score :: r.prompt, r.output)) (good _ rfl) (τ, fresh) (mem_salted.2 ⟨mτ, mf⟩)
  have named i : (batch.2 i).2.take 4 = ((batch.2 i).1.drop 1).take 4 := by rw [mem_ruled.1 mb, Steps.evidence_slot, proveBatch_slot]
  have seat i : ((batch.2 i).1.drop 1).take 4 = littleEndian 4 i := by rw [mem_ruled.1 mb, proveBatch_slot]
  dsimp only at pass mb
  rw [← mem_ruled.1 mb] at pass
  have each i r (at' : requests[i]? = some r) (formed : I.iop.WellFormed (0 :: r.prompt) r.output) : i < I.iop.maxBatchSize p ∧ (decides (I.iop.checkAll key.1 key.2.safeguardCommitment r
      (p, (I.iop.indexer.evaluate (ruledHash hash) p).key, { published with batch := batch.1, slotString := (batch.2 i).1 }) (batch.2 i).2)).evaluate hash = true := by
    obtain ⟨allowed, v, bits⟩ := valid p _ _ r ⟨(if_pos formed).mp (all r (List.mem_of_getElem? at')), formed⟩
    have t := (List.getElem?_map (f := fun r : ProofRequest => (r.score :: r.prompt, r.output))).trans (congrArg _ at')
    have lt := (List.getElem?_eq_some_iff.1 t).1.trans_le pass.few
    refine ⟨lt, checkAll_reads.2 ⟨allowed, pass.same, pass.accepts i _ t v, bits ▸ ?_⟩⟩
    exact read_one (List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩) (congrArg number (named i)) (pass.verdict i _ t v)
  refine ⟨⟨inv.keys, pass.same, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ⟨i, r⟩ mem => (each i r (own i r mem).1 (own i r mem).2).imp_left (Proofs.Core.Serve.seated pass · (seat i))),
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun ⟨i, _⟩ mem => ?_)⟩, inv⟩
  obtain ⟨r, at', formed, rfl⟩ := more i _ mem
  obtain ⟨lt, k⟩ := each i r at' formed
  replace k := (Statements.checkAll_iff.1 k).2.2.2
  rw [slotNumber, seat, number_four (lt.trans_le (slots p))] at k
  exact k

section
variable {I : KeyedIOP ProverDescription} {spec : SpecOnTensors} (test) {H : HonestProvers I.iop} {bound own}
def up {P} (y : DisclosedStep P) : OpenTurn P := y.map fun y => (y.1, y.2, [])
def closed (P : HolographicProtocol) : Front (Option P.BatchLayout) ProofStrings (Commitment × ProofStrings) (DisclosedStep P) (List ProofRequest) StepAnswer :=
  ⟨Prod.mk, fun y => (up y).map (·.1), fun y => (up y).map (·.2), fun _ => id, fun a => (a.1, a.2.1)⟩

attribute [local irreducible] drawSalts withWorkFallback in
theorem prove_up (keys s y u h) : ((I.batchProver spec.IsValid H bound own).prove keys s y u).run h =
    (((I.openService spec test H bound own).prove keys s (up y) u).run h).map fun b => ((b.1.1, b.1.2.1), b.2) := by
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := s
  obtain _ | ⟨_, _⟩ := y <;> simp only [KeyedIOP.batchProver, KeyedIOP.openService, up, Option.map_none, Option.map_some, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map]

theorem admits_up {x l y u} (a : (I.batchProver spec.IsValid H bound own).Admits x l y u) : (I.openService spec test H bound own).Admits x (l.map up) (up y) u := by
  refine ⟨?_, fun p shown opened e => ?_⟩
  · have k := a.1
    obtain _ | y := y
    · refine lt_of_eq_of_lt ?_ k
      rw [List.countP_map]; exact List.countP_congr fun | none, _ => .rfl | some _, _ => .rfl
    · refine lt_of_eq_of_lt ?_ k
      simp only [List.rtakeWhile, List.length_reverse, ← List.map_reverse, List.takeWhile_map, List.length_map]
      congr 2; funext y; cases y <;> rfl
  · obtain ⟨y, rfl, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
    have k := a.2.2 _ _ rfl
    exact ⟨k.1, k.2.1, k.2.2, nofun⟩

theorem closed_acts {S x keys k h} (acts : Front.Acts (Z := I.openService spec test H bound own) (alone I.iop) S x keys k h) : Front.Acts (Z := I.batchProver spec.IsValid H bound own) (closed I.iop) S x keys k h := by
  obtain ⟨All, a, b⟩ := acts
  refine ⟨fun l => All (l.map up), a, fun l y u s t lt ok r => ?_⟩
  rw [prove_up test, ← PMF.map_id (RandomizedAlgorithm.run h (S.batch ..))]
  exact (b _ _ u s t (by rwa [List.length_map]) (admits_up test ok) r).map fun _ _ _ _ ⟨e, π, c, d, f, g⟩ =>
    ⟨e, π, List.length_map up ▸ c, d, congrArg (fun a : OpenAnswer => (a.1, a.2.1)) f, (congrArg (All · _ _) List.map_append).mpr g⟩
end

/-- The service that admits only what fits. -/
def fitted (I : KeyedIOP ProverDescription) (spec : SpecOnTensors) (H : HonestProvers I.iop) (bound own) (marks : ℕ → Bool) (Fits : I.iop.Provability) := let Z := I.batchProver spec.IsValid H bound own
  { Z with Admits x earlier turn requests := Z.Admits x earlier turn requests ∧ ∀ batch ∈ turn, marks (I.iop.indexOf batch.1) → Fits x.1 batch.1 requests }

variable [KL.Final.Intake] {files data marks A} {V : ParsedVerifierDescription} {s par} (is : Is files V) (passes : flashProveExtendedProverCheck files data marks = some A) (meant : Says s par V) (x : DomainSeparators) (test) {bound : ChosenProofBound}
include is passes meant

omit meant in
theorem fits_of {x H own Fits y l turn} {u : List ProofRequest} (a : (fitted (interp files V x) s H bound own marks Fits).Admits y l turn u) :
    ∀ b ∈ turn, (plansOf (gives is passes).1 Fits).Fits y.1 b.1 (u.map fun r => (r.score :: r.prompt, r.output)) := by
  rintro b rfl
  exact ⟨by rw [withoutScores, List.map_map]; exact (a.1.2.2 _ _ rfl).1, fun k => ⟨u, a.2 _ rfl k, rfl⟩⟩

attribute [local irreducible] drawSalts withWorkFallback Served HonestProvers.startBatchProver in
theorem fitted_serves {own Fits H} (m : Spec'd V data marks own Fits H) (hash) : let I := interp files V x
    ∀ keys ∈ (I.forSpec s test).index.evaluate hash, ∀ n k (session : (fitted I s (H.labelled x) bound own marks Fits).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, I.iop.DisclosedPass session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view := by
  obtain ⟨T, alone, classes, rfl, right⟩ := m
  intro I keys made n k session view m
  let D := plansOf (gives is passes).1 Fits
  have := D.faithful
  have pass := passing x D T alone classes session.secrets.1 (right _ session.secrets.2)
  obtain ⟨p, -⟩ := served V 0
  obtain ⟨⟨_, inv⟩, each⟩ := real_keeps session (Inv := Ready (P := I.iop) _ session.secrets.1 hash (D.Fits session.secrets.1)) (Good := fun c y π => ∃ o, Served I.iop hash keys.1 (fun p => (keys.2 p).2.2) c (up y) (π.1, π.2, o))
    (ready_start (f := id) pass.1 pass.2 ⟨⟨0, p⟩, Long.fits_nil D _ p, some_slots ((Witnesses.accepted_of_rooms D.accepted).sane _)⟩ fun _ => id)
    (fun _ _ y _ _ a inv r m => by
      obtain ⟨b, mb, rfl⟩ := (PMF.mem_support_map_iff ..).1 (prove_up (I := I) (spec := s) (bound := bound) (own := own) test .. ▸ m)
      exact And.imp_left (⟨_, ·⟩) <| ready_turn (I := I) made (fun p w g r => (meant.valid p w g r).1) (fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le) (admits_up test a.1)
        (fun z e => by obtain ⟨y, m, rfl⟩ := Option.map_eq_some_iff.1 e; exact fits_of is passes a y m) inv b mb) view m
  refine ⟨inv.opens, fun y strings own m => ?_⟩
  obtain ⟨_, k⟩ := each y _ m
  unfold Served at k
  obtain _ | ⟨_, _⟩ := y; exacts [k, ⟨k.1, k.2.1, k.2.2.1⟩]

theorem fitted_hides (covered : A.Covers bound) : let I := interp files V x; ∃ S, ∀ own Fits H, Spec'd V data marks own Fits H → ∀ N,
    HidesAfter (fitted I s (H.labelled x) bound own marks Fits) S 1 (I.forSpec s test).index N fun n m k => handBound bound.links n m (min k N) := by
  intro I
  obtain ⟨D, backs⟩ := backed (files := V) x bound (wide data V)
  let F := closed I.iop
  let S (D : Option (Stand _ ProofStrings (Option.map I.iop.maxBatchSize))) : StatefulSimulator (I.forSpec s test).Keys _ _ _ := D.elim ⟨Unit, fun _ => pure (F.key default .empty, ()), fun _ _ => none, fun _ _ => pure (F.out (.empty, [], []), ())⟩ (F.simulator _)
  refine ⟨S D, ?_⟩
  rintro own Fits _ ⟨T, al, classes, rfl, right⟩ N
  let plans := plansOf (gives is passes).1 Fits
  have := plans.faithful
  let H := (T.provers (wide data V) al classesOf).labelled x
  let Z := fitted I s H bound own marks Fits
  suffices main : HidesAfter Z (S D) 1 (I.forSpec s test).index N fun n m k => handBound bound.links n m (min k N) from same% main
  intro n m k session keys Q short made
  let z := session.secrets
  obtain ⟨d, ⟨⟩, near⟩ := backs plans T al classesOf z.1 rfl (right _ z.2) (renews is passes covered.1 covered.2) (n + min k N) m (min k N) Q short
  refine (Front.hides (Z := Z) F d near session keys le_rfl le_rfl (fun f => ?_) fun l y u a => ⟨?_, _, H, z.1, up y, rfl, rfl, rfl, by cases y <;> rfl, rfl, fun p shown e => fair_of meant (e ▸ admits_up test a.1)⟩).mono (add_right_comm ..).le
  · obtain ⟨All, a, b⟩ := closed_acts test <| alone_acts (I := I) (H := H) (bound := bound) (own := own) (x := z) (k := min k N) rfl (made f) fun _ _ _ _ => fair_of meant
    exact ⟨All, a, fun l y u s t lt ok => b l y u s t lt ok.1⟩
  · obtain _ | ⟨p, shown⟩ := y; · rfl
    have e := (fair_of meant (admits_up test a.1)).scored (H := H) rfl
    exact (congrArg (plans.Fits z.1 p) ((congrArg (H.scored z.1.1) members_fst).trans e)).mpr (fits_of is passes a _ rfl)

omit is passes meant in
theorem _root_.Proved.extendedBatchProversAreCompleteAndHide : delta% Statements.Goal.extendedBatchProversAreCompleteAndHide := by
  intro Parameters X
  let ck := false
  refine ⟨fun pp => ?_, ?_⟩
  · obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    refine at_chosen chose pp.proverDescription pp.isRestricted (φ := fun I₀ X => let I := I₀.under pp.separators; ∀ own Fits, ∀ H ∈ (HonestProvers.under · pp.separators) '' X own Fits, H.DrawWithoutQueries ∧ (fitted I pp.onTensors H pp.chosen own pp.isRestricted Fits).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ (I.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index.evaluate hash, ∀ n k (session : (fitted I pp.onTensors H pp.chosen own pp.isRestricted Fits).Session n k),
        ∀ view ∈ ((session.real keys).run hash).support, I.iop.DisclosedPass session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view) ?_
    rintro _ own Fits _ ⟨H, m, rfl⟩
    exact ⟨by obtain ⟨T, a, c, rfl, -⟩ := m; exact (blind T _ a c :), by
      obtain ⟨T, a, c, rfl, -⟩ := m
      exact same% (Hold.service_bound (I := interp pp.description V pp.separators) (valid := pp.onTensors.IsValid) (bound := pp.chosen) (own := own)
        (Framing.cheap_framed T (.inr (gives chose.is pp.proverPasses).1) a c pp.separators) (renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).1), same% (fitted_serves chose.is pp.proverPasses meant pp.separators (if ck then pp.separatorsPass else pure true) (bound := pp.chosen) m)⟩
  have each (pp : Parameters) : pp.chosen.links ≤ 2 ^ 15 ∧ ∃ S, ∀ own Fits, ∀ H ∈ pp.provers X own Fits, ∀ N,
      HidesAfter (pp.batchProver H own Fits) S 1 (pp.indexer ck) N fun n m k => handBound pp.chosen.links n m (min k N) := by
    obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    refine ⟨(renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).2.1.1, at_chosen chose pp.proverDescription pp.isRestricted (φ := fun I₀ X => let I := I₀.under pp.separators
      ∃ S, ∀ own Fits, ∀ H ∈ (HonestProvers.under · pp.separators) '' X own Fits, ∀ N, HidesAfter (fitted I pp.onTensors H pp.chosen own pp.isRestricted Fits) S 1 (I.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index N
        fun n m k => handBound pp.chosen.links n m (min k N)) ?_⟩
    obtain ⟨S, k⟩ := fitted_hides chose.is pp.proverPasses meant pp.separators (if ck then pp.separatorsPass else pure true) pp.covered.1
    refine ⟨S, ?_⟩
    rintro own Fits _ ⟨H, m, rfl⟩
    exact same% (k own Fits H m)
  choose few S each using each
  refine ⟨S, fun ι pp H own Fits specified => ?_⟩
  intro Hides
  have all (links N ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : handBound links (2 ^ 64) (2 ^ 54) N + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides N ε := by
    refine picked 1 (ε := fun n m _ => handBound links n m N) (fun i => (Hand.indexers_few ck _).bound) (fun i => ?_) fun n m _ => ?_
    · exact fun n u k session keys Q a b => (each (pp i) _ _ _ (specified i) N n u k session keys Q a b).mono (add_le_add (handBound_mono (le i) le_rfl le_rfl (min_le_right ..)) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (handBound_mono le_rfl (by omega) (by omega) le_rfl) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ (fun i => few _) (handBound_links t), fun none => all 0 _ _ (fun i => (none i).le) handBound_copy⟩

end Proofs.Extra.Long
