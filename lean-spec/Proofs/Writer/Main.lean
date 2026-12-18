-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Writer.Batch

/-! The page's honest provers write the implementation's files. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm)
variable {T : ServiceTypes} (Z : Source T) {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets}
  {μ : P.BatchLayout → T.Mode} {Good : P.BatchLayout → Texts → Prop} {trees : ℕ} {Tape : T.Mode → Type}
  {Secrets Report Fresh : Type} (provers : FlashProve.Iop.Provers (T := T) Z.family Secrets Tape) (x : Secrets)

variable (linking : Bool) in
/-- The compiler's protocols, at the setup or after a link. -/
abbrev Source.protocols := Z.protocol (partOf Z.model Z.layout.model linking) (partOf Z.guard Z.layout.safeguard linking)

/-- From the interactive provers to the files, for any of the compiler's provers that are made of them. -/
theorem Source.serving (fits : Z.Fits P μ trees) {tape : ∀ m, RandomizedOracleAlgorithm (Tape m)} {ρ ρ' a b online}
    (follows : Z.Follows H secrets μ Good trees tape ρ ρ' a b online) {salts salts' fresh fresh'}
    (near : Near trees salts salts') (near' : Near trees fresh fresh') {R : Type}
    (side : FlashProve.Compiler.Strategies (T := { T with Randomness := R }) (Z.protocols ρ'.isSome) Secrets fun m => Tape m × Salts)
    (r : R) (model : ∀ m, (side.committers m x r).model = proverOf Z.layout.model ρ'.isSome a salts' fresh')
    (guard : ∀ m, (side.committers m x r).safeguard _ rfl = proverOf Z.layout.safeguard ρ'.isSome b (KL.upper salts') (KL.upper fresh'))
    (draw : ∀ m, side.seededTape m = FlashProve.Compiler.withSalts (tape m) trees (2 ^ 35) 40)
    (strategy : ∀ m t texts, FlashProve.Compiler.Salts.Full t.2 40 → side.strategy m x r t texts = Z.onlineOf _ _ (online m t.1 texts) t.2)
    (hash : Hash) : Serving H secrets (T := { T with Randomness := R }) μ Good x side hash ρ ρ'
      ((H.commitOutputs secrets ρ ρ' salts fresh).evaluate (ruledHash hash)) r := by
  have finds : FlashProve.Compiler.SearchesFind (ruledHash hash) := FlashProve.Compiler.searchesFind_on hash
  have laid p := Z.laid_of (fits.same p)
  obtain ⟨any⟩ := fits.nonempty
  have L := laid any
  have coins : FlashProve.Compiler.Coins Z.stringLength (P.drawString.evaluate (ruledHash hash)) := by
    rw [← fits.string, L.string]; exact coins_string
  have first {next} accepts := release_eq (next := next) finds L.weights (fun _ => L.weightsLink) (fun s j => (follows.work s j).1)
    fits.two (follows.model _ coins) accepts near near'
  have second {next} accepts := release_eq (next := next) finds L.safeguard (fun _ => L.safeguardLink) (fun s j => (follows.work s j).2)
    fits.two (follows.guard _ coins) accepts (salts := KL.upper salts) (salts' := KL.upper salts') (fresh := KL.upper fresh)
    (fresh' := KL.upper fresh') (fun i o => near (4 + i.1, i.2) o) (fun i o => near' (4 + i.1, i.2) o)
  have theirs m : ((Z.protocols ρ'.isSome m).release (side.committers m x r)).evaluate (ruledHash hash) =
      (((partOf Z.model Z.layout.model ρ'.isSome).release (P.drawString.evaluate (ruledHash hash))
          (proverOf Z.layout.model ρ'.isSome a salts' fresh')).evaluate (ruledHash hash),
        ((partOf Z.guard Z.layout.safeguard ρ'.isSome).release (P.drawString.evaluate (ruledHash hash))
          (proverOf Z.layout.safeguard ρ'.isSome b (KL.upper salts') (KL.upper fresh'))).evaluate (ruledHash hash)) := by
    rw [← model m, ← guard m, ← string_eq, ← L.string]
    simp only [FlashProve.Compiler.Protocol.release, Src.evaluate_bind, Src.evaluate_pure]; rfl
  have ours : (H.commitOutputs secrets ρ ρ' salts fresh).evaluate (ruledHash hash) =
      ((P.weights.commitOutput false ρ'.isSome (P.drawString.evaluate (ruledHash hash)) secrets.1 (H.committers secrets ρ ρ').1
          salts fresh).evaluate (ruledHash hash),
        (P.safeguard.commitOutput true ρ'.isSome (P.drawString.evaluate (ruledHash hash)) secrets.2 (H.committers secrets ρ ρ').2
          (KL.upper salts) (KL.upper fresh)).evaluate (ruledHash hash)) := by
    simp only [HonestProvers.commitOutputs, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]; rfl
  rw [ours]
  have shaped := shaped_release (h := ruledHash hash) P.weights false ρ'.isSome (P.drawString.evaluate (ruledHash hash)) secrets.1 (H.committers secrets ρ ρ').1 salts fresh
  have shaped' := shaped_release (h := ruledHash hash) P.safeguard true ρ'.isSome (P.drawString.evaluate (ruledHash hash)) secrets.2 (H.committers secrets ρ ρ').2 (KL.upper salts) (KL.upper fresh)
  dsimp only at first second shaped shaped'
  generalize (P.weights.commitOutput _ _ _ _ _ _ _).evaluate (ruledHash hash) = one at first shaped
  generalize (P.safeguard.commitOutput _ _ _ _ _ _ _).evaluate (ruledHash hash) = two at second shaped'
  constructor
  · intro m
    obtain ⟨⟨_, f⟩, _, s⟩ := follows.accepts _ coins
    have f := (first f).1
    have s := (second s).1
    have copies : (partOf Z.model Z.layout.model ρ'.isSome).copies = 1 := L.weights.copies
    simp only [FlashProve.Compiler.Strategies.release, Src.evaluate_bind, Src.evaluate_pure, theirs, copies, List.range'_one,
      List.map_cons, List.map_nil, f.commitment, f.proof, f.copy, s.commitment, s.proof, s.copy, srcFiles]
  · intro p texts good
    rw [draw]
    refine (salted_near (follows.batch hash p texts good) fits.most 40).mono fun τ _ t _ ⟨proves, near, full⟩ => ?_
    obtain ⟨f, sent, long, accepts⟩ := first (proves.accepts _ coins)
    obtain ⟨s, sent', long', accepts⟩ := second accepts
    have size : Z.model.copy.2.symbols = P.weights.copy.symbols := congrArg (·.2.leaves) L.weights.copy
    have size' : Z.guard.copy.2.symbols = P.safeguard.copy.symbols := congrArg (·.2.leaves) L.safeguard.copy
    have name : Z.model.copy.1 = 1 := congrArg (·.1) L.weights.copy
    have name' : Z.guard.copy.1 = 8 := congrArg (·.1) L.safeguard.copy
    rw [name, name'] at accepts
    rw [FlashProve.Compiler.Strategies.prove, strategy _ _ _ full]
    exact Z.proveBatch_eq finds (laid p) (fits.work p) (model := partOf Z.model Z.layout.model ρ'.isSome)
      (by exact L.weights.publicFiles) (side.committers (μ p) x r) (r := (one, two))
      (size := Z.model.copy.2) (size' := Z.guard.copy.2) (by rw [theirs, size]; exact f) (by rw [theirs, size']; exact s)
      (fun q lt => (congrFun sent q).trans ((follows.model _ coins).copy q (size ▸ lt)).symm)
      (fun q lt => (congrFun sent' q).trans ((follows.guard _ coins).copy q (size' ▸ lt)).symm) proves.copy proves.entry
      (fun retry => ⟨proves.options .., proves.plays _ coins _ _ _ (long.trans L.weights.indexLength.symm)
        (long'.trans L.safeguard.indexLength.symm), accepts retry⟩) (fits.slots p) near
  · obtain ⟨⟨_, f⟩, _, s⟩ := follows.accepts _ coins
    exact ⟨shaped (first f).2.2.1, shaped' (second s).2.2.1⟩
  · intro p texts good τ m
    obtain ⟨t, -, proves, -⟩ := (salted_near (follows.batch hash p texts good) fits.most 40).left m
    obtain ⟨f, sent, long, accepts⟩ := first (proves.accepts _ coins)
    obtain ⟨s, sent', long', accepts⟩ := second accepts
    rw [show Z.model.copy.1 = 1 from congrArg (·.1) L.weights.copy, show Z.guard.copy.1 = 8 from congrArg (·.1) L.safeguard.copy] at accepts
    exact Z.steady finds (laid p) (fits.work p) (r := (one, two))
      (fun q lt => (congrFun sent q).trans ((follows.model _ coins).copy q lt).symm)
      (fun q lt => (congrFun sent' q).trans ((follows.guard _ coins).copy q lt).symm)
      (fun retry => ⟨proves.options .., proves.plays _ coins _ _ _ (long.trans L.weights.indexLength.symm)
        (long'.trans L.safeguard.indexLength.symm), accepts retry⟩) (full_salted m)
  · rintro rfl
    obtain ⟨⟨_, f⟩, _, s⟩ := follows.accepts _ coins
    exact ⟨steady_once finds L.weights (fun s j => (follows.work s j).1) (follows.model _ coins) f,
      steady_once finds L.safeguard (fun s j => (follows.work s j).2) (follows.guard _ coins) s⟩

/-- For `Spun.dressed` and `Troupe.dressed`. -/
theorem Source.realizes (fits : Z.Fits P μ trees) (laws : FlashProve.Iop.Hiding provers Report) (draws : laws.honest.Draws)
    (follows : ∀ hash, Coupled (Z.FollowsFirst H secrets μ Good trees draws.tape provers x)
      (H.sampleTape.run hash) (draws.sample.run (ruledHash hash))) :
    Realizes H secrets (T := { T with Randomness := T.Randomness × Salts }) μ Good x
      (Z.dressed trees laws draws).toStrategies (Z.dressed trees laws draws).sample := fun hash =>
  (salted_near (follows hash) fits.most 32).mono fun _ _ r _ ⟨f, near, _⟩ =>
    Z.serving x fits f near near (Z.dressed trees laws draws).toStrategies r (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ => rfl) hash

/-- `realizesLinks`, keeping a relation `X` between the first tapes, and that between the salts. With these,
`release_eq` compares the first releases. -/
theorem Source.realizesLinks_with (fits : Z.Fits P μ trees) (laws : FlashProve.Iop.Hiding provers Report) (draws : laws.honest.Draws)
    (draw : RandomizedOracleAlgorithm Fresh) (linkers) (renew : T.Randomness → Fresh → T.Randomness) (hash : Hash)
    {X : H.Tape → T.Randomness → Prop} (tapes : Coupled X (H.sampleTape.run hash) (draws.sample.run (ruledHash hash)))
    (follows : ∀ ρ r, X ρ r → Z.FollowsFirst H secrets μ Good trees draws.tape provers x ρ r ∧
        Coupled (fun ρ' fresh => Z.FollowsLink H secrets μ Good trees draws.tape provers x ρ ρ' r
            ((linkers : Secrets → T.Randomness → Fresh → _) x r fresh) (renew r fresh))
          (H.sampleLinkTape.run hash) (draw.run (ruledHash hash))) :
    Coupled (fun (a : H.Tape × Salts) (r : T.Randomness × Salts) =>
        (X a.1 r.1 ∧ Near trees a.2 r.2 ∧ FlashProve.Compiler.Salts.Full r.2 32) ∧
        Serving H secrets (T := { T with Randomness := T.Randomness × Salts }) μ Good x (Z.dressed trees laws draws).toStrategies hash
          a.1 none ((H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash hash)) r ∧
        Renewing H secrets (T := { T with Randomness := T.Randomness × Salts }) μ Good x (Z.dressed trees laws draws).toStrategies
          (Z.later trees laws draws draw linkers renew) hash a.1 a.2 r)
      (salted H.sampleTape 32 hash) ((Z.dressed trees laws draws).sample.run (ruledHash hash)) :=
  (salted_near tapes fits.most 32).mono fun _ _ r _ ⟨k, near, full⟩ => have f := follows _ _ k
    ⟨⟨k, near, full⟩, Z.serving x fits f.1 near near (Z.dressed trees laws draws).toStrategies r (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ => rfl) hash,
    fun number => (salted_near f.2 fits.most 32).mono fun _ _ fresh _ ⟨f, near', _⟩ =>
      Z.serving x fits f near near'
        ((Z.dressed trees laws draws).toStrategies.afterLink (Z.later trees laws draws draw linkers renew) number fresh) r
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) hash⟩

/-- For `Spun.later` and `Troupe.later`. -/
theorem Source.realizesLinks (fits : Z.Fits P μ trees) (laws : FlashProve.Iop.Hiding provers Report) (draws : laws.honest.Draws)
    (draw : RandomizedOracleAlgorithm Fresh) (linkers) (renew : T.Randomness → Fresh → T.Randomness)
    (follows : ∀ hash, Coupled (fun ρ r => Z.FollowsFirst H secrets μ Good trees draws.tape provers x ρ r ∧
        Coupled (fun ρ' fresh => Z.FollowsLink H secrets μ Good trees draws.tape provers x ρ ρ' r
            ((linkers : Secrets → T.Randomness → Fresh → _) x r fresh) (renew r fresh))
          (H.sampleLinkTape.run hash) (draw.run (ruledHash hash)))
      (H.sampleTape.run hash) (draws.sample.run (ruledHash hash))) :
    RealizesLinks H secrets (T := { T with Randomness := T.Randomness × Salts }) μ Good x
      (Z.dressed trees laws draws).toStrategies (Z.dressed trees laws draws).sample
      (Z.later trees laws draws draw linkers renew) := fun hash =>
  (Z.realizesLinks_with provers x fits laws draws draw linkers renew hash (follows hash) fun _ _ => id).mono fun _ _ _ _ k => k.2

end Proofs.Writer
