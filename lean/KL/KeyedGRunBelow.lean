-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunBelow.lean: the service behind the one-time indexes, with drawn tables, keys and reports by slot, hides if each service at prescribed hash values does. -/
import KL.KeyedGRunHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.AsRun.Proof
open FlashProve FlashProve.Compiler VerifiableInference
theorem asks_keeping {I : Interface} {X Ask : Type} {first : RandomizedOracleAlgorithm X} {s : X → Service I} {n a b ask} {cut : Ask → I.Part → I.Part} (few : first.QueryBound n) (k : ∀ x, (s x).AsksAtMost a b 0) :
    (keeping first fun x => (s x).asking ask cut).AsksAtMost (n + a) b 0 := by
  have go {α β : Type} {c : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {P Q} (u : c.Always P) (v : ∀ z, P z → (f z).Always Q) : (c.bind f).Always Q := by
    induction c with
    | done => exact v _ u
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (u d)
  have all {α : Type} (c : RandomizedOracleAlgorithm α) : c.Always fun _ => True := by induction c <;> trivial
  choose Q u v w using k
  exact ⟨fun σ => Q σ.1 σ.2, ManyProofsKit.qb_bind few fun x => qb_done (u x) _, go (all _) fun x _ => go (v x) fun _ z => z, fun σ z =>
    ⟨fun _ _ => ⟨qb_done ((w _ _ z).1 ..).1 _, go ((w _ _ z).1 ..).2 fun _ z => z⟩, fun _ _ => ⟨qb_done (qb_done ((w _ _ z).2 ..).1 _) _, go (go (Q := fun y : Option I.Part × (s σ.1).State => Q σ.1 y.2) ((w _ _ z).2 ..).2 fun _ z => z) fun _ z => z⟩⟩⟩
theorem real_keeping {I : Interface} {X : Type} (first : RandomizedOracleAlgorithm X) (s : X → Service I) : Mix.Real first (keeping first s) s :=
  Mix.real_of (fun x σ => ⟨x, σ⟩) (fun h => by simp only [keeping, Ride.run_bind, RandomizedOracleAlgorithm.run]; rfl)
    (fun h x σ m l => by simp only [keeping, Service.after, Ride.run_bind, RandomizedOracleAlgorithm.run]; rfl) fun h x σ i a => by simp only [keeping, Service.after, Ride.run_bind, RandomizedOracleAlgorithm.run]; rfl
theorem fewerBatches {I : Interface} {F A B n sim s leak ε t q u} {a a' : I.Mode → List ClientRequest → Prop} (k : Sealed.FromTables (I := I.withLinks F) (A := A) (B := B) n sim s leak (Limits.withLinks ⟨a', t, q, u⟩) ε) (sub : ∀ m l, a m l → a' m l) :
    Sealed.FromTables n sim s leak (Limits.withLinks ⟨a, t, q, u⟩) ε := fun l le run =>
  k l le ⟨run.scheduler, run.adversary, run.batchCount, fun v b m => by have := run.fits v b m; obtain ⟨_ | _, _⟩ := b; exacts [this, sub _ _ this], run.bounded, run.few⟩
section
variable {T : ServiceTypes} {G Z X W S : Type} {Tape : T.Mode → Type} {protocol : X → T.Mode → Protocol T.Weights G ℕ} (honest : ∀ x, Honest (protocol x) Z Tape ℕ) (later : ∀ x, LinkStrategies (protocol x) Z Tape)
  {modes : Modes T.Mode W S ℕ} {part : Committed modes.Name S} {count : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (count + 1) → X → Provider T.Mode W S modes.model.Randomness part.Randomness} (keys : KeyPlan (Turn T.Mode W S))
attribute [local irreducible] ZeroKnowledgeBy in
theorem hides {budget w s most more a b turns q tells admits ε} (small : ∀ x mode, (protocol x mode).slots ≤ most) (few : first.asExperimentStep.QueryBound more) (asks : ∀ i x, (((p i x).service w s).within budget).AsksAtMost a b 0)
    (still : ∀ i x, (((p i x).service w s).within budget).Still)
    (zk : ∀ i x, Sealed.FromTables more (fun table => ((honest x).linkingSimulator (later x) table).within budget) (((p i x).service w s).within budget) (leakWithLinks tells) (Limits.withLinks ⟨admits, turns, q, q + turns⟩) ε) :
    ZeroKnowledgeBy (ServiceSimulator.behind first.asExperimentStep fun x table => (honest x).slotsSimulator (later x) table budget).perAsk (derived first p keys budget w s) (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, q, q⟩)
      (ε + (q + turns * most : ℕ) * ((turns * most : ℕ) * (1 / 256 ^ 32)) + KeyPlan.price (q + (more + a) + turns * b) turns + 1 / 2 ^ 250) := by
  have each i := Mix.hides (real_keeping _ _) (Mix.ideal_behind fun x table => ((honest x).slotsSimulator (later x) table budget).perAsk) (Sealed.hides few fun x l le =>
    OwnSlot.hides_bySlot (honest x) (later x) (l.lookup ·) budget most (small x) (limits := Limits.withLinks ⟨admits, turns, q, q⟩) (parts := q) (still i x) (.withLinks _) (zk i x l le))
  exact ((derivedDrawsHide _ _ (drawn_asks fun i => asks_keeping few (asks i)) (costs (I := slotTurns T.Mode) _ keys _ _ _)).2 _ _ _ (undrawn (drawn_hides each))).underRule endRule_rare
end
theorem begins_ofHonest {T : ServiceTypes} {G X W S : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ} {honest : W → S → Honest protocol X Tape ℕ} {later secrets sample first model part has}
    (samples : ∀ w s, (honest w s).sample = sample) (quiet : sample.QueryBound 0) (firsts : ∀ w s, (honest w s).first = first) (copies : 0 < (protocol first).model.copies)
    (models : ∀ w s r, ((honest w s).committers first (secrets w s) r).model = model w r) : Begins (Provider.ofHonest honest later secrets sample first model part has) := fun w s => by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero copies.ne'
  refine ⟨quiet, fun _ _ _ => ⟨_, rfl⟩, (honest w s).release first (secrets w s), ?_, fun r h => ?_⟩
  · simp only [Provider.ofHonest, Honest.linkingService, Service.linking, Honest.service, bind, pure, samples, firsts, Ride.assoc]; rfl
  · simp only [Provider.ofHonest, Strategies.release, evaluate_bind, evaluate_pure, e, List.range'_succ, List.map_cons, List.headD_cons, release_model, models, and_self]
theorem still_within {I : Interface} {F : Type} {s : LinkingService I F} (k : s.Still) (budget) : (s.within budget).Still := by
  rintro ⟨t, σ⟩ i a
  simp only [LinkingService.within]; cases batchAt t i; · exact ⟨_, rfl⟩
  obtain ⟨q, e⟩ := k σ ‹_› a
  exact ⟨q, by simp only [Option.elim_some, e]; rfl⟩
theorem sums [Lifetime] {links hashes a b : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) (u : a ≤ 2 ^ 60) (v : b ≤ 2 ^ 55) : let most := Indexed.Proof.most; let t := Lifetime.turns
    Klv.linkBound links t (most + 2 ^ 42) hashes + (most + t * 2 ^ 24 : ℕ) * ((t * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + KeyPlan.price (most + a + t * b) t + 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤
      Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 := by
  intro most t
  have price : KeyPlan.price (most + a + t * b) t ≤ Lifetime.square / 2 ^ 195 := by
    rw [show most + a + t * b = 2 ^ 65 + a + t * (2 ^ 50 + b) by simp only [most, Indexed.Proof.most, t]; ring]; exact Lifetime.price_le (by omega) (by omega)
  have rest : Klv.linkBound links t (most + 2 ^ 42) hashes + (most + t * 2 ^ 24 : ℕ) * ((t * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ Lifetime.error (25 * 2 ^ 47) := by
    obtain rfl | rfl := m <;> (simp only [Klv.linkBound, most, t, Indexed.Proof.most]; grw [few]; over_turns)
  exact le_of_eq_of_le (by ring) (add_le_add rest price)
theorem back [Lifetime] : let ζ := Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195; ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ := by
  intro ζ
  have k := sums (links := 0) (a := 0) (b := 0) (by omega) (.inl rfl) (by omega) (by omega)
  have two : 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ := le_trans (by rw [add_assoc _ (1 / 2 ^ 250)]; exact le_add_self) k
  rw [tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_right (by finiteness) two), tsub_add_cancel_of_le (le_self_add.trans two)]
end KL.Keyed.AsRun.Proof
