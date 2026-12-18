-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Attacks.Reduce
import Proofs.Iop.Soundness
import Proofs.Keyed.Reframed

/-! The two theorems on attacks, for any scope whose outputs and bits are the implementation's. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped ENNReal Classical
open Statements Proofs.Games
namespace Proofs.Attacks
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel}

def roomsLink (F : ParsedVerifierDescription scope) [F.Wide] (O : F.OutputsAgree) (V : F.VerdictsAgree) :
    Link F.iop (F.rooms.onceSystem F.idleRoomsProver) F.rooms.ValidOutput F.rooms.onceBitCheckSome (KL.Final.OnRequests.Proof.BothIn F.rooms) F.weightsOf F.safeguardEquiv :=
  ⟨F.srcProof, _, _, _, F.verify_eq, fun w x y => (F.valid_of O w x y).2, F.bitCheckSomeAgrees, fun p x y a w g v k => ⟨(F.valid_of O w x y).2 k.1, (F.isReading_of_accepted V p x y a w g v).1 k.2⟩⟩

theorem stringError_eq : KL.stringError = 1 / 2 ^ 124 := by rw [← KL.up_strung]; simp [KL.up, KL.strung]

open KL KL.Klv KL.Bridge KL.Final KL.Final.OnRequests.Proof KL.Final.Once.Proof KL.Final.Keyed.Proof in
/-- As the implementation's soundnessWithoutCredit, on texts and for both checks apart. -/
theorem withoutCredit {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (prover : rooms.KeyedProver) {round total} (counted : ∀ room, ∃ count ∈ counts (rooms.files room).schedules, count.1.1 ≤ round ∧ count.1.2 + count.2.2 ≤ total) :
    VerifiableInference.SoundAdaptiveCounting (rooms.onceSystem prover) rooms.extractor rooms.ValidOutput anyPrompts (FlashProve.Compiler.EndsInUse [2]) (keyedUnworked round total) ∧
    VerifiableInference.VerdictsSoundAdaptiveCounting rooms.onceBitCheckSome anyPrompts rooms.extractor rooms.safeguardExtractor (BothIn rooms) (FlashProve.Compiler.EndsInUse [2]) (keyedUnworked round total) :=
  have k := Once.Proof.bareSpread id (fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩) (Once.Proof.bareWatched (Rooms.Once.Proof.kin rooms formed) (fun i => let ⟨⟨⟨_, _⟩, _, _⟩, k, a, b⟩ := counted i; let ⟨⟨⟨x, y, z⟩, u⟩, _, l⟩ := counts_ok k
    ⟨_, _, ⟨⟨x.trans a, fun _ _ _ _ m => (y _ _ _ _ m).trans a, fun _ _ m => (z _ _ m).trans a⟩, u⟩, l, b⟩) (fun c _ => c) id anyPrompts_length)
  have check c p o (π : rooms.KeyedProof) : rooms.outer.check false c p o π = (rooms.setup _).outer.check false c p o (pick rooms π).2 :=
    congrArg (· >>= _) (Rooms.Once.Proof.batch_eq rooms formed ..)
  ⟨fun a b c d n e g h i j l m => (counting_ruled (A := Rooms.Once.Proof.unruled rooms prover) FlashProve.Compiler.endRule_rare (k.1 (Rooms.Once.Proof.unruled rooms prover) (pick rooms) (fun h c x o π => by
    refine (FlashProve.Compiler.evaluate_bind ..).trans ?_; exact congrArg (Option.isSome <| FlashProve.Compiler.Check.at h ·) (check c x o π)) _ _ fun c log j p o w a b => by
    obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms j c log).1.symm.trans a); exact ⟨w, a', Rooms.Proof.valid b⟩) a b c d n e g h i j l m).trans bareAt_le,
  counted_le (plainly_ruled (k.2 (rooms.outer.bitCheckSome false) (pick rooms) id (fun _ _ => true) (fun m x => (m, x)) (fun h c π => let a := atRoom rooms formed h c π; ⟨a.1, rfl, a.2⟩) _ _ _ (found rooms))) fun _ _ _ => bareAt_le⟩

open KL KL.Final KL.Final.Once.Proof KL.Final.Keyed.Proof FlashProve in
theorem textsPicked {kinds : Published → ℕ → Bool} (rooms : ∀ v, Rooms (kinds v)) (formed : ∀ v, (rooms v).FormedOnce) (prover : ∀ v, (rooms v).KeyedProver) :
    ManyPicked anyPrompts (fun v => (rooms v).onceSystem (prover v)) (fun v => (rooms v).extractor) (fun v => (rooms v).ValidOutput) keyedErrorForMany := fun s t u v w x y z =>
  (manyPicked (A := fun v => Rooms.Once.Proof.unruled (rooms v) (prover v)) (e := fun v => (rooms v).extractor) (claim := fun v => (rooms v).ValidOutput) (fun g good =>
    (Rooms.Once.Proof.all (rooms _) (formed _) (VerifiableInference.hashWithValues (shown g)) (fun _ => ⟨fun _ _ _ _ => Compiler.Proof.evaluate_withValues .., fun _ _ _ => Compiler.Proof.evaluate_withValues ..⟩)
      (watchedAt (Rooms.Once.Proof.kin _ (formed _)) (fun j => (Final.Proof.checked ((rooms _).accepted j)).1.count.1) (fun c _ => c) id anyPrompts_length good)).1
      _ _ _ _ _ fun _ _ _ _ _ => Compiler.Proof.evaluate_withValues ..) s t u v w x y z).trans ((add_right_comm ..).trans_le wider)

theorem unworked_eq (ρ τ : ℚ≥0) (s n k : ℕ) : KL.Cards.Thin.unworked ρ τ s n k =
    ENNReal.ofReal (s * ρ + k * τ) + FlashProve.Compiler.collisionError (n + 2 ^ 49 * k) + 1 / 2 ^ 250 + 1 / 2 ^ 124 := by
  have up (q : ℚ≥0) : ENNReal.ofReal q = KL.up q := ENNReal.ofReal_coe_nnreal (p := q)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), up, up,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, KL.Cards.Thin.unworked, Nat.mul_comm k, stringError_eq]
  abel

theorem withoutWork (F : ParsedVerifierDescription scope) [F.Wide] (O : F.OutputsAgree) (V : F.VerdictsAgree) (ρ τ : ℚ≥0)
    (counted : ∀ i, ∃ round total credited links,
      KL.Klv.counts (F.contents i).schedules = some ((round, total), credited, links) ∧ round ≤ ρ ∧ total + links ≤ τ)
    (A : Attack F.iop) (mode : Bool) (n n' s k : ℕ) (bound : A.Bound n n' k) (count : A.ExtensionBound s) :
    Prob (A.succeeds mode F.extractor F.safeguardExtractor) {won | won} ≤ ENNReal.ofReal (s * max ρ (1 / 2 ^ 128) + k * (τ + 65 / 2 ^ 132)) +
      16 * (((n + n' + 2 ^ 49 * k : ℕ) : ℝ≥0∞) + 1) * ((n + n' + 2 ^ 49 * k : ℕ) + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 1 / 2 ^ 124 := by
  rw [F.safeguardExtractor_eq]
  refine ((roomsLink F O V).counting F.lifts (withoutCredit F.rooms F.roomsFormedOnce _ (round := ρ) (total := τ)
    fun i => let ⟨_, _, _, _, e, le⟩ := counted i; ⟨_, e, le⟩) mode bound count).trans_eq ?_
  rw [KL.Final.keyedUnworked, unworked_eq]
  simp only [FlashProve.Compiler.collisionError, Nat.mul_comm k, div_eq_mul_inv]
  push_cast; ring

/-- The random string, read off the implementation's table of published values. -/
def stringOf (v : KL.Published) (name : Bytes) : Digest := (digestOf (tagged 11 name)).evaluate fun i => (v i).getD default

theorem stringOf_shown (h : Hash) : stringOf (KL.shown h) = fun name => (digestOf (tagged 11 name)).evaluate h :=
  funext fun name => KL.shown_on h (fun _ => default) ⟨name, rfl⟩

abbrev Public (input : BitString) : Prop := ∃ name, digestOf (tagged 11 name) = .query input .done

theorem public_iff (i) : Public i ↔ KL.Public i := exists_congr fun name => by
  simp only [digestOf, DeterministicAlgorithm.query.injEq, and_true]
  exact eq_comm

theorem withoutValues_shown (h : Hash) (Q : Trace) : VerifiableInference.withoutValues (KL.shown h) Q = Q.filter fun query => ¬Public query.1 := by
  refine List.filter_congr fun q _ => Bool.eq_iff_iff.2 ?_
  have : (KL.shown h q.1).isNone = true ↔ ¬KL.Public q.1 := by unfold KL.shown; split <;> simp [*]
  rw [this, decide_eq_true_iff, public_iff]

theorem outer_true (p : PMF Prop) : p.toOuterMeasure {q | q} = p True := by
  rw [← PMF.toOuterMeasure_apply_singleton]; exact congrArg _ (Set.ext fun _ => eq_iff_iff.trans (iff_true _).to_iff |>.symm)

theorem afterString (F : (Bytes → Digest) → ParsedVerifierDescription scope) [∀ σ, (F σ).Wide] (O : ∀ σ, (F σ).OutputsAgree) (V : ∀ σ, (F σ).VerdictsAgree)
    (A : ∀ σ, Attack (F σ).iop) (mode : Bool) (n n' k : ℕ) (bound : ∀ σ, (A σ).Bound n n' k) :
    let others (Q : Trace) : Trace := Q.filter fun query => ¬Public query.1
    let success (σ) (h : Hash) := ((A σ).succeeds mode (fun C Q => (F σ).extractor C (others Q)) fun C Q => (F σ).safeguardExtractor C (others Q)).run h
    ∫⁻ h, success (fun name => (digestOf (tagged 11 name)).evaluate h) h True ∂VerifiableInference.uniformRandomOracle ≤ soundnessErrorForMany (n + n') k := by
  intro others success
  have same (h : Hash) : success (fun name => (digestOf (tagged 11 name)).evaluate h) h True =
      let v := KL.shown h; let G := F (stringOf v)
      (((A (stringOf v)).succeeds mode (fun c Q => G.extractor c (VerifiableInference.withoutValues v Q))
        (pull G.safeguardEquiv fun c Q => G.rooms.safeguardExtractor c (VerifiableInference.withoutValues v Q))).run h).toOuterMeasure {won | won} := by
    rw [← stringOf_shown]
    simp only [outer_true, withoutValues_shown]; rfl
  simp only [same]
  rw [soundnessErrorForMany_eq]
  let rooms v := (F (stringOf v)).rooms
  exact picked (fun v => roomsLink _ (O (stringOf v)) (V _)) ⟨textsPicked rooms (fun _ => (F _).roomsFormedOnce) _, KL.Final.OnRequests.Proof.picked (B := fun v => (rooms v).outer.bitCheckSome false) (d := fun v => (rooms v).extractor) (d' := fun v => (rooms v).safeguardExtractor)
    (right := fun v => KL.Final.OnRequests.Proof.BothIn (rooms v)) fun _ good => KL.Final.OnRequests.Proof.roomsAtString anyPrompts_length _ (F _).roomsFormedOnce good⟩ (fun v => (F (stringOf v)).lifts) (fun v => A _) mode fun _ => bound _

end Proofs.Attacks
