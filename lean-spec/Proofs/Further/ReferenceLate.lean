-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualBinds
import Proofs.Further.ReferenceTurns

/-! Requests and same-weights proofs in any order, under commitments that are named at any time. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Further.Reference

section
open Statements Proofs.Core Proofs.Games Proofs.Picked HashCore HashCore.Game FlashProve.Compiler KL.Bridge.Tie
variable {L H : Game.Log} {Q' Q : VerifiableInference.QueryLog} {C : VerifiableInference.Commitment}
variable (good : Good (KL.AnyFiles.places spelled) H) (s : L <:+ H) (e' : preimage Q' = preAt L) (e : preimage Q = preAt H) (same : pre (digOfDigest C) H = pre (digOfDigest C) L)
include good s e' e same
theorem tied_same {T laid text g model S F} {part : Committed ℕ S} (extract : Oracle → Option F) (ok : part.anchor.2.Regular) (frame : part.frame = (halfAt T g).frame ∧ part.publicFiles = []) :
    (if Under T laid text g C Q' model then part.extractor extract C Q' else none) = if Under T laid text g C Q model then part.extractor extract C Q else none := by
  have top : preimage Q' (Nat.ofBits C) = preimage Q (Nat.ofBits C) := by rw [e, e', ofBits_digest, preAt_toNat, preAt_toNat, same]
  by_cases framed : ∃ root : FlashProve.Compiler.Bytes, root.length = 32 ∧ preimage Q (Nat.ofBits C) = some (FlashProve.Compiler.tagged 7 ((halfAt T g).frame ++ root)); swap
  · rw [if_neg fun k => framed (top ▸ k.1.1), if_neg fun k => framed k.1.1]
  obtain ⟨root, l, k⟩ := framed
  have m : (_, digOfDigest C) ∈ L := pre_some (by rw [← preAt_toNat, ← ofBits_digest, ← e', top, k])
  have one {u x} (q : Names H x u → unhex u ∈ spelled (FlashProve.Compiler.tagged 7 ((halfAt T g).frame ++ root))) : Spells Q' u x ↔ Spells Q u x :=
    (spells_iff (good.mono s) e').trans (.trans ⟨fun ⟨d, a, b⟩ => ⟨d, s.subset a, b⟩, fun a => a.early good s m (q a)⟩ (spells_iff good e).symm)
  refine if_congr (and_congr (and_congr (by rw [top]) (one fun _ => by simp [spelled, marks, unH_tagged, l]))
    (and_congr (forall_congr' fun _ => and_congr_right' (forall₂_congr fun _ _ => one fun _ => by simp [spelled, unH_tagged, l])) (forall₂_congr fun _ _ => one ?_))) ?_ rfl
  · intro a; simp [spelled, unH_tagged, l]
  have place := seen_place m (extra_mem (X := KL.AnyFiles.places spelled) (KL.AnyFiles.last_mem (n := part.frame.length + 32 * part.publicFiles.length) (o := 32) (by decide) (by simp [unH_tagged, frame, l])))
  have still := openAt_stable (part := part) good s place ok
  rw [Committed.extractor, Committed.extractor, top, k, e, e', Option.bind_some, Option.bind_some]
  simp only [digestAt_eq, preAt_toNat]
  exact congrArg extract still.symm

end

open Statements Proofs.Core Proofs.Picked Proofs.Extra.Equal
open KL.AnyFiles (Near Misled Misread twoDesks)
open VerifiableInference (AdaptiveParty DeterministicOracleAlgorithm)

theorem near_same {D Q later} (k : Near (KL.AnyFiles.places KL.Bridge.Tie.spelled) D Q later) : (∀ x, extractor x D later = extractor x D Q) ∧ safeguardExtractor D later = safeguardExtractor D Q := by
  obtain ⟨L, H, good, s, a, b, same⟩ := k
  have rows := MasterPicked.rowsUnder_congr a b good s same
  have guard (x : KL.Final.Picked) : x.safeguard D Q = x.safeguard D later :=
    tied_same good s a b same (g := true) (part := safeguardPart x) x.files.kernel.indexScheme.extract (by exact trivial) ⟨rfl, rfl⟩
  exact ⟨fun _ => congrArg chosen (funext fun _ => by simp only [Extra.Equal.Gives, rows]), congrArg chosen (funext fun _ => by simp only [GivesSafeguard, guard])⟩

theorem step {α β : Type} {h} (x : VerifiableInference.RandomizedOracleAlgorithm α) (f : α → VerifiableInference.RandomizedOracleAlgorithm β) :
    (x.bind f).run h = (x.run h).bind fun y => (f y).run h := Src.run_bind h x f

/-- As party_le, for events on whole runs. -/
theorem party_run {Message Reply Sent Seen : Type} (encode : Message → Option Sent) (decode : Message → Seen → Reply) (empty : Reply) (h : Hash) (replyTo : Message → DeterministicAlgorithm Reply) (answer : Sent → DeterministicOracleAlgorithm Seen)
    (unsent : ∀ m, encode m = none → (replyTo m).evaluate h = empty) (sent : ∀ m s, encode m = some s → (replyTo m).evaluate h = decode m ((answer s).evaluate h)) (a : AdaptiveAdversary Message Reply) :
    ∀ (E : Set (List (Message × Reply))) (E' : Set (List (Sent × Seen))), (∀ run run', (∀ x ∈ run, x.2 = (replyTo x.1).evaluate h ∧ ∀ s ∈ encode x.1, (s, (answer s).evaluate h) ∈ run') → run ∈ E → run' ∈ E') →
    ((a.run replyTo).run h).toOuterMeasure E ≤ (((party encode decode empty a).interact answer).run h).toOuterMeasure E' := by
  induction a with
  | stop =>
    intro E E' k
    change (PMF.pure []).toOuterMeasure E ≤ (PMF.pure []).toOuterMeasure E'
    simp only [PMF.toOuterMeasure_pure_apply]
    split; swap; · exact zero_le
    rw [if_pos (k [] [] nofun ‹_›)]
  | query i next ih => exact ih _
  | sample n next ih => exact fun E E' k => bind_le _ fun x => ih x E E' k
  | send m next ih =>
    intro E E' k
    simp only [AdaptiveAdversary.run, party, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, bind_pure_measure]
    cases e : encode m with
    | none =>
      have a := unsent m e
      rw [a]
      exact ih _ _ _ fun run run' u w => k ((m, empty) :: run) run' (List.forall_mem_cons.2 ⟨⟨a.symm, fun s z => nomatch e.symm.trans z⟩, u⟩) w
    | some s =>
      simp only [AdaptiveParty.interact, step, Src.run_step, PMF.pure_bind, VerifiableInference.RandomizedOracleAlgorithm.run, bind_pure_measure, ← sent m s e]
      exact ih _ _ _ fun run run' u w => k ((m, (replyTo m).evaluate h) :: run) ((s, (answer s).evaluate h) :: run')
        (List.forall_mem_cons.2 ⟨⟨rfl, fun s' z => Option.some.inj (e.symm.trans z) ▸ .head _⟩, fun x mx => (u x mx).imp_right fun z s' ms => .tail _ (z s' ms)⟩) w

theorem late_le (l n k : ℕ) : 2 * ((n : ℝ≥0∞) * KL.up (1 / 2 ^ 128) + k * (1 / 2 ^ 117)) + KL.setupError + FlashProve.Compiler.collisionErrorAt (53 + (l - 7)) (n + k * 2 ^ 49) + 1 / 2 ^ 250 ≤ errorForManyCommitments l (2 * n) (8 * k) := by
  have b := KL.Final.OnRequests.Proof.collisions (a := 53 + (l - 7)) (b := 4 + (l - 1) / 7) (q := n + k * 2 ^ 49) (n := 2 * n + 2 ^ 49 * (8 * k)) (by omega) (by omega)
  have u : KL.up (1 / 2 ^ 128) = ((2 : ℝ≥0∞) ^ 128)⁻¹ := by simp [KL.up]
  have v : ((2 : ℝ≥0∞) ^ 117)⁻¹ = 4 * (2 ^ 119)⁻¹ := by
    rw [show (2 : ℝ≥0∞) ^ 119 = 4 * 2 ^ 117 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  refine (add_le_add (add_le_add le_rfl b) le_rfl).trans_eq ?_
  simp only [errorForManyCommitments, errorForAnyProtocol, KL.setupError, FlashProve.Compiler.collisionError, u]
  generalize 2 * n + 2 ^ 49 * (8 * k) = q
  simp only [div_eq_mul_inv, v]; push_cast; ring

theorem price_le : (193 : ℕ) * KL.up (1 / 2 ^ 128) + (7 * KL.up (1 / 2 ^ 128) + 5 * (KL.up (KL.perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) ≤ (1 / 2 ^ 117 : ℝ≥0∞) :=
  le_of_eq_of_le (b := KL.up (193 / 2 ^ 128 + (7 / 2 ^ 128 + 5 * ((KL.perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256)))) (by simp [KL.up, div_eq_mul_inv])
    ((KL.up_mono (b := 1 / 2 ^ 117) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [KL.up]))

attribute [local irreducible] VerifiableInference.BitCheck.answer AnySameWeightsProof.accepted AnyProof.accepted in
theorem late : SoundForCommitmentsAtAnyTime flashProveTranslator flashProveSameWeightsTranslator extractor safeguardExtractor fun l n k => errorForManyCommitments l (2 * n) (8 * k) := by
  intro n n' k l committer
  choose encode decode good using Core.encoded (l := 1)
  choose encode' decode' good' using Extra.Equal.encoded
  let B := ownBitCheck (Fin 1 → Commitment)
  let Any := Commitment × (Message ⊕ AnySameWeightsProof flashProveTranslator flashProveSameWeightsTranslator)
  let enc : Any → Option (((Commitment × (Fin 1 → Commitment)) × Core.Sent 1) ⊕ Commitment × Extra.Equal.Sent) := fun
    | (C, .inl x) => (encode x.1 x.2.1 x.2.2.1 x.2.2.2).map fun z => .inl ((C, fun _ => x.2.2.1.2.2.safeguardCommitment), z)
    | (C, .inr x) => (encode' x).map fun z => .inr (C, z)
  let dec : Any → Core.Seen 1 ⊕ Extra.Equal.Seen → Bool := fun
    | (_, .inl x), .inl s => (decode x.1 x.2.1 x.2.2.1 x.2.2.2 s).1
    | (_, .inr x), .inr s => decode' x s
    | _, _ => false
  refine le_trans (prob_le_src fun h => ?_) ((twoDesks (C := Commitment × (Fin l → Commitment)) (desk (A := Fin 1 → Commitment) .ofFn) (KL.Final.Once.Bonds.desk (g := false)) (k := 53) (t := l - 7)
    (fun x y m => (List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_append_left _ m))
    (fun x => (List.length_append ..).trans_le (add_le_add (le_refl 10) (KL.Final.Once.Brought.narrowed x))) KL.Final.Proof.rare (by omega) price_le (·.1) (.ofFn ·.2) (fun _ => by rw [List.length_ofFn]; omega) (fun c C => (C, c.1))
    ((RandomizedAlgorithm.queryBound_toSrc ..).2 committer.2) (party := fun a => party enc dec false a.1) fun a => party_bound _ _ _ _ a.2 le_rfl).trans (late_le ..))
  rw [RandomizedAlgorithm.run_bind, step, RandomizedAlgorithm.run_withTrace_toSrc]
  refine bind_le _ fun ⟨⟨⟨M, named⟩, a⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, step, RandomizedAlgorithm.run_pure, VerifiableInference.RandomizedOracleAlgorithm.run, bind_pure_measure]
  have first C (x : Message) : (AnyProof.accepted C x).evaluate h = _ := (accepted_eq h C x).trans (by simp only [replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]; rfl)
  refine party_run enc dec false h _ _ ?_ ?_ a.1 _ _ fun run run' u won later near => ?_
  · rintro ⟨C, x | x⟩ e
    · exact (first C x).trans (congrArg Prod.fst ((good _ _ _ _ h C fun _ => C).1 (Option.map_eq_none_iff.1 e)))
    · exact (good' x h C M).1 (Option.map_eq_none_iff.1 e)
  · rintro ⟨C, x | x⟩ _ e <;> obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e <;> simp only [KL.Visit.amid, Src.evaluate_bind, Src.evaluate_pure]
    · exact (first C x).trans (congrArg Prod.fst ((good _ _ _ _ h C _).2 z e').1)
    · exact ((good' x h C M).2 z e').1
  obtain ⟨C, ⟨x, m, no⟩ | ⟨x, m, no⟩⟩ := won (extractor none · later) (safeguardExtractor · later) fun D m =>
    have k := near_same (near D (List.mem_cons.2 (m.imp_right List.mem_ofFn.2))); ⟨k.1 _, k.2⟩
  · obtain ⟨yes, mem⟩ := u _ m
    replace yes := yes.trans (first C x)
    have k := good x.1 x.2.1 x.2.2.1 x.2.2.2 h C fun _ => x.2.2.1.2.2.safeguardCommitment
    cases e : encode x.1 x.2.1 x.2.2.1 x.2.2.2 with
    | none => cases yes.trans (congrArg Prod.fst (k.1 e))
    | some z =>
      have sent := mem _ (Option.mem_map_of_mem _ e)
      simp only [KL.Visit.amid, Src.evaluate_bind, Src.evaluate_pure] at sent
      refine .inl ⟨_, _, sent, by_contra fun all => no fun _ => ?_⟩
      obtain ⟨a, w, b, -, d⟩ := (k.2 z e).2 later yes.symm fun v mv r mr => by_contra fun bad => all ⟨v, mv, r, mr, bad⟩
      obtain ⟨g, u, v⟩ := d ⟨0, rfl⟩
      exact ⟨a, w, g, own_extracted _ _ _ b, u, v⟩
  · obtain ⟨yes, mem⟩ := u _ m
    have k := good' x h C M
    cases e : encode' x with
    | none => cases yes.trans (k.1 e)
    | some z =>
      have sent := mem _ (Option.mem_map_of_mem _ e)
      simp only [KL.Visit.amid, Src.evaluate_bind, Src.evaluate_pure] at sent
      rw [← (near_same (near _ (.head _))).1] at no
      exact .inr ⟨_, _, sent, (k.2 z e).2 later yes.symm no⟩

end Proofs.Further.Reference
