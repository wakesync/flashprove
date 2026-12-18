-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualBonds
import Proofs.Extra.EqualExtract
import Proofs.Goals.ExtraMasters

/-! Equality proofs tie a commitment to a master, and masters bind. -/

noncomputable section
attribute [local irreducible] KL.Final.Bonded.FormedOnce
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound Proofs.Picked Proofs.MasterPicked
open KL.Bridge.Tie (Beneath)
open KL.Bond (rowsOf)
open KL.Final.Once.Bonds (manyBonds manyError)

variable {d e V E} (k : Reads d e V E) (x : DomainSeparators) (y : Bytes × Bytes × Bytes) (alone : "root: rows alone".toUTF8.toList <+: y.1 ↔ E.contents.alone)

def Reads.pick : PickedEquality := ⟨V, E, k.record x y alone, rfl, rfl⟩
def Reads.once : KL.Final.BondedOnce false := ⟨k.record x y alone, byKernel% (bonded_formed (k.pick x y alone))⟩

theorem protocol_eq : ((interp d e V E).under (Equal.joined x y)).iop = protocolOf (k.pick x y alone) := rfl

theorem bits_zero {Φ : Parameters} (one : Φ.bitsBound = 1) (p s o i m) : ∀ b ∈ Φ.readBits p s o i m, b = 0 := fun b mem => by
  have := List.mem_range.1 (List.mem_of_find?_eq_some mem); omega

theorem Reads.checkAll {h C M r π opening} : let P := protocolOf (k.pick x y alone)
    (decides (P.checkAll C M r ((), {}, π) opening)).evaluate h = true ↔ r.bits = 0 ∧ (P.checkEquality () M C ⟨r.score :: r.prompt, r.output, π, [opening]⟩).evaluate h = true :=
  checkAll_iff (P := protocolOf (k.pick x y alone)) (p := ()) (fun _ => trivial) k.slots (bits_zero k.bits ())

/-- What the rows under both digests give. -/
theorem Reads.shown {C M Q} (z : KL.Final.Proof.Shown (k.record x y alone) C M Q) (r) :
    ∃ W ∈ extractor none C Q, ∃ W' ∈ extractor (comparedBy V (some E)) M Q, sameWeightsRelation.IsValid (comparedBy V (some E)) W W' r := by
  obtain ⟨⟨told, mine⟩, u, mu, v, mv, eq⟩ := z
  let b := k.record x y alone
  obtain ⟨t, all, word⟩ := of_decide_eq_true (KL.Final.Proof.bonded b).2.2
  replace eq : KL.Bond.Equal E.contents.pairs u v := (congrArg (KL.Bond.Equal E.contents.pairs u) (KL.Bond.rows_clip mv)).mp eq
  have weighs : E.contents.Weighs (V.contents 0).schedules (V.contents 0).layout v u :=
    ⟨t, fun d => KL.Bond.carries_ok eq (KL.Bond.each all rfl d), fun n => congrArg ZMod.val (KL.Bond.terms_ok eq (word.resolve_left n) KL.ok_zero)⟩
  obtain ⟨matrix, -, rfl⟩ := reframed_extracts (lists E) (stack := b.half) rfl ⟨rfl, rfl, rfl⟩ mv
  have agrees := agrees_of_weighs (some E) (matrix := matrix) weighs
  rw [MasterComparison.Agrees, if_neg (by simp)] at agrees
  refine ⟨_, mem_extractor.2 (gives_own (y := b.plan) rfl mine.1 mu), _, mem_extractor.2 ⟨V, some E, y.1, _, rfl, told_iff.2 ⟨told.1,
    KL.Cards.Rooted.rows_same (h := b.half) (h' := stackOf (some E) y.1) rfl rfl rfl rfl ▸ mv⟩, rfl⟩, fun layer name m => agrees layer name ?_⟩
  refine (em _).imp_right fun no => ?_
  obtain ⟨t, a, b⟩ := List.mem_map.1 (m _ (if_neg no))
  exact ⟨t, a, Prod.mk.inj b⟩

abbrev bonds := KL.Final.Once.Bonds.joined false
abbrev Sent : Type := List Token × List Token × bonds.ClientFiles × bonds.Evidence
abbrev Seen : Type := List (List Token × Bool) × (ℕ → Option bonds.Reading)
abbrev Bad (C M : Commitment) (Q : Trace) (z : Sent × Seen) : Prop := ∃ variant, (variant, true) ∈ z.2.1 ∧ ∃ u ∈ z.2.2 (bonds.slot z.1.2.2.1),
  ¬ ∀ v ∈ u.2, v.isSome → KL.Final.Proof.Shown u.1 C M Q

attribute [local irreducible] KL.Final.Bonded.tieOnce in
open KL FlashProve.Compiler in
theorem answers (b : KL.Final.BondedOnce false) (π : EqualityProof) (h C M) : let g := given π
    let seen := (bonds.answer ([·]) (C, M) (g.1.1, g.1.2.1, (b, g.1.2.2.1, g.2), g.1.2.2.2)).evaluate h
    let yes := (KL.Final.comparesAnyOnce false M C (some (b, g))).evaluate h
    yes = (seen.1.all (·.2) && ((seen.2 (slotNumber π.strings.slotString)).bind (·.2.join)).isSome) ∧
      (yes = true → ∀ Q, ¬ KL.Final.Proof.Shown b.1 C M Q → Bad C M Q ((g.1.1, g.1.2.1, (b, g.1.2.2.1, g.2), g.1.2.2.2), seen)) := by
  intro g seen yes
  have named (c) (t : (b.1.bitCheckOnce.check (C, c) g.1.1 g.1.2.1 (g.1.2.2.1, g.2)).evaluate h = true) : π.strings.safeguardCommitment = c := by
    unfold KL.Final.Bonded.bitCheckOnce at t
    simp only [VerifiableInference.BitCheck.underRule, Src.evaluate_endRuled, KL.Paths.bitCheckOnce, Src.evaluate_bind, Src.evaluate_pure, decide_eq_true_eq] at t; exact t.2
  let t := b.1.tieOnce.evaluate h
  let c (M) := (b.1.bitCheckOnce.check (C, M) g.1.1 g.1.2.1 (g.1.2.2.1, g.2)).evaluate h
  let r := (b.1.bitCheckOnce.read (C, M) (b.1.bitCheckOnce.shared (g.1.2.2.1, g.2)) g.1.2.2.2).evaluate h
  have e : seen = ([(g.1.1, t && c π.strings.safeguardCommitment)], fun slot => some (b.1, if π.strings.safeguardCommitment = M then some (if t then r slot else none) else none)) := by
    simp only [seen, VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach, List.map_singleton]
    rfl
  have slot : b.1.bitCheckOnce.slot (g.1.2.2.1, g.2) = slotNumber π.strings.slotString := by
    rw [slotNumber, number_eq_old]; rfl
  have e' : yes = (t && (c M && (r (slotNumber π.strings.slotString)).isSome)) := by
    simp only [yes, KL.Final.comparesAnyOnce, KL.Bond.passes, Src.evaluate_bind, Src.evaluate_pure, MasterSound.evaluate_bind, ← slot]; rfl
  rw [e, e']
  by_cases same : π.strings.safeguardCommitment = M; swap
  · have : c M = false := Bool.eq_false_iff.2 fun u => same (named _ u)
    simp only [this, if_neg same, Bool.false_and, Bool.and_false]
    exact ⟨(Bool.and_false _).symm, nofun⟩
  rw [same]
  refine ⟨?_, fun ok Q no => ?_⟩
  · simp only [if_true, List.all_cons, List.all_nil, Bool.and_true, Option.bind_some, Option.join_some]
    cases t; exacts [rfl, rfl]
  simp only [Bool.and_eq_true] at ok
  refine ⟨_, by rw [ok.1, ok.2.1]; exact .head _, _, rfl, fun all => no (all _ (if_pos rfl) ?_)⟩
  rw [if_pos ok.1]; exact (congrArg (fun s => (r s).isSome) slot).trans ok.2.2

def Encoded (c : Compared) (r : ProofRequest) (reply : Hash → Commitment → Commitment → Bool) (o : Option Sent) (d : Seen → Bool) : Prop := ∀ h C M,
    (o = none → reply h C M = false) ∧ ∀ z ∈ o, let seen := (bonds.answer ([·]) (C, M) z).evaluate h
      reply h C M = d seen ∧ ∀ Q, reply h C M = true → (¬ ∃ W ∈ extractor none C Q, ∃ W' ∈ extractor c M Q, sameWeightsRelation.IsValid c W W' r) → Bad C M Q (z, seen)

attribute [local irreducible] VerifiableInference.BitCheck.answer KL.Final.comparesAnyOnce decides HolographicProtocol.checkEquality KL.Final.Bonded.tieOnce in
theorem encodedAt (r f opening) : ∃ o e', Encoded (comparedBy V (some E)) r (fun h C M => (checkSameWeightsSeparators d x e y).evaluate h &&
    (decides ((protocolOf (k.pick x y alone)).checkAll C M r ((), {}, f) opening)).evaluate h) o e' := by
  let π : EqualityProof := ⟨r.score :: r.prompt, r.output, f, [opening]⟩
  let G := k.pick x y alone
  let b := k.once x y alone
  let g := given π
  refine ⟨some (g.1.1, g.1.2.1, (b, g.1.2.2.1, g.2), g.1.2.2.2), fun seen => decide (r.bits = 0) && (decide (f.Suit (protocolOf G)) &&
    (seen.1.all (·.2) && ((seen.2 (slotNumber f.slotString)).bind (·.2.join)).isSome)), fun h C M => ⟨fun u => (Option.some_ne_none _ u).elim, fun z u => ?_⟩⟩
  rw [← Option.some.inj u]
  have a := answers b π h C M
  have p := pickedCheck_eq h (some G) M C π
  have all : (((checkSameWeightsSeparators d x e y).evaluate h && (decides ((protocolOf G).checkAll C M r ((), {}, f) opening)).evaluate h) = true) ↔
      r.bits = 0 ∧ (PickedEquality.check (some G) M C π).evaluate h = true := by
    refine Bool.and_eq_true_iff.trans ((and_congr (k.labels ..) (k.checkAll x y alone)).trans (and_left_comm.trans (and_congr_right' ?_)))
    simp only [PickedEquality.check, Option.elim, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, evaluate_run, Bool.and_eq_true]
    exact and_congr ⟨fun ⟨_, t⟩ => t, fun t => ⟨alone, t⟩⟩ .rfl
  rw [p] at all
  refine ⟨Bool.eq_iff_iff.2 (all.trans ?_), fun Q yes no => a.2 (Bool.and_eq_true_iff.1 (all.1 yes).2).2 Q fun z => no (k.shown _ _ alone z r)⟩
  exact .symm (Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff (iff_of_eq (congrArg (fun z => (_ && z) = true) a.1.symm))))

theorem encoded (m : AnySameWeightsProof flashProveTranslator flashProveSameWeightsTranslator) :
    ∃ o d, Encoded m.1.compared m.2.2.1 (fun h C M => (m.accepted C M).evaluate h) o d := by
  obtain ⟨pp, m⟩ := m
  obtain ⟨V, E, k, -, c⟩ := reads pp
  simp only [AnySameWeightsProof.accepted, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  rw [c]
  revert m; rw [k.comparison]; intro m
  by_cases alone : "root: rows alone".toUTF8.toList <+: pp.referenceSeparators.1 ↔ E.contents.alone
  · exact encodedAt k pp.separators pp.referenceSeparators alone m.2.1 m.2.2.1 m.2.2.2
  · exact ⟨none, fun _ => false, fun h C M => ⟨fun _ => Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun t => alone ((k.labels _ _ h).1 t).1)), fun _ u => (Option.some_ne_none _ u.symm).elim⟩⟩

theorem error_le (n k : ℕ) : manyError n k ≤ errorForAnyProtocol n (2 * k) := by
  have a : (73 : ℝ≥0∞) / 2 ^ 125 ≤ 2 / 2 ^ 119 := le_of_eq_of_le (by simp [KL.up]) ((KL.up_mono (show (73 / 2 ^ 125 : ℚ≥0) ≤ 2 / 2 ^ 119 by
    rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [KL.up]))
  have l (a b : ℕ) (le : a ≤ b) : FlashProve.Compiler.collisionErrorAt 52 a ≤ 32 * (b + 1) * (b + 2) / 2 ^ 256 := by
    refine le_trans (b := (64 : ℝ≥0∞) * ((b + 1) * (b + 2)) / 2 ^ 257) (ENNReal.div_le_div_right (by push_cast; gcongr; norm_num) _) (le_of_eq ?_)
    rw [pow_succ' _ 256, show (64 : ℝ≥0∞) = 2 * 32 by norm_num, mul_assoc 2, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), mul_assoc]
  rw [manyError, errorForAnyProtocol, KL.setupError, add_right_comm _ (3 / 5 / _), add_right_comm _ (3 / 5 / _)]
  gcongr _ + ?_ + ?_ + _ + _
  · rw [Nat.cast_mul, mul_comm _ (k : ℝ≥0∞), mul_div_assoc]; exact mul_le_mul' le_rfl (by exact_mod_cast a)
  · exact l _ _ (by omega)

theorem ties : RarelyFooledRepeatedly (fun (C, M) (π : AnySameWeightsProof flashProveTranslator flashProveSameWeightsTranslator) => π.accepted C M)
    (fun (C, M) Q ⟨pp, _, r, _⟩ accepted => accepted ∧ ¬ ∃ W ∈ extractor none C Q, ∃ W' ∈ extractor pp.compared M Q, sameWeightsRelation.IsValid pp.compared W W' r)
    fun n k => errorForAnyProtocol n (2 * k) := by
  intro n n' k committer
  choose encode decode good using encoded
  refine le_trans (prob_le_src fun h => ?_) ((manyBonds (g := false) n n' k _ committer.1.toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 committer.2)
    (fun a => party encode decode false a.1) fun a => party_bound _ _ _ _ a.2 le_rfl).trans (error_le ..))
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc]
  refine bind_le _ fun ⟨⟨⟨C, M⟩, a⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
  refine (party_le encode decode false h (AnySameWeightsProof.accepted C M) (bonds.answer ([·]) (C, M))
    (fun x => x.2 = true ∧ ¬ ∃ W ∈ extractor none C Q, ∃ W' ∈ extractor x.1.1.compared M Q, sameWeightsRelation.IsValid x.1.1.compared W W' x.1.2.2.1)
    (Bad C M Q) (fun m e => ⟨(good m h C M).1 e, nofun⟩) (fun m s e => ?_) a.1).trans (MeasureTheory.measure_mono ?_)
  · have k := (good m h C M).2 s e
    exact ⟨k.1, fun ⟨yes, no⟩ => k.2 Q yes no⟩
  · rintro run ⟨⟨⟨prompt, output, files, evidence⟩, each, readings⟩, mem, variant, yes, r, read, bad⟩
    exact ⟨prompt, output, files, evidence, each, readings, variant, mem, yes, r, read, by rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; exact bad k⟩

end Proofs.Extra.Equal
