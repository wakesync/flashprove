-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Twins
import Proofs.Extra.CountFitted
import Proofs.Extra.LongFit
import Proofs.Family.PlainChecked

/-! What the page says of restricted provers and of same-weights protocols, from the theorems on descriptions and keyed IOPs. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family.Twins
open Statements Proofs.Pair Proofs.Core

section Fewer
variable {K Pub I Pf : Type} {Z : StatefulProver K Pub I Pf} {A : Z.Secrets → List I → I → Z.Witness → Prop} (less : ∀ x e i u, A x e i u → Z.Admits x e i u)
include less
def wider {n k} (s : StatefulProver.Session { Z with Admits := A } n k) : Z.Session n k := { s with fair := fun v x u e => less _ _ _ _ (s.fair v x u e) }
set_option smartUnfolding false in
theorem hides_fewer {index S N ζ} (h : Z.Hides index S N ζ) : StatefulProver.Hides { Z with Admits := A } index S N ζ := fun n n' m c => by
  let back (y : K × Z.Session n' (min m N) × InstanceView Pub I Pf) : Option (K × StatefulProver.Session { Z with Admits := A } n' (min m N) × InstanceView Pub I Pf) :=
    if f : ∀ view x u, y.2.1.environment view = some (x, u) → A y.2.1.secrets (view.proofs.map fun (earlier, _) => earlier) x u then some (y.1, { y.2.1 with fair := f }, y.2.2) else none
  have b k (s : StatefulProver.Session { Z with Admits := A } n' (min m N)) v : back (k, wider less s, v) = some (k, s, v) := dif_pos s.fair
  refine le_trans (le_of_eq ?_) ((distance_map (Option.bind · back) _ _).trans (h n n' m fun k => mapped (wider less) (c k)))
  congr 2 <;> erw [after_map (up := id) (down := id) (index := index) (fun _ => rfl) (by simp) (wider less) c] <;> rw [bind_map_left, map_bind] <;> congr 1 <;> funext x <;> rcases x with _ | ⟨keys, session⟩ <;>
    simp only [Option.map_some, Option.map_none, map_bind, map_pure, Option.bind_some, id, b] <;> rfl
theorem runs_fewer {h k x} : StatefulProver.possibleRuns { Z with Admits := A } h k x ⊆ Z.possibleRuns h k x := fun _ ⟨n, m, s, e, v⟩ => ⟨n, m, wider less s, e, v⟩
end Fewer

theorem enforcing_fewer {P : HolographicProtocol} {V V' : P.Secrets → ProofRequest → Prop} (less : ∀ x r, P.WellFormed (0 :: r.prompt) r.output → V' x r → V x r) (H b s t) :
    ∀ x e i u, (P.boundEnforcingProver V' H b s t).Admits x e i u → (P.boundEnforcingProver V H b s t).Admits x e i u := by
  have one x e step u (k : (P.batchProver V' H ⟨1, 1⟩ s).Admits x e step u) : (P.batchProver V H ⟨1, 1⟩ s).Admits x e step u :=
    ⟨k.1, k.2.1, fun p d z => let ⟨a, b, c⟩ := k.2.2 p d z; ⟨a, fun r m => by
      have := b r m
      split <;> rename_i f
      · exact less _ _ f ((if_pos f).mp this)
      · exact (if_neg f).mp this, c⟩⟩
  rintro ⟨x, named⟩ e (step | ⟨n, p, slot, r⟩) u k
  · exact ⟨k.1, one _ _ _ _ k.2⟩
  · exact k.imp fun _ => .imp_right (one _ _ _ _)

theorem formed_bits {r : ProofRequest} {s n} (b c) (k : r.WellFormed s n) : ProofRequest.WellFormed { r with score := b, bits := c } s n :=
  let ⟨x, ⟨o, e⟩, k⟩ := k; ⟨x, ⟨o, congrArg (fun y : ProofRequest => { y with bits := c }) e⟩, k⟩

theorem serves_at {claim} {P : ExplicitProtocol claim} {par} (f : P.FormsBatches par) {j} (lt : j < par.variants) {r}
    (fits : ProofRequest.WellFormed { encode claim.spec r with score := 0, bits := 0 } claim.spec (par.longest j)) : ∃ q : P.iop.BatchLayout, P.argument.Serves q r ∧ P.iop.indexOf q = j := by
  obtain ⟨formed, ⟨place, all, own, shape⟩, full⟩ := f
  obtain ⟨some, q, admits⟩ := full j lt
  obtain ⟨p', rfl, start⟩ := all j lt q
  refine ⟨p', ⟨(formed { encode claim.spec r with score := 0, bits := 0 }).2 ⟨_, lt, fits⟩, ((shape p').2 _).2 ⟨?_, fun x y _ => by cases List.mem_singleton.1 y; exact fits⟩⟩, rfl⟩
  have := admits [⟨_, _, 0⟩] some fun i x y => by
    rcases i with _ | i
    · cases y; exact (if_pos (dvd_zero _)).mpr fits
    · cases y
  unfold BatchLayout.Admits at this ⊢
  rw [start]; exact this

/-- A supported request is supported in an unmarked length variant, if each marked one has an unmarked one of its length. -/
theorem serves_free {claim} {P : ExplicitProtocol claim} {par} (f : P.FormsBatches par) {R : ℕ → Prop}
    (k : ∀ i < par.variants, R i → ∃ j < par.variants, ¬ R j ∧ par.longest j = par.longest i) (p r) (s : P.argument.Serves p r) :
    ∃ q : P.iop.BatchLayout, P.argument.Serves q r ∧ ¬ R (P.iop.indexOf q) := by
  by_cases m : R (P.iop.indexOf p); swap; · exact ⟨p, s, m⟩
  obtain ⟨-, ⟨place, -, own, shape⟩, -⟩ := id f
  obtain ⟨j, lt, no, e⟩ := k _ (own p).1 m
  obtain ⟨q, a, rfl⟩ := serves_at f lt (r := r) (e ▸ (((shape p).2 _).1 s.2).2 _ (.head _) s.1 :)
  exact ⟨q, a, no⟩

section Says
variable {claim : ProtocolClaim} (P : ExplicitProtocol claim) (R : Set (HonestProvers P.iop × P.iop.Provability))
def Batches : Prop :=
    (∃ H Provable, (H, Provable) ∈ R ∧
      ∃ w, ∀ g p requests, Provable (w, g) p requests) ∧
    (∀ w g, ∃ p r, P.argument.Serves p r ∧ classRelation.IsValid
      claim.spec (P.model w) (P.constraints g) r) ∧
    (∀ H Provable, (H, Provable) ∈ R →
      ∀ p r, P.argument.Serves p r →
        ∃ q, P.argument.Serves q r ∧ ∀ x requests, Provable x q requests) ∧
    ∀ chosen, claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (DisclosedStep P.iop) _,
      ∀ H Provable, (H, Provable) ∈ R →
      let Y := P.iop.batchProver P.IsValid H chosen .univ
      let Z := Y.restrictedTo fun x _ step requests =>
        ∀ p disclosed, step = some (p, disclosed) → Provable x.val p requests
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ n k (session : Z.Session n k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.DisclosedPass session.secrets.val hash keys.commitKeys
            keys.indexKey view) ∧
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := Z.Hides P.iop.generateKeys simulator
        steps fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      (chosen.links = 0 → Hides (2 ^ 15) (1 / 2 ^ 146))
def Enforces : Prop :=
    ∀ chosen, claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H Provable, (H, Provable) ∈ R →
      let Y := P.iop.boundEnforcingProver P.IsCorrectlyScored H chosen .univ
      let Z t := (Y t).restrictedTo fun (x, batches) earlier instruction _ =>
        ∀ p number, Sum.inl (some (p, number)) ∈ instruction :: earlier →
          Provable x.val p (batches number)
      (∀ t, (Z t).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z t).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instructions,
        (Z t).Hides P.iop.generateKeys simulator instructions
          fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      (chosen.links = 0 → Hides (2 ^ 15) (1 / 2 ^ 146))
end Says

variable [intake : KL.Final.Intake]
section Long
variable (pp : Given) (on) (l : List ℕ) (b : ProofBound) (u : ForBoth ℕ)
theorem sets (g) : classRelation.AreConstraints pp.spec.resolvedText (tensorReaders.constraints pp.spec.resolvedText (pp.bare.safeguard g)) := sets_iff.1 ((members pp).2 g)
theorem isValid_eq : (bareOf pp on l b u).IsValid = fun x => pp.onTensors.IsValid (pp.translated.weights x.weights) (pp.translated.safeguard x.safeguard) :=
  funext₂ fun x r => propext (exists_congr fun y => and_congr_right' (valid_iff pp.passes (sets pp x.2)).symm)
theorem scored (x r) (f : pp.iop.WellFormed (0 :: r.prompt) r.output) (k : (bareOf pp on l b u).IsCorrectlyScored x r) : pp.onTensors.IsCorrectlyScored (pp.translated.weights x.weights) (pp.translated.safeguard x.safeguard) r := by
  obtain ⟨y, rfl, well, met, bare, bits⟩ := k
  obtain ⟨_, -, _, ⟨some, -⟩, -⟩ := ((Proved.iopMatchesSpec pp).1.2 _).1 f
  let s := pp.spec.resolvedText; let G := pp.translated.safeguard x.safeguard
  change (encode s y).output ≠ [] at some
  obtain ⟨⟨_, _, _, _, h⟩, -⟩ := Tie.seat pp.passes
  have one := Tie.one_set pp.passes
  have c : (encode s y).Carries y.toRequest := ⟨some, by
    revert some; simp only [encode]; unfold KL.Eval.toWire; simp only [KL.Eval.wireBits, if_true]
    cases y.score.number; · exact (absurd rfl ·)
    cases KL.Eval.wireBits _ s.blocks y.bits; · exact (absurd rfl ·)
    dsimp only; split
    · exact fun _ => rfl
    · exact (absurd rfl ·)⟩
  obtain ⟨t, e, i, -⟩ := sets pp x.safeguard
  have start : s.start = (tensorReaders.constraints s G).start_token := by
    have k {B : KL.Eval.ConstraintSet} (i : B.Instantiates t) : s.start = B.start_token := by
      rw [KL.Dsl.Spec.start, e, List.head?_cons, Option.bind_some, i.2.2.2.2]; cases B.start_token <;> simp
    exact k i
  have added : (tensorReaders.constraints s G).addedTokens = (tensorReaders.constraints s 0).addedTokens := by
    have := (KL.Eval.blocks_zero (spec := s) (g := G)).1
    rw [one, one] at this; exact List.head_eq_of_cons_eq this
  have rule {D} : pp.onTensors.IsRule D ↔ ∃ n, (n, .scored D) ∈ (tensorReaders.constraints s G).items := (Tie.rule_iff h (g := G)).trans (by rw [one]; simp; rfl)
  have d := (Tie.carries_iff.1 c).2
  refine ⟨⟨_, c, by erw [start, ← added]; exact well, fun D k => let ⟨n, o⟩ := rule.1 k; met n D o, fun no => bare fun n D o => no ⟨D, rule.2 ⟨n, o⟩⟩⟩, ?_⟩
  refine Eq.trans ?_ (Tie.bits_at (d ▸ c)).symm
  erw [← d]
  exact congrArg (fun z => (encode s ⟨y.toRequest, z⟩).bits) bits
variable (data : ProverDescription) (marks : ℕ → Bool)
/-- The restricted provers of a description with restriction marks. -/
def restricted : Set (HonestProvers pp.iop × pp.iop.Provability) :=
  {y | ∃ Provable, y.1 ∈ (·.under pp.separators) '' flashProveExtendedTranslator.provers pp.description data marks .univ Provable ∧
    y.2 = fun x p requests => marks (pp.iop.indexOf p) → Provable x p requests}
variable {b data marks} (passes : flashProveExtendedProverCheck pp.description data marks = some b) (few : b.batches ≤ 2 ^ 15)
abbrev extended (chosen) (k : b.Covers chosen) : ExtendedParameters (K := flashProveChecker) flashProveTranslator flashProveExtendedProverCheck := ⟨pp, data, marks, b, passes, chosen, k, k.2.trans few⟩
include passes few

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides InstanceVerifier.steps HolographicProtocol.DisclosedPass in
set_option smartUnfolding false in
theorem batches : Batches (bareOf pp on l b u) (restricted pp data marks) := by
  obtain ⟨-, free, ⟨-, Provable, ⟨H, m⟩, w, all⟩, has⟩ := Proved.extendedProversExist (extended pp passes few ⟨0, 0⟩ ⟨Nat.zero_le _, Nat.zero_le _⟩)
  obtain ⟨complete, S, hide⟩ := Proved.extendedBatchProversAreCompleteAndHide
  have forms : (bareOf pp on l b u).FormsBatches pp.shapes := formsAt ..
  refine ⟨⟨H, _, ⟨Provable, m, rfl⟩, w, fun g p r _ => all g p r⟩, fun w g => ?_, ?_, fun chosen k => ⟨S (extended pp passes few chosen k), ?_⟩⟩
  · obtain ⟨c, o⟩ := List.exists_mem_of_ne_nil _ has.someScore
    have lt : 0 < pp.shapes.variants := (Proved.iopMatchesSpec pp).1.1
    obtain ⟨⟨r, ⟨-, -, fits, -⟩, v⟩, -⟩ := has.both 0 lt w g c o
    obtain ⟨y, rfl, valid⟩ := (congrFun₂ (isValid_eq pp on l b u) (w, g) r).mpr v
    obtain ⟨q, a, -⟩ := serves_at forms lt (r := y) (formed_bits 0 0 fits)
    exact ⟨q, y, a, valid⟩
  · rintro H _ ⟨Provable, -, rfl⟩ p r s
    obtain ⟨q, a, no⟩ := serves_free forms (R := (marks ·)) free p r s
    exact ⟨q, a, fun _ _ y => absurd y no⟩
  rintro H _ ⟨Provable, m, rfl⟩
  let z := extended pp passes few chosen k
  obtain ⟨-, q, d⟩ := complete z .univ Provable H m
  obtain ⟨a, c⟩ := hide Unit (fun _ => z) (fun _ => H) (fun _ => .univ) (fun _ => Provable) fun _ => m
  rw [isValid_eq]
  have less : ∀ x e i v, ((pp.translated.batchProver pp.onTensors.IsValid H chosen .univ).restrictedTo fun x _ step requests =>
      ∀ (p : pp.iop.BatchLayout) (disclosed : List (ℕ × ProofRequest)), step = some (p, disclosed) → marks (pp.iop.indexOf p) → Provable x.val p requests).Admits x e i v → (z.batchProver H .univ Provable).Admits x e i v :=
    fun x e i v k => ⟨k.1, fun y m => by obtain ⟨p, d⟩ := y; exact k.2 p d m⟩
  exact ⟨⟨q, fun h keys o n j s => d h keys o n j (wider (Z := z.batchProver H .univ Provable) less s)⟩,
    fun t => hides_fewer (Z := z.batchProver H .univ Provable) less (hides_one (a t)), fun o => hides_fewer (Z := z.batchProver H .univ Provable) less (hides_one (c fun _ => o))⟩

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides StatefulProver.QueryBound StatefulProver.possibleRuns HolographicProtocol.InstructionsPass in
set_option smartUnfolding false in
theorem enforces : Enforces (bareOf pp on l b u) (restricted pp data marks) := fun chosen k => by
  obtain ⟨complete, S, same, hide⟩ := Proved.extendedBoundEnforcingProversAreCompleteAndHide
  let z := extended pp passes few chosen k
  refine ⟨S z, same z, ?_⟩
  rintro H _ ⟨Provable, m, rfl⟩
  have less t : ∀ x e i v, (((bareOf pp on l b u).iop.boundEnforcingProver (bareOf pp on l b u).IsCorrectlyScored H chosen .univ t).restrictedTo fun (x, batches) earlier instruction _ =>
      ∀ p number, Sum.inl (some (p, number)) ∈ instruction :: earlier → marks (pp.iop.indexOf p) → Provable x.val p (batches number)).Admits x e i v →
      (z.boundEnforcingProver H .univ Provable t).Admits x e i v :=
    fun ⟨x, named⟩ e i v k => ⟨enforcing_fewer (scored pp on l b u) H chosen .univ t _ _ _ _ k.1, k.2⟩
  obtain ⟨a, c⟩ := hide Unit (fun _ => z) (fun _ => H) (fun _ => .univ) (fun _ => Provable) fun _ => m
  refine ⟨fun t => ?_, fun t n => hides_fewer (Z := z.boundEnforcingProver H .univ Provable t) (less t) (hides_one (a t fun _ => n)), fun o n => hides_fewer (Z := z.boundEnforcingProver H .univ Provable (2 ^ 15)) (less _) (hides_one (c (fun _ => o) fun _ => n))⟩
  obtain ⟨q, d⟩ := complete z .univ Provable H m t
  refine ⟨?_, fun h keys o own named p i r => d h keys o own named p i (runs_fewer (Z := z.boundEnforcingProver H .univ Provable t) (less t) r)⟩
  unfold StatefulProver.QueryBound at q ⊢; exact q
end Long

section Same
theorem silent {M Reply : Type} {f : M → DeterministicAlgorithm Reply} {h} : ∀ {A : AdaptiveAdversary M Reply} {n}, A.Bound n 0 → ∀ l ∈ ((A.run f).run h).support, l = []
  | .stop, _, _, _, m => (PMF.mem_support_pure_iff ..).1 m
  | .query _ _, _, b, l, m => silent (b.2 _) l m
  | .sample _ _, _, b, l, m => let ⟨x, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; silent (b x) l m
  | .send _ _, _, b, _, _ => absurd b.1 (lt_irrefl 0)

/-- Errors have to be compared only from one submission on. -/
theorem repeatedly_pos {Cs M Reply : Type} {check : Cs → M → DeterministicAlgorithm Reply} {Wrong ε ε'} (z : RarelyFooledRepeatedly check Wrong ε)
    (less : ∀ n k, ε n (k + 1) ≤ ε' n (k + 1)) : RarelyFooledRepeatedly check Wrong ε' := fun n n' k c => by
  rcases k with _ | k; swap; · exact (z ..).trans (less ..)
  refine le_of_eq_of_le ((MeasureTheory.lintegral_congr fun h => ?_).trans MeasureTheory.lintegral_zero) zero_le
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  rintro _ ⟨⟨⟨C, a⟩, Q⟩, -, m⟩ won
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨l, m, rfl⟩ := m
  cases silent a.2 l m
  obtain ⟨_, ⟨⟩, _⟩ := won

theorem tie_error (n k : ℕ) : (let m : ℝ≥0∞ := (n + 2 ^ 49 * (k + 1) : ℕ)
    n / 2 ^ 128 + (k + 1 : ℕ) * (47 / 2 ^ 125) + (16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250) + 1 / 2 ^ 124) ≤ errorForManyCommitments 1 n (k + 1) := by
  refine le_add_right ?_
  unfold errorForAnyProtocol
  dsimp only
  generalize ((n + 2 ^ 49 * (k + 1) : ℕ) : ℝ≥0∞) = m
  have a : ((k + 1 : ℕ) : ℝ≥0∞) * (47 / 2 ^ 125) + 1 / 2 ^ 124 ≤ (k + 1 : ℕ) / 2 ^ 119 := by
    have one : (1 : ℝ≥0∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
    have e : (47 / 2 ^ 125 + 1 / 2 ^ 124 : ℝ≥0∞) ≤ (2 ^ 119)⁻¹ := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num
    calc _ ≤ (k + 1 : ℕ) * (47 / 2 ^ 125) + (k + 1 : ℕ) * (1 / 2 ^ 124 : ℝ≥0∞) := add_le_add le_rfl (le_mul_of_one_le_left' one)
      _ ≤ _ := by rw [← mul_add, div_eq_mul_inv ((k + 1 : ℕ) : ℝ≥0∞)]; exact mul_le_mul' le_rfl e
  have b : 16 * (m + 1) * (m + 2) / 2 ^ 256 ≤ 32 * (m + 1) * (m + 2) / 2 ^ 256 := by gcongr; norm_num
  calc _ = n / 2 ^ 128 + ((k + 1 : ℕ) * (47 / 2 ^ 125) + 1 / 2 ^ 124) + 16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 := by ring
    _ ≤ _ := le_add_right (add_le_add (add_le_add (add_le_add le_rfl a) b) le_rfl)

variable {D} (I : KeyedIOP D) (read : Tensors → KL.Eval.LanguageModel) (on : Option D) (domain : Set I.iop.Secrets)
/-- The same-weights protocol of a keyed IOP under its separators. -/
def twin : ExplicitSameWeights := ⟨I.iop, (read <| I.weights ·), (read <| I.safeguard ·), domain, on.elim ∅ (I.provers · domain)⟩

attribute [local irreducible] decides HolographicProtocol.checkAll in
/-- The first row of ClosedTwin.Sound, where all tensors are compared. -/
theorem ties {E X : TensorExtractor}
    (z : RarelyFooledRepeatedly (fun ((C, M) : Commitment × Commitment) ((p, r, proof, opening) : I.iop.BatchLayout × ProofRequest × ProofStrings × Bytes) => decides (I.iop.checkAll C M r (p, {}, proof) opening))
      (fun (C, M) Q (_, r, _) accepted => accepted ∧ ¬ ∃ W ∈ E C Q, ∃ W' ∈ X M Q, sameWeightsRelation.IsValid none W W' r)
      fun n k => let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ); n / 2 ^ 128 + k * (47 / 2 ^ 125) + (16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250) + 1 / 2 ^ 124) :
    RarelyFooledRepeatedly (fun (C, M) => (twin I read on domain).accepts C M) (fun (C, M) Q _ accepted => accepted ∧ ¬ ∃ N ∈ (X M Q).map read, N ∈ (E C Q).map read) (errorForManyCommitments 1) :=
  repeatedly_mono (repeatedly_pos z tie_error) (fun ⟨_, _⟩ _ ⟨_, _, _⟩ _ => .imp_right (mt fun ⟨W, a, W', b, e⟩ => 
    ⟨_, Option.mem_map_of_mem _ b, Option.mem_map_of_mem _ ((show W = W' from funext₂ fun l n => e l n nofun) ▸ a)⟩)) fun _ _ => le_rfl

theorem binding_error (n : ℕ) : fixedBindingError (2 ^ 54 + n) ≤ soundnessErrorForOne n := by
  unfold fixedBindingError soundnessErrorForOne
  have : ((2 ^ 54 + n + 2 ^ 49 : ℕ) : ℝ≥0∞) ≤ (n + 2 ^ 55 : ℕ) := by exact_mod_cast (by omega)
  refine le_add_right (add_le_add (le_add_left ?_) le_rfl)
  gcongr; norm_num

attribute [local irreducible] decides HolographicProtocol.makeKeys in
/-- The last row of ClosedTwin.Sound, after the indexer. -/
theorem binds {X : TensorExtractor} {F : Commitment → Trace → Option KL.Eval.LanguageModel}
    (few : (twin I read on domain).argument.index.toRandomized.QueryBound (2 ^ 54))
    (z : let A := (I.iop.safeguard.scheme (ofSafeguard := true) I.iop.drawString).onTensors I.safeguard
      ∀ (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n' ((IndexKey × Tensors) × A.Opening))),
      Prob (do
          let ((M, opener), Q) ← committer.val.withTrace
          let ((key, W), opening) ← opener.val
          let opens ← (A.opens key (M, []) W opening).toRandomized
          pure (opens = true ∧ X M Q ≠ some W))
        {won | won} ≤ fixedBindingError (n + n')) : let T := twin I read on domain
    let extractor : T.argument.Extractor := ⟨fun (C, _) => F C, fun (M, _) Q => (X M Q).map read⟩
    extractor.RarelyFooled soundnessErrorForOne (fun keys _ M (N, opening) => T.argument.constraints.opens keys.constraintsKey M N opening)
      fun _ extracted (N, _) => extracted ≠ some N := by
  intro T extractor n n' c
  let keys (y : ForBoth IndexKey × (I.iop.BatchLayout → CommittedIndex)) : T.argument.Keys := (y.1, fun p => ((p, y.2 p), p, (y.2 p).key))
  have index : T.argument.index.toRandomized = (some <| keys ·) <$> I.iop.makeKeys.toRandomized := random_map ..
  let both := I.iop.makeKeys.toRandomized >>= fun y => (keys y, ·) <$> (c (keys y)).1
  have after : afterIndexer T.argument.index c = some <$> both := by
    unfold afterIndexer; rw [index, bind_map_left, map_bind]; congr 1; funext y; simp only [Functor.map_map, ← bind_pure_comp, bind_assoc, pure_bind]
  have small : both.QueryBound (2 ^ 54 + n) := Keys.bound_bind (bound_unmap _ _ (index ▸ few)) fun y => (Proofs.Single.bound_map ..).2 (c _).2
  have := z (2 ^ 54 + n) n' ⟨(fun x => (x.2.1.2.1, mapped (fun a => ((x.1.constraintsKey, I.safeguard a.2.1), a.2)) x.2.2)) <$> both, (Proofs.Single.bound_map ..).2 small⟩
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (this.trans (by rw [Nat.add_assoc]; exact binding_error _))
  erw [after, log_map, log_map, bind_map_left, bind_map_left]
  simp only [RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨⟨k, ⟨C, M, head⟩, p⟩, Q⟩ => ?_
  simp only [mapped, RandomizedAlgorithm.run_map, PMF.bind_map, RandomizedAlgorithm.run_bind]
  refine Proofs.Picked.bind_le _ fun ⟨N, m, r⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨yes, no⟩ := won
  change DeterministicAlgorithm.evaluate h (((I.iop.safeguard.scheme true I.iop.drawString).onTensors (read <| I.safeguard ·)).opens k.constraintsKey (M, head) N (m, r)) = true at yes
  refine (if_pos ⟨?_, fun e => no ?_⟩).ge <;> simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at yes ⊢
  · exact ⟨trivial, yes.2⟩
  · exact (congrArg (Option.map read) e).trans (congrArg some yes.1)

theorem key_empty {P : HolographicProtocol} (none : P.indices = []) (p hash) : ∀ keys ∈ P.generateKeys.evaluate hash, keys.indexKey p = {} := by
  have k (h) : P.indexer.evaluate h p = {} := by simp [HolographicProtocol.indexer, none, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  rintro _ m
  simp only [HolographicProtocol.generateKeys, HolographicProtocol.makeKeys, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at m
  cases m
  exact congrArg (·.key) (k _)

variable {x : DomainSeparators} {compared : Compared}
abbrev keyedTwin (x : DomainSeparators) (compared : Compared) : PreprocessingArgument sameWeightsRelation :=
  { (I.compiled ⟨id, id, id⟩ compared (pure (some x)) : PreprocessingArgument sameWeightsRelation) with Serves _ r := r = emptyRequest }
abbrev keyedBy (x compared) (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) : (keyedTwin I x compared).Provider :=
  { I.provider (R := sameWeightsRelation) ⟨id, id, id⟩ compared (pure none) H join domain with }
abbrev plainTwin (on x) (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) : (twin (I.under x) read on domain).argument.Provider :=
  { (I.under x).iop.provider (R := equalModels) (spec := ()) (model := (read <| I.weights ·)) (constraints := (read <| I.safeguard ·)) (request := id) (H.under x) join with Holds w m := (w, m) ∈ domain }
abbrev up (compared : Compared) := upKeys I (R := sameWeightsRelation) ⟨id, id, id⟩ compared x

theorem twin_few {n} (k : (keyedTwin I x compared).index.toRandomized.QueryBound n) : (twin (I.under x) read on domain).argument.index.toRandomized.QueryBound n :=
  index_few (I := I) (R := sameWeightsRelation) (read := ⟨id, id, id⟩) (s := compared) k

variable {I domain} {H : HonestProvers I.iop} {join} (valid : ∀ y ∈ domain, sameWeightsRelation.IsValid compared (I.weights y.1) (I.safeguard y.2) emptyRequest)
include valid
attribute [local irreducible] drawSalts withWorkFallback HolographicProtocol.verifyRequest InstanceVerifier.steps decides in
theorem twin_complete {n} (z : (keyedBy I domain x compared H join).QueryBound n ∧ (keyedBy I domain x compared H join).Complete) :
    (plainTwin I read domain on x H join).QueryBound n ∧ (plainTwin I read domain on x H join).Complete := by
  refine ⟨⟨fun k w => z.1.1 (x.commitKeys (k, k)).1 w, fun k t g => z.1.2.1 (x.commitKeys (k, k)).2 t g, fun k t r => z.1.2.2 (x, k) t r⟩, fun h k m => ?_⟩
  obtain ⟨a, b⟩ := z.2 h (up I compared k) (by erw [index_up, DeterministicAlgorithm.evaluate_bind, Option.mem_def.1 m]; rfl)
  refine ⟨fun w g o C π s u C' π' s' v => ?_, fun n j session => b n j { session with fair := fun v y u e => ⟨(session.fair v y u e).1, (session.fair v y u e).1 ▸ valid _ session.secrets.2⟩ }⟩
  have := a w g o C π s u C' π' s' v
  simp only [List.forall_mem_cons] at this ⊢
  have step {Secret K : Type} {S : CommitmentScheme Secret K (Commitment × Bytes) Bytes} {f : Secret → Tensors} {k C w} {o : Secret × S.Opening}
      (yes : ((S.onTensors f).opens k C (f w) o).evaluate h = true) : ((S.onTensors (read <| f ·)).opens k C (read (f w)) o).evaluate h = true := by
    obtain ⟨t, o⟩ := o
    simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at yes ⊢
    exact ⟨congrArg read yes.1, yes.2⟩
  obtain ⟨p, q, r, t, -⟩ := this
  obtain ⟨_, _, _, _⟩ := s; obtain ⟨_, _, _, _⟩ := s'
  refine ⟨?_, ?_, r, t, nofun⟩
  · exact step (S := I.iop.weights.keyedScheme false I.iop.drawString) (f := I.weights) (k := (up I compared k).modelKey) (C := C) (w := w) (o := (_, _, _)) p
  · exact step (S := I.iop.safeguard.keyedScheme true I.iop.drawString) (f := I.safeguard) (k := (up I compared k).constraintsKey) (C := C') (w := g) (o := (_, _, _)) q

attribute [local irreducible] drawSalts withWorkFallback StatefulProver.Hides in
theorem twin_hides {S N ζ} (z : (keyedBy I domain x compared H join).stateful.Hides (keyedTwin I x compared).index S N ζ) :
    (plainTwin I read domain on x H join).stateful.Hides (twin (I.under x) read on domain).argument.index { S with start k := S.start (up I compared k) } N ζ :=
  hides_fewer (Z := along (keyedBy I domain x compared H join).stateful (up I compared)) (A := (plainTwin I read domain on x H join).stateful.Admits) (fun y _ _ _ k => ⟨k.1, k.1 ▸ valid _ y.2⟩)
    (hides_along (up := up I compared) (downKeys I (R := sameWeightsRelation) ⟨id, id, id⟩ compared x) (fun _ => rfl) ((congrArg _ (index_up I (R := sameWeightsRelation) ⟨id, id, id⟩ compared x)).trans (random_map ..)) z)
end Same

end Proofs.Family.Twins
