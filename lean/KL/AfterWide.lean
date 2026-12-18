-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterWide.lean: kits on common masters hide after a first step of any length. -/
import KL.GlueFleet
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Star
/-- After.Tabled, for tables up to this size. -/
def After.Wide {I : Interface} {A B : Type} (most : ℕ) (sim : VerifiableInference.Table → ServiceSimulator I A B) (s : Service I) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  (∀ T, (sim T).AnswersConsistently leak limits) ∧ ∀ [At.Given], At.size ≤ most → s.world.SimulatedAt (sim At.table) leak limits (ε + 2 * At.law At.stuck)
open Sealed Prob HashCore.ZK HashCore.Hide.Twin2 in
theorem After.Wide.hides {I : Interface} {X A B : Type} {first : RandomizedOracleAlgorithm X} {most} (few : first.QueryBound most) {s : X → Service I} {sim : X → VerifiableInference.Table → ServiceSimulator I A B} {leak limits ε}
    (each : ∀ x, After.Wide most (sim x) (s x) leak limits ε) : ZeroKnowledgeBy (ServiceSimulator.after first sim) (Service.after first s) leak limits (ε + (1 / 2 ^ 249 + most * (most * (1 / 2 ^ 256)))) := fun run => by
  have e : VerifiableInference.Prob (Sealed.real (Service.after first s) run) = ProbWithValues (fun _ => none) (first.bind fun x => (Sealed.real (s x) (Sealed.given run x)).bind fun v => .done (beside x v)) := funext fun E => by
    simp only [VerifiableInference.Prob, real_eq]; rfl
  intro ideal
  rw [show ideal = _ from ideal_eq run]
  refine ⟨?_, Sealed.never _ fun z m => (event_map' ..).trans ((each z.1).1 z.2 _)⟩
  erw [e, Twin2.AtStart.values_lrun, lrun_tabled, tabled_bind, PMF.map_bind]
  have meas := endRule_rare.choose_spec.1
  let ρ (T : Ans) := ∫⁻ h, At.stuck.indicator (1 : Hash → ℝ≥0∞) (ovr T h) ∂uniformRandomOracle
  refine (mixedAt _ (ε := fun z => ε + (ρ z.2 + ρ z.2 + if After.Short most z.2 then 0 else 1)) fun ⟨y, T⟩ _ => ?_).trans ?_; swap
  · dsimp only; split; swap
    · exact le_add_left (le_add_left (iSup_le fun _ => max_le (tsub_le_self.trans (event_le_one ..)) (tsub_le_self.trans (event_le_one ..))))
    obtain ⟨l, apart, short, rfl⟩ := ‹After.Short ..›
    let _ : At.Given := ⟨l⟩
    have k := (each y).2 short (Sealed.given run y)
    rw [At.chance_eq, two_mul, show At.law At.stuck = ρ (l.lookup ·) from (MeasureTheory.lintegral_indicator_one meas).symm.trans (MeasureTheory.lintegral_map (measurable_one.indicator meas) (measurable_ovr _))] at k
    refine iSup_le fun E => le_trans ?_ ((le_iSup _ (beside y ⁻¹' E)).trans (k.trans_eq (by rw [add_zero])))
    rw [← lrun_tabled, show eventProbability (lrun ..) E = _ from (congrFun (Twin2.AtStart.values_lrun ..) E).symm]
    simp only [ProbWithValues, Ride.run_map, event_map']; rfl
  have a : expect (tabled first fun _ => none) (ρ ·.2) ≤ 1 / 2 ^ 250 := (After.anew (measurable_one.indicator meas) first _).trans_le ((MeasureTheory.lintegral_indicator_one meas).trans_le endRule_rare.choose_spec.2.1)
  have b := (After.kept first _ [] few (Nat.zero_add _).le).trans (clash_le first _ [] _ few nofun (by simp [Clash]) (Nat.zero_add _).le)
  simp only [expect_add, Prob.expect_const]
  refine add_le_add le_rfl ((add_le_add (add_le_add a a) b).trans (add_le_add ?_ le_rfl))
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
end FlashProve.Compiler
namespace FlashProve.Compiler.Kits.At
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open Star.At (size)
attribute [-simp] evaluate_hash
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {bounds : Fin K.n → HidingBounds} [Star.At.Given]
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
theorem hidesWide [Lifetime] {w q S} (fewer : q + S ≤ Lifetime.turns * 2 ^ 51) (good : K.Good bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) (few : K.n ≤ 2 ^ 16) (short : size ≤ S) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) (p) :
    Below (K.service x).world (K.program.world (leakOfAll fun e => (K.life e).node.tells (x e))) (Limits.all (fun e => (K.life e).node.takes) Lifetime.turns q p)
      (K.n * (9 * Lifetime.turns) / 2 ^ 160 + (K.n * K.n * S * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + 2 * Star.At.law Star.At.stuck) := fun run E => by
  refine (below good valid tied matched (fun e => (small e).2.2.trans Lifetime.le) _ p run E).trans (add_le_add le_rfl ?_)
  have k : K.k ≤ K.n * 2 := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective (g := fun u : _ × _ => K.of u.1 u.2) good.makes)
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {f : Fin K.n → ℝ≥0∞} {c : ℝ≥0∞} (u : ∀ i, f i ≤ c) : ∑ i, f i ≤ K.n * c := (Finset.sum_le_card_nsmul _ _ _ fun i _ => u i).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have two {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c m : ℕ} (u : a ≤ K.n * c + K.n * K.n * S * m) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) + (K.n * K.n * S * m : ℕ) * (1 / 2 ^ 256) := by
    rw [← mul_assoc, ← add_mul]; exact mul_le_mul_left (by exact_mod_cast u) _
  have := Lifetime.least
  have most : total K (2 ^ 48) (turn ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 48) (2 ^ 53)) Lifetime.turns q + size ≤ Lifetime.turns * 2 ^ 55 := by simp only [total, turn]; omega
  have asked : q + (K.k * (0 + 2 ^ 48) + (K.k * 0 + K.n * 2 * 2 ^ 48)) + size ≤ Lifetime.turns * 2 ^ 51 + 2 ^ 66 := by omega
  unfold error; generalize total .. = Q at most; dsimp only; generalize q + _ + size = q' at asked
  have tree : Q + K.n * 2 * 2 ^ 48 + K.k * 2 ^ 48 + size ≤ Lifetime.turns * 2 ^ 55 + 2 ^ 66 := by omega
  generalize Q + K.n * 2 * 2 ^ 48 + K.k * 2 ^ 48 + size = Q' at tree
  have last {a b c d e f g : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ 9 * Lifetime.turns / 2 ^ 160) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * K.n * S * (23 * 2 ^ 48) : ℕ) * (1 / 2 ^ 256) + (K.n * e + (K.n * K.n * S * (9 * 2 ^ 48) : ℕ) * (1 / 2 ^ 256) + g))) ≤
      K.n * (9 * Lifetime.turns) / 2 ^ 160 + (K.n * K.n * S * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + 2 * g :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (add_le_add ((mul_le_mul_right u K.n).trans_eq (mul_div_assoc ..).symm) le_rfl) le_rfl)
  refine (add_le_add (add_le_add (sum (c := 62 * Lifetime.turns / 2 ^ 163) fun e => ?_) (mul_le_mul_right (sum fun e => (small e).1) _)) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (Lifetime.turns / 2 ^ 182 : ℝ≥0∞)) ?_) (mul_le_mul_right (add_le_add
    (cast (c := Lifetime.turns * 2 ^ 90) (le_add_right ((add_le_add (add_le_add (add_le_add (two (c := 6) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega)) (two (c := 2 ^ 29) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega))) (two (d := Lifetime.turns * 2 ^ 56) k (by omega))) (early_le (S := 2 ^ 81) k (by have := Lifetime.most; omega))).trans
      (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)))))
    (add_le_add (cast (c := 26 * 2 ^ 112) ((add_le_add (meets_le (S := 2 ^ 81) k few (by have := Lifetime.most; omega)) (add_le_add (add_le_add (two (d := 2 ^ 17) le_rfl (by omega)) (two (d := 2 ^ 17) k (by omega)))
      (two (d := 2 ^ 17) k (by omega)))).trans (by omega))) le_rfl)) 2))).trans (last ?_)
  all_goals
  try simp only [turn, treeError, hidingErrorWithLinks, Compiler.hidingError, none ((min_le_right _ _).trans (good.life _).plain.2.2.1), none le_rfl, mul_zero, add_zero, zero_add]
  try grw [(small e).1, (small e).2.1, (small e).2.2]
  try grw [tree]
  try grw [asked]
  try grw [k]
  try grw [few]
  over_turns
end FlashProve.Compiler.Kits.At
namespace KL.Fleet
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
variable {p : ℕ} [Big p] {F : Fleet p}
theorem Bands.hidesWide {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
    (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    (valid : ∀ i, (B i).Valid (y i)) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) [Lifetime] {q S} (fewer : q + S ≤ Lifetime.turns * 2 ^ 51) :
    After.Wide (I := F.face) S B.standing.simulatorFrom (((B.fleet y first).sites blank).service (B.secrets y)) (leakOfAll fun i => leakWithLinks (((B i).member (y i)).tells (B.secrets y i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * (9 * Lifetime.turns) / 2 ^ 160 + ((∑ i, ((F.budget i).links + 1)) * (∑ i, ((F.budget i).links + 1)) * S * 2 ^ 54 : ℕ) * (1 / 2 ^ 256)) := by
  obtain ⟨o, s, r, ⟨good⟩⟩ := Bands.good (y := y) first blank ready k' size met work serves only
  have L := Bands.lived admits y first blank ready
  have v e : ((B.sites admits y first blank).life e).bare.Valid (y (F.split e).1) := (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _)
  have t := Bands.tied admits y first blank ready k; have m := Bands.matched admits first blank ready k k' size room
  rw [← Bands.service_eq admits y first blank ready]
  refine ⟨fun _ => remembering_consistent _ _ _ _, fun short => ?_⟩
  rw [← (B.simulator_eq admits y first blank).2]
  exact At.Sites.hides L (At.hidesWide fewer good few short (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) v t m _)
variable {W : ∀ i, Spun.Witnesses (F.C i).S} {t : ∀ i, List Bytes → (F.C i).Mode → (F.C i).Secrets → Texts → Leaves (ZMod p)} {v : ∀ i, (F.C i).Mode → (F.C i).Secrets → Texts → ℕ → ℕ} {first : ∀ i, (F.C i).Mode}
  {x blank : F.Secrets} (ready : F.Ready) (ready' : (F.taking W t v first).Ready) [Lifetime] {q S : ℕ} (fewer : q + S ≤ Lifetime.turns * 2 ^ 51)
include ready ready' fewer
attribute [local irreducible] After.Wide
theorem acrossWide (blank') (k : (F.taking W t v first).Tied x) (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → ((F.C i).taking (W i) (t i) (v i)).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) :
    After.Wide (I := F.face) S (F.sites blank).simulatorFrom (((F.taking W t v first).sites blank').service x) (leakOfAll fun i => leakWithLinks (((F.C i).taking (W i) (t i) (v i)).tells (x i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * (9 * Lifetime.turns) / 2 ^ 160 + ((∑ i, ((F.budget i).links + 1)) * (∑ i, ((F.budget i).links + 1)) * S * 2 ^ 54 : ℕ) * (1 / 2 ^ 256)) :=
  Bands.hidesWide (B := F.duo W t v x blank) (y := fun _ => true) first blank' (duo_ready ready ready') k k' size room
    (fun i => by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(met i m l).1 a, (met i m []).2]) work serves only (fun _ => rfl) few fewer
set_option maxHeartbeats 1600000 in
theorem namedWide {y} (framed : F.Framed y) (blank') (k : (F.taking W t v first).Tied x) (k' : F.Tied blank)
    (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size) (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → ((F.C i).taking (W i) (t i) (v i)).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) :
    After.Wide (I := F.face) S ((F.named y).sites blank).simulatorFrom ((((F.taking W t v first).named y).sites blank').service x) (leakOfAll fun i => leakWithLinks (((F.C i).taking (W i) (t i) (v i)).tells (x i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * (9 * Lifetime.turns) / 2 ^ 160 + ((∑ i, ((F.budget i).links + 1)) * (∑ i, ((F.budget i).links + 1)) * S * 2 ^ 54 : ℕ) * (1 / 2 ^ 256)) := by
  have e i := same_named (y := y) i
  let D i := (F.C i).taking (W i) (t i) (v i); let G := (F.taking W t v first).named y
  have r := Ready.named (F := F.taking W t v first) ready' framed; have z := Tied.named (F := F.taking W t v first) (y := y) k
  have n i : (G.C i).Met = (D i).Met ∧ (G.C i).tells = (D i).tells := Troupe.same_named (C := D i) (y i)
  have mt i m l : (admits i m l → (G.C i).Met (x i) m l) ∧ ((F.named y).C i).Met (blank i) m [] := by
    rw [(n i).1, show ((F.named y).C i).Met = (F.C i).Met from (Troupe.same_named (y i)).1]; exact met i m l
  have := acrossWide (F := F.named y) (W := fun i => (G.C i).W) (t := fun i => (G.C i).tables) (v := fun i => (G.C i).verdict) (first := G.first) (ready.named framed) r fewer blank' z k'.named (fun i c => (e i).2.1 c ▸ size i c)
    (fun j => by simp only [(e _).1, stamp_named]; exact room j) (admits := admits) mt (fun i r c => (e i).2.2 r c ▸ work i r c) serves (fun i c => (e i).2.1 c ▸ only i c) few
  rw [show (fun i => leakWithLinks ((D i).tells (x i))) = fun i => leakWithLinks ((G.C i).tells (x i)) by simp only [(n _).2]; rfl]
  exact this
end KL.Fleet
