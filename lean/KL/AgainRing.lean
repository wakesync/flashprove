-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainRing.lean: roots and bonds beside further seals and tries. After KL/JointCount, JointTame and GlueRing. -/
import KL.AgainShow
import KL.GlueRing
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint.Tried
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open Again (Plan)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail]
section
variable {K : Kits Report Tail} {D : Plan K} {bounds : Fin K.n → HidingBounds} {shows : Fin K.n → ℕ}
set_option maxHeartbeats 400000 in
theorem aboveError_le [Lifetime] {w q} (fewer : q ≤ Lifetime.turns * 2 ^ 51) (makes : ∀ j, K.of (K.maker j).1 (K.maker j).2 = j) (few : D.ties ≤ 2 ^ 16)
    (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15) (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (rare : ∑ e, shows e ≤ 2 ^ 10) :
    aboveError D shows bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53) Lifetime.turns q ≤ D.ties * (90 * Lifetime.turns / 2 ^ 163) + 1 / 2 ^ 249 := by
  have k : K.k ≤ K.n * 2 := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective (g := fun u : _ × _ => K.of u.1 u.2) makes)
  have n : K.n ≤ D.ties := le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum Finset.univ _ 1 fun _ _ => Nat.succ_pos _)
  have count : D.count = D.ties * 2 := by simp [Plan.ties]
  have drops : ∑ e, (D.tries e + 1 : ℕ) * (bounds e).abort ≤ D.ties * (1 / 2 ^ 180) := by
    rw [Plan.ties, Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun e _ => mul_le_mul_right (small e).1 _
  generalize D.ties = T at *
  replace k : K.k ≤ T * 2 := by omega
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {f : Fin K.n → ℝ≥0∞} {c : ℝ≥0∞} (u : ∀ i, f i ≤ c) : ∑ i, f i ≤ T * c := (Finset.sum_le_card_nsmul _ _ _ fun i _ => u i).trans (by rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 n) _)
  have two {a b c d} (u : a ≤ T * c) (v : b ≤ d) : a * b ≤ T * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ T * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ T * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  have := Lifetime.least
  have one e : shows e ≤ 2 ^ 10 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans rare
  unfold aboveError Twice.error Again.hopError Again.Hop.swapping hopError; generalize e : Twice.total .. = Q
  simp only [Twice.total, turn, Node.more] at e; dsimp only [wide]; erw [count] at e ⊢
  have most : Q ≤ Lifetime.turns * 2 ^ 55 := by omega
  have last {a s b c d e g f : ℝ≥0∞} (u : a + 4 * s + f * b + 2 * (c + d + e + g) ≤ 90 * Lifetime.turns / 2 ^ 163) (v : 2 * (1 / 2 ^ 250 : ℝ≥0∞) ≤ 1 / 2 ^ 249) :
      T * a + 2 * ((T * 2 : ℕ) * s) + f * (T * b) + ((T * 2 : ℕ) * c + 2 * (T * d + (T * e + 1 / 2 ^ 250 + T * g))) ≤ T * (90 * Lifetime.turns / 2 ^ 163) + 1 / 2 ^ 249 :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (mul_le_mul_right u T) v)
  refine (add_le_add (add_le_add (add_le_add (sum (c := 72 * Lifetime.turns / 2 ^ 163) fun e => ?_) (mul_le_mul_right (mul_le_mul_right (show _ ≤ (Lifetime.turns / 2 ^ 165 : ℝ≥0∞) from ?_) _) 2)) (mul_le_mul_right drops _))
    (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (Lifetime.turns / 2 ^ 182 : ℝ≥0∞)) ?_) (mul_le_mul_right (add_le_add
    (cast (c := Lifetime.turns * 2 ^ 87) ((add_le_add (add_le_add (two (c := 6) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega)) (two (c := 2 ^ 29) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega))) (two (d := Lifetime.turns * 2 ^ 56) k (by omega))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (add_le_add (cast (c := 50 * 2 ^ 112) ((add_le_add (two (c := 7 * 2 ^ 48 + 2) (d := 7 * 2 ^ 64 + 2 ^ 17) (by omega) (by omega)) (add_le_add (add_le_add (two (d := 2 ^ 18) le_rfl (by omega)) (two (d := 2 ^ 18) le_rfl (by omega)))
      (two (d := 2 ^ 18) k (by omega)))).trans (by omega))) le_rfl) (cast (two (d := 2 ^ 18) k (by omega))))) 2))).trans (last ?_ ?_)
  all_goals
  try simp only [turn, Node.more, treeError, swapError, hidingErrorWithLinks, Compiler.hidingError, none ((min_le_right _ _).trans (room _)), none le_rfl, mul_zero, add_zero, zero_add]
  try grw [(small e).1, (small e).2.1, (small e).2.2, one e]
  try grw [rare]
  try grw [most]
  try grw [n]
  try grw [k, few]
  try grw [fewer]
  clear * -
  over_turns
theorem above_hides [Lifetime] {w lists} (good : D.Good bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) (few : D.ties ≤ 2 ^ 16) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : D.Tied x) (matched : D.Matched x) (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (rare : ∑ e, shows e ≤ 2 ^ 10)
    (inner : ∀ e g, ∀ place ∈ List.flatten (lists e g), place < ((K.life e).part g).copy.2.leaves) (places : ∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
    {more : _ → RA (X × Entries)} {cost} (cheap : ∀ s, (more s).QueryBound cost) {q : ℕ} (le : q + cost ≤ Lifetime.turns * 2 ^ 51) (p) :
    Below (above D (real x) x shows lists more) (above D (feigned x) K.blank shows lists more) (Limits.all (fun e => (K.life e).node.takes) Lifetime.turns q p) (D.ties * (90 * Lifetime.turns / 2 ^ 163) + 1 / 2 ^ 249) := fun run E =>
  (above_below good valid tied matched room inner places cheap (by norm_num) (fun e => (small e).2.2.trans Lifetime.le) q p run E).trans (add_le_add le_rfl (aboveError_le le good.kits.makes few small room rare))
end
variable {S : Sites Report Tail} (D : Plan S.toKits) (write : ∀ i, (Fin S.k → Master Tail) → (S.node i).T.Randomness → (S.node i).T.Randomness)
abbrev treed : Sites Report Tail := { S with toKits := D.kits, write }
variable (T : Star Report) (nodeOf : Fin T.k → Fin S.m) (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness) {c : Star.Layer S.face} (φ : (∀ e, (S.life e).Begun) → c.State) (y : S.Secrets)
def pre : RA (Pre (onSites (treed D write) T nodeOf) (also c D.Files)) := (begun (K := D.kits) y).bind fun w => (D.further y w).bind fun t => (each fun e => (sides (S.life e).lengths (w.2 e).2).asExperimentStep).bind fun s =>
  .done ((default, (shown w, t), φ w.2), draws (treed D write) first w, fun i => s (S.find i 0))
variable {D write T nodeOf first φ y} {side : Sides S} {z : (onSites (treed D write) T nodeOf).Secrets}
theorem readyBy {abort} (k : SidedBy (S := treed D write) side first y) (r : ReadyBy (S := treed D write) side z abort) : Ready (pre D write T nodeOf first φ y) z abort := fun e h w m b u => by
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨t, -, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  have := r e h _ (k h w v _).1 b u
  dsimp only at this ⊢; rw [(k h w v _).2] at this; exact this
theorem servedBy (k : SidedBy (S := treed D write) side first y) {f : _ × _ → X} {more} (all : ∀ h w, RandomizedOracleAlgorithm.run h (more w) = ((D.further y w).run h).bind fun t => ((filesBy (S := treed D write) side z (draws (treed D write) first w)).run h).map fun u => f (t, u)) (h) :
    (extended (K := D.kits) φ y more).start.run h = ((served (pre D write T nodeOf first φ y) z).start.bind fun a => .done (a.1, (a.2.1.1.1, f (a.2.1.1.2, a.2.1.2)), a.2.2)).run h := by
  refine (Ride.run_bind ..).trans (Eq.trans (bind_on fun w m => ?_) ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).symm)
  refine (Ride.run_map ..).trans ((congrArg _ (all h w)).trans ((PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun t => ?_)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).symm)))
  simp only [filesBy, Ride.assoc, Ride.run_bind h _ (each _), each_sure, PMF.pure_bind, (k h w m _).2, PMF.map_comp]
  exact Eq.symm ((Ride.run_map h (.bind (filesFrom ..) _) _).trans ((congrArg _ (Ride.run_map ..)).trans (PMF.map_comp ..)))
theorem last_eq {shows : Fin S.m → ℕ} (zero : ∀ i, S.number (S.find i 0) = 0) (some : ∀ e, shows (nodeOf e) ≠ 0) (M L) : let U := onSites (treed D write) T nodeOf; (last (pre D write T nodeOf first φ y) M L).start =
    (above D φ y (fun e => if S.number e = 0 then shows (S.site e) else 0) (listsAt (S := treed D write) (nodeOf := nodeOf) (U.coins L)) fun s => U.more M L fun i => s (S.find i 0)).start.bind fun a => .done (a.1, ((a.2.1.1, a.2.1.2.1), a.2.1.2.2), a.2.2) := by
  intro U
  have e (s s' : U.Sides) (k : ∀ e, s (nodeOf e) = s' (nodeOf e)) : U.more M L s = U.more M L s' := by unfold Star.more Star.after; simp only [U, sideAt, k]
  simp only [last, above, pre, Layer.world, Ride.assoc, listsAt, zero, if_true, (S.find _ 0).2]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (RandomizedOracleAlgorithm.bind · _) (e _ _ fun e => (if_neg (some e)).symm))))
variable {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks)
include good
theorem tame {turn} (k : Kits.Tame φ turn) (avoids : ∀ h ok, Lets' h ok → Seals ok → (∀ y, First S.toKits y → ok y) → ∀ σ b, Avoids h ok (c.batch σ b)) : Tame (pre D write T nodeOf first φ y) (First S.toKits) (D.ties * (9 * once + 18)) turn := by
  refine ⟨⟨?_, k.few⟩, fun h ok lets b all => ⟨?_, avoids h ok lets b all⟩, fun h w m => ?_, k.seals⟩
  · have sum : ∀ {n} {α : Fin n → Type} {g : ∀ i, RA (α i)} {c : Fin n → ℕ}, (∀ i, (g i).QueryBound (c i)) → (each g).QueryBound (∑ i, c i) := fun {n} => by
      induction n with
      | zero => exact fun _ => trivial
      | succ n ih => intro _ _ _ u; rw [Fin.sum_univ_succ]; exact ManyProofsKit.qb_bind (u 0) fun _ => qb_done (ih fun i => u i.succ) _
    refine qb_mono _ (ManyProofsKit.qb_bind (ManyProofsKit.qb_bind Sites.quiet fun _ => qb_done (qb_each fun e => Life.begin_asks (good.life e) ..) _) fun _ => ManyProofsKit.qb_bind
      (sum fun e => qb_each fun _ => ManyProofsKit.qb_bind (Life.quiet (good.life e)).1 fun _ => qb_done (FewAlg.queryBound (Life.few_kept (good.life e) ..)) _) fun _ => qb_done (qb_each (c := 4) fun _ => by exact fun _ _ _ _ => trivial) _) ?_
    simp only [Plan.ties, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring_nf; omega
  · have one e g x t o s σ : Calm h ok ((filled ((S.life e).part g)).salted.release s (((S.life e).prover g x t o s).salted σ)) := lets.release s _ ((good.life e).plain.2.2.2 g).1
      (fun _ z second => (Aside.salted (fun _ => []) (Aside.salted _ ((((good.life e).neat g x t o s).choose_spec.2 z).2 second).2.1).1).2) fun y b => all y ⟨e, .inr ⟨g, b⟩⟩
    have made e x μ r : Only h ok ((S.life e).made x μ r) := (lets.string _).bind ((one ..).1.bind ((one ..).1.bind (only_pure _)))
    exact ((Avoids.quiet Sites.quiet).bind fun μ _ => (Avoids.each fun e => (Avoids.quiet (Life.quiet (good.life e)).1).bind fun r _ => (Avoids.step (made _ _ _ _)).map _).map _).bind fun w m =>
      (Avoids.each fun e => Avoids.each fun _ => (Avoids.quiet (Life.quiet (good.life e)).1).bind fun r _ => (Avoids.step (made _ _ _ _)).map _).bind fun _ _ =>
      (Avoids.each fun e => .step (by exact (only_side (lets.statement _ _ _ _)).bind ((only_side (lets.statement _ _ _ _)).bind (only_pure _)))).map _
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨_, -, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  refine ⟨k.start _, fun i g => ?_⟩
  cases g <;> simp only [sides, cond, sideOf, statementOf, evaluate_bind, evaluate_pure, Compiler.hash, List.length_append, length_digestBytes]
omit good
theorem ring_by {z' side'} (zero : ∀ i, S.number (S.find i 0) = 0) (good : S.Good bounds sizes moves once asks) {room abort guess once' M asks'}
    (roots : Good (onSites (treed D write) T nodeOf) (First S.toKits) room abort guess once' M asks') (k : SidedBy (S := treed D write) side first y) (k' : SidedBy (S := treed D write) side' first S.blank)
    (r : ReadyBy (S := treed D write) side z abort) (r' : ReadyBy (S := treed D write) side' z' abort) {shows : Fin S.m → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0)
    (firsts : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧ ∀ τ, ((onSites (treed D write) T nodeOf).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε} (f : _ × _ → X) {more more'}
    (all : ∀ h w, RandomizedOracleAlgorithm.run h (more w) = ((D.further y w).run h).bind fun t => ((filesBy (S := treed D write) side z (draws (treed D write) first w)).run h).map fun u => f (t, u))
    (all' : ∀ h w, RandomizedOracleAlgorithm.run h (more' w) = ((D.further S.blank w).run h).bind fun t => ((filesBy (S := treed D write) side' z' (draws (treed D write) first w)).run h).map fun u => f (t, u))
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0; ∀ lists (more : _ → RA ((onSites (treed D write) T nodeOf).Files × Entries)), (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (T.m * (once'.start + 2) + T.k * (asks' + (M * 2 ^ 41 + 5)))) → Below (above D (real y) y shows lists more) (above D (feigned y) S.blank shows lists more) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (I := S.face.also X) (extended (K := D.kits) (c := plainly (S.toKits.service y)) (real (K := S.toKits) y) y more) (extended (K := D.kits) (c := feigning (K := S.toKits) y) (feigned (K := S.toKits) y) S.blank more') (Limits.all (fun e => (S.life e).node.takes) b q p)
      (ε + 2 * bondError (onSites (treed D write) T nodeOf) M abort guess once' asks' (D.ties * (9 * once + 18)) (turn sizes once asks) b q) := by
  have mid := bonds_below roots (tame (D := D) (write := write) (first := first) (y := y) good (Kits.tame_real good y) fun h ok a b c => ((tame_real (T := T) (nodeOf := nodeOf) (first := first) good).avoids h ok a b c).2)
    (tame (D := D) (write := write) (first := first) (y := S.blank) good (Kits.tame_feigned good y) fun h ok a b c => ((tame_feigned (T := T) (nodeOf := nodeOf) (first := first) (y := y) good y).avoids h ok a b c).2) (readyBy k r) (readyBy k' r')
    (limits := Limits.all (fun e => (S.life e).node.takes) b q p) (ε := ε) fun L => by
    have := republished (near (listsAt (S := treed D write) (nodeOf := nodeOf) ((onSites (treed D write) T nodeOf).coins L)) (fun s => (onSites (treed D write) T nodeOf).more M L fun i => s (S.find i 0)) (fun e g => ?_) (fun e g => ?_) fun _ => more_bound roots ..)
      fun a => ((a.1, a.2.1), a.2.2)
    · exact Eq.mp (congrArg₂ (fun u v => Below (Layer.world _ u) (Layer.world _ v) _ _) (last_eq zero some M L).symm (last_eq zero some M L).symm) this
    all_goals simp only [listsAt]; split
    exacts [(firsts e g ‹_›).1 ▸ lists_inside roots _ _ _, nofun, (firsts e g ‹_›).2 _, Nat.zero_le _]
  have := ((same_start _ (servedBy (φ := real y) k all) _).trans (republished mid fun a => (a.1.1, f (a.1.2, a.2)))).trans (same_start _ (fun h => (servedBy (φ := feigned y) k' all' h).symm) _)
  rw [zero_add, add_zero] at this
  exact this
end FlashProve.Compiler.Joint.Tried
namespace KL.Final
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride
variable {m k : ℕ} (rootOf : Fin k → Fin m) (maker : Fin m → Fin k) (cut : Fin k → List ℕ)
theorem straps_tried [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {P : Again.Plan S.toKits} {write first y} (zero : ∀ i, S.number (S.find i 0) = 0) {bounds : _ → HidingBounds} (good : P.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : P.ties ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : P.Tied y) (matched : P.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Bool → Sides S} (sided : SidedBy (S := Tried.treed P write) (side true) first y ∧ SidedBy (S := Tried.treed P write) (side false) first S.blank)
    {E : Bool → ∀ e, Ridden p128 Unit (S.node (memberOf e)).T.Randomness} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    {Shared : Bool → ∀ e, List Bytes → (S.node (memberOf e)).T.Randomness → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} (straps : ∀ e, ∃ certs tails, ∀ b, Strap (E b e) (E b (maker (rootOf e))) (cut e) (Shared b e) certs tails)
    (shown : ∀ b e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, let a := ((side b _ r).evaluate h); let g := (E false e).front; ∃ w, Shared b e a.1 r w (a.2 g).data.1 ∧ Shows (a.2 g) w)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let B := D.bond u; (∀ c, (B.copy c).2 = B.order (E false (maker (rootOf e))).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (E false e).front = g, (E false e).H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q ≤ Lifetime.turns * 2 ^ 50)
    {X} (f : P.Files × (Fin m → Star.Posted) × (Fin k → List Bytes) → X) {more : Bool → Begun P.kits → RandomizedOracleAlgorithm X} (all : ∀ b h w, (more b w).run h = ((P.further (bif b then y else S.blank) w).run h).bind fun t =>
      ((strapFiles memberOf rootOf maker cut (E b) (side b) (draws (Tried.treed P write) first w)).run h).map fun z => f (t, z)) :
    Star.Below (extended (K := P.kits) (Kits.real y) y (more true)) (extended (K := P.kits) (Kits.feigned y) S.blank (more false)) (.all (fun e => (S.life e).node.takes) Lifetime.turns q (2 ^ 64))
      (P.ties * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  choose D same using pair
  obtain rfl : (fun b e => (D e).only b) = E := funext₂ fun b e => same e b
  choose certs tails straps using straps
  have each e : (D e).Each (Shared · e) (certs e) (tails e) _ _ _ := fun b => (straps e b).fits
  let any e : Bool × _ := (false, (lawOf (S.node (memberOf e)).honest.sample).support_nonempty.some)
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (D (maker j)).stock false, fun e => (D e).bond (any e), memberOf, rootOf⟩
  let U := onSites (Tried.treed P write) T memberOf; let at' b : U.Secrets := ⟨fun i => (S.node i).honest.blank, fun _ => b, fun e r d => (b, r, Tied.retape (cut e) d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (D e).H.opens := Ridden.few_lists (each e) (any e) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => Ridden.stockGood (each (maker j)) _, fun e => Ridden.bondGood (each e) (any e) (facts e).1.1 (facts e).1.2,
    fun e => ((facts e).2 ((), (any e).2)).1, fun τ j => (card_lists _ _ _ fun e => few e _ _).trans (atRoots j), fun e => ((facts e).2 ((), (any e).2)).2, First.form⟩
  have fits b : ReadyBy (S := Tried.treed P write) (side b) (at' b) (1 / 2 ^ 180) := fun e h r drawn a made => let ⟨w, u⟩ := shown b e h r drawn
    Ridden.ready (w := w) (each e) (any e) _ _ _ _ ((straps e b).carried _ _ (Ridden.made (each _) _ _ h a made)) u
  have := Tried.ring_by (z := at' true) (z' := at' false) zero good.kits roots sided.1 sided.2 (fits true) (fits false) some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) f (all true) (all false) fun lists more inner few cheap => Tried.above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (by change q + (m * (2 ^ 53 + 2 ^ 48 + 2) + k * _) ≤ _; have := Lifetime.least; omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (bondError_le (n := P.ties) most.2.1 most.2.2 most.1 (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num [Kits.turn]) (le.trans (Nat.mul_le_mul_left _ (by norm_num)))) 2)).trans ?_))
  have sum {n a b : ℝ≥0∞} (u : a + 2 * (Lifetime.turns / 2 ^ 159) ≤ Lifetime.turns / b) (v : (1 / 2 ^ 249 + 2 * (Lifetime.turns / 2 ^ 160) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 157) : n * a + 1 / 2 ^ 249 + 2 * (n * Lifetime.turns / 2 ^ 159 + Lifetime.turns / 2 ^ 160) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 157 :=
    le_of_eq_of_le (by rw [mul_div_assoc n]; ring) (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v)
  refine sum ?_ ?_ <;> clear * - <;> over_turns
end KL.Final
