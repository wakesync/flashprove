-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootCount.lean: KL/JointCount, GlueRing and GlueBands under a table of given answers: its length counts as queries. -/
import KL.PickedRootLay
import KL.PickedRootShow
import KL.GlueBands
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint.At
open VerifiableInference Ride Counted Star Kits
variable [Given] {Report Tail : Type} [Fintype Tail] [Nonempty Tail]
section
variable {K : Kits Report Tail} {bounds : Fin K.n → HidingBounds} {shows : Fin K.n → ℕ}
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
/-- For up to 2^16 copies of up to 2^15 batches each: at t turns under n t / 2^156 at 2^73 queries, under n t / 2^155 at 2^56 t + 2^73. -/
theorem aboveError_le [Lifetime] {w} (makes : ∀ j, K.of (K.maker j).1 (K.maker j).2 = j) (few : K.n ≤ 2 ^ 16) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (rare : ∑ e, shows e ≤ 2 ^ 10) {q c : ℕ} (le : q + size ≤ Lifetime.turns * 2 ^ 50 + 2 ^ 72 ∧ c = 71 ∨ q + size ≤ Lifetime.turns * 2 ^ 56 + 2 ^ 73 ∧ c = 252) :
    aboveError K shows bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53) Lifetime.turns q ≤ K.n * (c * Lifetime.turns / 2 ^ 163) + 2 * law stuck := by
  have k : K.k ≤ K.n * 2 := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective (g := fun u : _ × _ => K.of u.1 u.2) makes)
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {f : Fin K.n → ℝ≥0∞} {c : ℝ≥0∞} (u : ∀ i, f i ≤ c) : ∑ i, f i ≤ K.n * c := (Finset.sum_le_card_nsmul _ _ _ fun i _ => u i).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have two {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  have one e : shows e ≤ 2 ^ 10 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans rare
  unfold aboveError Kits.At.error hopError; generalize e : Kits.total .. = Q
  have := Lifetime.least
  have most : Q + size ≤ Lifetime.turns * (7 * 2 ^ 54) := by simp only [← e, Kits.total, Kits.turn, Node.more]; omega
  have last {a b c d e f g s : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ g) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + s))) ≤ K.n * g + 2 * s :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (mul_le_mul_right u K.n) le_rfl)
  dsimp only [wide]
  have tree : Q + K.n * 2 * 2 ^ 48 + K.k * 2 ^ 48 + size ≤ Lifetime.turns * 2 ^ 57 := by omega
  have asked : q + K.n * (2 ^ 48 + 4) + (K.k * (0 + 2 ^ 48) + (K.k * 0 + K.n * 2 * 2 ^ 48)) + size ≤ q + size + 2 ^ 67 := by omega
  generalize Q + K.n * 2 * 2 ^ 48 + K.k * 2 ^ 48 + size = Q' at tree
  generalize q + K.n * (2 ^ 48 + 4) + _ + size = q' at asked
  refine (add_le_add (add_le_add (sum (c := (c - 3 : ℕ) * Lifetime.turns / 2 ^ 163) fun e => ?_) (mul_le_mul_right (sum fun e => (small e).1) _)) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (Lifetime.turns / 2 ^ 182 : ℝ≥0∞)) ?_) (mul_le_mul_right (add_le_add
    (cast (c := Lifetime.turns * 2 ^ 88) ((add_le_add (add_le_add (add_le_add (two (c := 6) (d := Lifetime.turns * 2 ^ 59) (by omega) (by omega)) (two (c := 2 ^ 28 + 2) (d := Lifetime.turns * (3 * 2 ^ 57)) (by omega) (by omega))) (two (d := Lifetime.turns * 2 ^ 58) k (by omega)))
      (Kits.At.early_le (S := 2 ^ 87) k (by have := Lifetime.most; omega))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (cast (c := Lifetime.turns * 2 ^ 92) ((add_le_add (Kits.At.meets_le (S := 2 ^ 87) k few (by have := Lifetime.most; omega)) (add_le_add (add_le_add (two (d := 2 ^ 17) le_rfl (by omega)) (two (d := 2 ^ 17) k (by omega)))
      (two (d := 2 ^ 17) k (by omega)))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)))) le_rfl)) 2))).trans (last ?_)
  all_goals
  obtain ⟨le, rfl⟩ | ⟨le, rfl⟩ := le
  all_goals
  replace asked := asked.trans (Nat.add_le_add_right le _)
  try simp only [Kits.turn, Node.more, treeError, hidingErrorWithLinks, Compiler.hidingError, none ((min_le_right _ _).trans (room _)), none le_rfl, mul_zero, add_zero, zero_add, Nat.reduceSub]
  try grw [(small e).1, (small e).2.1, (small e).2.2, asked, one e]
  try grw [rare]
  try grw [tree]
  try grw [k]
  try grw [few]
  over_turns
/-- **Opened copies hide**, at the sizes of Kits.hides. -/
theorem above_hides [Lifetime] {w X lists} (good : K.Good bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) (few : K.n ≤ 2 ^ 16) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (rare : ∑ e, shows e ≤ 2 ^ 10)
    (inner : ∀ e g, ∀ place ∈ List.flatten (lists e g), place < ((K.life e).part g).copy.2.leaves) (places : ∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
    {more : _ → RandomizedOracleAlgorithm (X × Entries)} {cost} (cheap : ∀ s, (more s).QueryBound cost) {q c : ℕ} (le : q + cost + size ≤ Lifetime.turns * 2 ^ 50 + 2 ^ 72 ∧ c = 71 ∨ q + cost + size ≤ Lifetime.turns * 2 ^ 56 + 2 ^ 73 ∧ c = 252) (p) :
    Below (above (real x) x shows lists more) (above (feigned x) K.blank shows lists more) (Limits.all (fun e => (K.life e).node.takes) Lifetime.turns q p) (K.n * (c * Lifetime.turns / 2 ^ 163) + 2 * law stuck) := fun run E =>
  (above_below good valid tied matched room inner places cheap (by norm_num) (fun e => (small e).2.2.trans Lifetime.le) q p run E).trans (add_le_add le_rfl (aboveError_le good.makes few small room rare le))
end
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
/-- The sum at 32 bonds and t turns. -/
theorem bondError_le [Lifetime] {S : Star Report} {start turn q : ℕ} (m : S.m ≤ 32) (k : S.k ≤ 32) (u : start ≤ 2 ^ 68) (v : turn ≤ 2 ^ 55) (w : q + size ≤ Lifetime.turns * 2 ^ 56) : let a := 2 ^ 53 + 2 ^ 48
    Lay.At.bondError S (2 ^ 25) (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, a, 0⟩ a start turn Lifetime.turns q ≤ Lifetime.turns / 2 ^ 161 + law stuck := by
  refine add_le_add ?_ le_rfl
  have := Lifetime.least; have := Nat.mul_le_mul_left Lifetime.turns v
  generalize e : Lay.total .. = Q
  have most : Q + size ≤ Lifetime.turns * (3 * 2 ^ 55) + 2 ^ 72 := by simp only [← e, Lay.total]; omega
  have a : S.k * (2 * 2 ^ 25 + 1) * (3 * Q + S.k * (2 * 2 ^ 25 + 1) + 2 * size) ≤ 2 ^ 32 * (Lifetime.turns * 2 ^ 59) := Nat.mul_le_mul (by omega) (by omega)
  have b : S.k * (3 * (2 * size + (start + S.m * (2 ^ 53 + 2 ^ 48 + 2)) + S.k * 6 + 5)) ≤ 32 * (Lifetime.turns * 2 ^ 59) := Nat.mul_le_mul k (by omega)
  generalize Q + size = Q' at most
  refine (add_le_add (add_le_add (add_le_add (b := (6 * Lifetime.turns / 2 ^ 165 : ℝ≥0∞)) (d := (4 * Lifetime.turns / 2 ^ 165 : ℝ≥0∞)) ?_ ?_) (d := (Lifetime.turns / 2 ^ 165 : ℝ≥0∞)) ?_) (d := (2 * Lifetime.turns / 2 ^ 165 : ℝ≥0∞)) ?_).trans ?_
  all_goals
  try simp only [rootError, swapError, Compiler.hidingError, unloaded le_rfl, mul_zero, add_zero, zero_add]
  try grw [a, b]
  try grw [most]
  try grw [k]
  try grw [m]
  over_turns
variable {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m} {side : Sides S} {y : S.Secrets} {z : (onSites S T nodeOf).Secrets}
theorem ring_by {z' x side'} (L : S.Lives x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) {room abort guess once' M asks'}
    (roots : Good (onSites S T nodeOf) (First S.toKits) room abort guess once' M asks') (k : SidedBy side L.first y) (k' : SidedBy side' L.first S.blank) (r : ReadyBy side z abort) (r' : ReadyBy side' z' abort)
    {shows : Fin S.m → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0) (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧ ∀ τ, ((onSites S T nodeOf).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε}
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0; ∀ lists (more : _ → RandomizedOracleAlgorithm ((onSites S T nodeOf).Files × Entries)), (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (T.m * (once'.start + 2) + T.k * (asks' + (M * 2 ^ 41 + 5)))) → Below (above (real y) y shows lists more) (above (feigned y) S.blank shows lists more) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S (filesBy side z) x).world ((program S L.first (filesBy side' z')).world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p)
      (ε + 2 * Lay.At.bondError (onSites S T nodeOf) M abort guess once' asks' (S.n * (9 * once + 18)) (turn sizes once asks) b q) := by
  have zero i := L.counts i 0 (Nat.zero_le _)
  have := ((same_start _ (servedBy (φ := real y) k) _).trans (Lay.At.bonds_below roots (tame_real good) (tame_feigned good y) (readyBy k r) (readyBy k' r') (limits := Limits.all (fun e => (S.life e).node.takes) b q p) fun L => by
    rw [last_eq zero some, last_eq zero some]
    refine near _ _ (fun e g => ?_) (fun e g => ?_) fun _ => more_bound roots .. <;> simp only [listsAt] <;> split
    exacts [(first e g ‹_›).1 ▸ lists_inside roots _ _ _, nofun, (first e g ‹_›).2 _, Nat.zero_le _])).trans (same_start _ (fun h => (servedBy (φ := feigned y) k' h).symm) _)
  rw [zero_add, add_zero] at this
  exact sites_below L this
end FlashProve.Compiler.Joint.At
namespace KL
section
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride
namespace Final
variable {n m k : ℕ} (rootOf : Fin k → Fin m) (maker : Fin m → Fin k) (cut : Fin k → List ℕ)
set_option maxHeartbeats 1600000 in
theorem strapsAt [Star.At.Given] [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {x y} (L : S.Lives x y) {bounds : _ → HidingBounds} (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Bool → Sides S} (sided : SidedBy (side true) L.first y ∧ SidedBy (side false) L.first S.blank)
    {E : Bool → ∀ e, Ridden p128 Unit (S.node (memberOf e)).T.Randomness} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    {Shared : Bool → ∀ e, List Bytes → (S.node (memberOf e)).T.Randomness → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} (straps : ∀ e, ∃ certs tails, ∀ b, Strap (E b e) (E b (maker (rootOf e))) (cut e) (Shared b e) certs tails)
    (shown : ∀ b e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, let a := ((side b _ r).evaluate h); let g := (E false e).front; ∃ w, Shared b e a.1 r w (a.2 g).data.1 ∧ Shows (a.2 g) w)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let B := D.bond u; (∀ c, (B.copy c).2 = B.order (E false (maker (rootOf e))).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (E false e).front = g, (E false e).H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 56) :
    let files b := strapFiles memberOf rootOf maker cut (E b) (side b)
    Star.At.Below (service S (files true) x).world ((program S L.first (files false)).world (leakOfAll fun i => (S.node i).tells (x i))) (.all (fun i => (S.node i).takes) Lifetime.turns q (2 ^ 64))
      (S.n * Lifetime.turns / 2 ^ (if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  choose D same using pair
  obtain rfl : (fun b e => (D e).only b) = E := funext₂ fun b e => same e b
  choose certs tails straps using straps
  have each e : (D e).Each (Shared · e) (certs e) (tails e) _ _ _ := fun b => (straps e b).fits
  let any e : Bool × _ := (false, (lawOf (S.node (memberOf e)).honest.sample).support_nonempty.some)
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (D (maker j)).stock false, fun e => (D e).bond (any e), memberOf, rootOf⟩
  let U := onSites S T memberOf; let at' b : U.Secrets := ⟨x, fun _ => b, fun e r d => (b, r, Tied.retape (cut e) d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (D e).H.opens := Ridden.few_lists (each e) (any e) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => Ridden.stockGood (each (maker j)) _, fun e => Ridden.bondGood (each e) (any e) (facts e).1.1 (facts e).1.2,
    fun e => ((facts e).2 ((), (any e).2)).1, fun τ j => (card_lists _ _ _ fun e => few e _ _).trans (atRoots j), fun e => ((facts e).2 ((), (any e).2)).2, First.form⟩
  have fits b : ReadyBy (side b) (at' b) (1 / 2 ^ 180) := fun e h r drawn a made => let ⟨w, u⟩ := shown b e h r drawn
    Ridden.ready (w := w) (each e) (any e) _ _ _ _ ((straps e b).carried _ _ (Ridden.made (each _) _ _ h a made)) u
  have := Joint.At.ring_by (z := at' true) (z' := at' false) L good roots sided.1 sided.2 (fits true) (fits false) some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) fun lists more inner few cheap => Joint.At.above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (c := if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 71 else 252) (by change q + (m * (2 ^ 53 + 2 ^ 48 + 2) + k * _) + _ ≤ _ ∧ _ ∨ q + (m * (2 ^ 53 + 2 ^ 48 + 2) + k * _) + _ ≤ _ ∧ _; split <;> omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (Joint.At.bondError_le most.2.1 most.2.2 (by have := most.1; omega) (by norm_num [Kits.turn]) le) 2)).trans ?_))
  have sum {n a b s : ℝ≥0∞} (u : a ≤ Lifetime.turns / b) (v : (2 * (Lifetime.turns / 2 ^ 161) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 160) : n * a + 2 * s + 2 * (Lifetime.turns / 2 ^ 161 + s) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 160 + 4 * s :=
    le_of_eq_of_le (by ring) (add_le_add (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v) le_rfl)
  refine sum ?_ ?_ <;> (try split_ifs) <;> over_turns
end Final
end
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
namespace Fleet.Bands
variable {F : Fleet p128} {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
variable (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include ready k' size met work serves only wide k room
set_option maxHeartbeats 400000 in
theorem ringedAt [Star.At.Given] [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (maker : Fin m → Fin n) (cut : Fin n → List ℕ)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {E : Bool → ∀ e, Ridden p128 Unit ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    (straps : ∀ e, ∃ certs tails, ∀ b, let i := memberOf e; let z := bif b then y i else (B i).blank
      Final.Strap (E b e) (E b (maker (rootOf e))) (cut e) (fun s r => Spun.Shares (F.C i).S (F.C i).H ((B i).W z) (E false e).front ((B i).secret z) s r.1) certs tails)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let A := D.bond u; (∀ c, (A.copy c).2 = A.order (E false (maker (rootOf e))).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (E false e).front = g, (E false e).H.opens ≤ shows i * places i) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 56) :
    let T := (B.fleet y first).narrowed blank (B.secrets y) admits; let files := Final.strapFiles (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf maker cut
    Star.At.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes))) (service T (files (E true) ((B.fleet y first).sides blank (B.secrets y))) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (program B.standing (fun e => (B.carry e).2.2) (files (E false) ((B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks)))) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ (if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  intro T files
  obtain ⟨_, ⟨good⟩⟩ := eased (y := y) first blank ready k' size met work serves only wide
  let S := B.sites admits y first blank; let L := lived admits y first blank ready
  let side (b : Bool) i (r : (F.C i).S.Both (F.C i).H × Salts) := bif b then (B.fleet y first).sides blank (B.secrets y) i r else (B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks) i r
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have blanks : (fun e => B.blanks (F.split e).1) = S.blank := funext fun e => (form admits y first blank e false).2.1.2.symm
  have := Final.strapsAt rootOf maker cut L good memberOf ⟨most.1.2, most.2⟩ (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _))
    (tied admits y first blank ready k) (matched admits first blank ready k k' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (side := side) ⟨sided first blank ready y first blank, Eq.mp (congrArg (SidedBy (S := S) _ L.first) blanks) (sided first blank ready B.blanks F.first _)⟩ (E := E) pair straps
    (fun | true, e, h, r, u => shown first blank ready y first blank _ h r u _ | false, e, h, r, u => shown first blank ready B.blanks F.first _ _ h r u _)
    (fun e => by rw [shape]; exact facts e) atRoots (fun u g _ => atCopies _ g) q le
  rw [← service_also first blank ready, ← program_also B admits y first blank]
  exact this
end Fleet.Bands
end KL
