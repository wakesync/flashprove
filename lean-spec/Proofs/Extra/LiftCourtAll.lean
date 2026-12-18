-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.CourtUpTo
import KL.PickedRootCount

/-! KL/JointAll, JointSearch and CourtUpTo where the hash function has given answers: their number counts as queries. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
variable [Star.At.Given]
local notation "RA" => VerifiableInference.RandomizedOracleAlgorithm
section
open VerifiableInference Prob Posting Extending Function Counted Star Kits
open Ride hiding run_map
local notation "Batch" => VerifiableInference.Batch
section
variable {A B : Type} {I : Interface} {n : ℕ} {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} {P : ∀ i, Program (I.moded (M i)) A B} (told : ∀ i, Batch (M i) → A × B)
  {start turn rate b q p : ℕ} {N : Fin n → ℕ} (meet : ∀ i, Meet (s i) (P i) start rate (N i) b) {admits : ∀ i, M i → List ClientRequest → Prop}
  (turns : ∀ i, (∀ σ m r, ((s i).batch σ m r).QueryBound turn) ∧ ∀ σ m r a, ((P i).batch σ m r a).QueryBound turn)
include meet turns
/-- All members hide, with starts counted apart. -/
theorem all_belowAt {ε : Fin n → ℝ≥0∞} (near : ∀ j, (s j).world.NearAt ((P j).world (told j)) ⟨admits j, b, q + (n * start + b * turn), p⟩ (ε j)) :
    Star.At.Below (Service.all s).world ((Program.all P).world (leakOfAll told)) (Limits.all admits b q p) (∑ j, (ε j + b * ((rate * N j : ℕ) * (1 / 2 ^ 256)))) := by
  have change (j : Fin n) : Star.At.Below (around _ j (starts s P told j)) (around _ j (starts s P told (j + 1))) (Limits.all admits b q p) (ε j) := fun run E => by
    have few i : (starts s P told j i).QueryBound start := by
      unfold Star.starts; split
      exacts [qb_done (qb_done (meet i).made.1 _) _, qb_done (meet i).real.1 _]
    rw [← Star.At.root_out (c := two s P told) (d := plainly (s j)) (φ := Sum.inl) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ (s j).start _ (fun _ _ => rfl) (if_neg (lt_irrefl _)) fun _ _ _ => rfl,
      ← Star.At.root_out (c := two s P told) (d := (P j).layer (told j)) (φ := Sum.inr) (g := starts s P told j) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ ((P j).begin (told j)) (starts s P told (j + 1))
        (fun i ne => if_congr (by have := mt Fin.ext ne; omega) rfl rfl) (if_pos (Nat.lt_succ_self _)) fun h y m => let ⟨z, u, e⟩ := mem_map_run m; e ▸ ((meet j).start h z u).1]
    refine Star.At.tree_near (near j) _ run.few (fun id x => ?_) E
    have k v σ c' p' := build_ok (c := two s P told) (j := j) (turn := turn) (fun i σ => ⟨fun _ => by cases σ; exacts [qb_done (qb_done ((turns i).1 ..) _) _, qb_done (qb_done ((turns i).2 ..) _) _], (two_asks told meet i σ).2⟩)
      run.fits _ run.batchCount v σ [] _ _ _ (run.bounded c' p')
    refine ⟨lift_batches (fun _ => (k ..).1) _, (lift_bounded (fun _ => (k ..).2) _ _ (qb_each few)).mono ?_ le_rfl⟩
    have : run.batchCount * turn ≤ b * turn := Nat.mul_le_mul_right _ run.few
    show q + _ + _ ≤ q + _; omega
  let e (k : ℕ) : ℝ≥0∞ := if lt : k < n then ε ⟨k, lt⟩ + b * ((rate * N ⟨k, lt⟩ : ℕ) * (1 / 2 ^ 256)) else 0
  have hops : ∀ k ≤ n, Star.At.Below (Service.all s).world (joint _ (starts s P told k)) (Limits.all admits b q p) (∑ i ∈ Finset.range k, e i) := fun k => by
    induction k with
    | zero => exact fun _ => Star.At.atFirst told
    | succ k ih =>
      intro lt
      have := (((ih (Nat.le_of_lt lt)).trans (Star.At.into told ⟨k, lt⟩)).trans (change _)).trans (Star.At.outOf told meet _)
      rwa [Finset.sum_range_succ_comm, show e k = _ from dif_pos lt, add_comm (ε _), add_assoc, ← zero_add (∑ _ ∈ _, _)]
  have := (hops n le_rfl).trans (Star.At.atLast told)
  rwa [zero_add, Finset.sum_range, Finset.sum_congr rfl fun (i : Fin n) _ => show e i = _ from dif_pos i.2] at this
end


theorem below_showingAt {A B X : Type} {I : Interface} (f : I.Published → X) {limits : Limits I.Mode} {s : Service I} {P : Program I A B} {told ε} (k : Star.At.Below s.world (P.world told) limits ε) : Star.At.Below (s.showing f).world ((showing f P).world told) limits ε := fun run E => by
  have e : (showing f P).world told = posting f (P.world told) := congrArg ((showing f P).layer told).world ((Ride.assoc ..).trans (Eq.symm (Ride.assoc ..)))
  have := k (inner f run) (posted f ⁻¹' E)
  rw [e, show (s.showing f).world = posting f s.world from rfl, posting_eq, posting_eq]
  simpa only [Star.At.Chance, Ride.run_map, eventProbability, PMF.toOuterMeasure_map_apply] using this
theorem near_below {I : Interface} {limits : Limits I.Mode} {W W' : World RA I} {ε} (k : W.NearAt W' limits ε) : Star.At.Below W W' limits ε := fun run E => tsub_le_iff_left.1 ((le_max_left _ _).trans ((le_iSup _ E).trans (k run)))
theorem board_belowAt {Report : Type} {Note A B told b q p} : Star.At.Below (board Note Report).world ((boardProgram Note Report A B).world told) ⟨fun _ l => l = [], b, q, p⟩ 0 := .of_along fun h =>
  ⟨fun _ _ _ _ _ => True, ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => .pure ⟨rfl, trivial⟩, fun _ _ _ _ _ ⟨m, l⟩ e _ => by obtain rfl := List.map_eq_nil_iff.1 e; exact .pure ⟨rfl, trivial⟩,
    fun _ _ _ _ s t _ _ => by simp only [World.at, Layer.world, Program.layer]; cases s.2[t]? <;> exact .pure ⟨rfl, trivial⟩⟩, fun _ _ => .pure ⟨rfl, rfl, trivial⟩⟩

end

section
open VerifiableInference Ride Counted Star
open Kits (Cover)
variable {I : Interface} {X : Type} {n : ℕ} {c c' : Star.Layer I} {a a' admits b q p ε}
theorem adding_belowAt {more : RA X} {cost} (near : Star.At.Below (c.world a) (c'.world a') ⟨admits, b, q + cost, p⟩ ε) (few : more.QueryBound cost) (bare : Bare c a) (bare' : Bare c' a') :
    Star.At.Below (adding c a more) (adding c' a' more) ⟨admits, b, q, p⟩ ε := fun run E => by
  let w : Cover I (I.Published × X) := ⟨Unit, fun y => more.bind fun f => .done ((y, f), ()), fun _ _ => none, fun _ _ => (), fun _ _ => id, fun _ _ => id⟩
  have steps (c : Star.Layer I) u v : ∀ (D : Adversary (I.also X)) k view s, ((w.upon c).world u).steps run.scheduler D k view ((), s) = ((also c X).world v).steps run.scheduler D k view s := fun D => by
    induction D with
    | «stop» => exact fun _ _ _ => rfl
    | sample _ _ ih => exact fun _ _ _ => congrArg _ (funext fun _ => ih ..)
    | query x _ ih =>
      intro _ _ s
      show (ask (c.laid s x) x _).bind _ = (ask (c.laid s x) x _).bind _
      cases c.laid s x; exacts [congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => ih ..), ih ..]
    | askPart _ _ _ ih => exact fun _ _ _ => (Ride.assoc ..).trans (congrArg _ (funext fun ⟨y, _⟩ => by cases y <;> exact ih ..))
    | nextBatch _ ih =>
      rintro (_ | _) view _; · rfl
      simp only [World.steps]; cases run.scheduler view; exacts [rfl, (Ride.assoc ..).trans (congrArg _ (funext fun _ => ih ..))]
  have e {c : Star.Layer I} {a} (bare : Bare c a) : Star.At.Chance (((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount) E = Star.At.Chance ((adding c a more).experiment run.scheduler run.adversary run.batchCount) E :=
    MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) <| ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans <|
      Eq.trans (bind_on fun y m => by
        rw [bare h y m, values_none]
        exact congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (steps ..).symm)))))))
      ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).symm
  exact e bare ▸ e bare' ▸ Kits.At.Cover.near (w := w) near.near (fun _ => qb_done few _) run E
variable {K : Fin n → Stock} {room : Fin n → ℕ} {abort once} (good : ∀ j, (K j).Good (room j) abort once)
include good
attribute [local irreducible] Star.At.Under
theorem posts_belowAt (y) (near : Star.At.Below (c.world a) (c'.world a') ⟨admits, b, q + n * (once.start + 2), p⟩ ε) (bare : Bare c a) (bare' : Bare c' a') {start turn Q}
    (few : a.QueryBound start ∧ ∀ σ, (∀ x, (c.batch σ x).QueryBound turn) ∧ ∀ i x, (c.part σ i x).QueryBound 0) (all : start + (q + b * turn) + n * (once.start + 2) ≤ Q) :
    Star.At.Below (adding c a (posts K y)) (adding c' a' (posts K fun j => (K j).blank)) ⟨admits, b, q, p⟩ (ε + n * rootError abort once (Q + Star.At.size)) := by
  refine Star.At.Below.trans (fun run E => ?_) (adding_belowAt near (posts_bound good _) bare bare')
  have e (more : RA (Fin n → Posted)) : (adding c a more).experiment run.scheduler run.adversary run.batchCount = a.bind fun y => more.bind fun f =>
      (adding c a (.done f)).steps run.scheduler (run.adversary y.1 (y.2.1, f)) run.batchCount { commitment := y.1, published := (y.2.1, f) } y.2.2 :=
    (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun f => Kits.steps_start (adding c a (.done f)) ..))))
  rw [e, e]
  refine (Star.At.Under.each (c := once.start + 2) (q := start + (q + b * turn)) (Z := Unit) (fun j => ?_) fun _ _ => ⟨post_bound good .., post_bound good ..⟩).use (fun _ => ()) le_rfl few.1 (fun _ f => qb_mono _
    (steps_bound (W := adding c a (.done f)) (fun _ _ => trivial) (fun σ x => by show (ask _ ..).QueryBound 1; cases (also c _).laid σ x; exacts [fun _ => trivial, trivial]) (few.2 · |>.1) (few.2 · |>.2) _ _ _ _ _ _ _ (run.bounded ..))
    (Nat.add_le_add_left (Nat.mul_le_mul_right turn run.few) _)) E
  have := ((Star.At.root_hop (good j) (y j) (lists := []) nofun (Nat.zero_le _) Q).mono all).then (c := 0) (fun _ : Unit => ()) (k := fun _ x => .done x.1) fun _ _ => trivial
  simp only [Stock.shown, Ride.assoc] at this; exact this
end

open VerifiableInference Ride Counted Star Kits
variable {n k : ℕ} {Mode Note Files Report : Type} {K : Fin k → Stock} {P : Program (ownFace Mode Files Report) (Option (List Bool × List ℕ)) (Option (List Report))} {node : Fin n → Node Report}
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
theorem court_at [Lifetime] {asked : ℕ} (fewer : asked + Star.At.size ≤ 2 ^ 68 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {s : Service (ownFace Mode Files Report)} {told admits ε p} (meet : Meet s P (2 ^ 69) (2 ^ 26) (4 * 2 ^ 24 * Lifetime.turns) Lifetime.turns) (turns : (∀ σ m r, (s.batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ σ m r a, (P.batch σ m r a).QueryBound (3 * 2 ^ 53))
    (near : ∀ q, q + Star.At.size ≤ Lifetime.turns * 2 ^ 56 → Star.At.Below s.world (P.world told) ⟨admits, Lifetime.turns, q, p⟩ ε) {x : ∀ j, (node j).Secrets} (valid : ∀ j, (node j).honest.Valid (x j)) (few : n ≤ 16 ∧ k ≤ 16)
    (good : ∀ j, ∃ a b z o, (∃ g : (node j).Good ⟨a, (node j).budget.batches, b, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ z o (2 ^ 54), g.hides.abort = fun _ => 1 / 2 ^ 180) ∧ (node j).budget.links ≤ 2 ^ 15 ∧ z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ 2 ^ 51)
    (stock : ∀ j, Nonempty ((K j).Good 0 0 ⟨2 * 2 ^ 20 + 1, 4 * 2 ^ 20 + 2, 2 ^ 20, 1, 2 ^ 48, 0⟩)) (y) : let S := court Note K (member Note s fun j => (node j).service (x j)) y
    Star.At.Below S.world ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told told (none, none) fun j => (node j).tells (x j))) (Limits.all (fun i => (who i).admits admits fun j => (node j).takes) Lifetime.turns asked p) (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  choose a b z o good links sizes using good
  choose good even using good
  let t := member Note s fun j => (node j).service (x j); let Y := memberProgram Note P node; let q := asked + k * (2 ^ 48 + 2); let Q := q + ((n + 2) * 2 ^ 69 + Lifetime.turns * (3 * 2 ^ 53))
  let N : Who n → ℕ | .first => 4 * 2 ^ 24 * Lifetime.turns | .board => 0 | .other j => 4 * (z j).slots * Lifetime.turns
  let e : Who n → ℝ≥0∞ | .first => ε | .board => 0 | .other j => hidingErrorWithLinks ⟨a j, (node j).budget.batches, b j, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ (z j) 1 (node j).budget Lifetime.turns (Q + Star.At.size) + (4 * (z j).slots * Lifetime.turns * (Q + Star.At.size) : ℕ) * (1 / 2 ^ 256)
  have one j := Node.meet (good j) (x j) (rate := 2 ^ 26) (by have := (sizes j).2.2.1; omega) Lifetime.turns
  have meets : ∀ w, Meet (t w) (Y w) (2 ^ 69) (2 ^ 26) (N w) Lifetime.turns := fun
    | .first => meetShowing _ meet le_rfl | .board => meetShowing _ boardMeet (Nat.zero_le _) | .other j => meetShowing _ (one j) (by norm_num)
  have steps : ∀ w, (∀ σ m r, ((t w).batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ σ m r a, ((Y w).batch σ m r a).QueryBound (3 * 2 ^ 53) := fun
    | .first => turns | .board => ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    | .other j => ⟨fun σ _ _ => qb_mono _ (((one j).real.2 σ).1 _ _) (by norm_num), fun σ _ _ _ => qb_mono _ (((one j).made.2 σ).1 _ _ _) (by norm_num)⟩
  have least := Lifetime.least
  have most : Q + Star.At.size ≤ Lifetime.turns * (27 * 2 ^ 50) := by simp only [Q, q]; omega
  have nears : ∀ w, Star.At.Below (t w).world ((Y w).world (w.told told (none, none) fun j => (node j).tells (x j))) ⟨w.admits admits fun j => (node j).takes, Lifetime.turns, Q, p⟩ (e w) := fun
    | .first => below_showingAt _ (near Q (most.trans (Nat.mul_le_mul_left _ (by norm_num)))) | .board => below_showingAt _ board_belowAt | .other j => below_showingAt _ (near_below (Star.At.Node.near (good j) (valid j) (abort := 1 / 2 ^ 180) (by rw [even j]; exact (Prob.expect_const ..).le) _ _ _))
  have all := all_belowAt (q := q) _ (fun i => meets (who i)) (fun i => steps (who i)) fun i => (nears (who i)).near
  have real : (Service.all fun i => t (who i)).start.QueryBound ((n + 2) * 2 ^ 69) ∧ ∀ σ, (∀ m r, ((Service.all fun i => t (who i)).batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ u v, ((Service.all fun i => t (who i)).part σ u v).QueryBound 0 :=
    ⟨qb_done (qb_each fun _ => (meets _).real.1) _, fun σ => ⟨fun _ _ => qb_done ((steps _).1 ..) _, fun u _ => by simp only [Service.all]; cases σ.2[u]?; exacts [trivial, qb_done (((meets _).real.2 _).2 ..) _]⟩⟩
  intro _ run E
  rw [courtProgram, adding_program]
  refine (posts_belowAt (fun j => (stock j).some) (c := plainly (Service.all fun i => t (who i))) y all (fun _ _ _ => rfl) (fun h w m => ?_) (Q := Lifetime.turns * 2 ^ 56) (real.imp_right fun u σ => (u σ).imp_left fun v _ => qb_done (v _ _) _) (show (n + 2) * 2 ^ 69 + (asked + Lifetime.turns * (3 * 2 ^ 53)) + k * (2 ^ 48 + 2) ≤ _ by clear * - few least fewer; omega) run E).trans (add_le_add le_rfl ?_)
  · obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨w, v, rfl⟩ := mem_map_run u
    exact funext fun _ => List.findSome?_eq_none_iff.2 fun i _ => congrFun ((meets _).start h _ (mem_each v i)).1 _
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have last {u v w r : ℝ≥0∞} (a : w ≤ n * (Lifetime.square / 2 ^ 172)) (b : r ≤ Lifetime.turns / 2 ^ 168) (c : u + v + Lifetime.turns / 2 ^ 168 ≤ Lifetime.turns / 2 ^ 167) : ε + u + (0 + v + w) + r ≤ ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) :=
    le_of_eq_of_le (by ring) (add_le_add_right (add_le_add (a.trans_eq (mul_div_assoc ..).symm) ((add_le_add_right b _).trans c)) ε)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine last ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])) (searchError_le few.2 (by clear * - least fewer; omega)) ?_
  all_goals
  simp only [who, Fin.cases_succ, Fin.cases_zero, e, N, hidingErrorWithLinks, Compiler.hidingError, none (min_le_right _ _), mul_zero, add_zero, zero_add]
  try grw [links j, most, (sizes j).1, (sizes j).2.1, (sizes j).2.2.1, (sizes j).2.2.2.1, (sizes j).2.2.2.2]
  over_turns
end FlashProve.Compiler.Joint
