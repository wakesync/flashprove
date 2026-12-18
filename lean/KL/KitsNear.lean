-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsNear.lean: masters change where they aren't opened, tails turn, and drops are rare in the mean. -/
import KL.KitsEnds
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} {φ : (∀ e, (K.life e).Begun) → c.State} {limits : Limits K.face.Mode} (run : Run K.face limits)
variable {h : Hash} {once : ℕ} {x y : K.Secrets} {u v : Fin K.k → List Bytes → Tail} {L : Key K.k → Digest} {L' : Key (K.n * 2) → Digest} {bounds sizes moves asks T} (good : K.Good bounds sizes moves once asks) (tame : Tame φ T)
local notation "𝐐" => total K once T (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
theorem under_if {Z α A B W V : Type} [Inhabited Z] {q ε p p'} {a b : Z → RA α} (k : Under q ε a b) {x : RA A} {y : RA B} {g : A → B → RA W} {P : W → Prop} [DecidablePred P] (z : ∀ w, P w → Z) {f : A → ∀ w, P w → α → RA V} (no : V) (le : p + p' ≤ q)
    (few : (x.bind fun r => y.bind fun s => (g r s).bind fun w => .done (r, w)).QueryBound p) (few' : ∀ r w u x, (f r w u x).QueryBound p') (E) :
    let all (a : Z → RA α) := x.bind fun r => y.bind fun s => (g r s).bind fun w => if u : P w then (a (z w u)).bind (f r w u) else .done no; Pr (all a) E ≤ Pr (all b) E + ε := by
  intro all
  have e a : Pr (all a) E = Pr ((x.bind fun r => y.bind fun s => (g r s).bind fun w => .done (r, w)).bind fun w => (a (if u : P w.2 then z w.2 u else default)).bind fun x => if u : P w.2 then f w.1 w.2 u x else .done no) E :=
    MeasureTheory.lintegral_congr fun h => by
      simp only [all, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      refine congrArg (eventProbability · E) (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split; exacts [Ride.run_bind .., (PMF.bind_const ..).symm]
  rw [e, e]
  exact k.use _ le few (fun _ _ => by split; exacts [few' .., trivial]) E
theorem more_eq (told) (same : ∀ trees, content x u (told · |>.1) trees (points L) = content y v (told · |>.1) trees (points L)) : more once x u L L' told =
    (each fun j => shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (wordOf x u (told · |>.1) j)).bind fun trees => (each fun _ => drawBytes 32).bind fun b =>
      finish once y v L L' trees b (flat fun j => [(sealing y v (told · |>.1) trees b (points L) j, digestIn ((told (K.maker j).1).2 (K.maker j).2).1 2)]) told := by
  have s trees b : sealing x u (told · |>.1) trees b (points L) = sealing y v (told · |>.1) trees b (points L) := funext fun j => by simp only [sealing, same]
  simp only [more, finish, Sound, piece, same, s]
theorem tails_turned (π : Fin K.k → Equiv.Perm Tail) (F) : expect (K.tails.run h) (fun t => F fun j => π j (t j)) = expect (K.tails.run h) F := by
  have e : (CodeToy.uniform Tail).run h = unif Tail := KL.law_uniform Tail
  conv_rhs => rw [each_map (h := h) (f := fun _ => CodeToy.uniform Tail) (π ·) fun j => by rw [e]; exact (map_unif_equiv (π j)).symm, expect_map]
variable (K) in
/-- States and coins of points and proofs, and the tails. -/
def fixed (moves : ℕ) := (labLaw (box K.k 1)).bind fun L => (labLaw (box (K.n * 2) moves)).bind fun L' => (lawOf K.tails).map (L, L', ·)
include good
theorem middle_congr (same : ∀ e c, u (K.of e c) (K.strings h e) = v (K.of e c) (K.strings h e)) : (middle φ run x u (points L) (tosses L') (more once x u L L')).run h = (middle φ run x v (points L) (tosses L') (more once x v L L')).run h := by
  have first j : u j (K.strings h (K.maker j).1) = v j (K.strings h (K.maker j).1) := by have := same (K.maker j).1 (K.maker j).2; rwa [good.makes] at this
  have a r : attempt x u (K.strings h) (points L) r = attempt x v (K.strings h) (points L) r := funext fun _ => by simp only [attempt, same]
  have b r ρ d : told x u (K.strings h) (points L) h (tosses L') r ρ d = told x v (K.strings h) (points L) h (tosses L') r ρ d := funext fun _ => by simp only [told, head, moved, a]
  have d r ρ d y : begun x u (K.strings h) (points L) r ρ d y = begun x v (K.strings h) (points L) r ρ d y := funext fun _ => by simp only [begun, head, a]
  have e r ρ d : more once x u L L' (told x v (K.strings h) (points L) h (tosses L') r ρ d) = more once x v L L' (told x v (K.strings h) (points L) h (tosses L') r ρ d) := by
    rw [more_eq (y := x) (v := v) _ fun _ => funext fun j => by simp only [content, told, first]]; simp only [more, wordOf, told, first]
  simp only [middle, Ride.run_bind, after_run, result, same, b, d, e]
theorem mean_lost (may : ∀ e, (K.life e).May (x e)) (π : _ → _ → Fin K.k → List Bytes → Equiv.Perm Tail) (e) :
    expect (K.fixed moves) (fun w => lost x (fun j s => π w.1 w.2.1 j s (w.2.2 j)) (points w.1) (tosses w.2.1) e) ≤ 2 * (bounds e).abort := by
  refine (expect_comm ..).trans_le ((expect_mono _ fun d => ?_).trans_eq (expect_const ..))
  generalize eq : List.map _ _ = s
  have starts : (K.life e).bare.Starts (x e) s := ⟨may e, by simp [← eq], eq ▸ List.forall_mem_map.2 fun _ _ => length_digestBytes _⟩
  have one c : expect (K.fixed moves) (fun w => eventProbability (lawOf (K.life e).bare.sample) {o | ¬ ((K.life e).result c (x e) (π w.1 w.2.1 (K.of e c) s (w.2.2 (K.of e c))) s (points w.1 (K.of e c)) (tosses w.2.1 e c) o).2}) ≤ (bounds e).abort := by
    simp only [fixed, expect_bind, expect_map]
    refine (expect_mono _ fun L => le_of_eq_of_le ?_ ((good.life e).drops c _ s (points L (K.of e c)) starts)).trans_eq (expect_const ..)
    have turn L' (G : Tail → ℝ≥0∞) : expect (lawOf K.tails) (fun t => G (π L L' (K.of e c) s (t (K.of e c)))) = expect (unif Tail) G := by
      rw [lawOf, each_first (K.of e c) fun _ _ => rfl, show (CodeToy.uniform Tail).run _ = unif Tail from KL.law_uniform Tail, ← expect_equiv (π L L' (K.of e c) s)]
      simp only [expect_bind, expect_map, Function.update_self, expect_const]
    refine (expect_congr _ fun L' => turn L' fun t => eventProbability _ {o | ¬ ((K.life e).result c (x e) t s _ (tosses L' e c) o).2}).trans ((expect_comm ..).trans (expect_congr _ fun t => ?_))
    simp only [event_eq]
    refine (expect_comm ..).trans (expect_congr _ fun o => ?_)
    have neat := (((good.life e).neat c (x e) t o s).choose_spec.2 (digestBytes (points L (K.of e c)))).1
    let y := (K.life e).held c (x e) t o s ⟨default, points L (K.of e c), default⟩
    have := (Twin.fair_labels (box (K.n * 2) moves) (fun k i => (spot.symm (e, c), .inr (k, i))) (by simp) mem_box.2).dropped (given := [y.anchor, y.sealed]) _ [] [] _ _ neat.regular fun _ => (neat.short ..).1
    rw [PMF.tsum_coe, one_mul] at this
    exact (tsum_congr fun L' => congrArg _ (by rw [Set.indicator_apply]; exact (ite_not ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl))).trans this
  refine le_trans ?_ ((add_le_add (one false) (one true)).trans_eq (two_mul _).symm)
  rw [← expect_add]
  exact expect_mono _ fun w => (event_mono _ fun o _ m => by simpa [or_iff_not_imp_left] using m).trans (MeasureTheory.measure_union_le ..)
include tame
theorem tree_step (same : ∀ S j, (∀ place ∈ (K.lists (tosses L') j).flatten, wordOf x u S j place = wordOf y v S j place) ∧ ∀ trees, content x u S trees (points L) j = content y v S trees (points L) j) (E) :
    Pr (middle φ run x u (points L) (tosses L') (more once x u L L')) E ≤ Pr (middle φ run x u (points L) (tosses L') (more once y v L L')) E + K.k * treeError once (𝐐 + K.n * 2 * once + K.k * once) := by
  have long x u S j : Salted (0, (K.first j).anchor.2, fun place => ([], wordOf x u S j place)) := ((good.life _).long _ _ _ (K.life _).any.1.1 _ ⟨default, default, default⟩).1
  have k : Under 𝐐 (K.k * treeError once (𝐐 + K.n * 2 * once + K.k * once)) (more once x u L L') (more once y v L L') := by
    let tree x u j (told : K.Told) := shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (wordOf x u (told · |>.1) j)
    let next (told : K.Told) trees := (each fun _ => drawBytes 32).bind fun b => finish once y v L L' trees b (flat fun j => [(sealing y v (told · |>.1) trees b (points L) j, digestIn ((told (K.maker j).1).2 (K.maker j).2).1 2)]) told
    rw [show more once x u L L' = fun z => (each (tree x u · (id z))).bind (next z) from funext fun told => more_eq (y := y) (v := v) told fun _ => funext fun _ => (same ..).2 _, show more once y v L L' = fun z => (each (tree y v · (id z))).bind (next z) from rfl]
    intro W V
    refine Under.then (k := next) (q := 𝐐) (c := K.n * 2 * once) (a := fun z => each (tree x u · z)) (b := fun z => each (tree y v · z)) (Under.each (c := once) (a := tree x u) (b := tree y v) (fun j => ?_) fun j _ => ⟨qb_mono _ (shown_asks good ..) (Nat.zero_add _).le, qb_mono _ (shown_asks good ..) (Nat.zero_add _).le⟩) id
      fun _ _ => qb_mono _ (ManyProofsKit.qb_bind (qb_each (c := 0) fun _ => Twin2.drawBytes_quiet _) fun _ => finish_asks ..) (Nat.zero_add _).le
    refine fun pre z => tree_hop (shape := (K.first j).anchor.2) (lists := K.lists (tosses L') j) ((plain good (K.maker j)).2.2.2 _ (.head _)).2.2 (fun place m => ?_) _ pre fun w => ⟨(wordOf x u (z w · |>.1) j, wordOf y v (z w · |>.1) j), List.forall_mem_cons.2 ⟨long x u (z w · |>.1) j, List.forall_mem_singleton.2 (long y v (z w · |>.1) j)⟩, (same (z w · |>.1) j).1⟩
    obtain ⟨l, m, n⟩ := List.mem_flatten.1 m; obtain ⟨p, -, m'⟩ := List.mem_flatMap.1 m
    split at m'; swap; · cases m'
    subst ‹_ = j›
    exact (good.same p.1 p.2).1 ▸ (good.life _).inner _ _ _ (List.mem_flatten.2 ⟨l, m', n⟩)
  unfold middle after
  refine under_if k _ _ (p' := limits.queries + limits.batches * T) ?_ (ManyProofsKit.qb_bind (qb_each fun e => (Life.quiet (good.life e)).1) fun _ => ManyProofsKit.qb_bind (qb_each (c := 4) fun _ => by exact fun _ _ _ _ _ _ => trivial) fun _ =>
    qb_done (qb_each (c := 5 * once + 4) fun e => FewAlg.queryBound (Q := Any) ?_) _) (fun _ _ _ a => by cases a; exacts [trivial, qb_done (tame.bound ..) _]) E
  · unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once)]
  have := (good.life e).plain.2.1
  exact step (few_strings _) (fun _ _ => step (Life.few_thin (good.life e) ..) (fun _ _ => step (Life.few_thin (good.life e) ..) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
theorem served_ge (tied : K.Tied x) (E) : let N := K.n * 2 * (2 * moves + 1); expect (K.fixed moves) (fun w => Pr (middle φ run x (fun j _ => w.2.2 j) (points w.1) (tosses w.2.1) (more once x (fun j _ => w.2.2 j) w.1 w.2.1)) (Keyed.Gives E)) ≤
    Pr ((served φ x).experiment run.scheduler run.adversary run.batchCount) E + (K.k * 3 * (2 * 𝐐 + K.k * 3) + N * (2 * 𝐐 + N) + K.k * (𝐐 + K.k) : ℕ) * (1 / 2 ^ 256) := by
  simp only [fixed, expect_bind, expect_map, fun L => expect_comm (labLaw (box (K.n * 2) moves)) (lawOf K.tails) L]
  rw [expect_comm, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  refine (expect_more fun t _ => ?_).trans (add_le_add (first_le φ run good tied E) le_rfl)
  rw [add_assoc, ← add_assoc]
  refine (expect_more fun L _ => ?_).trans (add_le_add (pointed_le run x _ good tame E) le_rfl)
  rw [← add_assoc]
  exact (expect_more fun L' _ => middle_le run x _ L L' good tame E).trans (add_le_add (proved_le run x _ L good tame E) le_rfl)
end FlashProve.Compiler.Kits
