-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainNear.lean: trees change where they aren't opened, tails turn, and drops are rare in the mean. After KL/KitsNear. -/
import KL.AgainEnds
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.Twice
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
open HashCore.Hide.Twin2.Addr (labLaw)
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
open Again (Plan)
open Again.Plan (tried under)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits)
variable {φ f} {h : Hash} {once : ℕ} {x y : K.Secrets} {u v : Fin K.k → List Bytes → Tail} {L : Key K.k → Digest} {L' : Key D.count → Digest} {bounds sizes moves asks T} (fine : D.Good bounds sizes moves once asks) (tame : Tame φ T)
local notation "𝐐" => total D once T (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
theorem under_at {Z α A B C W V : Type} [Inhabited Z] {q ε p p'} {a b : Z → RA α} (k : Under q ε a b) {x : RA A} {y : RA B} {y' : RA C} {g : A → B → C → RA W} {P : W → Prop} [DecidablePred P] (z : C → ∀ w, P w → Z) {f : A → C → ∀ w, P w → α → RA V}
    (no : V) (le : p + p' ≤ q) (few : (x.bind fun r => y.bind fun s => (y'.bind fun t => (g r s t).bind fun w => .done (t, w)).bind fun w => .done (r, w)).QueryBound p) (few' : ∀ r t w u x, (f r t w u x).QueryBound p') (E) :
    let all (a : Z → RA α) := x.bind fun r => y.bind fun s => y'.bind fun t => (g r s t).bind fun w => if u : P w then (a (z t w u)).bind (f r t w u) else .done no; Pr (all a) E ≤ Pr (all b) E + ε := by
  have := under_if k (P := fun w : C × W => P w.2) (fun w => z w.1 w.2) (f := fun r w => f r w.1 w.2) no le few (fun _ _ => few' _ _ _) E
  simp only [Ride.assoc] at this; exact this
theorem closing_eq (told) (same : ∀ trees, content x u told.1 trees (points L) = content y v told.1 trees (points L)) (trees) : closing once x u L L' trees told = closing once y v L L' trees told := by
  have s trees b : sealing x u told.1 trees b (points L) = sealing y v told.1 trees b (points L) := funext fun j => by simp only [sealing, same]
  simp only [closing, finish, Sound, piece, same, s]
variable (D) in
def fixed (moves : ℕ) := (labLaw (box K.k 1)).bind fun L => (labLaw (box D.count (moves + 1))).bind fun L' => (lawOf K.tails).map (L, L', ·)
theorem points_apart : eventProbability (fixed D moves) {w | ¬ (points w.1).Injective} ≤ (K.k * K.k : ℕ) * (1 / 2 ^ 256) := by
  have := labels_apart (B := box K.k 1) ((List.finRange K.k).map (·, .inr (0, 0))) (List.forall_mem_map.2 fun _ _ => mem_box.2 _ one_pos _ (by norm_num)) default
  rw [List.length_map, List.length_finRange] at this
  refine le_of_eq_of_le (event_map' _ Prod.fst {L | ¬ (points L).Injective}).symm (le_trans ?_ (le_trans (event_mono (E := {L | ¬ (points L).Injective}) _ fun L _ => mt fun k i j e => ?_) this))
  · simp only [fixed, event_eq, expect_map, expect_bind, expect_const, le_refl]
  exact congrArg Prod.fst ((k _ (List.mem_map_of_mem (List.mem_finRange i))).2 _ (List.mem_map_of_mem (List.mem_finRange j)) e)
include fine
theorem middle_congr (same : ∀ e c, u (K.of e c) (K.strings h e) = v (K.of e c) (K.strings h e)) : (Again.middle φ f run x u (points L) (tosses L') (more once x u L L')).run h = (Again.middle φ f run x v (points L) (tosses L') (more once x v L L')).run h := by
  have first j : u j (K.strings h (K.maker j).1) = v j (K.strings h (K.maker j).1) := by have := same (K.maker j).1 (K.maker j).2; rwa [fine.kits.makes] at this
  have a (r : D.Own) : attempt x u (K.strings h) (points L) r = attempt x v (K.strings h) (points L) r := funext fun _ => by simp only [attempt, same]
  have b r ρ d : told x u (K.strings h) (points L) h (tosses L') r ρ d = told x v (K.strings h) (points L) h (tosses L') r ρ d := by simp only [told, head, moved, a]
  have d (r : D.Own) ρ d y : made x u (K.strings h) (points L) r ρ d y = made x v (K.strings h) (points L) r ρ d y := funext fun _ => by simp only [made, head, a]
  have e r ρ d : more once x u L L' (told x v (K.strings h) (points L) h (tosses L') r ρ d) = more once x v L L' (told x v (K.strings h) (points L) h (tosses L') r ρ d) :=
    by simp only [more, closing_eq (x := x) (y := x) (u := u) (v := v) (L := L) (told x v (K.strings h) (points L) h (tosses L') r ρ d) fun _ => funext fun j => by simp only [content, told, first]]; simp only [wordOf, told, first]
  simp only [Again.middle, Ride.run_bind, after_run, result, same, b, d, e]
theorem mean_lost (may : ∀ e, (K.life e).May (x e)) (π : _ → _ → Fin K.k → List Bytes → Equiv.Perm Tail) (e) :
    expect (fixed D moves) (fun w => Again.lost x (fun j s => π w.1 w.2.1 (D.tree j) s (w.2.2 (D.tree j))) (points w.1) (tosses w.2.1) e) ≤ 2 * ((D.tries e + 1 : ℕ) * (bounds e).abort) := by
  have good := fine.kits
  refine (expect_comm ..).trans_le ((expect_mono _ fun d => ?_).trans_eq (expect_const ..))
  generalize eq : List.map _ _ = s
  have starts : (K.life e).bare.Starts (x e) s := ⟨may e, by simp [← eq], eq ▸ List.forall_mem_map.2 fun _ _ => length_digestBytes _⟩
  let bad (w : _ × _ × (Fin K.k → Tail)) (p : Fin (D.tries e + 1) × Bool) := let j := D.tree (K.of e p.2); {o | ¬ ((K.life e).result p.2 (x e) (π w.1 w.2.1 j s (w.2.2 j)) s (points w.1 (K.of e p.2)) (tosses w.2.1 (⟨e, p.1⟩, p.2)) o).2}
  have one p : expect (fixed D moves) (fun w => eventProbability (lawOf (K.life e).bare.sample) (bad w p)) ≤ (bounds e).abort := by
    obtain ⟨i, c⟩ := p
    simp only [bad, fixed, expect_bind, expect_map]
    refine (expect_mono _ fun L => le_of_eq_of_le ?_ ((good.life e).drops c _ s (points L (K.of e c)) starts)).trans_eq (expect_const ..)
    have turn L' j (G : Tail → ℝ≥0∞) : expect (lawOf K.tails) (fun t => G (π L L' j s (t j))) = expect (unif Tail) G := by
      rw [lawOf, each_first j fun _ _ => rfl, show (CodeToy.uniform Tail).run _ = unif Tail from KL.law_uniform Tail, ← expect_equiv (π L L' j s)]
      simp only [expect_bind, expect_map, Function.update_self, expect_const]
    refine (expect_congr _ fun L' => turn L' _ fun t => eventProbability _ {o | ¬ ((K.life e).result c (x e) t s _ (tosses L' (⟨e, i⟩, c)) o).2}).trans ((expect_comm ..).trans (expect_congr _ fun t => ?_))
    simp only [event_eq]
    refine (expect_comm ..).trans (expect_congr _ fun o => ?_)
    have neat := (((good.life e).neat c (x e) t o s).choose_spec.2 (digestBytes (points L (K.of e c)))).1
    let y := (K.life e).held c (x e) t o s ⟨default, points L (K.of e c), default⟩
    have := (Twin.fair_labels (box D.count (moves + 1)) (fun k j => (D.spot.symm (⟨e, i⟩, c), .inr (k, j))) (by simp) mem_box.2).dropped (given := [y.anchor, y.sealed]) _ [] [] _ _ neat.regular fun _ => (neat.short ..).1.trans (Nat.le_succ _)
    rw [PMF.tsum_coe, one_mul] at this
    exact (tsum_congr fun L' => congrArg _ (by rw [Set.indicator_apply]; exact (ite_not ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl))).trans this
  have even i : (lawOf (each fun _ : Fin (D.tries e + 1) => (K.life e).bare.sample)).map (fun o => D.graft e (o 0) (o i)) = lawOf (K.life e).bare.sample := by
    rw [lawOf, run_each, PMF.map_bind]
    induction i using Fin.cases
    · simp only [PMF.map_comp, Function.comp_def, Fin.cons_zero, ((fine.retry e).keeps _).1]
      exact (congrArg _ (funext fun _ => PMF.map_const ..)).trans (PMF.bind_pure _)
    refine (congrArg _ (funext fun a => ?_)).trans (fine.retry e).even
    rw [each_first ‹_› fun _ _ => rfl]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_zero, Fin.cons_succ, Function.update_self]
    exact congrArg _ (funext fun _ => PMF.map_const ..)
  refine (expect_mono (G := fun w => ∑ p, eventProbability (lawOf (K.life e).bare.sample) (bad w p)) _ fun w => ?_).trans ?_
  · refine le_trans (event_mono _ fun o _ m => ?_) ((MeasureTheory.measure_iUnion_fintype_le _ fun p => {o | D.graft e (o 0) (o p.1) ∈ bad w p}).trans (Finset.sum_le_sum fun p _ => (event_map' ..).ge.trans_eq (congrArg (eventProbability · _) (even p.1))))
    exact Set.mem_iUnion.2 (not_forall.1 fun k => m fun i c => k (i, c))
  simp only [expect, Finset.mul_sum] at one ⊢
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact (Finset.sum_le_card_nsmul _ _ _ fun p _ => one p).trans_eq (by simp; ring)
include tame
theorem tree_step (same : ∀ S j, (∀ place ∈ (D.lists (tosses L') j).flatten, wordOf x u S j place = wordOf y v S j place) ∧ ∀ trees, content x u S trees (points L) j = content y v S trees (points L) j) (E) :
    Pr (Again.middle φ f run x u (points L) (tosses L') (more once x u L L')) E ≤ Pr (Again.middle φ f run x u (points L) (tosses L') (more once y v L L')) E + K.k * treeError once (𝐐 + D.count * once + K.k * once) := by
  have good := fine.kits
  have long x u S j : Salted (0, (K.first j).anchor.2, fun place => ([], wordOf x u S j place)) := ((good.life _).long _ _ _ (K.life _).any.1.1 _ ⟨default, default, default⟩).1
  have k : Under 𝐐 (K.k * treeError once (𝐐 + D.count * once + K.k * once)) (more once x u L L') (more once y v L L') := by
    let tree x u j (told : D.Told) := shownTree (K.first j).anchor.2 (D.lists (tosses L') j) (wordOf x u told.1 j)
    let next (told : D.Told) trees := closing once y v L L' trees told
    rw [show more once x u L L' = fun z => (each (tree x u · (id z))).bind (next z) from funext fun told => by simp only [more, closing_eq (y := y) (v := v) told fun _ => funext fun _ => (same ..).2 _]; rfl, show more once y v L L' = fun z => (each (tree y v · (id z))).bind (next z) from rfl]
    intro W V
    refine Under.then (k := next) (q := 𝐐) (c := D.count * once) (a := fun z => each (tree x u · z)) (b := fun z => each (tree y v · z)) (Under.each (c := once) (a := tree x u) (b := tree y v) (fun j => ?_) fun j _ => ⟨qb_mono _ (shown_asks good ..) (Nat.zero_add _).le, qb_mono _ (shown_asks good ..) (Nat.zero_add _).le⟩) id
      fun _ _ => qb_mono _ (closing_asks ..) (Nat.zero_add _).le
    refine fun pre z => tree_hop (shape := (K.first j).anchor.2) (lists := D.lists (tosses L') j) ((plain good (K.maker j)).2.2.2 _ (.head _)).2.2 (fun place m => ?_) _ pre fun w => ⟨(wordOf x u (z w).1 j, wordOf y v (z w).1 j), List.forall_mem_cons.2 ⟨long x u (z w).1 j, List.forall_mem_singleton.2 (long y v (z w).1 j)⟩, (same (z w).1 j).1⟩
    obtain ⟨l, m, n⟩ := List.mem_flatten.1 m; obtain ⟨p, -, m'⟩ := List.mem_flatMap.1 m
    split at m'; swap; · cases m'
    subst ‹_ = j›
    exact (fine.trees _).2 ▸ (good.same p.1.1 p.2).1 ▸ (good.life _).inner _ _ _ (List.mem_flatten.2 ⟨l, m', n⟩)
  unfold Again.middle Again.after
  refine under_at k _ _ (p' := limits.queries + limits.batches * T) ?_ (ManyProofsKit.qb_bind (own_quiet good) fun _ => ManyProofsKit.qb_bind (qb_each (c := 4) fun _ => by exact fun _ _ _ _ _ _ => trivial) fun _ =>
    qb_done (ManyProofsKit.qb_bind (qb_each fun e => qb_mono _ (FewAlg.queryBound (few_strings _)) (good.life e).plain.2.1) fun _ => qb_done (qb_each fun _ => FewAlg.queryBound (Life.few_thin (good.life _) ..)) _) _)
    (fun _ _ _ _ a => by cases a; exacts [trivial, qb_done (rest_asks run tame ..) _]) E
  unfold total; linarith [Nat.zero_le (K.n * once), Nat.zero_le (K.k * once), Nat.zero_le (D.count * once)]
theorem served_ge (tied : D.Tied x) {show'} (shows : ∀ h w, RandomizedOracleAlgorithm.run h (show' w) = ((D.further x w).run h).map f) (E) : let N := D.count * (2 * (moves + 1) + 1); expect (fixed D moves) (fun w => Pr (Again.middle φ f run x (fun j _ => w.2.2 (D.tree j)) (points w.1) (tosses w.2.1) (more once x (fun j _ => w.2.2 (D.tree j)) w.1 w.2.1)) (Keyed.Gives E)) ≤
    Pr ((Joint.extended (K := D.kits) φ x show').experiment run.scheduler run.adversary run.batchCount) E + (K.k * 3 * (2 * 𝐐 + K.k * 3) + N * (2 * 𝐐 + N) + K.k * (𝐐 + K.k) : ℕ) * (1 / 2 ^ 256) := by
  simp only [fixed, expect_bind, expect_map, fun L => expect_comm (labLaw (box D.count (moves + 1))) (lawOf K.tails) L]
  rw [expect_comm, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  refine (expect_more fun t _ => ?_).trans (add_le_add (first_le φ f run fine tied shows E) le_rfl)
  rw [add_assoc, ← add_assoc]
  refine (expect_more fun L _ => ?_).trans (add_le_add (pointed_le run x _ fine.kits tame E) le_rfl)
  rw [← add_assoc]
  exact (expect_more fun L' _ => middle_le run x _ L L' fine.kits tame E).trans (add_le_add (proved_le run x _ L fine.kits tame E) le_rfl)
end FlashProve.Compiler.Kits.Twice
