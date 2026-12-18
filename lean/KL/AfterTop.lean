-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterTop.lean: KL/KitsEnds, KitsNear, KitsTop and KitsLinks under a table of given answers. -/
import KL.AfterHop
import KL.AfterStep
namespace FlashProve.Compiler.Kits.At
open Star.At (strand)
/-- Salts and roots of the start that a table may hold; roots that may meet. -/
def early (n k once size : ℕ) : ℕ := k * 2 * size + (k + n * 2) * strand once size
def meets (n k once size : ℕ) : ℕ := (k * k + n * 2 * (n * 2)) * strand once size
theorem early_le {n k size S} (u : k ≤ n * 2) (short : size ≤ S) : early n k (2 ^ 48) size ≤ n * (S * 2 ^ 9 + 2 ^ 59) :=
  (add_le_add (Nat.mul_le_mul (show _ ≤ n * 4 by omega) short) (Nat.mul_le_mul (show _ ≤ n * 4 by omega) (show _ ≤ S * 88 + 2 ^ 57 by unfold strand; omega))).trans (by rw [← Nat.mul_add, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
theorem meets_le {n k size S} (u : k ≤ n * 2) (few : n ≤ 2 ^ 16) (short : size ≤ S) : meets n k (2 ^ 48) size ≤ n * (S * 2 ^ 26 + 2 ^ 76) :=
  (Nat.mul_le_mul (show _ ≤ n * 2 ^ 19 from (add_le_add (Nat.mul_le_mul u (show k ≤ 2 ^ 17 by omega)) (Nat.mul_le_mul_left _ (show _ ≤ 2 ^ 17 by omega))).trans (by omega)) (show _ ≤ S * 88 + 2 ^ 57 by unfold strand; omega)).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
end FlashProve.Compiler.Kits.At
open VerifiableInference FlashProve.Compiler.Star in
noncomputable def FlashProve.Compiler.Kits.Sites.simulatorFrom {Report Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (table : VerifiableInference.Table) : ServiceSimulator (nodes S.node) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  (S.program.simulatorFrom table).extend (same _).remembering
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => Star.At.Chance
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) {limits : Limits K.face.Mode} (run : Run K.face limits)
variable {α : Type} {h : Hash} {once : ℕ} {x : K.Secrets} {bounds sizes moves asks} (good : K.Good bounds sizes moves once asks)
include good
theorem first_le (tied : K.Tied x) (E) : expect (lawOf K.tails) (fun t => Pr ((grown x fun j _ => t j).bind fun w => (each fun j => (sampling w.2.2 j).made.asExperimentStep).bind fun y =>
    later φ run x (fun j _ => t j) (y · |>.2) w [] True) (Keyed.Gives E)) ≤ Pr ((served φ x).experiment run.scheduler run.adversary run.batchCount) E := by
  rw [← prob_quiet tails_quiet]
  refine prob_mono fun h => ?_
  have law : K.masters.run h = (K.tails.run h).bind fun t => (((each fun j => drawList (K.first j).anchor.2.leaves 32).run h).bind fun a => ((each fun _ => drawBytes 32).run h).map fun b j => (a j, b j)).map fun ab j => (t j, ab j) := by
    rw [← each_pair, ← each_pair]; simp only [masters, master, Ride.assoc]; rfl
  have begun' (μ : Fin K.k → Master Tail) := each_map (h := h) (h' := h) (f := fun e => (K.life e).honest.sample) (g := fun e => (K.life e).begin (x e) (μ ∘ K.of e)) (fun e r => (r, ((K.life e).made (x e) (μ ∘ K.of e) r).evaluate h))
    fun e => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
  have last y : (rest φ run y []).run h = ((served φ x).steps run.scheduler (run.adversary default fun e => ((y e).2.2.1.commitment, (y e).2.files)) run.batchCount
      { commitment := default, published := fun e => ((y e).2.2.1.commitment, (y e).2.files) } (φ y)).run h :=
    (World.steps_at ..).trans ((law_of (W' := (served φ x).at h) (W := ((topped c).world _).at h) (fun s => ([], s)) (fun _ => True) (by rfl) (fun s y _ => ⟨_, run_ask .., run_ask ..⟩)
      (fun _ _ _ => ⟨Ride.run_map .., fun _ _ => trivial⟩) (fun _ _ _ _ => ⟨Ride.run_map .., fun _ _ => trivial⟩) _ _ _ _ _ trivial).trans (World.steps_at ..).symm)
  refine le_of_le_of_eq ?_ (congrArg (eventProbability · E) (show (K.masters.bind fun μ => (each fun e => (K.life e).begin (x e) (μ ∘ K.of e)).bind (rest φ run · [])).run h = _ by
    simp only [Ride.run_bind, last]; erw [Ride.run_bind, Ride.run_bind, PMF.bind_bind]
    exact congrArg _ (funext fun μ => by erw [Ride.run_bind, PMF.bind_bind]; exact congrArg _ (funext fun _ => Eq.symm (PMF.pure_bind ..)))))
  simp only [Ride.run_bind, law, begun', event_bind, expect_bind, expect_map, grown_run, draws, RandomizedOracleAlgorithm.run, expect_pure, each_sure, later, closed_run]
  refine expect_mono _ fun t => ?_
  rw [expect_comm]; refine expect_mono _ fun a => ?_
  rw [expect_comm]; refine expect_mono _ fun b => expect_mono _ fun r => ?_
  generalize grown : (fun j => (build x (fun j _ => t j) (K.strings h) a j).evaluate h) = trees
  generalize drawn : (fun j => ((sampling trees j).made.evaluate h).2) = z
  generalize closed : digestBytes ∘ h ∘ sealing x (fun j _ => t j) (K.strings h) trees b z = ρ
  generalize copies : (fun p => (copied x (K.strings h) r ρ p).evaluate h) = d
  unfold ending; split; swap; · exact gives_none
  rename_i kept
  rw [Ride.run_map, event_map']
  refine le_of_eq (congrArg₂ (fun y => eventProbability ((rest φ run y []).run h)) (funext fun e => Prod.ext rfl ?_) (by ext; simp [Keyed.Gives]))
  have one c := (spot.symm.surjective.forall.1 kept.2) (e, c)
  simp only [Equiv.apply_symm_apply, begun, Life.made, evaluate_bind, evaluate_pure] at one ⊢
  have key c := release_eq (h := h) (P := (filled (K.at' (e, c))).salted) (b := b (K.of e c)) (plain good (e, c)).1 (plain good (e, c)).2.1 (K.strings h e)
    (((K.life e).prover c (x e) (t (K.of e c)) (r e).1 (K.strings h e)).salted (Master.onto (t (K.of e c), a (K.of e c), b (K.of e c)) (half c (r e).2)))
    (tree := trees (K.of e c)) (content := content x (fun j _ => t j) (K.strings h) trees z (K.of e c)) (z := digestBytes (z (K.of e c))) (a := attempt x (fun j _ => t j) (K.strings h) z r (e, c)) (copy := (d (e, c)).1.1) (top := (d (e, c)).1.2)
    (y := (proving x (fun j _ => t j) (K.strings h) trees b z r ρ d (e, c)).made.evaluate h) (by simp only [← grown, build, wordOf, strings_eq, ← (tied e c _ _).1, ← (good.same e c).1]; rfl)
    (by unfold Committed.point; rw [← drawn, (good.same e c).2.1, (good.same e c).2.2.1]; exact congrArg digestBytes (Twin2.Seals.digestIn_digestBytes _).symm)
    (by simp only [content, strings_eq, ← (tied e c _ _).2]; rfl) rfl (by simp only [← copies, copied, Life.copied, evaluate_bind, evaluate_pure]; rfl) (by simp only [← copies, copied, Life.copied, evaluate_bind, evaluate_pure])
    (by subst closed; rfl) (one c)
  have id c : (d (e, c)).2 = ((K.at' (e, c)).commitment (ρ (K.of e c))).evaluate h := by simp only [← copies, copied, evaluate_bind, evaluate_pure]
  refine Prod.ext rfl (Prod.ext (Eq.trans ?_ (key false).symm) (Eq.trans ?_ (key true).symm)) <;> simp only [id] <;> subst closed <;> rfl
variable (x) (u : Fin K.k → List Bytes → Tail) (L : Key K.k → Digest) (L' : Key (K.n * 2) → Digest)
theorem middle_none : Pr (middle φ run x u (points L) (tosses L') (more once x u L L')) {none} ≤ ∑ e, lost x u (points L) (tosses L') e +
    ((meets K.n K.k once size + (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k) : ℕ) * (1 / 2 ^ 256) + Star.At.law Star.At.stuck) := by
  obtain ⟨g, meas', small', clash⟩ := roots_apart x u good
  obtain ⟨T, meas, small, same⟩ := Star.At.ruled
  let bad e s := eventProbability (lawOf (K.life e).bare.sample) {o | ¬ ∀ c, ((K.life e).result c (x e) (u (K.of e c) s) s (points L (K.of e c)) (tosses L' e c) o).2}
  have meas₀ e : Measurable fun h => bad e (K.strings h e) := by
    have := FlashProve.Proof.measurable_run {y : List Bytes × _ | ¬ ∀ c, ((K.life e).result c (x e) (u (K.of e c) y.1) y.1 (points L (K.of e c)) (tosses L' e c) y.2).2} ((drawString (K.life e).pieces).asExperimentStep.bind fun s => (K.life e).bare.sample.bind fun o => .done (s, o))
    refine Eq.mp (congrArg _ (funext fun h => ?_)) this
    rw [Ride.run_bind, Ride.run_step, PMF.pure_bind, Ride.run_map, event_map', run_quiet h (fun _ _ => false) _ (good.life e).small.draws.1]; rfl
  refine (MeasureTheory.lintegral_mono (g := fun h => ∑ e, bad e (K.strings h e) + (g h + (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k : ℕ) * (1 / 2 ^ 256) + T.indicator 1 h)) fun h => ?_).trans (by
    rw [MeasureTheory.lintegral_add_left (Finset.measurable_sum _ fun e _ => meas₀ e), MeasureTheory.lintegral_finsetSum _ fun e _ => meas₀ e, MeasureTheory.lintegral_add_left (meas'.add_const _), MeasureTheory.lintegral_add_left meas',
      MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_indicator_one meas, Nat.cast_add (meets ..), add_mul]
    exact add_le_add (Finset.sum_le_sum fun e _ => (Star.At.string_mean ..).le) (add_le_add (add_le_add small' le_rfl) small))
  dsimp only
  by_cases m : h ∈ T; · exact (event_le_one ..).trans (le_add_left (by simp [m]))
  have finds : SearchesFind h := same h m ▸ searchesFind_on h
  have drop : eventProbability (K.draws.run h) {ω | ¬ ∀ p, (result x u (K.strings h) (points L) (tosses L') ω.1 p).2} ≤ ∑ e, bad e (K.strings h e) := by
    refine le_trans (event_mono _ fun ω _ m => ?_) ((MeasureTheory.measure_iUnion_fintype_le _ fun e => {ω | ¬ ∀ c, (result x u (K.strings h) (points L) (tosses L') ω.1 (e, c)).2}).trans (Finset.sum_le_sum fun e _ => ?_))
    · simpa using m
    refine le_of_eq_of_le (event_map' _ Prod.fst {r | ¬ ∀ c, (result x u (K.strings h) (points L) (tosses L') r (e, c)).2}).symm ?_
    simp only [draws, Ride.run_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map, PMF.bind_const, PMF.bind_pure]
    refine one_of e fun o => ?_
    rw [(run_quiet h _ _ (Life.quiet (good.life e)).1).trans (drawn_withSalts ..), event_bind]
    simp only [bad, result, event_eq, expect_map, Set.indicator_apply, Set.mem_ofPred_eq, Function.update_self, Pi.one_apply, expect_const]
    exact expect_mono _ fun _ => by rw [Set.indicator_apply]; exact (ite_congr rfl (fun _ => rfl) fun _ => rfl).le
  replace clash := clash h
  rw [lawOf, run_quiet _ h _ (draws_quiet good)] at clash
  refine le_trans ?_ (add_le_add drop (le_add_right (add_le_add clash (salts_apart (h := h) good))))
  have trees (w : Fin K.k → ℕ → Bytes) := each_map (h := h) (h' := h) (f := fun j => drawList (K.first j).anchor.2.leaves 32) (g := fun j => shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (w j))
    (fun j a => cut (K.lists (tosses L') j) (((K.first j).anchor.2.build fun place => (a place, w j place)).evaluate h)) fun j => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
  simp only [event_eq (K.draws.run h), ← expect_add]
  simp only [middle, draws, Ride.run_bind, event_bind, expect_bind, RandomizedOracleAlgorithm.run, expect_pure, after_run]
  refine expect_mono_support _ fun r own => (expect_mono _ fun ρ => ?_).trans_eq (expect_const ..)
  split <;> rename_i kept; swap
  · exact (event_le_one ..).trans ((expect_const ..).ge.trans (expect_mono _ fun a => (expect_const ..).ge.trans (expect_mono _ fun b => le_add_right (Set.indicator_of_mem (by exact kept) 1).ge)))
  simp only [more, Ride.run_bind, trees, event_bind, expect_bind, expect_map, finish_run, expect_pure]
  refine expect_mono_support _ fun a ha => expect_mono_support _ fun b hb => le_add_left ?_
  by_cases no : (fun j => ((build x u (K.strings h) a j).evaluate h).root).Injective ∧ (fun p : Fin K.n × Bool => (((K.life p.1).copied p.2 (x p.1) (r p.1) (K.strings h p.1)).evaluate h).2).Injective
  swap; · exact le_add_right (le_trans (event_le_one ..) (Set.indicator_of_mem (by exact no) 1).ge)
  by_cases apart : (fun p : Fin K.n × Bool => half p.2 (r p.1).2 (1, 1, 0)).Injective ∧ (a · 0).Injective ∧ b.Injective
  swap; · exact le_add_left (le_trans (event_le_one ..) (Set.indicator_of_mem (by exact apart) 1).ge)
  have fit (p : Fin K.n × Bool) := (good.labels p.1 p.2 _ false (K.life p.1).bare.first).1
  have play e c := let y := (K.life e).held c (x e) (u (K.of e c) (K.strings h e)) (r e).1 (K.strings h e) ⟨default, points L (K.of e c), tosses L' e c⟩
    (play_salted (tosses L' e c) (given := [y.anchor, y.sealed]) rfl (y.attempts false).2 (half c (r e).2 ⟨2, ·⟩) [] (sent := []) rfl).1
  have opened e c := (((good.life e).opened c _ _ _ _ ⟨default, _, _⟩).2 (kept (e, c))).2
  rw [if_pos, packed, if_pos]
  · exact event_none fun _ m => let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ nofun
  · refine spot.symm.surjective.forall.2 fun ⟨e, c⟩ => lay_some finds _ _ _ _ fun bits m => ?_
    rw [Equiv.apply_symm_apply] at m
    exact (opened e c).2 _ (play e c ▸ (steps_facts _ [] [] [] 0 rfl).2 bits m :)
  refine ⟨fun i j e => no.1 (List.append_inj (chainInput_inj length_zeros length_zeros (fit _).2.1 (fit _).2.1 e).2.2 ((TreeShape.length_root ..).trans (TreeShape.length_root ..).symm)).1, fun p q e => no.2 ?_,
    fun i j e => apart.2.2 (seal_inj e ((length_of_drawBytes (mem_each hb i)).trans (length_of_drawBytes (mem_each hb j)).symm)), fun e c => (steps_toil _ [] [] [] 0 rfl).le.trans ((congrArg toil (play e c)).trans_le (opened e c).1)⟩
  replace e := (chainInput_inj length_zeros length_zeros (fit _).1 (fit _).1 e).2.2
  simp only [told, head, copied, Life.copied, evaluate_bind, evaluate_pure, ← List.append_assoc] at e ⊢
  exact (List.append_inj' e ((length_digestBytes _).trans (length_digestBytes _).symm)).2
end FlashProve.Compiler.Kits.At
end
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => Star.At.Chance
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
include good
theorem mean_lost (may : ∀ e, (K.life e).May (x e)) (π : _ → _ → Fin K.k → List Bytes → Equiv.Perm Tail) (e) :
    expect (K.fixed moves) (fun w => lost x (fun j s => π w.1 w.2.1 j s (w.2.2 j)) (points w.1) (tosses w.2.1) e) ≤ 2 * (bounds e).abort := by
  refine (expect_comm ..).trans_le ((Star.At.string_mean ..).symm.trans_le ((MeasureTheory.lintegral_mono fun h => ?_).trans_eq ((MeasureTheory.lintegral_const _).trans ((congrArg _ MeasureTheory.measure_univ).trans (mul_one _)))))
  rw [Twin2.Proof.evaluate_drawString]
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
    Pr (middle φ run x u (points L) (tosses L') (more once x u L L')) E ≤ Pr (middle φ run x u (points L) (tosses L') (more once y v L L')) E + K.k * treeError once (𝐐 + K.n * 2 * once + K.k * once + size) := by
  have long x u S j : Salted (0, (K.first j).anchor.2, fun place => ([], wordOf x u S j place)) := ((good.life _).long _ _ _ (K.life _).any.1.1 _ ⟨default, default, default⟩).1
  have k : Under 𝐐 (K.k * treeError once (𝐐 + K.n * 2 * once + K.k * once + size)) (more once x u L L') (more once y v L L') := by
    let tree x u j (told : K.Told) := shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (wordOf x u (told · |>.1) j)
    let next (told : K.Told) trees := (each fun _ => drawBytes 32).bind fun b => finish once y v L L' trees b (flat fun j => [(sealing y v (told · |>.1) trees b (points L) j, digestIn ((told (K.maker j).1).2 (K.maker j).2).1 2)]) told
    rw [show more once x u L L' = fun z => (each (tree x u · (id z))).bind (next z) from funext fun told => more_eq (y := y) (v := v) told fun _ => funext fun _ => (same ..).2 _, show more once y v L L' = fun z => (each (tree y v · (id z))).bind (next z) from rfl]
    intro W V
    refine Star.At.Under.then (k := next) (q := 𝐐) (c := K.n * 2 * once) (a := fun z => each (tree x u · z)) (b := fun z => each (tree y v · z)) (Star.At.Under.each (c := once) (a := tree x u) (b := tree y v) (fun j => ?_) fun j _ => ⟨qb_mono _ (shown_asks good ..) (Nat.zero_add _).le, qb_mono _ (shown_asks good ..) (Nat.zero_add _).le⟩) id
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
    Pr ((served φ x).experiment run.scheduler run.adversary run.batchCount) E +
    (K.k * 3 * (3 * 𝐐 + K.k * 3 + 2 * size) + N * (3 * 𝐐 + N + 2 * size) + K.k * (𝐐 + K.k) + early K.n K.k once size : ℕ) * (1 / 2 ^ 256) := by
  simp only [fixed, expect_bind, expect_map, fun L => expect_comm (labLaw (box (K.n * 2) moves)) (lawOf K.tails) L]
  rw [expect_comm]
  refine (expect_more fun t _ => ?_).trans (add_le_add (first_le φ run good tied E) le_rfl)
  refine ((expect_more fun L _ => ((expect_more fun L' _ => (middle_le run x _ L L' good tame E).trans_eq (add_assoc ..)).trans (add_le_add (proved_le run x _ L good tame E) le_rfl)).trans_eq (add_assoc ..)).trans
    (add_le_add (pointed_le run x _ good tame E) le_rfl)).trans_eq ?_
  unfold early; push_cast; ring
end FlashProve.Compiler.Kits.At
end
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => Star.At.Chance
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {bounds : Fin K.n → HidingBounds}
variable (K bounds) in
def error (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := let Q := total K once (turn sizes once asks) b q; let N := K.n * 2 * (2 * moves + 1)
  K.hopError bounds sizes moves once asks b (q + (K.k * (0 + once) + (K.k * 0 + K.n * 2 * once)) + size) + (8 * (b + 1) + 4) * ∑ e, (bounds e).abort + (K.k * treeError once (Q + K.n * 2 * once + K.k * once + size) +
    2 * ((K.k * 3 * (3 * Q + K.k * 3 + 2 * size) + N * (3 * Q + N + 2 * size) + K.k * (Q + K.k) + early K.n K.k once size : ℕ) * (1 / 2 ^ 256) +
      ((meets K.n K.k once size + (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k) : ℕ) * (1 / 2 ^ 256) + Star.At.law Star.At.stuck)))
theorem below {sizes moves once asks} (good : K.Good bounds sizes moves once asks) {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) {b} (most : ∀ e, (K.life e).batches ≤ b) (q p) :
    Below (K.service x).world (K.program.world (leakOfAll fun e => (K.life e).node.tells (x e))) (Limits.all (fun e => (K.life e).node.takes) b q p) (error K bounds sizes moves once asks b q) := by
  have first := same_start (plainly (K.service x)) (a := (K.service x).start) (b := (served (real x) x).start) (fun h => (Ride.run_bind ..).trans ((congrArg _ (funext fun μ => (Ride.run_bind ..).trans
    ((congrArg (PMF.bind · _) (each_map (h := h) _ fun _ => Ride.run_map ..)).trans ((PMF.bind_map ..).trans (Ride.run_bind ..).symm)))).trans (Ride.run_bind ..).symm)) (Limits.all (fun e => (K.life e).node.takes) b q p)
  have last := same_start (feigning x) (a := (served (feigned x) K.blank).start) (b := K.program.begin _) (fun h => Eq.symm ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans ((congrArg _ (funext fun μ =>
    (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_map (h := h) _ fun _ => Ride.run_map ..)).trans ((PMF.bind_map ..).trans (Ride.run_bind ..).symm))))).trans (Ride.run_bind ..).symm))))
    (Limits.all (fun e => (K.life e).node.takes) b q p)
  refine fun run E => (first run E).trans ((add_zero _).trans_le (le_trans ?_ (add_le_add (show Pr ((served (feigned x) K.blank).experiment run.scheduler run.adversary run.batchCount) E ≤ _ from (last run E).trans_eq (add_zero _)) le_rfl)))
  choose π turns using matched
  let μ := K.fixed moves
  let mid {c} (φ : _ → Layer.State c) x u y v (w : _ × _ × (Fin K.k → Tail)) := Pr (middle φ run x u (points w.1) (tosses w.2.1) (more once y v w.1 w.2.1))
  let t (w : (Key K.k → Digest) × (Key (K.n * 2) → Digest) × (Fin K.k → Tail)) j (_ : List Bytes) := w.2.2 j
  let t' (w : (Key K.k → Digest) × (Key (K.n * 2) → Digest) × (Fin K.k → Tail)) j s := π (tosses w.2.1) (points w.1) j s (w.2.2 j)
  have sum {f : Fin K.n → _ → ℝ≥0∞} (le : ∀ e, expect μ (f e) ≤ 2 * (bounds e).abort) : expect μ (fun w => ∑ e, f e w) ≤ 2 * ∑ e, (bounds e).abort := by
    simp only [expect, Finset.mul_sum] at le ⊢
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]; exact Finset.sum_le_sum fun e _ => le e
  have drops := sum (mean_lost good (fun e => .inl (valid e)) fun _ _ _ _ => 1)
  have drops' := sum (mean_lost good (x := K.blank) (fun e => .inr rfl) fun L L' => π (tosses L') (points L))
  have turned : expect μ (fun w => mid (feigned x) K.blank (t' w) K.blank (t' w) w (Keyed.Gives E)) = expect μ fun w => mid (feigned x) K.blank (t w) K.blank (t w) w (Keyed.Gives E) := by
    simp only [μ, mid, fixed, expect_bind, expect_map, ← prob_quiet tails_quiet]
    refine expect_congr _ fun L => expect_congr _ fun L' => MeasureTheory.lintegral_congr fun h => ?_
    rw [Ride.run_bind, Ride.run_bind, event_bind, event_bind, ← tails_turned (fun j => π (tosses L') (points L) j (K.strings h (K.maker j).1)) fun a => eventProbability ((middle _ _ _ (t (L, L', a)) ..).run h) _]
    exact expect_congr _ fun a => congrArg (eventProbability · _) (middle_congr run good fun e c => by simp only [t, t', strings_eq, (turns _ _ e c).1])
  refine (flip (μ := μ) (fun w => (add_comm ..).trans (prob_compl ..)) (prob_compl ..) (served_ge run good (tame_real good x) tied Eᶜ)).trans ?_
  have one w := (show mid (real x) x (t w) x (t w) w (Keyed.Gives Eᶜ)ᶜ ≤ _ from (prob_mono fun h => event_mono (F := Keyed.Gives E ∪ {none}) _ fun o _ m => by cases o <;> simp_all [Keyed.Gives]).trans (prob_union ..)).trans (add_le_add
    ((tree_step run good (tame_real good x) (y := K.blank) (v := t' w) (fun S j => by
      have k := (turns (tosses w.2.1) (points w.1) (K.maker j).1 (K.maker j).2).2 (S (K.maker j).1) (w.2.2 j); rw [good.makes] at k
      exact ⟨k.1, fun _ => congrArg _ k.2⟩) _).trans (add_le_add ((hop good valid (tails' := t' w) (fun e c s => ((turns _ _ e c).2 s _).imp_left fun k => funext fun place => ite_congr rfl (fun m => k place (by
        obtain ⟨l, m, n⟩ := List.mem_flatten.1 m; exact List.mem_flatten.2 ⟨l, List.mem_flatMap.2 ⟨(e, c), by cases c <;> simp, by rwa [if_pos rfl]⟩, n⟩)) fun _ => rfl) (more_asks _ _ _ _ good) most run E).trans
      (add_le_add (add_le_add le_rfl (middle_none _ run _ good ..)) le_rfl)) le_rfl)) (middle_none _ run _ good ..))
  have expect_const_mul (a : ℝ≥0∞) f : expect μ (fun w => a * f w) = a * expect μ f := by simp only [expect, mul_left_comm _ a, ENNReal.tsum_mul_left]
  refine (add_le_add (expect_mono _ one) le_rfl).trans ?_
  simp only [expect_add, expect_const, Finset.sum_add_distrib, mul_add (2 * _ : ℝ≥0∞) (∑ _, _), expect_const_mul]
  erw [turned]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (served_ge run good (tame_feigned good x) good.tied E) (add_le_add drops' le_rfl)) (add_le_add le_rfl (add_le_add (mul_le_mul_right drops _) (mul_le_mul_right drops' _)))) le_rfl)
    (add_le_add drops le_rfl)) le_rfl).trans_eq ?_
  simp only [error, Limits.all]; ring
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
/-- **Zero knowledge of copies on common masters**, for up to 2^16 copies of up to 2^15 batches each. -/
theorem hides [Lifetime] {w} (good : K.Good bounds ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) (few : K.n ≤ 2 ^ 16) (short : size ≤ 2 ^ 32) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (K.life e).batches ≤ 2 ^ 15)
    {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) (p) :
    Below (K.service x).world (K.program.world (leakOfAll fun e => (K.life e).node.tells (x e))) (Limits.all (fun e => (K.life e).node.takes) Lifetime.turns (2 ^ 64) p) (K.n * Lifetime.turns / 2 ^ 157 + 2 * Star.At.law Star.At.stuck) := fun run E => by
  refine (below good valid tied matched (fun e => (small e).2.2.trans Lifetime.le) _ p run E).trans (add_le_add le_rfl ?_)
  have k : K.k ≤ K.n * 2 := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective (g := fun u : _ × _ => K.of u.1 u.2) good.makes)
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {f : Fin K.n → ℝ≥0∞} {c : ℝ≥0∞} (u : ∀ i, f i ≤ c) : ∑ i, f i ≤ K.n * c := (Finset.sum_le_card_nsmul _ _ _ fun i _ => u i).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have two {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  have := Lifetime.least
  have most : total K (2 ^ 48) (turn ⟨w, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 48) (2 ^ 53)) Lifetime.turns (2 ^ 64) ≤ Lifetime.turns * 2 ^ 55 := by simp only [total, turn]; omega
  unfold error; generalize total .. = Q at most
  have last {a b c d e f g : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ Lifetime.turns / 2 ^ 157) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + g))) ≤ K.n * Lifetime.turns / 2 ^ 157 + 2 * g :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add ((mul_le_mul_right u K.n).trans_eq (mul_div_assoc ..).symm) le_rfl)
  refine (add_le_add (add_le_add (sum (c := 57 * Lifetime.turns / 2 ^ 163) fun e => ?_) (mul_le_mul_right (sum fun e => (small e).1) _)) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (Lifetime.turns / 2 ^ 182 : ℝ≥0∞)) ?_) (mul_le_mul_right (add_le_add
    (cast (c := Lifetime.turns * 2 ^ 90) ((add_le_add (add_le_add (add_le_add (two (c := 6) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega)) (two (c := 2 ^ 29) (d := Lifetime.turns * 2 ^ 57) (by omega) (by omega))) (two (d := Lifetime.turns * 2 ^ 56) k (by omega)))
      (early_le k short)).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (cast (c := 26 * 2 ^ 112) ((add_le_add (meets_le k few short) (add_le_add (add_le_add (two (d := 2 ^ 17) le_rfl (by omega)) (two (d := 2 ^ 17) k (by omega)))
      (two (d := 2 ^ 17) k (by omega)))).trans (by omega))) le_rfl)) 2))).trans (last ?_)
  all_goals
  try simp only [turn, treeError, hidingErrorWithLinks, Compiler.hidingError, none ((min_le_right _ _).trans (good.life _).plain.2.2.1), none le_rfl, mul_zero, add_zero, zero_add]
  try grw [(small e).1, (small e).2.1, (small e).2.2]
  try grw [most]
  try grw [short]
  try grw [k, few]
  over_turns
end FlashProve.Compiler.Kits.At
end
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.At
variable [Star.At.Given]
open VerifiableInference Ride Star Function Counted
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type}
namespace Sites
export Kits.Sites (service into turns program simulator Lives drawn stepAt part_all drawn_ahead quiet service_asks program_asks)
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail)
variable (x : ∀ i, (S.node i).Secrets) (y : S.Secrets)
variable {S x y} (L : S.Lives x y) {limits : Limits (nodes S.node).Mode}
include L
theorem feigned_below : let told := leakOfAll fun e => (S.life e).node.tells (y e); let c := S.toKits.program.layer told
    Below ((S.turns.on c).world (S.turns.begin c (S.toKits.program.begin told))) (S.program.world (leakOfAll fun i => (S.node i).tells (x i))) limits 0 := .of_along fun h => by
  generalize e : S.toKits.program = Y
  have told σ (b : VerifiableInference.Batch _) m (u : S.turns.pass σ b.mode = .inl m) : leakOfAll (fun e => (S.life e).node.tells (y e)) ⟨m, b.members⟩ = leakOfAll (fun i => (S.node i).tells (x i)) b := by
    obtain ⟨⟨i, v⟩, l⟩ := b
    simp only [turns] at u; split at u; swap; · cases u
    obtain _ | v := v <;> cases u
    generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
    exact congrArg (Prod.map some some) (((L.each e).2.1 v).2 l).symm
  unfold program; rw [e]
  refine ⟨fun _ _ _ σ σ' => σ'.1 = (σ.1, σ.2.1) ∧ σ'.2.length = σ.1.2.2.length ∧ σ.2.2.length = σ.1.2.2.count true ∧ ∀ t, ∀ i ∈ placed σ.1.2.2 t, σ.2.2[i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ ⟨_, l⟩ z ⟨rfl, r⟩
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl, r⟩
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ b - ⟨rfl, u, v, w⟩
    have step (p : Bool) (a) : let l₁ := if p then l ++ [a] else l; (l' ++ [a]).length = (σ.2.2 ++ [p]).length ∧ l₁.length = (σ.2.2 ++ [p]).count true ∧ ∀ t, ∀ i ∈ placed (σ.2.2 ++ [p]) t, l₁[i]? = (l' ++ [a])[t]? := by
      dsimp only at u v w ⊢
      refine ⟨by simp [u], by cases p <;> simp [v], fun t i m => ?_⟩
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
      by_cases lt : t < σ.2.2.length
      · rw [List.getElem?_append_left lt] at c
        rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← w t _ (if_pos c)]
        split; exacts [List.getElem?_append_left (v ▸ count_less c), rfl]
      obtain rfl : t = σ.2.2.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
      obtain rfl : p = true := by simpa using c
      rw [List.take_left' rfl, ← v, ← u]; simp
    have n : (S.turns.next σ b.mode).2.2 = σ.2.2 ++ [(S.turns.pass σ b.mode).isLeft] := rfl
    have t := told σ b
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert n t; cases S.turns.pass σ b.mode <;> intro n t
    · simp only [Sum.elim_inl, t _ rfl, Ride.run_map, PMF.map_comp]
      exact .maps fun z _ => ⟨rfl, rfl, n ▸ step true _⟩
    · refine .pure ⟨Prod.ext rfl (Prod.ext rfl ?_), rfl, n ▸ step false _⟩
      dsimp only; conv_lhs => rw [← List.zipIdx_map_fst 0 b.corrupted, List.map_map]
      rfl
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ t a ⟨rfl, u, v, w⟩
    have k : ∀ i ∈ S.turns.place σ t, l[i]? = l'[t]? := w t
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert k; cases S.turns.place σ t <;> intro k
    · cases l'[t]? <;> exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, k _ rfl]
    cases l'[t]?; · exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl, u, v, w⟩
  refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩)
theorem real_below : let c := plainly (S.toKits.service y); Below (S.service x).world ((S.turns.on c).world (S.turns.begin c (S.toKits.service y).start)) limits 0 := fun run E => prob_le fun h => Lift.event (E := E) <| by
  let D := (each fun e => (S.life e).honest.sample).run h
  let kept μ (f : ∀ e, _) e := ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h
  let pub μ f e := ((kept μ f e).2.1.commitment, (kept μ f e).files)
  let σ₀ μ f : (S.service x).State := (fun i => ([], none, S.write i μ (drawn L (S.find i 0) f).1, []), [])
  let rest (s : Service (nodes S.node)) μ f := s.world.steps run.scheduler (run.adversary default fun i => pub μ f (S.find i 0)) run.batchCount { commitment := default, published := fun i => pub μ f (S.find i 0) }
  have zero i := L.counts i 0 (Nat.zero_le _)
  refine .of (a' := (S.masters.run h).bind fun μ => D.bind fun f => (rest { S.service x with batch := stepAt L f } μ f (σ₀ μ f)).run h) ?_
    (b' := (S.masters.run h).bind fun μ => D.bind fun f => (((S.turns.on (plainly (S.toKits.service y))).world (S.turns.begin _ (S.toKits.service y).start)).steps run.scheduler (run.adversary default fun i => pub μ f (S.find i 0)) run.batchCount
      { commitment := default, published := fun i => pub μ f (S.find i 0) } ((pub μ f, fun _ => [], []), fun e => (kept μ f e, [], none, f e, []), [])).run h) ?_ (.both fun μ _ => .both fun f _ => ?_)
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    let one i (e : {e // S.site e = i}) r : _ × _ × ((S.node i).service (x i)).State := let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, [], none, S.write i μ (e.2 ▸ L.first e r), [])
    rw [each_map (h := h) (f := fun i => (S.life (S.find i 0)).honest.sample) (fun i => one i (S.find i 0)) fun i => ?_, ← each_sub (fun e => (S.life e).honest.sample) _ fun i j e => (S.find i 0).2.symm.trans ((congrArg S.site e).trans (S.find j 0).2)]
    · conv_rhs => rw [show D = _ from (each_mix _ fun e => S.number e ≤ 0).symm]
      simp only [PMF.bind_map, PMF.bind_bind, comp_def]
      refine congrArg _ (funext fun g => (drawn_ahead L h _ _ _ _ _ g).trans (congrArg _ (funext fun f => ?_)))
      have u i : mix (fun e => S.number e ≤ 0) g f (S.find i 0) = g (S.find i 0) := if_pos (zero i).le
      have v i : (drawn L (S.find i 0) (mix (fun e => S.number e ≤ 0) g f)).1 = (S.find i 0).2 ▸ L.first _ (g (S.find i 0)) := by
        rw [← u]; generalize S.find i 0 = e; obtain ⟨e, rfl⟩ := e; rfl
      simp only [rest, pub, kept, σ₀, u, v]; rfl
    have := zero i
    generalize S.find i 0 = e at this ⊢; obtain ⟨e, rfl⟩ := e
    simp only [outset]; rw [Ride.run_bind, ((L.each e).2.2 h).1.1, PMF.bind_map]
    exact congrArg _ (funext fun r => (step_map ..).trans (by rw [((((L.each e).2.2 h).2 μ r).1 this).1]; rfl))
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    refine (congrArg (PMF.bind · _) (each_map (h := h) (f := fun e => (S.life e).honest.sample) (fun e r => let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, k, [], none, r, [])) fun e => ?_)).trans (PMF.bind_map ..)
    exact (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun r => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (step_map ..))))
  simp only [rest, World.steps_at]
  let since (l : List Served) := (l.reverse.takeWhile (· ≠ .link)).count .batch
  let R (σ : (S.service x).State) (σ' : S.turns.State × (S.toKits.service y).State) : Prop := ∃ T : List (Option _), σ'.1 = (pub μ f, fun i => (σ.1 i).1, T.map (·.isSome)) ∧ Answers σ.2 (fun i => (σ.1 i).1) (fun i => (σ.1 i).2.2.2) T ∧
    Answers σ'.2.2 (fun e => (σ'.2.1 e).2.1) (fun e => (σ'.2.1 e).2.2.2.2) (T.filter (·.isSome)) ∧
    (∀ i, let s := σ.1 i; let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((σ₀ μ f).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (drawn L (S.find i k) f).2)) ∧
    ∀ e, let s := σ'.2.1 e; let t := (σ.1 (S.site e)).1; (s.1 = kept μ f e ∧ s.2.2.2.1 = f e) ∧ (S.number e = t.count .link → since s.2.1 = since t) ∧ (t.count .link < S.number e → s.2.1 = [])
  refine Along.steps (ok := fun _ => True) (W := ({ S.service x with batch := stepAt L f } : Service _).world.at h) (W' := ((S.turns.on (plainly (S.toKits.service y))).world (S.turns.begin _ (S.toKits.service y).start)).at h) (R := fun _ _ _ => R) ⟨fun _ => rfl, fun _ _ _ _ _ _ r => .pure ⟨rfl, r⟩, ?_, ?_⟩ (fun _ _ _ => trivial) _ _ _ _ _ _ _ _ _ (run.bounded ..)
    ⟨[], rfl, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, fun _ => ⟨Nat.zero_le _, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩; swap
  · rintro _ _ _ σ ⟨_, τ⟩ t ⟨⟩ ⟨T, rfl, a, b, r⟩
    refine .of (congrArg (RandomizedOracleAlgorithm.run h) (part_all (s := fun i => (S.node i).service (x i)) (T := fun _ σ => σ.1) (a := fun _ σ => σ.2.2.2) (fun _ _ _ => Node.part_eq ..) σ t)) (b' := PMF.pure (T[t]?.join, _, τ)) ?_ (.pure ⟨a.2 t, T, rfl, a, b, r⟩)
    rw [← placed_at]
    show RandomizedOracleAlgorithm.run h ((placed (T.map (·.isSome)) t).elim _ _) = _
    cases placed _ t; · rfl
    exact (congrArg (fun a : RA _ => (a.bind _).run h) (part_all (s := fun e => (S.life e).service (y e) (S.life e).any) (T := fun _ σ => σ.2.1) (a := fun _ σ => σ.2.2.2.2) (fun _ _ _ => by simp only [Life.service, Node.part_eq]; rfl) τ _)).trans (congrArg (PMF.pure <| Prod.mk · _) (b.2 _))
  rintro _ _ _ ⟨σ, who⟩ ⟨_, τ, who'⟩ ⟨⟨i, m⟩, l⟩ - ⟨T, rfl, a, b, c, d⟩
  dsimp only at a b c d
  have turns (z : ((S.node i).service (x i)).State) : update (fun i => (σ i).1) i z.1 = fun j => (update σ i z j).1 := funext fun j => (apply_update (fun _ s => s.1) σ i z j).symm
  have push {s o} (z : ((S.node i).service (x i)).State) (u v w) : Answers _ (fun j => (update σ i z j).1) (fun j => (update σ i z j).2.2.2) _ :=
    a.push (i := i) (s := s) (o := o) u (by simp only [update_self]; exact ⟨v, w⟩) fun j ne => by simp only [update_of_ne ne, and_self]
  have shown (p : (nodes S.node).Package) : ((l.zipIdx.filter (·.1.2)).map fun z => (z.1.1, p)) = (VerifiableInference.Batch.corrupted ⟨(⟨i, m⟩ : (nodes S.node).Mode), l⟩).map (·, p) := by rw [Ride.corrupted_eq _ fun _ => p, List.map_map, List.map_map]; rfl
  have site {z} (new) (j) := keep (σ := σ) (i := i) (z := z) (Q := fun i s => let k := s.1.count .link; k ≤ (S.node i).budget.links ∧ s.2.2.1 = ((σ₀ μ f).1 i).2.2.1 ∧ s.2.1 = if k = 0 then none else some (k, (drawn L (S.find i k) f).2)) (c j) fun _ => new
  have copy {z} e := keep (σ := σ) (i := i) (z := z) (Q := fun _ z => ((τ e).1 = kept μ f e ∧ (τ e).2.2.2.1 = f e) ∧ (S.number e = z.1.count .link → since (τ e).2.1 = since z.1) ∧ (z.1.count .link < S.number e → (τ e).2.1 = [])) (d e)
  simp only [World.at, Service.world, Layer.world, Wrap.on, Sites.turns, stepAt, turnAt, bind, pure]
  by_cases yes : (S.node i).budget.Allows (σ i).1 m <;> simp only [yes, if_true, if_false]; swap
  · refine .pure ⟨congrArg (_, _, ·) (shown _), T ++ [none], Prod.ext rfl (Prod.ext (turns (_, (σ i).2)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl (List.append_nil _).symm, by simpa using b, site (by simpa using c i), fun e => ?_⟩
    exact copy e (by simp [since])
  obtain _ | m := m <;> simp only [Option.elim]
  · have n := L.counts i _ yes
    refine .of ((Ride.run_map ..).trans ((congrArg _ ((Ride.run_map ..).trans ((congrArg _ (step_map ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..))) rfl
      (.pure ⟨Prod.ext rfl (Prod.ext (congrArg (some <| Sum.inr ·) ?_) (shown _)), T ++ [none], Prod.ext rfl (Prod.ext (turns (_, _, (σ i).2.2)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl (List.append_nil _).symm, by simpa using b,
        site (by simpa using ⟨yes, (c i).2.1⟩), fun e => ?_⟩)
    · rw [(c i).2.1]; simp only [σ₀]
      generalize (drawn L (S.find i 0) f).1 = ρ; generalize S.find i _ = e at n ⊢; obtain ⟨e, rfl⟩ := e
      rw [show _ + 1 = _ from n.symm]; exact ((((L.each e).2.2 h).2 μ (f e)).2 (n ▸ Nat.succ_ne_zero _) ρ).1
    exact copy e fun k => ⟨k.1, fun u => by rw [k.2.2 (by simp at u; omega)]; simp [since], fun u => k.2.2 (by simp at u; omega)⟩
  have n := L.counts i _ (c i).1; obtain ⟨few, ρ, now⟩ := c i
  generalize found : S.find i _ = e at n now ⊢; obtain ⟨e, rfl⟩ := e
  obtain ⟨⟨u, v⟩, w, -⟩ := d e
  have same : (once _ (x _) (σ _).2.1 (σ _).2.2.1 m (l.map (·.1))).run h = ((S.life e).once (y e) ((τ e).2.2.2.1, (τ e).1) (S.mode e m) (l.map (·.1))).run h := by
    have k := ((L.each e).2.2 h).2 μ (f e)
    rw [u, v, ρ, now, ← n]; simp only [σ₀]; split; swap; · exact (k.2 ‹_› _).2 ..
    rw [show S.find _ 0 = ⟨e, rfl⟩ by rw [← found, ← n]; congr 1; exact Eq.symm ‹_›]; exact (k.1 ‹_›).2 ..
  simp only [Sum.elim_inl, plainly, Service.world, Kits.service, together, Service.all, into, bind, pure]
  rw [Life.turn_eq _ _ _ _ _ _ ((w n).trans_lt (lt_of_lt_of_eq yes (L.each e).1.symm))]
  simp only [Ride.run_map, PMF.map_comp, same]; erw [Ride.run_map, PMF.map_comp]
  refine .maps fun z _ => ⟨rfl, T ++ [some z.2.2], Prod.ext rfl (Prod.ext (turns (_, _, _, _)) (Eq.symm (by exact List.map_append))), push _ (by simp) rfl rfl, ?_, site (by simpa using c _), fun e' => ?_⟩
  · rw [List.filter_append]
    exact b.push (i := e) (s := .batch) (o := some z.2.2) (by simp) (by simp) fun j ne => by simp only [comp_apply, update_of_ne ne, and_self]
  by_cases o : e' = e
  · subst o; simp only [comp_apply, update_self]
    exact ⟨⟨u, v⟩, fun _ => by simpa [since] using w n, fun k => absurd k (by simp [n])⟩
  simp only [comp_apply, update_of_ne o]
  by_cases s : S.site e' = S.site e; swap; · rw [update_of_ne s]; exact d e'
  have k := d e'; have one := L.only e'
  generalize S.site e' = j at s k one; subst s; rw [update_self]
  exact ⟨k.1, fun q => absurd (one.symm.trans (by rw [q]; simp [found])) o, by simpa using k.2.2⟩
variable {b q p ε} (near : Below (S.toKits.service y).world (S.toKits.program.world (leakOfAll fun e => (S.life e).node.tells (y e))) (Limits.all (fun e => (S.life e).node.takes) b q p) ε)
include near
/-- **The services with links hide as their copies do.** -/
theorem hides : (S.service x).world.SimulatedAt (S.simulatorFrom table) (leakOfAll fun i => (S.node i).leak (x i)) (Limits.all (fun i => (S.node i).takes) b q p) ε := by
  rw [show (leakOfAll fun i => (S.node i).leak (x i)) = fun b => PMF.pure (leakOfAll (fun i => (S.node i).tells (x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  have := ((real_below L).trans (Star.At.Wrap.near (w := S.turns) (c := plainly (S.toKits.service y)) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => ?_) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L)
  · rw [zero_add, add_zero] at this; exact remembered fun run => Star.At.Program.lazy _ _ run ▸ this.near run
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _; cases (S.turns.pass σ m).isLeft <;> simp
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
  simp only [turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
end Sites
end FlashProve.Compiler.Kits.At
end
