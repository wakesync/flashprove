-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainEnds.lean: the service lies above the world of first attempts, and the world at fixed coins seldom fails. After KL/KitsEnds. -/
import KL.AgainStep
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
local notation "DA" => DeterministicOracleAlgorithm
open HashCore.Hide.Twin2.Addr (labLaw)
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
open Again (Plan)
open Again.Plan (tried under)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {D : Plan K} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (f : D.Files → X) {limits : Limits K.face.Mode} (run : Run (K.face.also X) limits)
variable {α : Type} {h : Hash} {once : ℕ} {x : K.Secrets} {bounds sizes moves asks} (fine : D.Good bounds sizes moves once asks)
theorem play_more {τ given} (s : Strategy ℕ α) : ∀ moves sent, moves <+: (s.play τ given moves sent).moves := by
  induction s with
  | done => exact fun _ _ => List.prefix_rfl
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ => (List.prefix_append ..).trans (ih ..)
  | work _ _ ih | coins _ _ ih | draw _ _ ih => exact fun _ _ => (List.prefix_append ..).trans (ih ..)
theorem begins_so {τ given names places found name shape rest} {s : Strategy ℕ α} (e : (s.play τ given [] []).moves = .answer names places false found :: .oracle name shape :: rest) :
    ∃ leaves next, s = .answer names places false (.oracle name shape leaves next) := by
  have k {s : Strategy ℕ α} {moves sent l} (e : (s.play τ given moves sent).moves = l) : moves <+: l := e ▸ play_more ..
  cases s; · cases e
  all_goals cases (List.cons_prefix_cons.1 (k e)).1
  rename_i s; cases s; · cases e
  all_goals cases (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 (k (moves := [_, _]) e)).2).1
  exact ⟨_, _, rfl⟩
theorem grafts (r : D.Own) (p : D.Tie) {i} : half p.2 (tried r p).2 (1, i) = half p.2 (r p.1.1 0).2 (1, i) ∧ half p.2 (tried r p).2 (2, i) = half p.2 (r p.1.1 p.1.2).2 (2, i) := by cases p.2 <;> simp [half, KL.upper, tried, Plan.join, Again.grafted]
theorem own_run : D.own.run h = ((each fun e => (K.life e).honest.sample).run h).bind fun a => ((each fun e => each fun _ : Fin (D.tries e) => (K.life e).honest.sample).run h).map fun b e => Fin.cons (a e) (b e) := by
  refine (each_map (h := h) (f := fun e => (K.life e).honest.sample.bind fun a => (each fun _ : Fin (D.tries e) => (K.life e).honest.sample).bind fun b => .done (a, b)) (fun _ y => Fin.cons y.1 y.2) fun e => ?_).trans ?_
  · simp only [run_each, Ride.run_bind h _ (K.life e).honest.sample, Ride.run_map, PMF.map_bind, PMF.map_comp]; rfl
  rw [each_pair, PMF.map_bind]; simp only [PMF.map_comp]; rfl
theorem rest_eq (a y z) : let p := (fun e => ((y e).2.2.1.commitment, (y e).2.files), z); (((Joint.also c X).world a).steps run.scheduler (run.adversary default p) run.batchCount { commitment := default, published := p } (φ y)).run h =
    ((rest φ (Sealed.given run z) y []).run h).map (Sealed.beside z) :=
  let W := (c.world (.done (default, default, φ y))).at h
  (World.steps_at ..).trans ((Sealed.steps (W := W) (W' := ((Joint.also c X).world a).at h) id rfl (fun _ _ => (PMF.map_id _).symm) (fun _ _ => (PMF.map_id _).symm) (fun _ _ _ => (PMF.map_id _).symm) _ z _ _ { commitment := _, published := _ } (φ y)).trans
    (congrArg _ (Eq.symm ((World.steps_at ..).trans (law_of (W' := W) (W := ((topped c).world _).at h) (fun s => ([], s)) (fun _ => True) (by rfl) (fun s y _ => ⟨_, run_ask .., run_ask ..⟩)
      (fun _ _ _ => ⟨Ride.run_map .., fun _ _ => trivial⟩) (fun _ _ _ _ => ⟨Ride.run_map .., fun _ _ => trivial⟩) _ _ _ _ _ trivial)))))
def Spread (ω : D.Own × (Fin K.k → ℕ → Bytes) × (Fin K.k → Bytes)) : Prop := let salt i (p : D.Tie) := half p.2 (ω.1 p.1.1 p.1.2).2 i; (salt (1, 1, 0)).Injective ∧ (salt (2, 0, 0)).Injective ∧ (ω.2.1 · 0).Injective
include fine
theorem first_le (tied : D.Tied x) {more} (shows : ∀ h w, RandomizedOracleAlgorithm.run h (more w) = ((D.further x w).run h).map f) (E) : expect (lawOf K.tails) (fun t => Pr ((grown D x fun j _ => t (D.tree j)).bind fun w =>
    (each fun j => (sampling w.2.2 j).made.asExperimentStep).bind fun y => later φ f run x (fun j _ => t (D.tree j)) (y · |>.2) w [] True) (Keyed.Gives E)) ≤
    Pr ((Joint.extended (K := D.kits) φ x more).experiment run.scheduler run.adversary run.batchCount) E := by
  have good := fine.kits
  rw [← prob_quiet tails_quiet]
  refine prob_mono fun h => ?_
  have law : K.masters.run h = (K.tails.run h).bind fun t => (((each fun j => drawList (K.first j).anchor.2.leaves 32).run h).bind fun a => ((each fun _ => drawBytes 32).run h).map fun b j => (a j, b j)).map fun ab j => (t j, ab j) := by
    rw [← each_pair, ← each_pair]; simp only [masters, master, Ride.assoc]; rfl
  let kept (μ : Fin K.k → Master Tail) (r : D.Own) e i := ((K.life e).made (x e) (μ ∘ D.kits.of e) (D.join (r e 0) (r e i))).evaluate h
  let last μ r := let files := f fun e i => (kept μ r e i.succ).files; ((rest φ (Sealed.given run files) (fun e => (r e 0, kept μ r e 0)) []).run h).map (Sealed.beside files)
  refine le_of_le_of_eq ?_ (congrArg (eventProbability · E) (show ((K.masters.run h).bind fun μ => (D.own.run h).bind (last μ)) = _ from ?_)); swap
  · refine Eq.symm ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))))
    rw [own_run, PMF.bind_bind, each_map (h := h) (h' := h) (f := fun e => (K.life e).honest.sample) (g := fun e => (D.kits.life e).begin (x e) (μ ∘ D.kits.of e)) (fun e r => (r, ((K.life e).made (x e) (μ ∘ D.kits.of e) r).evaluate h)) fun e => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)), PMF.bind_map]
    refine congrArg _ (funext fun a => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_)
    rw [shows, Plan.further, each_map (h := h) (h' := h) (f := fun e => each fun _ : Fin (D.tries e) => (K.life e).honest.sample) _ fun e => each_map _ fun _ => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..)),
      PMF.bind_map, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun b => ?_)
    have same e : D.join (a e) (a e) = a e := Prod.ext ((fine.retry e).keeps _).1 (funext fun _ => ite_self _)
    simp only [last, kept, Function.comp, Fin.cons_zero, Fin.cons_succ, same]
    exact rest_eq φ run _ _ _
  simp only [Ride.run_bind, law, event_bind, expect_bind, expect_map, grown_run, draws, RandomizedOracleAlgorithm.run, expect_pure, each_sure, later, closed_run]
  refine expect_mono _ fun t => ?_
  rw [expect_comm]; refine expect_mono _ fun a => ?_
  rw [expect_comm]; refine expect_mono _ fun b => expect_mono _ fun r => ?_
  generalize grown : (fun j => (build x (fun j _ => t (D.tree j)) (K.strings h) a (D.tree j)).evaluate h) = trees
  generalize drawn : (fun j => ((sampling trees j).made.evaluate h).2) = z
  generalize closed : digestBytes ∘ h ∘ sealing x (fun j _ => t (D.tree j)) (K.strings h) trees (b ∘ D.tree) z = ρ
  generalize copies : (fun p => (copied x (K.strings h) r ρ p).evaluate h) = d
  unfold ending; split; swap; · exact gives_none
  rename_i held
  have one := D.spot.symm.surjective.forall.1 held.2
  simp only [Equiv.apply_symm_apply] at one ⊢
  have key (p : D.Tie) := let e := p.1.1; let c := p.2; let j := D.tree (under p); release_eq (h := h) (P := (filled (side p)).salted) (b := b j) (plain good (e, c)).1 (plain good (e, c)).2.1 (K.strings h e)
    (((K.life e).prover c (x e) (t j) (tried r p).1 (K.strings h e)).salted (Master.onto (t j, a j, b j) (half c (tried r p).2)))
    (tree := trees (under p)) (content := content x (fun j _ => t (D.tree j)) (K.strings h) trees z (under p)) (z := digestBytes (z (under p))) (a := attempt x (fun j _ => t (D.tree j)) (K.strings h) z r p) (copy := (d p).1.1) (top := (d p).1.2)
    (y := (proving x (fun j _ => t (D.tree j)) (K.strings h) trees (b ∘ D.tree) z r ρ d p).made.evaluate h)
    (by simp only [← grown, build, wordOf, strings_eq, (fine.trees _).1, ← (fine.trees (under p)).2, ← tied.2 (under p), ← (tied.1 p.1.1 p.2 _ _).1, ← (good.same p.1.1 p.2).1]; rfl)
    (by unfold Committed.point; rw [← drawn, (good.same e c).2.1, (good.same e c).2.2.1]; exact congrArg digestBytes (Twin2.Seals.digestIn_digestBytes _).symm)
    (by simp only [content, strings_eq, ← (tied.1 p.1.1 p.2 _ _).2]; rfl) rfl (by simp only [← copies, copied, Life.copied, evaluate_bind, evaluate_pure]; rfl) (by simp only [← copies, copied, Life.copied, evaluate_bind, evaluate_pure])
    (by subst closed; rfl) (one p)
  have id p : (d p).2 = ((side p).commitment (ρ (under p))).evaluate h := by simp only [← copies, copied, evaluate_bind, evaluate_pure]
  generalize are : made _ _ _ _ _ _ _ _ = y
  have all e i : kept (fun j => (t j, a j, b j)) r e i = (K.strings h e, y (⟨e, i⟩, false), y (⟨e, i⟩, true)) := by
    simp only [kept, Life.made, evaluate_bind, evaluate_pure, ← are, made, id]
    subst closed; exact Prod.ext rfl (Prod.ext (key (⟨e, i⟩, false)) (key (⟨e, i⟩, true)))
  simp only [last, all, Again.rest, Ride.run_map, event_map']
  exact le_of_eq (congrArg _ (by ext; simp [Keyed.Gives]))
theorem salts_apart : eventProbability ((draws D).run h) {ω | ¬ Spread ω} ≤ (D.count * D.count + D.count * D.count + K.k * K.k : ℕ) * (1 / 2 ^ 256) := by
  have good := fine.kits
  have a g (u : g < 4) t (v : t < 2) := pairs (μ := D.own.run h) (v := fun r (p : D.Tie) => half p.2 (r p.1.1 p.1.2).2 (g, t, 0)) (δ := 1 / 2 ^ 256) fun ⟨⟨e, i⟩, c⟩ ⟨⟨e', i'⟩, c'⟩ n => one_of e fun o => one_of i fun o' => by
    have two := (good.life e).within.two
    rw [(run_quiet h _ _ (Life.quiet (good.life e)).1).trans (drawn_withSalts ..)]
    refine bind_le_on fun w _ => (event_map' ..).trans_le ?_
    rw [saltLaw, tableOver_fresh (index := (bif c then 4 + g else g, t, 0)) (mem_indices (by cases c <;> simp <;> omega) (by omega) (by omega))]
    refine bind_le_on fun σ _ => (event_map' ..).trans_le ?_
    rw [ite_self]
    refine salt_fresh fun s v s' v' _ _ => ?_
    by_cases k : e' = e; swap; · cases c <;> simp_all [half, KL.upper]
    subst k
    by_cases k : i' = i; swap; · cases c <;> simp_all [half, KL.upper]
    subst k; cases c <;> cases c' <;> simp_all [half, KL.upper]
  have b := pairs (μ := (each fun j => drawList (K.first j).anchor.2.leaves 32).run h) (v := fun a j => a j 0) (δ := 1 / 2 ^ 256) fun i j n => one_of i fun o => by
    rw [run_quiet h (fun _ _ => false) _ (Twin2.drawList_quiet ..)]
    exact HashCore.Hide.Twin2.drawList_fresh ((good.life _).long _ (K.blank _) (Classical.arbitrary _) (K.life _).any.1.1 [] ⟨default, default, default⟩).1.2.1 fun _ _ _ _ _ v v' => by simp_all [n.symm]
  rw [Fintype.card_fin] at b
  refine le_trans ?_ ((add_le_add (add_le_add (a 1 (by omega) 1 (by omega)) (a 2 (by omega) 0 (by omega))) b).trans_eq (by push_cast; ring))
  simp only [draws, Ride.run_bind, event_eq, expect_bind, RandomizedOracleAlgorithm.run, expect_pure, ← expect_add]
  refine expect_more fun r _ => ?_
  rw [add_comm]; refine expect_more fun a _ => (expect_mono _ fun b => ?_).trans_eq (expect_const ..)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Spread]
  split_ifs <;> first | (exfalso; tauto) | simp
variable (x) (u : Fin K.k → List Bytes → Tail) (L : Key K.k → Digest) (L' : Key D.count → Digest)
local notation "𝐂" => Kits.n K * once + (Kits.k K * once + Again.Plan.count D * (2 * once + 1))
theorem middle_none (far : (points L).Injective) : Pr (Again.middle φ f run x u (points L) (tosses L') (more once x u L L')) {none} ≤ ∑ e, Again.lost x u (points L) (tosses L') e +
    (((𝐂 : ℕ) * (𝐂 : ℕ) + (D.count * D.count + D.count * D.count + K.k * K.k) : ℕ) * (1 / 2 ^ 256) + 1 / 2 ^ 250) := by
  have good := fine.kits
  let d (w : (D.Own × (Fin K.k → ℕ → Bytes) × (Fin K.k → Bytes)) × (Fin K.n → List Bytes)) := (List.finRange K.k).mapM (build x u w.2 w.1.2.1) >>= fun _ =>
    (List.finRange D.count).mapM fun v => let p := D.spot v; (K.life _).copied p.2 (x p.1.1) (tried w.1.1 p) (w.2 p.1.1) >>= fun _ => moved x u w.2 (points L) (tosses L') w.1.1 p
  obtain ⟨g, meas', small', clash⟩ := clash_rare (a := (draws D).bind fun ω => (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S => .done (ω, S)) (d := d) (q := 𝐂)
    (ManyProofsKit.qb_bind (Nat.zero_add (K.n * once) ▸ ManyProofsKit.qb_bind (draws_quiet good) fun _ => qb_done (qb_each fun e => qb_mono _ (FewAlg.queryBound (few_strings _)) (good.life e).plain.2.1) _) fun _ =>
      FewAlg.queryBound (Q := Any) (step (few_mapM (c := once) fun j _ => ((plain good (K.maker j)).2.2.2 _ (.head _)).2.2 _) (fun _ _ => Counted.mono (few_mapM (c := 2 * once + 1) fun _ _ => step (Life.few_copied (good.life _) ..) (fun _ _ => few_le ((few_along _ _ _ _ 0 once ⟨[], 0, []⟩ [] [] (Life.few_attempts (good.life _) ..)).1 []) (by omega)) (by omega)) (fun _ _ => trivial) (by simp)) (by simp)))
  obtain ⟨T, meas, small, same⟩ := endRule_rare
  have : MeasureTheory.IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  let Kept e s (o : Fin (D.tries e + 1) → _) := ∀ i c, ((K.life e).result c (x e) (u (K.of e c) s) s (points L (K.of e c)) (tosses L' (⟨e, i⟩, c)) (D.graft e (o 0) (o i))).2
  let bad e s := eventProbability (lawOf (each fun _ => (K.life e).bare.sample)) {o | ¬ Kept e s o}
  have quiet e : (each fun _ : Fin (D.tries e + 1) => (K.life e).bare.sample).QueryBound 0 := qb_each (c := 0) fun _ => (good.life e).small.draws.1
  have meas₀ e : Measurable fun h => bad e (K.strings h e) := by
    have := FlashProve.Proof.measurable_run {y : List Bytes × _ | ¬ Kept e y.1 y.2} ((drawString (K.life e).pieces).asExperimentStep.bind fun s => (each fun _ => (K.life e).bare.sample).bind fun o => .done (s, o))
    refine Eq.mp (congrArg _ (funext fun h => ?_)) this
    rw [Ride.run_bind, Ride.run_step, PMF.pure_bind, Ride.run_map, event_map', run_quiet h (fun _ _ => false) _ (quiet e)]; rfl
  refine (MeasureTheory.lintegral_mono (g := fun h => ∑ e, bad e (K.strings h e) + (g h + (D.count * D.count + D.count * D.count + K.k * K.k : ℕ) * (1 / 2 ^ 256) + T.indicator 1 h)) fun h => ?_).trans (by
    rw [MeasureTheory.lintegral_add_left (Finset.measurable_sum _ fun e _ => meas₀ e), MeasureTheory.lintegral_finsetSum _ fun e _ => meas₀ e, MeasureTheory.lintegral_add_left (meas'.add_const _), MeasureTheory.lintegral_add_left meas',
      MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_indicator_one meas, Nat.cast_add (_ * _), add_mul, Nat.cast_mul]
    exact add_le_add (Finset.sum_le_sum fun e _ => (Twin2.string_mean ..).le) (add_le_add (add_le_add (small'.trans_eq (mul_assoc ..).symm) le_rfl) small))
  dsimp only
  by_cases m : h ∈ T; · exact (event_le_one ..).trans (le_add_left (by simp [m]))
  have finds : SearchesFind h := same h m ▸ searchesFind_on h
  have drop : eventProbability ((draws D).run h) {ω | ¬ ∀ p, (result x u (K.strings h) (points L) (tosses L') ω.1 p).2} ≤ ∑ e, bad e (K.strings h e) := by
    refine le_trans (event_mono _ fun ω _ m => ?_) ((MeasureTheory.measure_iUnion_fintype_le _ fun e => {ω | ¬ Kept e (K.strings h e) (ω.1 e · |>.1)}).trans (Finset.sum_le_sum fun e _ => ?_))
    · exact Set.mem_iUnion.2 (not_forall.1 fun k => m fun p => k p.1.1 p.1.2 p.2)
    refine le_of_eq_of_le (event_map' _ Prod.fst {r : D.Own | ¬ Kept e (K.strings h e) (r e · |>.1)}).symm ?_
    simp only [draws, Ride.run_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map, PMF.bind_const, PMF.bind_pure]
    refine one_of e fun o => ?_
    simp only [bad, Set.mem_ofPred_eq, Function.update_self]
    rw [lawOf, each_map (h := h) (f := fun _ => (K.life e).honest.sample) (fun _ => Prod.fst) fun _ => ?_, event_map']; · rfl
    rw [(run_quiet h _ _ (Life.quiet (good.life e)).1).trans (drawn_withSalts ..), PMF.map_bind]
    exact (PMF.bind_pure _).symm.trans (congrArg _ (funext fun _ => Eq.symm ((PMF.map_comp ..).trans (PMF.map_const ..))))
  replace clash := clash h
  simp only [Ride.run_bind, each_sure, PMF.pure_bind, RandomizedOracleAlgorithm.run] at clash
  refine le_trans ?_ (add_le_add drop (le_add_right (add_le_add ((event_map' _ (·, K.strings h) _).symm.trans_le clash) (salts_apart (h := h) fine))))
  have trees (w : Fin K.k → ℕ → Bytes) := each_map (h := h) (h' := h) (f := fun j => drawList (K.first j).anchor.2.leaves 32) (g := fun j => shownTree (K.first j).anchor.2 (D.lists (tosses L') j) (w j))
    (fun j a => cut (D.lists (tosses L') j) (((K.first j).anchor.2.build fun place => (a place, w j place)).evaluate h)) fun j => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
  simp only [event_eq ((draws D).run h), ← expect_add]
  simp only [Again.middle, draws, Ride.run_bind, event_bind, expect_bind, RandomizedOracleAlgorithm.run, expect_pure, after_run]
  refine expect_mono_support _ fun r own => (expect_mono _ fun ρ => ?_).trans_eq (expect_const ..)
  split <;> rename_i kept; swap
  · exact (event_le_one ..).trans ((expect_const ..).ge.trans (expect_mono _ fun a => (expect_const ..).ge.trans (expect_mono _ fun b => le_add_right (Set.indicator_of_mem (by exact kept) 1).ge)))
  simp only [more, closing, Ride.run_bind, trees, event_bind, expect_bind, expect_map, finish_run, expect_pure]
  refine expect_mono_support _ fun a ha => expect_mono_support _ fun b hb => le_add_left ?_
  by_cases no : ∃ y ∈ (d ((r, a, b), K.strings h)).inputs h, ∃ z ∈ (d ((r, a, b), K.strings h)).inputs h, y ≠ z ∧ h y = h z
  · exact le_add_right (le_trans (event_le_one ..) (Set.indicator_of_mem (by exact no) 1).ge)
  by_cases apart : Spread (r, a, b)
  swap; · exact le_add_left (le_trans (event_le_one ..) (Set.indicator_of_mem (by exact apart) 1).ge)
  replace no y z (u : y ∈ (d ((r, a, b), K.strings h)).inputs h) (v : z ∈ (d ((r, a, b), K.strings h)).inputs h) (e : h y = h z) : y = z := by_contra fun n => no ⟨y, u, z, v, n, e⟩
  have all {A B : Type} {f : A → DA B} {ok} : ∀ l : List A, Only h ok (l.mapM f) → ∀ e ∈ l, Only h ok (f e) := fun l => by
    induction l with
    | nil => nofun
    | cons _ _ ih => rw [List.mapM_cons]; exact fun u => List.forall_mem_cons.2 ⟨(only_bind.1 u).1, ih (only_bind.1 (only_bind.1 u).2).1⟩
  obtain ⟨built, made⟩ := only_bind.1 (show Only h (· ∈ (d ((r, a, b), K.strings h)).inputs h) (d ((r, a, b), K.strings h)) from fun _ => id)
  have salt {A B : TreeShape} {l l' : Leaves} (u v u' v' o o') (long : (l 0).1.length = (l' 0).1.length) (e : ((A.build l).evaluate h).root = ((B.build l').evaluate h).root) : (l 0).1 = (l' 0).1 :=
    let ⟨_, _, p, s⟩ := spine (shape := A) u v o; let ⟨_, _, p', s'⟩ := spine (shape := B) u' v' o'; (List.append_inj' (List.append_inj' ((s.one no).2 s' e) (p.trans p'.symm)).1 long).2
  have long (p : Fin K.n × Bool) := (good.life p.1).long p.2 (x _) (Classical.arbitrary _) (r _ 0).1 [] ⟨default, default, default⟩
  have fit (p : Fin K.n × Bool) := (good.labels p.1 p.2 _ false (K.life p.1).bare.first).1
  let y (p : D.Tie) := (K.life p.1.1).held p.2 (x _) (u (under p) (K.strings h p.1.1)) (tried r p).1 (K.strings h p.1.1) ⟨default, points L (under p), tosses L' p⟩
  have play p := (play_salted (tosses L' p) (given := [(y p).anchor, (y p).sealed]) rfl ((y p).attempts false).2 (half p.2 (tried r p).2 ⟨2, ·⟩) [] (sent := []) rfl).1
  have opened (p : D.Tie) := (((good.life p.1.1).opened p.2 _ _ _ _ ⟨default, _, _⟩).2 (kept p)).2
  rw [if_pos, packed, if_pos]
  · exact event_none fun _ m => let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ nofun
  · refine D.spot.symm.surjective.forall.2 fun p => lay_some finds _ _ _ _ fun bits m => ?_
    rw [Equiv.apply_symm_apply] at m
    exact (opened p).2 _ (play p ▸ (steps_facts _ [] [] [] 0 rfl).2 bits m :)
  have o p := only_bind.1 (D.spot.apply_symm_apply p ▸ all _ made (D.spot.symm p) (List.mem_finRange _) : Only h _ ((K.life p.1.1).copied p.2 (x p.1.1) (tried r p) (K.strings h p.1.1) >>= fun _ => moved x u (K.strings h) (points L) (tosses L') r p))
  have l (p : D.Tie) i : (half p.2 (r p.1.1 p.1.2).2 i).length = 32 := by cases p.2 <;> exact Fixed.long (good.life _) (mem_each (mem_each own _) _) _
  refine ⟨fun i j e => ?_, fun p q => ⟨⟨fun e => apart.1 ?_, fun e => ?_⟩, fun n e => ?_⟩, fun i j e => far ?_, fun p => (steps_toil _ [] [] [] 0 rfl).le.trans ((congrArg toil (play p)).trans_le (opened p).1)⟩
  · have l j : (a j 0).length = 32 := ghost_length (always_of_quiet h (Twin2.drawList_quiet ..) (mem_each ha j)) 0 (long _).1.2.1
    replace e := List.append_inj (chainInput_inj length_zeros length_zeros (fit _).2.1 (fit _).2.1 e).2.2 ((TreeShape.length_root ..).trans (TreeShape.length_root ..).symm)
    exact fine.frames i j (apart.2.2 (salt ⟨(long _).1.1, (long _).1.2.1⟩ ((plain good (K.maker _)).2.2.2 _ (.head _)).2.1 ⟨(long _).1.1, (long _).1.2.1⟩ ((plain good (K.maker _)).2.2.2 _ (.head _)).2.1 (all _ built _ (List.mem_finRange _))
      (all _ built _ (List.mem_finRange _)) ((l _).trans (l _).symm) e.1)) e.2
  · have o p := only_bind.1 (o p).1
    refine (grafts r p).1.symm.trans (Eq.trans (salt ⟨(long (p.1.1, p.2)).2.2.1, (long (p.1.1, p.2)).2.2.2.1⟩ ((plain good (p.1.1, p.2)).2.2.2 _ (.tail _ (.head _))).2.1 ⟨(long (q.1.1, q.2)).2.2.1, (long (q.1.1, q.2)).2.2.2.1⟩
      ((plain good (q.1.1, q.2)).2.2.2 _ (.tail _ (.head _))).2.1 (o p).1 (o q).1 (by simp only [grafts, l (lead _)]) ?_) (grafts r q).1)
    replace e := (chainInput_inj length_zeros length_zeros (fit _).1 (fit _).1 e).2.2
    simp only [told, head, copied, Life.copied, evaluate_bind, evaluate_pure, ← List.append_assoc] at e
    exact (hashInput_inj (by norm_num) (by norm_num) (no _ _ (asked (only_bind.1 (o p).2).1) (asked (only_bind.1 (o q).2).1)
      (CodeToy.digestBytes_injective (List.append_inj' e ((length_digestBytes _).trans (length_digestBytes _).symm)).2))).2
  · obtain ⟨⟨e', i⟩, c⟩ := p; obtain ⟨⟨_, j⟩, _⟩ := q; cases e
    by_cases n : i = j; · rw [n]
    obtain ⟨options, k⟩ := (fine.retry e').first (by omega) c
    have one i : (attempt x u (K.strings h) (points L) r (⟨e', i⟩, c)).1 = options := (k _ _ _ _ ⟨default, _, default⟩).1
    simp only [begins, told, head, one, copied, Life.copied, grafts, show ∀ i, (K.life e').copy c (x e') (tried r (⟨e', i⟩, c)).1 = _ from fun _ => ((fine.retry e').keeps _).2 ..]
  · have one (p : D.Tie) (some : D.tries p.1.1 ≠ 0) : ∃ (shape : TreeShape) (leaves : Leaves), ((shape.rule.saltLength ≠ 0 ∧ 0 < shape.leaves) ∧ ¬shape.InFours) ∧ (leaves 0).1 = half p.2 (r p.1.1 p.1.2).2 (2, 0, 0) ∧
        Only h (· ∈ (d ((r, a, b), K.strings h)).inputs h) (shape.build leaves) ∧ fork ((moved x u (K.strings h) (points L) (tosses L') r p).evaluate h) = Option.some ((shape.build leaves).evaluate h).root := by
      obtain ⟨_, _, _, _, shape, _, k, v⟩ := (((fine.retry _).first some p.2).choose_spec _ _ _ _ ⟨default, _, _⟩).2 (kept p)
      obtain ⟨leaves, next, k⟩ := begins_so k
      have o := (o p).2
      simp only [moved, attempt, Life.attempts, Attempts.salted] at o ⊢
      erw [k] at o ⊢
      exact ⟨shape, _, v, (grafts r p).2, (only_bind.1 (only_bind.1 o).1).1, by simp only [Strategy.salted, Star.steps, evaluate_bind, evaluate_pure, fork]⟩
    obtain ⟨⟨e', i⟩, c⟩ := p; obtain ⟨⟨_, j⟩, _⟩ := q; cases e
    have some : D.tries e' ≠ 0 := fun z => n (by rw [show i = j by omega])
    obtain ⟨_, _, v, w, k, t⟩ := one (⟨e', i⟩, c) some; obtain ⟨_, _, v', w', k', t'⟩ := one (⟨e', j⟩, c) some
    exact ⟨t.trans_ne nofun, fun e => n (apart.2.1 (w.symm.trans ((salt v.1 v.2 v'.1 v'.2 k k' (by rw [w, w', l, l]) (Option.some.inj (t.symm.trans (e.trans t')))).trans w')))⟩
  replace e := (hashInput_inj (by norm_num) (by norm_num) e).2
  simp only [content, List.append_assoc] at e
  exact CodeToy.digestBytes_injective (List.append_inj (List.append_inj e ((TreeShape.length_root ..).trans (TreeShape.length_root ..).symm)).2 ((length_digestBytes _).trans (length_digestBytes _).symm)).1
end FlashProve.Compiler.Kits.Twice
