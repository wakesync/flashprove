-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsEnds.lean: the service lies above the world of first attempts, and the world at fixed coins seldom fails. -/
import KL.KitsStep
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
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) {limits : Limits K.face.Mode} (run : Run K.face limits)
variable {α : Type} {h : Hash} {once : ℕ} {x : K.Secrets} {bounds sizes moves asks} (good : K.Good bounds sizes moves once asks)
theorem release_eq {P : Committed ℕ Unit} (plain : Plain P) (zero : P.sealTree = 0) (s) (q : P.Prover) {tree z b content a copy top y}
    (e₁ : (P.anchor.2.build (P.leaf s q.secret q.randomness)).evaluate h = tree) (e₂ : (P.point tree.root).evaluate h = z) (e₃ : P.sealLeaf s q.secret q.randomness tree.root z = fun _ => (b, content))
    (e₄ : q.attempts s tree.root z false = a) (e₅ : (P.copy.2.build (q.copy s 1)).evaluate h = copy) (e₆ : (hash (tagged 21 copy.root)).evaluate h = top) :
    let ρ := digestBytes (h (bitsOfBytes (sealInput b content))); let head := a.1 ++ ρ ++ top
    (Job.made ⟨P.label, P.configuration ++ head, a.2, (P.anchor.1, tree), (P.sealName, sealTree b content ρ)⟩).evaluate h = y → y.2.2 →
    (P.release s q).evaluate h = released P ((P.commitment ρ).evaluate h) copy head y.2.1 y.1 := by
  intro ρ head e kept
  have e₇ : (P.sealShape.build fun _ => (b, content)).evaluate h = sealTree b content ρ := by
    have c {n r} : ¬TreeShape.InFours ⟨1, n, r, false⟩ := fun c => Bool.false_ne_true c.1
    simp only [TreeShape.build, Committed.sealShape, c, zero, if_false, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours, List.append_nil]; rfl
  simp only [Job.made, evaluate_bind, head, ← List.append_assoc, zeros] at e
  simp only [Committed.release, plain.2.2.2, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, evaluate_bind, evaluate_pure, levels_one, Committed.fileHashes, plain.2.2.1, List.flatten_nil, List.append_nil, Attempts.write,
    Nat.zero_add, e₁, e₂, e₃, e₄, e₅, e₆, e₇, neighbours, show (sealTree b content ρ).root = ρ from rfl, show Compiler.top [[top]] = top from rfl, e, kept, not_true, and_false, if_false]; rfl
theorem steps_toil {a b : ℕ} {t given} (s : Strategy ℕ α) : ∀ moves sent own k, Twin.tossesIn moves = k → price ((steps t a b s k own).evaluate h) + toil moves = toil (s.play t given moves sent).moves := by
  have count (moves : List (Move ℕ)) m : Twin.tossesIn (moves ++ [m]) = Twin.tossesIn moves + Twin.tossesIn [m] := List.countP_append
  have add {l moves n} (x m) (e : price [x] = toil [m]) (k : price l + toil (moves ++ [m]) = n) : price (x :: l) + toil moves = n := by
    simp only [price, toil, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil] at *; omega
  induction s with
  | done => exact fun _ _ _ _ _ => Nat.zero_add _
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih =>
    rintro moves sent own _ rfl; simp only [Star.steps, evaluate_bind, evaluate_pure, Strategy.play]
    exact add _ _ (by rfl) (ih _ _ _ _ (by exact count ..))
  | coins _ _ ih | draw _ _ ih | work _ _ ih =>
    rintro moves sent own _ rfl; simp only [Star.steps, evaluate_bind, evaluate_pure, Strategy.play]
    exact add _ _ (by rfl) (ih _ _ _ _ _ (by exact count ..))
theorem expect_more {μ : PMF α} {f g : α → ℝ≥0∞} {c} (le : ∀ a ∈ μ.support, f a ≤ g a + c) : expect μ f ≤ expect μ g + c := by
  rw [← expect_const μ c, ← expect_add]; exact expect_mono_support _ le
theorem strings_eq (e) : K.strings h e = (K.life e).pieces.map fun a => (hash (tagged 11 a)).evaluate h := evaluate_mapM ..
variable (K) in
abbrev tails : RA (Fin K.k → Tail) := each fun _ => CodeToy.uniform Tail
theorem tails_quiet : K.tails.QueryBound 0 := qb_each (c := 0) fun _ => by exact fun _ => trivial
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
theorem salts_apart : eventProbability (K.draws.run h) {ω | ¬ ((fun p : Fin K.n × Bool => half p.2 (ω.1 p.1).2 (1, 1, 0)).Injective ∧ (ω.2.1 · 0).Injective ∧ ω.2.2.Injective)} ≤
    (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k : ℕ) * (1 / 2 ^ 256) := by
  have a := pairs (μ := (each fun e => (K.life e).honest.sample).run h) (v := fun r (p : Fin K.n × Bool) => half p.2 (r p.1).2 (1, 1, 0)) (δ := 1 / 2 ^ 256) fun ⟨e, c⟩ ⟨e', c'⟩ n => one_of e fun o => by
    have two := (good.life e).within.two
    rw [(run_quiet h _ _ (Life.quiet (good.life e)).1).trans (drawn_withSalts ..)]
    refine bind_le_on fun w _ => (event_map' ..).trans_le ?_
    rw [saltLaw, tableOver_fresh (index := (bif c then 5 else 1, 1, 0)) (mem_indices (by cases c <;> decide) two.1 (by omega))]
    refine bind_le_on fun σ _ => (event_map' ..).trans_le ?_
    rw [ite_self]
    refine salt_fresh fun s v s' v' _ _ => ?_
    by_cases k : e' = e
    · subst k; cases c <;> cases c' <;> simp_all [half, KL.upper]
    · cases c <;> simp_all [half, KL.upper]
  have b := pairs (μ := (each fun j => drawList (K.first j).anchor.2.leaves 32).run h) (v := fun a j => a j 0) (δ := 1 / 2 ^ 256) fun i j n => one_of i fun o => by
    rw [run_quiet h (fun _ _ => false) _ (Twin2.drawList_quiet ..)]
    exact HashCore.Hide.Twin2.drawList_fresh ((good.life _).long _ (K.blank _) (Classical.arbitrary _) (K.life _).any.1.1 [] ⟨default, default, default⟩).1.2.1 fun _ _ _ _ _ v v' => by simp_all [n.symm]
  have d := pairs (μ := (each fun _ : Fin K.k => drawBytes 32).run h) (v := id) (δ := 1 / 2 ^ 256) fun i j n => one_of i fun o => salt_fresh fun _ v _ v' _ _ => by simp_all [n.symm]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at a b d
  refine le_trans ?_ ((add_le_add (add_le_add a b) d).trans_eq (by push_cast; ring))
  simp only [draws, Ride.run_bind, event_eq, expect_bind, RandomizedOracleAlgorithm.run, expect_pure]
  rw [add_assoc]; refine expect_more fun r _ => ?_
  rw [add_left_comm]; refine expect_more fun a _ => ?_
  rw [← add_assoc, add_comm]; refine expect_more fun b _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, id]
  split_ifs <;> first | (exfalso; tauto) | simp
local notation "𝐂" => Kits.n K * once + (Kits.k K * once + Kits.n K * 2 * (once + 1))
theorem middle_none : Pr (middle φ run x u (points L) (tosses L') (more once x u L L')) {none} ≤ ∑ e, lost x u (points L) (tosses L') e +
    (((𝐂 : ℕ) * (𝐂 : ℕ) + (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k) : ℕ) * (1 / 2 ^ 256) + 1 / 2 ^ 250) := by
  let d (w : (K.Own × (Fin K.k → ℕ → Bytes) × (Fin K.k → Bytes)) × (Fin K.n → List Bytes)) := (List.finRange K.k).mapM (build x u w.2 w.1.2.1) >>= fun _ =>
    (List.finRange (K.n * 2)).mapM fun v => (K.life _).copied (spot v).2 (x (spot v).1) (w.1.1 _) (w.2 (spot v).1)
  obtain ⟨g, meas', small', clash⟩ := clash_rare (a := K.draws.bind fun ω => (each fun e => (drawString (K.life e).pieces).asExperimentStep).bind fun S => .done (ω, S)) (d := d) (q := 𝐂)
    (ManyProofsKit.qb_bind (Nat.zero_add (K.n * once) ▸ ManyProofsKit.qb_bind (draws_quiet good) fun _ => qb_done (qb_each fun e => qb_mono _ (FewAlg.queryBound (few_strings _)) (good.life e).plain.2.1) _) fun _ =>
      FewAlg.queryBound (Q := Any) (step (few_mapM (c := once) fun j _ => ((plain good (K.maker j)).2.2.2 _ (.head _)).2.2 _) (fun _ _ => Counted.mono (few_mapM (c := once + 1) fun _ _ => Life.few_copied (good.life _) ..) (fun _ _ => trivial) (by simp)) (by simp)))
  obtain ⟨T, meas, small, same⟩ := endRule_rare
  have : MeasureTheory.IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  let bad e s := eventProbability (lawOf (K.life e).bare.sample) {o | ¬ ∀ c, ((K.life e).result c (x e) (u (K.of e c) s) s (points L (K.of e c)) (tosses L' e c) o).2}
  have meas₀ e : Measurable fun h => bad e (K.strings h e) := by
    have := FlashProve.Proof.measurable_run {y : List Bytes × _ | ¬ ∀ c, ((K.life e).result c (x e) (u (K.of e c) y.1) y.1 (points L (K.of e c)) (tosses L' e c) y.2).2} ((drawString (K.life e).pieces).asExperimentStep.bind fun s => (K.life e).bare.sample.bind fun o => .done (s, o))
    refine Eq.mp (congrArg _ (funext fun h => ?_)) this
    rw [Ride.run_bind, Ride.run_step, PMF.pure_bind, Ride.run_map, event_map', run_quiet h (fun _ _ => false) _ (good.life e).small.draws.1]; rfl
  refine (MeasureTheory.lintegral_mono (g := fun h => ∑ e, bad e (K.strings h e) + (g h + (K.n * 2 * (K.n * 2) + K.k * K.k + K.k * K.k : ℕ) * (1 / 2 ^ 256) + T.indicator 1 h)) fun h => ?_).trans (by
    rw [MeasureTheory.lintegral_add_left (Finset.measurable_sum _ fun e _ => meas₀ e), MeasureTheory.lintegral_finsetSum _ fun e _ => meas₀ e, MeasureTheory.lintegral_add_left (meas'.add_const _), MeasureTheory.lintegral_add_left meas',
      MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_indicator_one meas, Nat.cast_add (_ * _), add_mul, Nat.cast_mul]
    exact add_le_add (Finset.sum_le_sum fun e _ => (Twin2.string_mean ..).le) (add_le_add (add_le_add (small'.trans_eq (mul_assoc ..).symm) le_rfl) small))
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
  simp only [Ride.run_bind, each_sure, PMF.pure_bind, RandomizedOracleAlgorithm.run] at clash
  refine le_trans ?_ (add_le_add drop (le_add_right (add_le_add ((event_map' _ (·, K.strings h) _).symm.trans_le clash) (salts_apart (h := h) good))))
  have trees (w : Fin K.k → ℕ → Bytes) := each_map (h := h) (h' := h) (f := fun j => drawList (K.first j).anchor.2.leaves 32) (g := fun j => shownTree (K.first j).anchor.2 (K.lists (tosses L') j) (w j))
    (fun j a => cut (K.lists (tosses L') j) (((K.first j).anchor.2.build fun place => (a place, w j place)).evaluate h)) fun j => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => step_map ..))
  simp only [event_eq (K.draws.run h), ← expect_add]
  simp only [middle, draws, Ride.run_bind, event_bind, expect_bind, RandomizedOracleAlgorithm.run, expect_pure, after_run]
  refine expect_mono_support _ fun r own => (expect_mono _ fun ρ => ?_).trans_eq (expect_const ..)
  split <;> rename_i kept; swap
  · exact (event_le_one ..).trans ((expect_const ..).ge.trans (expect_mono _ fun a => (expect_const ..).ge.trans (expect_mono _ fun b => le_add_right (Set.indicator_of_mem (by exact kept) 1).ge)))
  simp only [more, Ride.run_bind, trees, event_bind, expect_bind, expect_map, finish_run, expect_pure]
  refine expect_mono_support _ fun a ha => expect_mono_support _ fun b hb => le_add_left ?_
  by_cases no : ∃ y ∈ (d ((r, a, b), K.strings h)).inputs h, ∃ z ∈ (d ((r, a, b), K.strings h)).inputs h, y ≠ z ∧ h y = h z
  · exact le_add_right (le_trans (event_le_one ..) (Set.indicator_of_mem (by exact no) 1).ge)
  by_cases apart : (fun p : Fin K.n × Bool => half p.2 (r p.1).2 (1, 1, 0)).Injective ∧ (a · 0).Injective ∧ b.Injective
  swap; · exact le_add_left (le_trans (event_le_one ..) (Set.indicator_of_mem (by exact apart) 1).ge)
  replace no y z (u : y ∈ (d ((r, a, b), K.strings h)).inputs h) (v : z ∈ (d ((r, a, b), K.strings h)).inputs h) (e : h y = h z) : y = z := by_contra fun n => no ⟨y, u, z, v, n, e⟩
  have all {A B : Type} {f : A → DA B} {ok} : ∀ l : List A, Only h ok (l.mapM f) → ∀ e ∈ l, Only h ok (f e) := fun l => by
    induction l with
    | nil => nofun
    | cons _ _ ih => rw [List.mapM_cons]; exact fun u => List.forall_mem_cons.2 ⟨(only_bind.1 u).1, ih (only_bind.1 (only_bind.1 u).2).1⟩
  obtain ⟨built, made⟩ := only_bind.1 (show Only h (· ∈ (d ((r, a, b), K.strings h)).inputs h) (d ((r, a, b), K.strings h)) from fun _ => id)
  have salt {A B : TreeShape} {l l' : Leaves} (u v u' v' o o') (long : (l 0).1.length = (l' 0).1.length) (e : ((A.build l).evaluate h).root = ((B.build l').evaluate h).root) : (l 0).1 = (l' 0).1 :=
    let ⟨_, _, p, s⟩ := spine (shape := A) u v o; let ⟨_, _, p', s'⟩ := spine (shape := B) u' v' o'; (List.append_inj' (List.append_inj' ((s.one no).2 s' e) (p.trans p'.symm)).1 long).2
  have long (p : Fin K.n × Bool) := (good.life p.1).long p.2 (x _) (Classical.arbitrary _) (r _).1 [] ⟨default, default, default⟩
  have fit (p : Fin K.n × Bool) := (good.labels p.1 p.2 _ false (K.life p.1).bare.first).1
  have play e c := let y := (K.life e).held c (x e) (u (K.of e c) (K.strings h e)) (r e).1 (K.strings h e) ⟨default, points L (K.of e c), tosses L' e c⟩
    (play_salted (tosses L' e c) (given := [y.anchor, y.sealed]) rfl (y.attempts false).2 (half c (r e).2 ⟨2, ·⟩) [] (sent := []) rfl).1
  have opened e c := (((good.life e).opened c _ _ _ _ ⟨default, _, _⟩).2 (kept (e, c))).2
  rw [if_pos, packed, if_pos]
  · exact event_none fun _ m => let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ nofun
  · refine spot.symm.surjective.forall.2 fun ⟨e, c⟩ => lay_some finds _ _ _ _ fun bits m => ?_
    rw [Equiv.apply_symm_apply] at m
    exact (opened e c).2 _ (play e c ▸ (steps_facts _ [] [] [] 0 rfl).2 bits m :)
  refine ⟨fun i j e => apart.2.1 (salt ⟨(long _).1.1, (long _).1.2.1⟩ ((plain good (K.maker i)).2.2.2 _ (.head _)).2.1 ⟨(long _).1.1, (long _).1.2.1⟩ ((plain good (K.maker j)).2.2.2 _ (.head _)).2.1 (all _ built i (List.mem_finRange _))
      (all _ built j (List.mem_finRange _)) ?_ (List.append_inj (chainInput_inj length_zeros length_zeros (fit _).2.1 (fit _).2.1 e).2.2 ((TreeShape.length_root ..).trans (TreeShape.length_root ..).symm)).1), fun p q e => apart.1 ?_,
    fun i j e => apart.2.2 (seal_inj e ((length_of_drawBytes (mem_each hb i)).trans (length_of_drawBytes (mem_each hb j)).symm)), fun e c => (steps_toil _ [] [] [] 0 rfl).le.trans ((congrArg toil (play e c)).trans_le (opened e c).1)⟩
  · have l j : (a j 0).length = 32 := ghost_length (always_of_quiet h (Twin2.drawList_quiet ..) (mem_each ha j)) 0 (long _).1.2.1
    exact (l i).trans (l j).symm
  have o p := only_bind.1 (spot.apply_symm_apply p ▸ all _ made (spot.symm p) (List.mem_finRange _) : Only h _ ((K.life p.1).copied p.2 (x p.1) (r _) (K.strings h p.1)))
  have l (p : Fin K.n × Bool) : (half p.2 (r p.1).2 (1, 1, 0)).length = 32 := by
    have := (mem_withSalts.1 (always_of_quiet h (Life.quiet (good.life p.1)).1 (mem_each own p.1))).2
    cases p.2 <;> exact (length_tableOver this).trans (ite_self _)
  refine salt ⟨(long p).2.2.1, (long p).2.2.2.1⟩ ((plain good p).2.2.2 _ (.tail _ (.head _))).2.1 ⟨(long q).2.2.1, (long q).2.2.2.1⟩ ((plain good q).2.2.2 _ (.tail _ (.head _))).2.1 (o p).1 (o q).1 ((l p).trans (l q).symm) ?_
  replace e := (chainInput_inj length_zeros length_zeros (fit _).1 (fit _).1 e).2.2
  simp only [told, head, copied, Life.copied, evaluate_bind, evaluate_pure, ← List.append_assoc] at e
  exact (hashInput_inj (by norm_num) (by norm_num) (no _ _ (asked (only_bind.1 (o p).2).1) (asked (only_bind.1 (o q).2).1)
    (CodeToy.digestBytes_injective (List.append_inj' e ((length_digestBytes _).trans (length_digestBytes _).symm)).2))).2
end FlashProve.Compiler.Kits
