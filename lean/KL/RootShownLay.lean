-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootShownLay.lean: bonds on roots that any given program makes may be made from what the copies show. The proofs follow KL/JointLay. -/
import KL.JointLay
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint.Lay.Given
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK Star
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
attribute [local irreducible] box low Under
variable {Report : Type} {I : Interface} {S : Star Report} (M : ℕ) (L : S.Key → Digest) (z : S.Secrets) {c : Star.Layer I} (mk : ∀ j, ROA ((S.stock j).Drawn × Posted × Side)) (pre : ROA (Pre S c))
/-- As filesFrom, Star.more, served, last and Ready, with these programs for the roots. -/
def filesBy (r : Draws S) (sides : S.Sides) : ROA S.Files := (each mk).bind fun roots =>
  (each fun e => let B := S.bond e; let a := sides (S.nodeOf e); let b := roots (S.stockOf e)
    B.own.bind fun o => (B.make (z.data e (r _) b.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).2.1, made)
def moreBy (sides : S.Sides) : ROA (S.Files × Entries) := (each mk).bind fun r => S.after M L sides fun j => ((r j).2.1, (r j).2.2.cut (S.atStock (S.coins L) j))
def servedBy (pre : ROA (Pre S c)) (mk : ∀ j, ROA ((S.stock j).Drawn × Posted × Side)) (z : S.Secrets) : World ROA (I.also S.Files) :=
  (also c _).world (pre.bind fun w => (filesBy z mk w.2.1 w.2.2).bind fun f => .done (w.1.1, (w.1.2.1, f), w.1.2.2))
def lastBy : World ROA (I.also S.Files) := (laid c _).world (pre.bind fun w => (moreBy M L mk (cut L w.2.2)).bind fun y => .done (w.1.1, (w.1.2.1, y.1), y.2, w.1.2.2))
def ReadyBy (pre : ROA (Pre S c)) (mk : ∀ j, ROA ((S.stock j).Drawn × Posted × Side)) (z : S.Secrets) (abort : ℝ≥0∞) : Prop := ∀ e h, ∀ w ∈ (pre.run h).support, ∀ b ∈ ((mk (S.stockOf e)).run h).support,
    let B := S.bond e; let a := w.2.2 (S.nodeOf e); let side := B.order b.2.2 a.2; let D := z.data e (w.2.1 _) b.1
    (∀ τ, B.Fits τ a.1 side D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t a.1 (side false).data (side true).data false).2.dropped ≤ abort
def pre' : ROA (Pre S c × S.Roots) := pre.bind fun w => (each mk).bind fun r => .done (w, r)
/-- The programs ask no input of a bond. -/
structure Aside : Prop where
  avoids : ∀ h ok, Lets' h ok → (∀ y, ¬ HasUse [2, 3, 8, 12] y → ok y) → (∀ j y, Begins (S.stock j).part y → ok y) → ∀ j, Avoids h ok (mk j)
  long : ∀ h j, ∀ a ∈ ((mk j).run h).support, a.2.2.statement.length = 96
structure Begun (cost : ℕ) : Prop extends Aside mk where
  few : (pre' mk pre).QueryBound cost
variable {limits : Limits I.Mode} (run : Run (I.also S.Files) limits)
def middle (other : Bool) := (pre' mk pre).bind fun w => (each fun e => piece M L z w e other).bind (ending M L pre run w)
def keyedRun : Keyed S.Key (ServiceView (I.also S.Files)) := .lift (pre' mk pre) fun w => keach (fun e κ => .lift (S.bond e).own fun o => Bond.keyed (e, ·) (known z w e) o (w.1.2.2 (S.nodeOf e)).1 (whole w e) κ)
  fun made => .lift (realRest z pre run w made) fun v => .done (some v)
theorem keyed_real (E) : VerifiableInference.Prob (keyedRun z mk pre run).plain (Keyed.Gives E) ≤ VerifiableInference.Prob ((servedBy pre mk z).experiment run.scheduler run.adversary run.batchCount) E := prob_mono fun h => by
  have e : (servedBy pre mk z).experiment run.scheduler run.adversary run.batchCount = (pre' mk pre).bind fun w =>
      (each fun e => (S.bond e).own.bind fun o => ((S.bond e).make (known z w e) o (w.1.2.2 (S.nodeOf e)).1 (whole w e)).asExperimentStep).bind (realRest z pre run w) := by
    refine (Ride.assoc ..).trans ?_
    simp only [pre', filesBy, Ride.assoc]
    exact congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => Kits.steps_start (served pre z) ..)))))
  simp only [e, keyedRun, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
  refine expect_mono _ fun w => (keach_plain (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (fun e κ => ?_) _).trans (expect_mono _ fun y => ?_)
  · simp only [Keyed.plain_lift, Ride.run_bind, Ride.run_step, expect_bind, expect_pure]
    exact expect_mono _ fun o => Bond.plain_keyed ..
  · rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
variable {M L z mk pre} {first room abort guess once asks start start' turn} (good : Good S first room abort guess once M asks) (tame : Tame pre first start' turn) (given : Begun mk pre (start + S.m * (once.start + 2)))
include good
local notation "𝐐" => total S M (ProverSizes.start once) asks start turn (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
include tame given in
theorem laid_under (apart : ∀ a ∈ S.states M, (L a ≠ fun _ => false) ∧ ∀ b ∈ S.states M, L a = L b → a = b) (h : Hash) (off : ∀ x, h x ∉ (S.states M).map L) (E) :
    eventProbability ((middle M L z mk pre run false).run h) (Keyed.Gives E) ≤ eventProbability (((keyedRun z mk pre run).run (S.box M) L [] [] []).run h) (Keyed.Gives E) := by
  let Own e y := (S.bond e).Begins y ∨ ∃ j ≤ 2 * M, At (L (e, .inl j)) y
  let ok y := ¬ ∃ e, Own e y
  have zero : digestBytes (fun _ => false) = zeros := congrArg (littleEndian 32) (Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ofBits])
  have zeroth {label d e j} (le : j ≤ 2 * M) : ¬ At (L (e, .inl j)) (chainInput zeros label d) := fun a => (apart _ (mem_states.2 ⟨e, j, le, rfl⟩)).1 (a.eq (zero ▸ at_chain ..))
  have form {y} (o : ¬ ok y) : ∃ u ∈ [2, 3, 8, 12], ∃ b, y = hashInput u b := by
    obtain ⟨e, ⟨d, rfl⟩ | ⟨j, -, u, m, _, rfl⟩⟩ := not_not.1 o
    exacts [⟨2, by simp, _, rfl⟩, ⟨u, m, _, rfl⟩]
  have use u (m : u < 128 ∧ u ∉ [2, 3, 8, 12]) x : ok (bitsOfBytes (tagged u x)) := by_contra fun o => by
    obtain ⟨v, m', b, e⟩ := form o; exact m.2 ((hashInput_inj m.1 (by simp at m'; omega) e).1 ▸ m')
  have new {y x e j} (le : j ≤ 2 * M) (a : At (h y) x) : ¬ At (L (e, .inl j)) x := fun b => off y (List.mem_map.2 ⟨_, mem_states.2 ⟨e, j, le, rfl⟩, b.eq a⟩)
  have lets : Lets' h ok := ⟨fun b even => by_contra fun o => let ⟨_, _, _, e⟩ := form o; HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by simp at m ⊢; omega),
    fun y label m data ⟨e, o⟩ => o.elim (fun ⟨d, u⟩ => (good.bond e).label.2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (good.bond e).label.1 u).2.1 ▸ m))
      fun ⟨j, le, a⟩ => new le (at_chain ..) a,
    fun y u m x ⟨e, o⟩ => o.elim (fun ⟨d, v⟩ => by have := (hashInput_inj (by simp at m; omega) (by norm_num) v).1; simp [this] at m) fun ⟨j, le, a⟩ => new le ⟨u, .tail _ m, x, rfl⟩ a⟩
  have seals : Seals ok := fun u m => use u (by simp at m ⊢; omega)
  have part {N A} {p : Committed N A} {y} (b : Begins p y) : ∃ l d, y = chainInput zeros l d := let ⟨_, b⟩ := b; b.elim (⟨_, _, ·⟩) (⟨_, _, ·.2⟩)
  have node y (b : first y) : ok y := fun ⟨e, o⟩ => o.elim (fun o => (good.apart e y o).1 b) fun ⟨j, le, a⟩ => by obtain ⟨_, _, rfl⟩ := good.form y b; exact zeroth le a
  have begins : Avoids h ok (pre' mk pre) := (tame.avoids h ok lets seals node).1.bind fun _ _ =>
    (Avoids.each (given.avoids h ok lets (fun y n => by_contra fun o => n (form o)) fun j y b ⟨e, o⟩ => o.elim (fun o => (good.apart e y o).2 j b) fun ⟨_, le, a⟩ => by obtain ⟨_, _, rfl⟩ := part b; exact zeroth le a)).map _
  simp only [event_eq, Keyed.gives, middle, Ride.run_bind, expect_bind]
  refine le_trans (expect_mono_support _ fun w mem => ?_) ((low_lift (U := fun c => c.1.val < 0) nofun _ begins).trans (low_le _ nofun nofun))
  refine keach_low (P := Apart (S := S)) (fun _ _ p => (List.pairwise_append.1 p).2.1) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ Own e z.1) (U := fun i (c : S.Key) => c.1.val < i) (fun e old before κ G no le => ?_) [] nofun _ _
    (fun y u => by rw [ending, if_pos (by rwa [List.append_nil] at u)]; exact expect_pure ..) fun y own => ?_
  · refine le_trans ?_ (low_lift (fun z m o => o ((before z m).imp fun _ => And.right)) _ (.quiet (own_quiet _)))
    simp only [piece, Bond.thin, Ride.run_bind, expect_bind]
    refine expect_mono _ fun o => ?_
    split; swap; · simp [RandomizedOracleAlgorithm.run, expect_pure]
    rename_i agree
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, expect_pure, Option.elim_some, laidAt]
    generalize made : DeterministicOracleAlgorithm.evaluate h (Bond.laid ..) = y
    obtain _ | y := y; · exact zero_le
    by_cases new : Apart (S := S) (y.2 ++ old); swap; · exact (no y new).trans_le zero_le
    obtain ⟨a, b⟩ := Bond.low_keyed (f := E.indicator 1) (old := old) (key := (e, ·)) (Old := fun c => c.1.val < e.val) (Q := fun y => ∃ e' : Fin S.k, e'.val < e.val + 1 ∧ Own e' y)
      ⟨lets, ⟨Prod.mk_right_injective e, fun _ => lt_irrefl _, S.mem_box M⟩, fun j u j' v c => by simpa using (apart _ (mem_states.2 ⟨e, j, u, rfl⟩)).2 _ (mem_states.2 ⟨e, j', v, rfl⟩) c,
        fun y ⟨e', _, o⟩ n => n ⟨e', o⟩, fun j u y a => ⟨e, Nat.lt_succ_self _, .inr ⟨j, u, a⟩⟩⟩ (good.bond e) (known z w e) o _ (whole w e) κ seals
      (fun y b => ⟨⟨e, Nat.lt_succ_self _, .inl b⟩, fun j u => let ⟨_, c⟩ := b; c ▸ zeroth u⟩) (fun x m => by
        obtain ⟨e', lt, o⟩ := before x m
        refine ⟨⟨e', lt.trans (Nat.lt_succ_self _), o⟩, fun j u a => ?_⟩
        obtain o | ⟨j', v, o⟩ := o
        · obtain ⟨_, c⟩ := o; exact zeroth u (c ▸ a)
        · exact lt.ne (congrArg (·.1.val) ((apart _ (mem_states.2 ⟨e', j', v, rfl⟩)).2 _ (mem_states.2 ⟨e, j, u, rfl⟩) (o.eq a))))
      (fun c => List.Subset.trans (List.subset_append_left ..) (lists_wide L e c)) (fun a u b x v => (List.pairwise_append.1 new).2.2 a u x v ⟨e, b⟩) agree.1 made
    exact (le y a).trans ((low_mono fun c u => u.elim (·.trans (Nat.lt_succ_self _)) fun ⟨_, c⟩ => c ▸ Nat.lt_succ_self _).trans b)
  rw [List.append_nil] at own ⊢
  generalize es : (pack y).2 = es' at own
  unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
  rw [Keyed.run_last, expect_map, ending, es]
  split; · exact (expect_pure ..).trans_le zero_le
  rw [Ride.run_map, expect_map]
  have none x (o : ok x) : es'.lookup x = none := lookup_none fun z m e => o ((e ▸ own z m :).imp fun _ => And.right)
  have sim : Sim h (hashWithValues (es'.lookup ·) h) ∅ (rest M L pre run w.1 ((fun j => (w.2 j).2.1, (pack y).1), es')) (realRest z pre run w (pack y).1) Eq := by
    have both {α : Type} {a : ROA α} {β : Type} {k : α → _} {R : β × (last pre M L).State → α → Prop} (v : Avoids h ok a) (r : ∀ y ∈ (a.run h).support, R (k y) y) : Sim h (hashWithValues (es'.lookup ·) h) ∅ (a.bind fun y => .done (k y)) a R :=
      ((sim_same (v.values none)).bind (k' := .done) fun y _ e => Sim.done (e.1 ▸ r y e.2)).right (by rw [Ride.run_bind]; exact (PMF.bind_pure _).symm)
    refine Sim.steps (W := last pre M L) (W' := served pre z) (ok := fun _ => True) (R := fun s s' => s = (es', s') ∧ ∀ y, c.laid s' y ≠ .none → HasUse [6, 23, 24, 26] y) (fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ (fun _ _ _ => trivial) _ _ _ _ _ ⟨rfl, fun y u => absurd (by obtain ⟨a, v, m⟩ := mem_bind mem; obtain ⟨_, -, rfl⟩ := mem_map_run m; exact (tame.begun h a v).1 y) u⟩
    · rintro _ s ⟨rfl, k⟩ x
      show Sim _ _ _ (ask ((es'.lookup x).or (c.laid s x)) ..) (ask (c.laid s x) ..) _
      cases u : c.laid s x; swap
      · obtain ⟨v, m, _, rfl⟩ := k x (u ▸ nofun)
        erw [none _ (seals v m _)]; exact Sim.done ⟨rfl, rfl, k⟩
      cases c : es'.lookup x
      · exact Sim.query rfl fun _ => ⟨by simp [hashWithValues, c], rfl, k⟩
      · exact Sim.skip fun y m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨by simp [hashWithValues, c], rfl, k⟩
    · rintro _ s ⟨rfl, k⟩ b -; exact both ((tame.avoids h ok lets seals node).2 ..) fun y m => ⟨rfl, rfl, (tame.seals h s k).1 b y m⟩
    · rintro _ s ⟨rfl, k⟩ i a; exact both (.quiet ((tame.few.2 _).2 ..)) fun y m => ⟨rfl, rfl, (tame.seals h s k).2 i a y m⟩
  have := sim (E.indicator 1) (E.indicator 1) (fun _ => 0) (fun x => by by_cases m : x ∈ E <;> simp [m]) fun _ _ e => by simp [e]
  rwa [cost_none, expect_zero, add_zero, add_zero] at this
include tame given in
theorem middle_real (E) : let N := S.k * (2 * M + 1); expect (labLaw (S.box M)) (fun L => VerifiableInference.Prob (middle M L z mk pre run false) (Keyed.Gives E)) ≤
    VerifiableInference.Prob ((servedBy pre mk z).experiment run.scheduler run.adversary run.batchCount) E + (N * (2 * 𝐐 + N) : ℕ) * (1 / 2 ^ 256) := by
  intro N
  have len : (S.states M).length = N := by simp [Star.states, List.length_product, N]
  have bad := labels_apart (S.states M) (fun a m => by obtain ⟨e, j, le, rfl⟩ := mem_states.1 m; exact (S.mem_box M).1 j le) fun _ => false
  rw [event_eq, len] at bad
  refine le_trans ?_ ((add_le_add (add_le_add ((Keyed.ahead_le (B := S.box M) _ E).trans (keyed_real z mk pre run E)) (le_refl (2 * (𝐐 * (N * (1 / 2 ^ 256))) : ℝ≥0∞))) bad).trans_eq (by push_cast; ring))
  rw [← expect_const (labLaw (S.box M)) (2 * _), ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ a ∈ S.states M, (L a ≠ fun _ => false) ∧ ∀ b ∈ S.states M, L a = L b → a = b
  swap; · exact (FlashProve.Proof.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_self)
  refine le_trans ((moved ((S.states M).map L) (q := 𝐐) (qb_mono _ ?_ (Nat.le_add_right ..)) (Keyed.run_bound _ _ _ _ _ (qb_mono _ ?_ (Nat.le_add_right ..))) (fun m => let ⟨a, m, e⟩ := List.mem_map.1 m; (apart a m).1 e) fun h off => laid_under run good tame given apart h off E).trans_eq (by rw [List.length_map, len])) le_self_add
  · exact ManyProofsKit.qb_bind (given.few) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => qb_mono _ ((piece_bound good).1 _ _ _) (by omega)) (ending_bound run tame _)
  rw [keyedRun, Keyed.plain_lift]
  refine ManyProofsKit.qb_bind (given.few) fun _ => keach_bound (fun e κ p u => ?_) _ fun _ => ?_ <;> rw [Keyed.plain_lift]
  · exact qb_mono _ (ManyProofsKit.qb_bind (own_quiet _) fun _ => Bond.keyed_bound (good.bond e) _ _ _ _ _ u) (by omega)
  · exact qb_done ((rest_bound (M := M) (L := L) run tame).2 ..) _
local notation "𝐂" => start + Star.m S * (ProverSizes.start once + 2) + Star.k S * 5
include given in
/-- Two bonds seldom have one slot. -/
theorem slots_apart : ∃ g : Hash → ℝ≥0∞, Measurable g ∧ ∫⁻ h, g h ∂uniformRandomOracle ≤ (𝐂 : ℕ) * ((𝐂 : ℕ) * (1 / 2 ^ 256)) ∧ ∀ h, expect ((pre' mk pre).run h) (fun w =>
    eventProbability ((each fun e => (S.bond e).own).run h) {o | ∃ e e', e ≠ e' ∧ ((sealed z w o e).evaluate h).1 = ((sealed z w o e').evaluate h).1}) ≤ g h + (S.k * S.k : ℕ) * (1 / 2 ^ 256) := by
  obtain ⟨g, a, b, c⟩ := clash_rare (a := (pre' mk pre).bind fun w => (each fun e => (S.bond e).own).bind fun o => .done (w, o)) (d := fun x => (List.finRange S.k).mapM (sealed z x.1 x.2)) (q := 𝐂)
    (ManyProofsKit.qb_bind (qb_mono _ (ManyProofsKit.qb_bind (given.few) fun _ => qb_done (qb_each fun _ => own_quiet _) _) le_rfl) fun _ => qb_mono _ (FewAlg.queryBound (few_mapM (c := 5) fun _ _ => Star.few_sealing ..)) (by simp))
  refine ⟨g, a, b, fun h => le_trans ?_ (add_le_add (c h) le_rfl)⟩
  rw [Ride.run_bind, event_bind, ← expect_const ((pre' mk pre).run h) (_ * _), ← expect_add]
  refine expect_mono _ fun w => ?_
  have salts := union_le ((each fun e => (S.bond e).own).run h) (List.finRange S.k ×ˢ List.finRange S.k) (fun x => {o | x.1 ≠ x.2 ∧ (o x.1).2 (1, 0, 1) = (o x.2).2 (1, 0, 1)}) (ε := 1 / 2 ^ 256) fun ⟨e, e'⟩ _ => by
    rw [each_first e fun _ _ => rfl]
    simp only [event_eq, expect_bind, expect_map]
    rw [expect_comm]
    refine (expect_mono _ fun o => le_trans ?_ (heads_fresh (freshIn_withSalts (program := CodeToy.uniform (S.bond e).Tape) (first := 40) (value := (·.2 (1, 0, 1))) (replace := fun s _ => s) fun _ =>
      .inl ⟨1, by omega, 0, (good.bond e).copies.2.2.1.trans' one_le_two, 1, (good.bond e).copies.2.2.2, rfl, fun _ _ => by simp⟩) le_rfl id (fun _ _ => rfl) (bitsOfBytes (tagged 0 ((o e').2 (1, 0, 1) ++ []))))).trans_eq (expect_const ..)
    rw [run_quiet h (fun _ _ => false) _ (own_quiet _), event_eq]
    refine expect_mono _ fun t => ?_
    rw [Set.indicator_apply]; split; swap; · exact zero_le
    obtain ⟨n, u⟩ := ‹_ ∈ _›
    simp only [Function.update_self, Function.update_of_ne n.symm] at u
    rw [Set.indicator_of_mem (by exact ⟨0, [], u ▸ rfl⟩)]; rfl
  rw [List.length_product, List.length_finRange] at salts
  rw [Ride.run_map, event_map']
  refine le_trans ?_ (add_le_add le_rfl salts)
  simp only [event_eq, ← expect_add]
  refine expect_mono _ fun o => ?_
  rw [Set.indicator_apply]; split; swap; · exact zero_le
  obtain ⟨e, e', n, same⟩ := ‹_ ∈ _›
  by_cases s : (o e).2 (1, 0, 1) = (o e').2 (1, 0, 1); · exact (Set.indicator_of_mem (by exact ⟨(e, e'), by simp, n, s⟩) 1).ge.trans le_add_self
  refine (Set.indicator_of_mem (by_contra fun no => s ?_) 1).ge.trans le_self_add
  have all {ok} : ∀ l : List (Fin S.k), Only h ok (l.mapM (sealed z w o)) → ∀ e ∈ l, Only h ok (sealed z w o e) := fun l => by
    induction l with
    | nil => nofun
    | cons _ _ ih => rw [List.mapM_cons]; exact fun u => List.forall_mem_cons.2 ⟨(only_bind.1 u).1, ih (only_bind.1 (only_bind.1 u).2).1⟩
  have u e := all _ (fun _ => id) e (List.mem_finRange e)
  have one {a b} (x : Only h _ (hash a)) (y : Only h _ (hash b)) (e : (hash a).evaluate h = (hash b).evaluate h) : a = b :=
    bitsOfBytes_injective (by_contra fun n => no ⟨_, x _ (.head _), _, y _ (.head _), n, CodeToy.digestBytes_injective e⟩)
  simp only [sealed, sealing, only_bind, evaluate_bind, evaluate_pure] at u same
  have v := (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (one (u e).2.2.2.2.1 (u e').2.2.2.2.1 same)).2
  exact List.append_cancel_right (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (one (u e).2.2.1 (u e').2.2.1
    (List.append_inj' (List.append_inj' v ((length_digestBytes _).trans (length_digestBytes _).symm)).1 ((length_digestBytes _).trans (length_digestBytes _).symm)).2)).2
include tame given in
theorem middle_none (ready' : ReadyBy pre mk z abort) : expect (labLaw (S.box M)) (fun L => VerifiableInference.Prob (middle M L z mk pre run false) {none}) ≤
    S.k * (2 * abort) + (S.k * S.k : ℕ) * (1 / 2 ^ 256) + (𝐂 : ℕ) * ((𝐂 : ℕ) * (1 / 2 ^ 256)) + 1 / 2 ^ 250 := by
  obtain ⟨g, meas', small', slots⟩ := slots_apart (z := z) good given
  obtain ⟨T, meas, small, same⟩ := endRule_rare
  rw [← mean_labels]
  have e := prob_quiet (a := .sample (labels (S.box M)) .done) (fun _ => trivial) (fun i => middle M (labelAt _ i) z mk pre run false) {none}
  rw [show lawOf (.sample _ .done) = unif _ from PMF.bind_pure _] at e
  have : MeasureTheory.IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  refine e.ge.trans ((MeasureTheory.lintegral_mono (g := fun h => S.k * (2 * abort) + (S.k * S.k : ℕ) * (1 / 2 ^ 256) + g h + T.indicator 1 h) fun h => ?_).trans (by
    rw [MeasureTheory.lintegral_add_left (meas'.const_add _), MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_indicator_one meas]; exact add_le_add (add_le_add le_rfl small') small))
  dsimp only
  by_cases m : h ∈ T; · exact (event_le_one ..).trans (by simp [m])
  have finds : SearchesFind h := same h m ▸ searchesFind_on h
  refine le_trans ?_ le_self_add
  erw [event_bind, mean_labels (S.box M) fun L => eventProbability ((middle M L z mk pre run false).run h) {none}]
  simp only [middle, Ride.run_bind, event_bind ((pre' mk pre).run h)]
  rw [expect_comm]
  refine le_trans ?_ ((add_le_add (expect_const ((pre' mk pre).run h) (S.k * (2 * abort))).le (slots h)).trans_eq (by rw [add_comm (g h), add_assoc]))
  rw [← expect_add]
  refine expect_mono_support _ fun w mem => ?_
  obtain ⟨a, u, v⟩ := mem_bind mem; obtain ⟨r, v', rfl⟩ := mem_map_run v
  let w : Pre S c × S.Roots := (a, r); let s := a.2.2
  have ready e : (∀ τ, (S.bond e).Fits τ (s (S.nodeOf e)).1 (whole w e) (known z w e)) ∧ expect (unif _) (fun t => ((S.bond e).attempts (known z w e) t (s (S.nodeOf e)).1 (whole w e false).data (whole w e true).data false).2.dropped) ≤ abort := ready' e h a u _ (mem_each v' _)
  have one L e : eventProbability ((piece M L z w e false).run h) {none} ≤ 2 * eventProbability (unif _) {t | ¬ (S.bond e).Kept (S.coins L e) (s (S.nodeOf e)).1 (whole w e) (known z w e) t} := by
    let B := S.bond e; let τ := S.coins L e; let side := shown L w e; let s := (s (S.nodeOf e)).1; let D := known z w e
    have fits : B.Fits τ s side D := fun c p m => ((ready e).1 τ c p m).trans (congrArg (fun l : Compiler.Bytes => (l.drop 32).take _) (if_pos (lists_wide L e c (List.mem_append_right _ (List.mem_map_of_mem m)))).symm)
    obtain ⟨fits', least⟩ : B.Fits τ s side (B.pick τ s side) ∧ _ := Classical.epsilon_spec (p := fun D => B.Fits τ s side D ∧ ∀ D', B.Fits τ s side D' → B.lost τ s side D ≤ B.lost τ s side D')
      ⟨_, Function.argminOn_mem (B.lost τ s side) {D | B.Fits τ s side D} ⟨D, fits⟩, fun _ => Function.argminOn_le (B.lost τ s side) {D | B.Fits τ s side D}⟩
    have seen : B.seen τ s (B.pick τ s side) = B.seen τ s D := funext₂ fun c p => ite_congr rfl (fun m => (fits' c p m).trans (fits c p m).symm) fun _ => rfl
    have count D : eventProbability (unif _) {t | ¬ B.Kept τ s side D t} = B.lost τ s side D / Fintype.card B.Tape := by
      rw [eventProbability, PMF.toOuterMeasure_uniformOfFintype_apply, Bond.lost, ← Fintype.card_subtype]; congr
    have match' := Classical.epsilon_spec ((matching ((good.bond e).hides τ s side D).1 (seen ▸ ((good.bond e).hides τ s side _).1)).imp fun π k => k.trans
      ((add_le_add le_rfl (show _ ≤ eventProbability (unif _) {t | ¬ B.Kept τ s side D t} by rw [count, count]; exact ENNReal.div_le_div_right (Nat.cast_le.2 (least D fits)) _)).trans_eq (two_mul _).symm))
    refine le_trans ?_ match'
    rw [piece, Bond.thin, Ride.assoc, Ride.run_bind, event_bind, own_law, event_eq]
    refine expect_mono _ fun t => (expect_mono _ fun σ => ?_).trans_eq (expect_const ..)
    split <;> rename_i agree
    swap; · exact (event_le_one ..).trans_eq (Set.indicator_of_mem (by exact agree) 1).symm
    refine event_none fun o m e => ?_
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, Option.elim, laidAt, PMF.mem_support_pure_iff] at m
    exact Option.isSome_iff_ne_none.1 (Bond.laid_some (good.bond _) _ (t, σ) _ _ finds _ _ agree.1) (m.symm.trans e)
  have long e : (whole w e true).statement.length = 96 := by
    unfold whole sideAt Bond.order; split
    exacts [(tame.begun h a u).2 .., given.long h _ _ (mem_each v' _)]
  refine (expect_mono _ fun L => le_trans ?_ (add_le_add ((each_none _).trans (Finset.sum_le_sum fun e _ => one L e)) (pieces_apart (L := L) good h w long))).trans ((expect_add ..).trans_le (add_le_add ?_ (expect_const ..).le))
  · rw [event_bind, event_eq, event_eq, ← expect_add]
    refine expect_mono _ fun y => ?_
    unfold ending; split <;> rename_i c
    exacts [(event_le_one ..).trans (c.elim (fun c => (Set.indicator_of_mem (by exact c) 1).ge.trans le_self_add) fun c => (Set.indicator_of_mem (by exact c) 1).ge.trans le_add_self), event_none fun o m e => by obtain ⟨_, -, rfl⟩ := mem_map_run m; cases e]
  rw [expect_finset_sum]
  refine (Finset.sum_le_card_nsmul _ _ (2 * abort) fun e _ => ?_).trans_eq (by simp)
  simp only [expect_const_mul, event_eq]
  rw [expect_comm]
  refine mul_le_mul_right (le_trans (expect_mono _ fun t => le_of_eq ?_) (ready e).2) _
  have neat := (good.bond e).neat.choose_spec.2 (known z w e) t (s (S.nodeOf e)).1 (whole w e false).data (whole w e true).data
  refine Eq.trans (expect_congr _ fun L => ?_) (((Twin.fair_labels (S.box M) (fun k i => (e, .inr (k, i))) (by simp) (S.mem_box M).2).dropped (given := [false, true].map fun c => (((S.bond e).copy c).1, ((S.bond e).copy c).2, fun place => ([], (S.bond e).word (known z w e) (s (S.nodeOf e)).1 c place))) _ [] [] _ 0 neat.regular fun τ => (neat.short τ _).1).trans (by rw [PMF.tsum_coe, one_mul]))
  unfold Twin.lostAt; split <;> rename_i c
  exacts [Set.indicator_of_notMem (not_not.2 c) _, Set.indicator_of_mem (by exact c) _]
include tame given in
theorem middle_swap (E) : VerifiableInference.Prob (middle M L z mk pre run false) E ≤ VerifiableInference.Prob (middle M L z mk pre run true) E + S.k * swapError guess M asks 𝐐 := by
  refine (Under.each (c := asks + (M * 2 ^ 41 + 5)) (q := start + S.m * (once.start + 2) + (limits.queries + limits.batches * turn)) (a := fun e w => piece M L z w e false) (b := fun e w => piece M L z w e true)
    (fun e => ?_)
    (fun _ _ => ⟨(piece_bound good).1 _ _ _, (piece_bound good).1 _ _ _⟩)).use (fun w => w) le_rfl (given.few) (ending_bound run tame) _
  unfold piece
  refine Under.then (c := M * 2 ^ 41 + 5) (Under.mono (swap (good.bond e) _ 𝐐) ?_) (fun w => matched L z w e) fun _ => laid_bound _ _
  have := Nat.mul_le_mul_left S.k (show asks + (M * 2 ^ 41 + 5) ≤ asks + (M * 2 ^ 41 + 6) by omega); unfold total; omega
omit good in
theorem middle_last (E) : VerifiableInference.Prob (middle M L z mk pre run true) (Keyed.Gives E) ≤ VerifiableInference.Prob ((lastBy M L mk pre).experiment run.scheduler run.adversary run.batchCount) E := by
  rw [show (lastBy M L mk pre).experiment run.scheduler run.adversary run.batchCount = pre.bind fun w => (moreBy M L mk (cut L w.2.2)).bind (rest M L pre run w) by
    exact (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => Kits.steps_start (last pre M L) ..))))]
  refine prob_mono fun h => ?_
  simp only [middle, moreBy, pre', Star.after, Ride.run_bind, event_eq, Keyed.gives, expect_bind, expect_map, RandomizedOracleAlgorithm.run, expect_pure]
  refine expect_mono _ fun w => expect_mono _ fun r => (each_sub (fun e F none => shown_eq L (w, r) e ▸ piece_picked h (w, r) e F none) _ fun y i u => by rw [ending, if_pos (.inl ⟨i, u⟩)]; exact expect_pure ..).trans (expect_mono _ fun y => ?_)
  unfold ending; split
  exacts [(expect_pure ..).trans_le zero_le, by rw [Ride.run_map, expect_map]; rfl]
include tame given in
theorem served_last (ready : ReadyBy pre mk z abort) : let P := VerifiableInference.Prob ((servedBy pre mk z).experiment run.scheduler run.adversary run.batchCount)
    let J E := expect (labLaw (S.box M)) fun L => VerifiableInference.Prob ((lastBy M L mk pre).experiment run.scheduler run.adversary run.batchCount) E
    ∀ E, P E ≤ J E + bondError S M abort guess once asks start turn limits.batches limits.queries ∧ J E ≤ P E + bondError S M abort guess once asks start turn limits.batches limits.queries := by
  intro P J
  have whole E : P E + P Eᶜ = 1 := prob_compl ..
  have whole' E : J E + J Eᶜ = 1 := by simp only [J, ← expect_add, prob_compl, expect_const]
  have cancel {a b c : ℝ≥0∞} (u : c ≤ 1) (v : a + c ≤ b + c) : a ≤ b := (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top u)).1 v
  suffices one : ∀ E, P E ≤ J E + _ from fun E => ⟨one E, cancel (le_add_self.trans_eq (whole' E)) (by rw [whole', ← whole E, add_assoc, add_comm _ (J Eᶜ)]; exact add_le_add le_rfl (one _))⟩
  intro E
  let V F := expect (labLaw (S.box M)) fun L => VerifiableInference.Prob (middle M L z mk pre run false) F
  have all : 1 ≤ V (Keyed.Gives E) + V {none} + V (Keyed.Gives Eᶜ) := by
    simp only [V, ← expect_add, prob_eq_lrun, pr_eq_expect]
    refine (expect_const _ 1).ge.trans (expect_mono _ fun L => (expect_const _ 1).ge.trans (expect_mono _ fun o => ?_))
    obtain _ | v := o <;> [skip; by_cases v ∈ E] <;> simp [Keyed.Gives, *]
  have up : V (Keyed.Gives E) ≤ J E + (S.m * rootError abort once 𝐐 + S.k * swapError guess M asks 𝐐) :=
    (expect_mono _ fun L => (middle_swap run good tame given _).trans ((add_le_add ((middle_last run E).trans le_self_add) le_rfl).trans_eq (add_assoc ..))).trans_eq ((expect_add ..).trans (congrArg _ (expect_const ..)))
  refine cancel (le_add_self.trans_eq (whole E)) ((whole E).trans_le (all.trans ((add_le_add (add_le_add up (middle_none run good tame given ready)) (middle_real run good tame given Eᶜ)).trans_eq ?_)))
  simp only [bondError, total]; push_cast; ring
omit run
/-- **Worlds that are near when copies are opened are near with bonds on given roots.** -/
theorem bonds_below {c' : Star.Layer I} {other : ROA (Pre S c')} {z z'} (tame : Tame pre first start' turn) (tame' : Tame other first start' turn) (given : Begun mk pre (start + S.m * (once.start + 2))) (given' : Begun mk other (start + S.m * (once.start + 2)))
    (ready : ReadyBy pre mk z abort) (ready' : ReadyBy other mk z' abort) {ε} (near : ∀ L, Below (lastBy M L mk pre) (lastBy M L mk other) limits ε) :
    Below (servedBy pre mk z) (servedBy other mk z') limits (ε + 2 * bondError S M abort guess once asks start turn limits.batches limits.queries) := fun run E =>
  (served_last run good tame given ready E).1.trans ((add_le_add ((expect_mono _ fun L => near L run E).trans (((expect_add ..).trans (congrArg _ (expect_const ..))).trans_le
    (add_le_add (served_last run good tame' given' ready' E).2 le_rfl))) le_rfl).trans_eq (by ring))
theorem more_bound {cost} (few : ∀ j, (mk j).QueryBound cost) (L s) : (moreBy M L mk s).QueryBound (S.m * cost + S.k * (asks + (M * 2 ^ 41 + 5))) :=
  ManyProofsKit.qb_bind (qb_each few) fun _ => qb_done (qb_each fun e => Nat.zero_add (asks + _) ▸ ManyProofsKit.qb_bind (own_quiet _) fun _ =>
    ManyProofsKit.qb_bind (FewAlg.queryBound (few_inner (good.bond e) ..)) fun a => laid_bound _ _ (some a)) _
end FlashProve.Compiler.Joint.Lay.Given
