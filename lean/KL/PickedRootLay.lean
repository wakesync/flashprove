-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootLay.lean: KL/JointLay under a table of given answers. The first inputs of bonds must miss the table. -/
import KL.JointLay
import KL.PickedRootSolo
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint.Lay.At
export Star.At (Given table size law stuck Below Under prob_eq_lrun prob_quiet prob_mono prob_compl moved held seen mem_seen listed root_hop swap thread_after own_anew each_anew)
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK Star
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
open Function (update update_self update_of_ne)
attribute [-simp] evaluate_hash
attribute [local irreducible] box low Star.At.Under
local notation "Pr" => Star.At.Chance
variable [Given] {Report : Type} {I : Interface} {S : Star Report} (M : ℕ) (L : S.Key → Digest) (z : S.Secrets) {c : Star.Layer I} (pre : ROA (Pre S c)) {limits : Limits I.Mode} (run : Run (I.also S.Files) limits)
variable (S) in
/-- First inputs of bonds differ and miss the table. -/
def New (es : Entries) : Prop := Apart (S := S) es ∧ ∀ a ∈ es, ∀ e, (S.bond e).Begins a.1 → table a.1 = none
def ending (w : Pre S c × S.Roots) (y : Fin S.k → Option (List Compiler.Bytes × Entries)) :=
  if (∃ e, y e = none) ∨ ¬ New S (pack y).2 then .done none else (rest M L pre run w.1 ((fun j => (w.2 j).2.1, (pack y).1), (pack y).2)).bind fun v => .done (some v)
def middle (other : Bool) := (pre' z pre).bind fun w => (each fun e => piece M L z w e other).bind (ending M L pre run w)
variable (S) in
/-- As Joint.bondError. -/
def bondError (M : ℕ) (abort guess : ℝ≥0∞) (once : ProverSizes) (asks start turn b q : ℕ) : ℝ≥0∞ :=
  let Q := total S M once.start asks start turn b q; let N := S.k * (2 * M + 1); let C := 2 * size + (start + S.m * (once.start + 2)) + S.k * 6 + 5
  S.m * rootError abort once (Q + size) + S.k * swapError guess M asks (Q + size) + S.k * (2 * abort) + (N * (3 * Q + N + 2 * size) + S.k * (3 * C) : ℕ) * (1 / 2 ^ 256) + law stuck
theorem keyed_real (E) : Pr (keyedRun z pre run).plain (Keyed.Gives E) ≤ Pr ((served pre z).experiment run.scheduler run.adversary run.batchCount) E := prob_mono fun h => by
  have e : (served pre z).experiment run.scheduler run.adversary run.batchCount = (pre' z pre).bind fun w =>
      (each fun e => (S.bond e).own.bind fun o => ((S.bond e).make (known z w e) o (w.1.2.2 (S.nodeOf e)).1 (whole w e)).asExperimentStep).bind (realRest z pre run w) := by
    refine (Ride.assoc ..).trans ?_
    simp only [pre', filesFrom, Ride.assoc]
    exact congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..)))
  simp only [e, keyedRun, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
  refine expect_mono _ fun w => (keach_plain (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (fun e κ => ?_) _).trans (expect_mono _ fun y => ?_)
  · simp only [Keyed.plain_lift, Ride.run_bind, Ride.run_step, expect_bind, expect_pure]
    exact expect_mono _ fun o => Bond.plain_keyed ..
  · rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
variable {M L z pre} {first room abort guess once asks start turn} (good : Good S first room abort guess once M asks) (tame : Tame pre first start turn)
include tame in
theorem ending_bound (w y) : (ending M L pre run w y).QueryBound (limits.queries + limits.batches * turn) := by unfold ending; split; exacts [trivial, qb_done ((rest_bound run tame).1 ..) _]
include good
local notation "𝐐" => total S M (ProverSizes.start once) asks start turn (VerifiableInference.Limits.batches limits) (VerifiableInference.Limits.queries limits)
include tame in
theorem laid_under (apart : ∀ a ∈ S.states M, (L a ≠ fun _ => false) ∧ ∀ b ∈ S.states M, L a = L b → a = b) (unseen : ∀ a ∈ S.states M, L a ∉ seen Star.At) (h : Hash) (off : ∀ x, h x ∉ (S.states M).map L) (E) :
    eventProbability ((middle M L z pre run false).run h) (Keyed.Gives E) ≤ eventProbability (((keyedRun z pre run).run (S.box M) L [] [] (List.map Prod.fst Star.At.Given.list)).run h) (Keyed.Gives E) := by
  let Own e y := ((S.bond e).Begins y ∧ table y = none) ∨ ∃ j ≤ 2 * M, Star.At (L (e, .inl j)) y
  let ok y := ¬ ∃ e, Own e y
  have zero : digestBytes (fun _ => false) = zeros := congrArg (littleEndian 32) (Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ofBits])
  have zeroth {label d e j} (le : j ≤ 2 * M) : ¬ Star.At (L (e, .inl j)) (chainInput zeros label d) := fun a => (apart _ (mem_states.2 ⟨e, j, le, rfl⟩)).1 (a.eq (zero ▸ at_chain ..))
  have form {y} (o : ¬ ok y) : ∃ u ∈ [2, 3, 8, 12], ∃ b, y = hashInput u b := by
    obtain ⟨e, ⟨⟨d, rfl⟩, -⟩ | ⟨j, -, u, m, _, rfl⟩⟩ := not_not.1 o
    exacts [⟨2, by simp, _, rfl⟩, ⟨u, m, _, rfl⟩]
  have use u (m : u < 128 ∧ u ∉ [2, 3, 8, 12]) x : ok (bitsOfBytes (tagged u x)) := by_contra fun o => by
    obtain ⟨v, m', b, e⟩ := form o; exact m.2 ((hashInput_inj m.1 (by simp at m'; omega) e).1 ▸ m')
  have new {y x e j} (le : j ≤ 2 * M) (a : Star.At (h y) x) : ¬ Star.At (L (e, .inl j)) x := fun b => off y (List.mem_map.2 ⟨_, mem_states.2 ⟨e, j, le, rfl⟩, b.eq a⟩)
  have lets : Lets' h ok := ⟨fun b even => by_contra fun o => let ⟨_, _, _, e⟩ := form o; HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by simp at m ⊢; omega),
    fun y label m data ⟨e, o⟩ => o.elim (fun ⟨⟨d, u⟩, _⟩ => (good.bond e).label.2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (good.bond e).label.1 u).2.1 ▸ m))
      fun ⟨j, le, a⟩ => new le (at_chain ..) a,
    fun y u m x ⟨e, o⟩ => o.elim (fun ⟨⟨d, v⟩, _⟩ => by have := (hashInput_inj (by simp at m; omega) (by norm_num) v).1; simp [this] at m) fun ⟨j, le, a⟩ => new le ⟨u, .tail _ m, x, rfl⟩ a⟩
  have seals : Seals ok := fun u m => use u (by simp at m ⊢; omega)
  have part {N A} {p : Committed N A} {y} (b : Begins p y) : ∃ l d, y = chainInput zeros l d := let ⟨_, b⟩ := b; b.elim (⟨_, _, ·⟩) (⟨_, _, ·.2⟩)
  have node y (b : first y) : ok y := fun ⟨e, o⟩ => o.elim (fun o => (good.apart e y o.1).1 b) fun ⟨j, le, a⟩ => by obtain ⟨_, _, rfl⟩ := good.form y b; exact zeroth le a
  have begins : Avoids h ok (pre' z pre) := (tame.avoids h ok lets seals node).1.bind fun _ _ =>
    (Avoids.each fun j => Stock.avoids_make lets (good.stock j) (fun y b ⟨e, o⟩ => o.elim (fun o => (good.apart e y o.1).2 j b) fun ⟨_, le, a⟩ => by obtain ⟨_, _, rfl⟩ := part b; exact zeroth le a) _).map _
  simp only [event_eq, Keyed.gives, middle, Ride.run_bind, expect_bind]
  refine le_trans (expect_mono_support _ fun w mem => ?_) ((low_lift (U := fun c => c.1.val < 0) nofun _ begins).trans (low_le _ nofun fun y u ⟨e, o⟩ => o.elim (fun o => held.2 u o.2) fun ⟨j, le, a⟩ => unseen _ (mem_states.2 ⟨e, j, le, rfl⟩) (mem_seen (R := Star.At) (fun _ _ _ => Star.At.eq) a (held.2 u))))
  refine keach_low (P := New S) (fun _ _ p => ⟨(List.pairwise_append.1 p.1).2.1, fun a m => p.2 a (List.mem_append_right _ m)⟩) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ Own e z.1) (U := fun i (c : S.Key) => c.1.val < i) (fun e old before κ G no le => ?_) [] nofun _ _
    (fun y u => by rw [ending, if_pos (by rwa [List.append_nil] at u)]; exact expect_pure ..) fun y own => ?_
  · refine le_trans ?_ (low_lift (fun z m o => o ((before z m).imp fun _ => And.right)) _ (.quiet (own_quiet _)))
    simp only [piece, Bond.thin, Ride.run_bind, expect_bind]
    refine expect_mono _ fun o => ?_
    split; swap; · simp [RandomizedOracleAlgorithm.run, expect_pure]
    rename_i agree
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, expect_pure, Option.elim_some, laidAt]
    generalize made : DeterministicOracleAlgorithm.evaluate h (Bond.laid ..) = y
    obtain _ | y := y; · exact zero_le
    by_cases new : New S (y.2 ++ old); swap; · exact (no y new).trans_le zero_le
    obtain ⟨a, b⟩ := Star.At.low_keyed (f := E.indicator 1) (old := old) (key := (e, ·)) (Old := fun c => c.1.val < e.val) (Q := fun y => ∃ e' : Fin S.k, e'.val < e.val + 1 ∧ Own e' y)
      ⟨lets, ⟨Prod.mk_right_injective e, fun _ => lt_irrefl _, S.mem_box M⟩, fun j u j' v c => by simpa using (apart _ (mem_states.2 ⟨e, j, u, rfl⟩)).2 _ (mem_states.2 ⟨e, j', v, rfl⟩) c,
        fun y ⟨e', _, o⟩ n => n ⟨e', o⟩, fun j u y a => ⟨e, Nat.lt_succ_self _, .inr ⟨j, u, a⟩⟩⟩ (good.bond e) (known z w e) o _ (whole w e) κ seals
      (fun x m => by
        obtain ⟨e', lt, o⟩ := before x m
        refine ⟨⟨e', lt.trans (Nat.lt_succ_self _), o⟩, fun j u a => ?_⟩
        obtain o | ⟨j', v, o⟩ := o
        · obtain ⟨⟨_, c⟩, -⟩ := o; exact zeroth u (c ▸ a)
        · exact lt.ne (congrArg (·.1.val) ((apart _ (mem_states.2 ⟨e', j', v, rfl⟩)).2 _ (mem_states.2 ⟨e, j, u, rfl⟩) (o.eq a))))
      (fun c => List.Subset.trans (List.subset_append_left ..) (lists_wide L e c)) (fun a u b => ⟨⟨⟨e, Nat.lt_succ_self _, .inl ⟨b, new.2 a (List.mem_append_left _ u) e b⟩⟩, fun j u => let ⟨_, c⟩ := b; c ▸ zeroth u⟩, fun x v => (List.pairwise_append.1 new.1).2.2 a u x v ⟨e, b⟩⟩) agree.1 made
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
include tame in
theorem middle_real (E) : let N := S.k * (2 * M + 1); expect (labLaw (S.box M)) (fun L => Pr (middle M L z pre run false) (Keyed.Gives E)) ≤
    Pr ((served pre z).experiment run.scheduler run.adversary run.batchCount) E + (N * (3 * 𝐐 + N + 2 * size) : ℕ) * (1 / 2 ^ 256) := by
  intro N
  have len : (S.states M).length = N := by simp [Star.states, List.length_product, N]
  have box a (m : a ∈ S.states M) : a ∈ S.box M := by obtain ⟨e, j, le, rfl⟩ := mem_states.1 m; exact (S.mem_box M).1 j le
  have bad := labels_apart (S.states M) box fun _ => false
  let Y := seen Star.At ++ List.map Prod.snd Star.At.Given.list
  have bad' := union_le (labLaw (S.box M)) (S.states M ×ˢ Y) (fun z => {L | L z.1 = z.2}) fun z u => label_rare (box _ (List.mem_product.1 u).1) (fun _ => z.2) fun _ _ => rfl
  rw [event_eq, List.length_product, len, show Y.length = 2 * size by simp [Y, seen, two_mul]] at bad'
  rw [event_eq, len] at bad
  refine le_trans ?_ ((add_le_add (add_le_add ((Star.At.ahead_le (B := S.box M) _ E).trans (keyed_real z pre run E)) (le_refl (3 * (𝐐 * (N * (1 / 2 ^ 256))) : ℝ≥0∞))) (add_le_add bad bad')).trans_eq (by push_cast; ring))
  rw [← expect_const (labLaw (S.box M)) (3 * _), ← expect_add, ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ a ∈ S.states M, (L a ≠ fun _ => false) ∧ ∀ b ∈ S.states M, L a = L b → a = b
  swap; · exact (Star.At.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_left le_self_add)
  by_cases met : ∃ z ∈ S.states M ×ˢ Y, L z.1 = z.2; · exact (Star.At.prob_le_one ..).trans (le_add_left (le_add_left (Set.indicator_of_mem (by exact met) 1).ge))
  replace met a (u : a ∈ S.states M) (v : L a ∈ Y) : False := met ⟨(a, L a), List.mem_product.2 ⟨u, v⟩, rfl⟩
  refine le_trans ((moved ((S.states M).map L) (q := 𝐐) (c := .done ()) (G := ∅) (qb_mono _ ?_ (Nat.le_add_right ..)) (Keyed.run_bound _ _ _ _ _ (qb_mono _ ?_ (Nat.le_add_right ..))) trivial (fun m => let ⟨a, m, e⟩ := List.mem_map.1 m; (apart a m).1 e)
    (fun _ _ n u => let ⟨a, u, e⟩ := List.mem_map.1 u; met a u (e ▸ List.mem_append_right _ (List.mem_map_of_mem (f := (·.2)) (listed n))))
    fun h off => (laid_under run good tame apart (fun a u v => met a u (List.mem_append_left _ v)) h off E).trans le_self_add).trans_eq (by rw [List.length_map, len]; simp [Star.At.Chance, eventProbability])) le_self_add
  · exact ManyProofsKit.qb_bind (pre_bound' good tame) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => qb_mono _ ((piece_bound good).1 _ _ _) (by omega)) (ending_bound run tame _)
  rw [keyedRun, Keyed.plain_lift]
  refine ManyProofsKit.qb_bind (pre_bound' good tame) fun _ => keach_bound (fun e κ p u => ?_) _ fun _ => ?_ <;> rw [Keyed.plain_lift]
  · exact qb_mono _ (ManyProofsKit.qb_bind (own_quiet _) fun _ => Bond.keyed_bound (good.bond e) _ _ _ _ _ u) (by omega)
  · exact qb_done ((rest_bound (M := M) (L := L) run tame).2 ..) _
omit good in
/-- A digest 128 bytes before the end of a first input. -/
def Slot (label : String) (d : Digest) (y : BitString) : Prop := ∃ a b : Compiler.Bytes, b.length = 128 ∧ y = chainInput zeros label (a ++ digestBytes d ++ b)
omit good in
variable (z) in
def Met (h : Hash) (w : Pre S c × S.Roots) : Set (∀ e, (S.bond e).Tape × Salts) := {o | ∃ e, let slot e := ((sealed z w o e).evaluate h).1; slot e ∈ (seen (Slot (S.bond e).label)).map digestBytes ∨ ∃ e' ≠ e, slot e = slot e'}
local notation "𝐂" => 2 * size + (start + Star.m S * (ProverSizes.start once + 2)) + Star.k S * 6 + 5
include tame in
/-- The slot of a bond is seldom that of another, or in the table. -/
theorem slots_apart : ∃ g : Hash → ℝ≥0∞, Measurable g ∧ ∫⁻ h, g h ∂law ≤ (S.k * (3 * (𝐂)) : ℕ) * (1 / 2 ^ 256) ∧ ∀ h, expect ((pre' z pre).run h) (fun w => eventProbability ((each fun e => (S.bond e).own).run h) (Met z h w)) ≤ g h := by
  have quiet : (each fun e => (S.bond e).own).QueryBound 0 := qb_each (c := 0) fun _ => own_quiet _
  have one e := thread_after (pre_bound' (z := z) good tame) quiet (set := fun o s => update o e ((o e).1, update (o e).2 (1, 0, 1) s)) (each_anew (h := fun _ _ => false) (f := fun e => (S.bond e).own) e (set := fun r s => (r.1, update r.2 (1, 0, 1) s)) (own_anew (good.bond e).copies.2.2)) (q := 3 + S.k * 5) (s := size + S.k)
    (fun w o => let s := (S.bond e).seat (known z w e) (o e); do
      let reply ← Compiler.hash (tagged 23 (s.replySalt ++ s.replyMask))
      let request ← Compiler.hash (tagged 6 (s.salt ++ s.masks ++ (S.bond e).head ++ reply ++ (S.bond e).text))
      let verdict ← Compiler.hash (tagged 24 (s.verdictSalt ++ s.verdictMasks))
      let rest ← ((List.finRange S.k).filter (· ≠ e)).mapM fun e' => do pure (digestIn (← sealed z w o e').1 0)
      pure ((fun salt => bitsOfBytes (tagged 26 (salt ++ zeros)), [fun d => bitsOfBytes (tagged 22 (request ++ digestBytes d ++ verdict))]), seen (Slot (S.bond e).label) ++ rest))
    (fun w o => by
      have short : ((List.finRange S.k).filter (· ≠ e)).length ≤ S.k := (List.length_filter_le ..).trans_eq List.length_finRange
      refine step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_mapM (c := 5) fun _ _ => step (Star.few_sealing ..) (fun _ _ => done trivial) le_rfl) (fun r u => done ⟨⟨fun _ _ _ _ v => ?_, List.forall_mem_singleton.2 fun _ _ v => ?_, le_rfl⟩, ?_⟩) ?_) ?_) ?_) ?_
      · exact List.append_cancel_right (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (bitsOfBytes_injective v)).2
      · exact CodeToy.digestBytes_injective (List.append_cancel_left (List.append_cancel_right (HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) (bitsOfBytes_injective v)).2))
      · simp only [List.length_append, seen, List.length_map, u]; exact Nat.add_le_add_left short _
      all_goals omega)
    (E := fun h w => {o | let slot e := ((sealed z w o e).evaluate h).1; slot e ∈ (seen (Slot (S.bond e).label)).map digestBytes ∨ ∃ e' ≠ e, slot e = slot e'}) fun h w o s _ m => by
      have up i (n : i ≠ (1, 0, 1)) : update (o e).2 (1, 0, 1) s i = (o e).2 i := update_of_ne n ..
      have other e' (n : e' ≠ e) : sealed z w (update o e ((o e).1, update (o e).2 (1, 0, 1) s)) e' = sealed z w o e' := by simp only [sealed, update_of_ne n]
      simp only [Set.mem_ofPred_eq] at m
      generalize v : ((sealed z w _ e).evaluate h).1 = slot at m
      simp only [sealed, sealing, Bond.seat, update_self, up (0, 0, 0) (by decide), up (0, 0, 1) (by decide), up (1, 0, 0) (by decide), evaluate_bind, evaluate_pure] at v
      simp only [evaluate_bind, evaluate_pure, Bond.seat, evaluate_mapM]
      refine List.mem_append.2 (m.imp (fun m => (List.mem_map_of_injective CodeToy.digestBytes_injective).1 (by rw [← v] at m; exact m)) fun ⟨e', n, u⟩ => List.mem_map.2 ⟨e', List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true n⟩, ?_⟩)
      rw [← other e' n, ← u, ← v]; exact Twin2.Seals.digestIn_digestBytes _
  choose g a b d using one
  refine ⟨fun h => ∑ e, g e h, Finset.measurable_sum _ fun e _ => a e, (MeasureTheory.lintegral_finsetSum _ fun e _ => a e).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun e _ => b e).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]; exact mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))) _)), fun h => le_trans ?_ (Finset.sum_le_sum fun e _ => d e h)⟩
  rw [← expect_finset_sum, run_quiet h (fun _ _ => false) _ quiet]
  exact expect_mono _ fun w => (event_mono _ fun o _ m => Set.mem_iUnion.2 m).trans (MeasureTheory.measure_iUnion_fintype_le ..)
theorem pieces_apart (h) (w : Pre S c × S.Roots) (long : ∀ e, (whole w e true).statement.length = 96) : eventProbability ((each fun e => piece M L z w e false).run h) {y | ¬ New S (pack y).2} ≤
    eventProbability ((each fun e => (S.bond e).own).run h) (Met z h w) := by
  let φ e (o : (S.bond e).Tape × Salts) := if (S.bond e).Agree (S.coins L e) (matched L z w e) o.1 then
    ((S.bond e).laid (fun j => L (e, .inl j)) (S.coins L e) M (shown L w e) (((S.bond e).inner (S.coins L e) (w.1.2.2 (S.nodeOf e)).1 (shown L w e) (known z w e) o).evaluate h)).evaluate h else none
  rw [each_map (h := h) (f := fun e => (S.bond e).own) φ fun e => ?_, event_map']
  swap
  · rw [piece, Bond.thin, Ride.assoc, Ride.run_bind]
    refine congrArg _ (funext fun o => ?_)
    simp only [φ, Function.comp]; split; swap; · rfl
    simp only [cond, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, Option.elim_some, laidAt]; rfl
  refine event_mono _ fun o _ => Not.imp_symm fun no => ?_
  have form e : ∃ more options, (φ e (o e)).elim [] (·.2) <+: more ++ [(chainInput zeros (S.bond e).label ((S.bond e).stated (shown L w e) ((sealed z w o e).evaluate h).1 options), L (e, .inl 0))] ∧ ∀ a ∈ more, ¬ ∃ e, (S.bond e).Begins a.1 := by
    cases c : φ e (o e); · exact ⟨[], [], List.nil_prefix, nofun⟩
    obtain ⟨more, u, v⟩ := Bond.laid_later _ (Option.ite_none_right_eq_some.1 c).2
    simp only [Bond.inner, evaluate_bind, evaluate_pure] at u
    refine ⟨more, _, ⟨[], (List.append_nil _).trans u⟩, fun a m ⟨e', d, x⟩ => ?_⟩
    obtain ⟨_, ⟨label, m, _, y⟩ | ⟨cell, y⟩⟩ := v a m
    · exact (good.bond e').label.2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (good.bond e').label.1 (y.symm.trans x)).2.1 ▸ m)
    · exact chain_cell cell (x.symm.trans y)
  choose more options u v using form
  refine ⟨?_, fun a m e' f => by_contra fun n => ?_⟩; swap
  · obtain ⟨l, m, m'⟩ := List.mem_flatten.1 m; obtain ⟨e, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
    obtain rfl := List.mem_singleton.1 ((List.mem_append.1 ((u e).subset m')).resolve_left fun m => v _ _ m ⟨e', f⟩)
    have fit := (good.bond e).label.1
    obtain ⟨d, k⟩ : ∃ d, ((sealed z w o e).evaluate h).1 = digestBytes d := by simp only [sealed, sealing, evaluate_bind, evaluate_pure]; exact ⟨_, rfl⟩
    refine no ⟨e, .inl (List.mem_map.2 ⟨d, (mem_seen (fun _ _ _ ⟨_, _, l, e⟩ ⟨_, _, l', e'⟩ => CodeToy.digestBytes_injective (List.append_inj' (List.append_inj'
      (chainInput_inj length_zeros length_zeros fit fit (e.symm.trans e')).2.2 (l.trans l'.symm)).1 ((length_digestBytes _).trans (length_digestBytes _).symm)).2) ⟨(S.bond e).configuration ++ (shown L w e false).statement ++ options e, zeros ++ (shown L w e true).statement, ?_, ?_⟩ n), k.symm⟩)⟩
    · rw [List.length_append, length_zeros]; exact congrArg _ (long e)
    · rw [k]; simp only [Bond.stated, ← List.append_assoc]
  refine List.pairwise_flatten.2 ⟨fun l m => ?_, List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun e e' lt a m b m' f c => no ⟨e', .inr ⟨e, lt.ne, ?_⟩⟩)⟩
  · obtain ⟨e, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 m)
    exact (List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a m _ _ f => absurd f (v e a m), List.pairwise_singleton .., fun a m _ _ f => absurd f (v e a m)⟩).sublist (u e).sublist
  obtain rfl := List.mem_singleton.1 ((List.mem_append.1 ((u e').subset m)).resolve_left fun m => v _ _ m f)
  obtain rfl := List.mem_singleton.1 ((List.mem_append.1 ((u e).subset m')).resolve_left fun m => v _ _ m (c ▸ f))
  have := (chainInput_inj length_zeros length_zeros (good.bond _).label.1 (good.bond _).label.1 c).2.2
  simp only [Bond.stated, ← List.append_assoc] at this
  exact (List.append_inj' (List.append_cancel_right (List.append_inj' this ((long e').trans (long e).symm)).1) ((length_digestBytes _).trans (length_digestBytes _).symm)).2
include tame in
theorem middle_none (ready' : Ready pre z abort) : expect (labLaw (S.box M)) (fun L => Pr (middle M L z pre run false) {none}) ≤
    S.k * (2 * abort) + (S.k * (3 * (𝐂)) : ℕ) * (1 / 2 ^ 256) + law stuck := by
  obtain ⟨g, meas', small', slots⟩ := slots_apart (z := z) good tame
  obtain ⟨T, meas, small, same⟩ := Star.At.ruled
  rw [← mean_labels]
  have e := prob_quiet (a := .sample (labels (S.box M)) .done) (fun _ => trivial) (fun i => middle M (labelAt _ i) z pre run false) {none}
  rw [show lawOf (.sample _ .done) = unif _ from PMF.bind_pure _] at e
  refine e.ge.trans ((MeasureTheory.lintegral_mono (g := fun h => S.k * (2 * abort) + g h + T.indicator 1 h) fun h => ?_).trans (by
    rw [MeasureTheory.lintegral_add_left (meas'.const_add _), MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one, MeasureTheory.lintegral_indicator_one meas]; exact add_le_add (add_le_add le_rfl small') small))
  dsimp only
  by_cases m : h ∈ T; · exact (event_le_one ..).trans (by simp [m])
  have finds : SearchesFind h := same h m ▸ searchesFind_on h
  refine le_trans ?_ le_self_add
  erw [event_bind, mean_labels (S.box M) fun L => eventProbability ((middle M L z pre run false).run h) {none}]
  simp only [middle, Ride.run_bind, event_bind ((pre' z pre).run h)]
  rw [expect_comm]
  refine le_trans ?_ (add_le_add (expect_const ((pre' z pre).run h) (S.k * (2 * abort))).le (slots h))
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
    exacts [(tame.begun h a u).2 .., (side_length (Report := Report) h).2 _ _ _ (mem_each v' _)]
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
include tame in
theorem middle_swap (E) : Pr (middle M L z pre run false) E ≤ Pr (middle M L z pre run true) E + S.k * swapError guess M asks (𝐐 + size) := by
  refine (Star.At.Under.each (c := asks + (M * 2 ^ 41 + 5)) (q := start + S.m * (once.start + 2) + (limits.queries + limits.batches * turn)) (a := fun e w => piece M L z w e false) (b := fun e w => piece M L z w e true)
    (fun e => ?_)
    (fun _ _ => ⟨(piece_bound good).1 _ _ _, (piece_bound good).1 _ _ _⟩)).use (fun w => w) le_rfl (pre_bound' good tame) (ending_bound run tame) _
  unfold piece
  refine Star.At.Under.then (c := M * 2 ^ 41 + 5) (Star.At.Under.mono (swap (good.bond e) _ 𝐐) ?_) (fun w => matched L z w e) fun _ => laid_bound _ _
  have := Nat.mul_le_mul_left S.k (show asks + (M * 2 ^ 41 + 5) ≤ asks + (M * 2 ^ 41 + 6) by omega); unfold total; omega
omit good in
theorem middle_rooted (E) : Pr (middle M L z pre run true) (Keyed.Gives E) ≤ Pr (rooted M L pre run z.y) E := prob_mono fun h => by
  simp only [middle, rooted, pre', Star.after, Ride.run_bind, event_eq, Keyed.gives, expect_bind, each_map (h := h) (h' := h) (g := fun j => (S.stock j).shown (z.y j) (S.atStock (S.coins L) j)) _ fun _ => Ride.run_map ..,
    expect_map, RandomizedOracleAlgorithm.run, expect_pure]
  refine expect_mono _ fun w => expect_mono _ fun r => (each_sub (fun e F none => shown_eq L (w, r) e ▸ piece_picked h (w, r) e F none) _ fun y i u => by rw [ending, if_pos (.inl ⟨i, u⟩)]; exact expect_pure ..).trans (expect_mono _ fun y => ?_)
  unfold ending; split
  exacts [(expect_pure ..).trans_le zero_le, by rw [Ride.run_map, expect_map]; rfl]
include tame in
theorem rooted_last (E) : Pr (rooted M L pre run z.y) E ≤ Pr ((last pre M L).experiment run.scheduler run.adversary run.batchCount) E + S.m * rootError abort once (𝐐 + size) := by
  have shown j y l : ((S.stock j).shown y l).QueryBound (once.start + 2) := qb_done (make_bound good _ _) _
  rw [show (last pre M L).experiment run.scheduler run.adversary run.batchCount = rooted M L pre run fun j => (S.stock j).blank by
    exact (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (Ride.assoc ..)))]
  refine (Star.At.Under.each (c := once.start + 2) (fun j => Star.At.Under.mono (root_hop (good.stock j) (z.y j) (fun x m => ?_) (good.few (S.coins L) j) 𝐐) ?_) (fun _ _ => ⟨shown _ _ _, shown _ _ _⟩)).use
    (fun _ => ()) le_rfl tame.few.1 (fun _ _ => ManyProofsKit.qb_bind (qb_done (qb_each fun _ => (piece_bound (z := z) (c := c) good).2 _ _ _) _) ((rest_bound run tame).1 _)) E
  swap; · have := Nat.mul_le_mul_left S.k (show asks + (M * 2 ^ 41 + 5) ≤ asks + (M * 2 ^ 41 + 6) by omega); unfold total; omega
  obtain ⟨l, u₀, v⟩ := List.mem_flatten.1 m
  obtain ⟨e, -, u⟩ := List.mem_flatMap.1 u₀
  clear u₀
  split at u; swap; · cases u
  subst j
  exact (lists_inside good e _ _ x (List.mem_flatten.2 ⟨l, u, v⟩)).trans_eq (congrArg TreeShape.leaves (if_neg (Bool.not_ne_self _)))
include tame in
/-- **Roots and bonds may be made from what the copies show.** -/
theorem served_last (ready : Ready pre z abort) : let P := Pr ((served pre z).experiment run.scheduler run.adversary run.batchCount)
    let J E := expect (labLaw (S.box M)) fun L => Pr ((last pre M L).experiment run.scheduler run.adversary run.batchCount) E
    ∀ E, P E ≤ J E + bondError S M abort guess once asks start turn limits.batches limits.queries ∧ J E ≤ P E + bondError S M abort guess once asks start turn limits.batches limits.queries := by
  intro P J
  have whole E : P E + P Eᶜ = 1 := prob_compl ..
  have whole' E : J E + J Eᶜ = 1 := by simp only [J, ← expect_add, prob_compl, expect_const]
  have cancel {a b c : ℝ≥0∞} (u : c ≤ 1) (v : a + c ≤ b + c) : a ≤ b := (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top u)).1 v
  suffices one : ∀ E, P E ≤ J E + _ from fun E => ⟨one E, cancel (le_add_self.trans_eq (whole' E)) (by rw [whole', ← whole E, add_assoc, add_comm _ (J Eᶜ)]; exact add_le_add le_rfl (one _))⟩
  intro E
  let V F := expect (labLaw (S.box M)) fun L => Pr (middle M L z pre run false) F
  have all : 1 ≤ V (Keyed.Gives E) + V {none} + V (Keyed.Gives Eᶜ) := by
    simp only [V, ← expect_add, prob_eq_lrun, pr_eq_expect]
    refine (expect_const _ 1).ge.trans (expect_mono _ fun L => (expect_const _ 1).ge.trans (expect_mono _ fun o => ?_))
    obtain _ | v := o <;> [skip; by_cases v ∈ E] <;> simp [Keyed.Gives, *]
  have up : V (Keyed.Gives E) ≤ J E + (S.m * rootError abort once (𝐐 + size) + S.k * swapError guess M asks (𝐐 + size)) :=
    (expect_mono _ fun L => (middle_swap run good tame _).trans ((add_le_add ((middle_rooted run E).trans (rooted_last run good tame E)) le_rfl).trans_eq (add_assoc ..))).trans_eq ((expect_add ..).trans (congrArg _ (expect_const ..)))
  refine cancel (le_add_self.trans_eq (whole E)) ((whole E).trans_le (all.trans ((add_le_add (add_le_add up (middle_none run good tame ready)) (middle_real run good tame Eᶜ)).trans_eq ?_)))
  simp only [bondError, total]; push_cast; ring
omit run in
/-- **Worlds that are near when copies are opened are near with roots and bonds.** -/
theorem bonds_below {c c' : Star.Layer I} {pre : RandomizedOracleAlgorithm (Pre S c)} {pre' : RandomizedOracleAlgorithm (Pre S c')} {z z' start turn} (tame : Tame pre first start turn) (tame' : Tame pre' first start turn)
    (ready : Ready pre z abort) (ready' : Ready pre' z' abort) {limits : Limits I.Mode} {ε} (near : ∀ L, Below (last pre M L) (last pre' M L) limits ε) :
    Below (served pre z) (served pre' z') limits (ε + 2 * bondError S M abort guess once asks start turn limits.batches limits.queries) := fun run E =>
  (served_last run good tame ready E).1.trans ((add_le_add ((expect_mono _ fun L => near L run E).trans (((expect_add ..).trans (congrArg _ (expect_const ..))).trans_le
    (add_le_add (served_last run good tame' ready' E).2 le_rfl))) le_rfl).trans_eq (by ring))
end FlashProve.Compiler.Joint.Lay.At
