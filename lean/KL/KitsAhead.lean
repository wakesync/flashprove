-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsAhead.lean: first attempts at states and coins that are drawn ahead. The proof follows Star.laid_under and middle_real. -/
import KL.KitsMid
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
variable {α W V : Type}
/-- A first attempt on two trees. -/
structure Job (α : Type) where
  label : String
  stated : Bytes
  s : Strategy ℕ α
  (a b : ℕ × Tree)
def Job.first (J : Job α) : BitString := chainInput zeros J.label J.stated
def Job.made (J : Job α) : DA (Bytes × α) := do J.s.run (← chain zeros J.label J.stated) [J.a, J.b] []
abbrev Key (m : ℕ) : Type := Fin m × (ℕ ⊕ ℕ × ℕ)
variable (m M : ℕ)
def box : Finset (Key m) := Finset.univ ×ˢ (Finset.range (2 * M + 1)).disjSum (Finset.range M ×ˢ Finset.range (2 ^ 97))
def states : List (Key m) := List.finRange m ×ˢ (List.range (2 * M + 1)).map .inl
variable {m M}
theorem mem_box {e} : (∀ j ≤ 2 * M, (e, .inl j) ∈ box m M) ∧ ∀ k < M, ∀ i < 2 ^ 97, (e, .inr (k, i)) ∈ box m M := by
  simp only [box, Finset.mem_product, Finset.mem_univ, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_range, true_and]; exact ⟨fun _ => Nat.lt_succ_of_le, fun _ a _ b => ⟨a, b⟩⟩
theorem mem_states {a} : a ∈ states m M ↔ ∃ e, ∃ j ≤ 2 * M, a = (e, .inl j) := by obtain ⟨e, a⟩ := a; simp [states, Nat.lt_succ_iff, eq_comm]
abbrev coins (L : Key m → Digest) (e : Fin m) : Tosses := fun k i => L (e, .inr (k, i))
def laid (L : Key m → Digest) (e : Fin m) (opening) (first : BitString) (l : List Star.Step) := lay (fun j => L (e, .inl j)) (coins L e) opening l ⟨0, 0, [], [(first, L (e, .inl 0))]⟩ 0 []
def flat (y : Fin m → Entries) : Entries := (List.ofFn y).reverse.flatten
/-- All but the inputs of transcripts under these labels. -/
structure Clear (labels : Set String) (h : Hash) (ok : BitString → Prop) : Prop where
  lets : Lets' h ok
  seals : Seals ok
  first : ∀ l d, Ride.Fit l → l ∉ labels → ok (chainInput zeros l d)
/-- The attempt is laid along the coins. -/
def Job.Laid (J : Job α) (M : ℕ) (L : Key m → Digest) (e : Fin m) (h : Hash) (y : (Bytes × α) × Entries) : Prop := ∃ given shapes opening, let play := J.s.play (coins L e) given [] []
  J.s.EvenLeaves ∧ J.s.Regular shapes 0 ∧ play.moves.length ≤ M ∧ y.1.2 = play.result ∧ (∀ names places marked found, .answer names places marked found ∈ play.moves →
    (J.a.1 ∈ names → opening false places = J.a.2.opening places) ∧ (J.b.1 ∈ names → opening true places = J.b.2.opening places)) ∧
  (laid L e opening J.first ((steps (coins L e) J.a.1 J.b.1 J.s 0 []).evaluate h)).evaluate h = some (y.1.1, y.2)
attribute [local irreducible] box low
theorem laid_ahead [Inhabited α] {labels : Set String} (fit : ∀ l ∈ labels, Ride.Fit l ∧ l ∉ innerLabels) {pre : RA W} {job : W → Fin m → Job α} (named : ∀ w e, (job w e).label ∈ labels) {rest : W → (Fin m → Bytes × α) → RA V}
    {V'} {mid : (Key m → Digest) → RA V'} {E E' p c q Q} (few : pre.QueryBound p ∧ (∀ w e t, Few ((job w e).s.run t [(job w e).a, (job w e).b] []) c Any) ∧ (∀ w y, (rest w y).QueryBound q) ∧ p + (m * (1 + c) + q) ≤ Q) (few' : ∀ L, (mid L).QueryBound Q)
    (avoids : ∀ h ok, Clear labels h ok → Avoids h ok pre)
    (under : ∀ L h ok, Clear labels h ok → eventProbability ((mid L).run h) E' ≤ expect (pre.run h) fun w => ⨆ (y : Fin m → _) (_ : (fun e => (job w e).first).Injective ∧ ∀ e, (job w e).Laid M L e h (y e)),
      let es := flat fun e => (y e).2; ⨅ _ : ∀ z ∈ es, ¬ ok z.1, eventProbability ((rest w fun e => (y e).1).run (hashWithValues (es.lookup ·) h)) E) : let N := m * (2 * M + 1)
    expect (labLaw (box m M)) (fun L => Pr (mid L) E') ≤ Pr (pre.bind fun w => (each fun e => (job w e).made.asExperimentStep).bind (rest w)) E + (N * (2 * Q + N) : ℕ) * (1 / 2 ^ 256) := by
  intro N
  let g w e (κ : List (Bytes × α) → Keyed (Key m) V) := kchain (e, ·) zeros 0 (job w e).label (job w e).stated (krun (e, ·) (κ [·]) (job w e).s 0 [(job w e).a, (job w e).b] [])
  let keyed : Keyed (Key m) V := .lift pre fun w => keach (g w) fun made => .lift (rest w fun e => (made e).headD default) fun v => .done (some v)
  have plain w e κ : (g w e κ).plain = (chain zeros (job w e).label (job w e).stated).asExperimentStep.bind fun t => ((job w e).s.run t [(job w e).a, (job w e).b] []).asExperimentStep.bind fun a => (κ [a]).plain := plain_chain fun _ _ => plain_run ..
  have real : Pr keyed.plain (Keyed.Gives E) ≤ Pr (pre.bind fun w => (each fun e => (job w e).made.asExperimentStep).bind (rest w)) E := prob_mono fun h => by
    simp only [keyed, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
    refine expect_mono _ fun w => (keach_plain (h := h) (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (a := fun e => (job w e).made.asExperimentStep.bind fun a => .done [a]) (fun e κ => ?_) _).trans ?_
    · simp only [plain, Job.made, Ride.run_bind, Ride.run_step, PMF.pure_bind, evaluate_bind, RandomizedOracleAlgorithm.run, expect_pure, le_refl]
    rw [each_map (h := h) (f := fun e => (job w e).made.asExperimentStep) (fun _ a => [a]) fun _ => Ride.run_map .., expect_map]
    refine expect_mono _ fun y => ?_
    rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
  have len : (states m M).length = N := by simp [states, List.length_product, N]
  have bad := labels_apart (states m M) (fun a u => by obtain ⟨e, j, le, rfl⟩ := mem_states.1 u; exact mem_box.1 j le) fun _ => false
  rw [event_eq, len] at bad
  refine le_trans ?_ ((add_le_add (add_le_add ((Keyed.ahead_le (B := box m M) _ E).trans real) (le_refl (2 * (Q * (N * (1 / 2 ^ 256))) : ℝ≥0∞))) bad).trans_eq (by push_cast; ring))
  rw [← expect_const (labLaw (box m M)) (2 * _), ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ a ∈ states m M, (L a ≠ fun _ => false) ∧ ∀ b ∈ states m M, L a = L b → a = b
  swap; · exact (FlashProve.Proof.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_self)
  refine le_trans ((moved ((states m M).map L) (q := Q) (few' L) (Keyed.run_bound _ _ _ _ _ (qb_mono _ ?_ few.2.2.2)) (fun u => let ⟨a, u, e⟩ := List.mem_map.1 u; (apart a u).1 e) fun h off => ?_).trans_eq (by rw [List.length_map, len])) le_self_add
  · rw [Keyed.plain_lift]
    refine ManyProofsKit.qb_bind few.1 fun w => keach_bound (fun e κ p u => ?_) _ fun _ => by rw [Keyed.plain_lift]; exact qb_done (few.2.2.1 ..) _
    rw [plain, Nat.add_assoc]
    exact ManyProofsKit.qb_bind (FewAlg.queryBound (few_chain ..)) fun _ => ManyProofsKit.qb_bind (FewAlg.queryBound (few.2.1 ..)) fun _ => u _
  let ok y := ¬ ((∃ l ∈ labels, ∃ d, y = chainInput zeros l d) ∨ ∃ e, ∃ j ≤ 2 * M, At (L (e, .inl j)) y)
  have zero : digestBytes (fun _ => false) = zeros := congrArg (littleEndian 32) (Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ofBits])
  have first {label d e j} (le : j ≤ 2 * M) : ¬ At (L (e, .inl j)) (chainInput zeros label d) := fun a => (apart _ (mem_states.2 ⟨e, j, le, rfl⟩)).1 (a.eq (zero ▸ at_chain ..))
  have form {y} (o : ¬ ok y) : ∃ u ∈ [2, 3, 8, 12], ∃ b, y = hashInput u b := by
    obtain ⟨_, -, d, rfl⟩ | ⟨e, j, -, u, m, _, rfl⟩ := not_not.1 o
    exacts [⟨2, by simp, _, rfl⟩, ⟨u, m, _, rfl⟩]
  have use u (m : u < 128 ∧ u ∉ [2, 3, 8, 12]) x : ok (bitsOfBytes (tagged u x)) := by_contra fun o => by
    obtain ⟨v, m', b, e⟩ := form o; exact m.2 ((hashInput_inj m.1 (by simp at m'; omega) e).1 ▸ m')
  have new {y x e j} (le : j ≤ 2 * M) (a : At (h y) x) : ¬ At (L (e, .inl j)) x := fun b => off y (List.mem_map.2 ⟨_, mem_states.2 ⟨e, j, le, rfl⟩, b.eq a⟩)
  have clear : Clear labels h ok := ⟨⟨fun b even => by_contra fun o => let ⟨_, _, _, e⟩ := form o; HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by simp at m ⊢; omega),
    fun y label m data o => o.elim (fun ⟨l, k, d, u⟩ => (fit l k).2 ((chainInput_inj (length_digestBytes _) length_zeros ((by simp [Ride.Fit, innerLabels]; decide : ∀ a ∈ innerLabels, Ride.Fit a) _ m) (fit l k).1 u).2.1 ▸ m))
      fun ⟨_, j, le, a⟩ => new le (at_chain ..) a,
    fun y u m x o => o.elim (fun ⟨_, _, d, v⟩ => by have := (hashInput_inj (by simp at m; omega) (by norm_num) v).1; simp [this] at m) fun ⟨_, j, le, a⟩ => new le ⟨u, .tail _ m, x, rfl⟩ a⟩,
    fun u m => use u (by simp at m ⊢; omega), fun l d a n o => o.elim (fun ⟨l', k, _, u⟩ => n ((chainInput_inj length_zeros length_zeros a (fit l' k).1 u).2.1 ▸ k)) fun ⟨_, _, le, a⟩ => first le a⟩
  refine (under L h ok clear).trans ?_
  simp only [event_eq, Keyed.gives]
  refine le_trans (expect_mono _ fun w => iSup₂_le fun y ⟨one, each⟩ => ?_) ((low_lift (U := fun c => c.1.val < 0) nofun _ (avoids h ok clear)).trans (low_le _ nofun nofun))
  let Own e x := x = (job w e).first ∨ ∃ j ≤ 2 * M, At (L (e, .inl j)) x
  have owns {e x} (o : Own e x) : ¬ ok x := fun n => n (o.imp (fun u => ⟨_, named w e, _, u⟩) (⟨e, ·⟩))
  refine le_trans ?_ (keach_low (P := fun _ => True) (fun _ _ => id) (a := fun e => DeterministicOracleAlgorithm.asExperimentStep (.done (some ([(y e).1], (y e).2)))) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ Own e z.1) (U := fun i (c : Key m) => c.1.val < i)
    (fun e old before κ G _ le => ?_) [] nofun _ (fun x => if ∃ e, x e = none then 0 else ⨅ _ : ∀ z ∈ (pack x).2, ¬ ok z.1, expect ((rest w fun e => ((pack x).1 e).headD default).run (hashWithValues ((pack x).2.lookup ·) h)) (E.indicator 1))
    (fun x u => if_pos (u.resolve_right fun n => n trivial)) fun x own => ?_)
  · rw [each_sure, expect_pure, if_neg nofun]; rfl
  · obtain ⟨given, shapes, opening, even, regular, short, result, opens, made⟩ := each e
    have far x (u : x ∈ old) : x.1 ≠ (job w e).first ∧ ∀ j ≤ 2 * M, ¬ At (L (e, .inl j)) x.1 := by
      obtain ⟨e', lt, o | ⟨j', v, o⟩⟩ := before x u
      · exact ⟨fun c => lt.ne (congrArg _ (one (o.symm.trans c))), fun j u => o ▸ first u⟩
      · exact ⟨fun c => first v (c ▸ o :), fun j u a => lt.ne (congrArg (·.1.val) ((apart _ (mem_states.2 ⟨e', j', v, rfl⟩)).2 _ (mem_states.2 ⟨e, j, u, rfl⟩) (o.eq a)))⟩
    obtain ⟨a, b⟩ := low_run (B := box m M) (L := L) (ok := ok) (f := E.indicator 1) (old := old) (key := (e, ·)) (Old := fun c => c.1.val < e.val) (Q := fun y => ∃ e' : Fin m, e'.val < e.val + 1 ∧ Own e' y)
      ⟨clear.lets, ⟨Prod.mk_right_injective e, fun _ => lt_irrefl _, mem_box⟩, fun j u j' v c => by simpa using (apart _ (mem_states.2 ⟨e, j, u, rfl⟩)).2 _ (mem_states.2 ⟨e, j', v, rfl⟩) c,
        fun y ⟨e', _, o⟩ => owns o, fun j u y a => ⟨e, Nat.lt_succ_self _, .inr ⟨j, u, a⟩⟩⟩ (κ [·]) _ [] [] [] ⟨0, 0, [], [_]⟩ [] _ 0 _ 0 rfl even regular le_rfl short le_rfl
      (List.forall_mem_cons.2 ⟨⟨⟨e, Nat.lt_succ_self _, .inl rfl⟩, fun j u _ v => absurd v (first u)⟩, fun z u => ⟨(before z u).imp fun _ k => ⟨k.1.trans (Nat.lt_succ_self _), k.2⟩, fun j v _ a => absurd a ((far z u).2 j v)⟩⟩) opens made
    rw [Ride.run_step, expect_pure]
    refine (le _ a).trans ((low_mono (U := fun c => c.1.val < e.val ∨ ∃ z, c = (e, z)) fun c u => u.elim (·.trans (Nat.lt_succ_self _)) fun ⟨_, c⟩ => c ▸ Nat.lt_succ_self _).trans (le_trans (le_of_eq ?_) (b.trans
      (low_mark (U := fun c => c.1.val < e.val) (U' := Used (e, ·) (fun c => c.1.val < e.val) 0 0 0) (k := (e, .inl 0)) (mem_box.1 0 (Nat.zero_le _)) (lt_irrefl _) (owns (.inl rfl)) (fun z u => (far z u).1) fun a => Or.imp_right fun e => .inl ⟨0, le_rfl, e⟩))))
    rw [← result]
  rw [List.append_nil] at own ⊢
  unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
  rw [Keyed.run_last, expect_map]
  split; exacts [zero_le, iInf_le_of_le (fun z u => (own z u).elim fun _ o => owns o.2) le_rfl]
end FlashProve.Compiler.Kits
