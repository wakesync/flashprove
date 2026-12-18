-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainLay.lean: first attempts that share their first state and part at a root, at states and coins that are drawn ahead. After KL/KitsAhead. -/
import KL.KitsSeal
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
variable {α W V : Type} {m M : ℕ} (lead : Fin m → Fin m) (L : Key m → Digest)
def state (e : Fin m) (j : ℕ) : Digest := if j = 0 then L (lead e, .inl 0) else L (e, .inl (j + 1))
def laid (e : Fin m) (opening) (l : List Star.Step) := lay (state lead L e) (coins L e) opening l ⟨0, 0, [], []⟩ 0 []
def heads (first : Fin m → BitString) : Entries := flat fun e => if lead e = e then [(first e, L (e, .inl 0))] else []
def fork : List Star.Step → Option Bytes | .answer _ false :: .root r :: _ => some r | _ => none
/-- First inputs are those of the leads, and attempts under one lead part at once. -/
def Apart {ι : Type} (lead : ι → ι) (first : ι → BitString) (l : ι → List Star.Step) : Prop := ∀ e e', (first e = first e' ↔ lead e = lead e') ∧ (e ≠ e' → lead e = lead e' → fork (l e) ≠ none ∧ fork (l e) ≠ fork (l e'))
def Laid (J : Job α) (M : ℕ) (e : Fin m) (h : Hash) (y : (Bytes × α) × Entries) : Prop := ∃ given shapes opening, let play := J.s.play (coins L e) given [] []
  J.s.EvenLeaves ∧ J.s.Regular shapes 0 ∧ play.moves.length ≤ M ∧ y.1.2 = play.result ∧ (∀ names places marked found, .answer names places marked found ∈ play.moves →
    (J.a.1 ∈ names → opening false places = J.a.2.opening places) ∧ (J.b.1 ∈ names → opening true places = J.b.2.opening places)) ∧
  (laid lead L e opening ((steps (coins L e) J.a.1 J.b.1 J.s 0 []).evaluate h)).evaluate h = some (y.1.1, y.2)
variable {lead L}
theorem lay_congr {σ σ' : ℕ → Digest} {τ opening} (same : ∀ j, j ≠ 0 → σ j = σ' j) : ∀ (l : List Star.Step) (p : Star.Spot) k file, p.j ≠ 0 → lay σ τ opening l p k file = lay σ' τ opening l p k file := by
  have chain (p : Star.Spot) (u : p.j ≠ 0) a b : p.chain σ a b = p.chain σ' a b := by rw [Star.Spot.chain, same _ u, same _ p.j.succ_ne_zero]; rfl
  have flush (p : Star.Spot) (u : p.j ≠ 0) : p.flush σ = p.flush σ' ∧ (p.flush σ').j ≠ 0 := by unfold Star.Spot.flush; split; exacts [⟨rfl, u⟩, ⟨chain p u .., p.j.succ_ne_zero⟩]
  have cells k (c : List Cell) : ∀ i (p : Star.Spot), p.j ≠ 0 → p.cells σ τ k c i = p.cells σ' τ k c i ∧ (p.cells σ' τ k c i).j ≠ 0 := by
    induction c with
    | nil => exact fun _ _ u => ⟨rfl, u⟩
    | cons _ _ ih => intro i p u; rw [Star.Spot.cells, same _ u]; exact ih _ _ u
  intro l
  induction l with
  | nil => exact fun _ _ _ _ => rfl
  | cons a l ih =>
    intro p k file u; obtain ⟨f, v⟩ := flush p u
    cases a <;> simp only [lay, f, chain _ v, fun k c i => (cells k c i _ v).1, fun k c i => chain _ (cells k c i _ v).2, same _ v]
    case work => simp only [fun a b file => ih ((p.flush σ').chain σ' a b) k file (Nat.succ_ne_zero _)]
    all_goals refine ih _ _ _ ?_
    exacts [u, Nat.succ_ne_zero _, (cells _ _ _ _ v).2, Nat.succ_ne_zero _, by split; exacts [Nat.succ_ne_zero _, v]]
theorem low_known {K γ : Type} {B : Finset K} {L h ok} {f : γ → ℝ≥0∞} {es : Entries} {U x d} {next : Digest → Keyed K γ} (e : es.lookup x = some d) : low B L h ok f (next d) es U ≤ low B L h ok f (.query x next) es U :=
  le_iInf₂ fun _ u => le_iInf₂ fun _ a => by rw [Keyed.run, e]; exact low_le _ u a
attribute [local irreducible] box low
theorem laid_ahead [Inhabited α] (leads : ∀ e, lead (lead e) = lead e) {labels : Set String} (fit : ∀ l ∈ labels, Ride.Fit l ∧ l ∉ innerLabels) {pre : RA W} {job : W → Fin m → Job α} (named : ∀ w e, (job w e).label ∈ labels) {rest : W → (Fin m → Bytes × α) → RA V}
    {V'} {mid : (Key m → Digest) → RA V'} {E E' p c q Q} (few : pre.QueryBound p ∧ (∀ w e t, Few ((job w e).s.run t [(job w e).a, (job w e).b] []) c Any) ∧ (∀ w y, (rest w y).QueryBound q) ∧ p + (m * 1 + (m * (1 + c) + q)) ≤ Q) (few' : ∀ L, (mid L).QueryBound Q)
    (avoids : ∀ h ok, Clear labels h ok → Avoids h ok pre)
    (under : ∀ L h ok, Clear labels h ok → eventProbability ((mid L).run h) E' ≤ expect (pre.run h) fun w => ⨆ (y : Fin m → _)
      (_ : Apart lead (fun e => (job w e).first) (fun e => (steps (coins L e) (job w e).a.1 (job w e).b.1 (job w e).s 0 []).evaluate h) ∧ ∀ e, Laid lead L (job w e) M e h (y e)),
      let es := flat (fun e => (y e).2) ++ heads lead L fun e => (job w e).first; ⨅ _ : ∀ z ∈ es, ¬ ok z.1, eventProbability ((rest w fun e => (y e).1).run (hashWithValues (es.lookup ·) h)) E) : let N := m * (2 * (M + 1) + 1)
    expect (labLaw (box m (M + 1))) (fun L => Pr (mid L) E') ≤ Pr (pre.bind fun w => (each fun e => (job w e).made.asExperimentStep).bind (rest w)) E + (N * (2 * Q + N) : ℕ) * (1 / 2 ^ 256) := by
  intro N
  let solo e := ∀ e', lead e' = lead e → e' = e
  let key e : ℕ ⊕ ℕ × ℕ → Key m := fun z => (e, z.map (fun j => if j = 0 ∧ solo e then 0 else j + 1) id)
  let g₀ w e (κ : List Unit → Keyed (Key m) V) := if lead e = e then .mark (e, .inl 0) (job w e).first fun _ => κ [] else κ []
  let g w e (κ : List (Bytes × α) → Keyed (Key m) V) := Keyed.query (job w e).first fun d => krun (key e) (κ [·]) (job w e).s 0 [(job w e).a, (job w e).b] [] { state := digestBytes d } 0
  let keyed : Keyed (Key m) V := .lift pre fun w => keach (g₀ w) fun _ => keach (g w) fun made => .lift (rest w fun e => (made e).headD default) fun v => .done (some v)
  have plain w e κ : (g w e κ).plain = (chain zeros (job w e).label (job w e).stated).asExperimentStep.bind fun t => ((job w e).s.run t [(job w e).a, (job w e).b] []).asExperimentStep.bind fun a => (κ [a]).plain :=
    congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => plain_run ..)
  have real : Pr keyed.plain (Keyed.Gives E) ≤ Pr (pre.bind fun w => (each fun e => (job w e).made.asExperimentStep).bind (rest w)) E := prob_mono fun h => by
    simp only [keyed, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
    refine expect_mono _ fun w => (keach_plain (h := h) (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (a := fun _ => .done []) (fun e κ => ?_) _).trans ((expect_const ..).trans_le ?_)
    · refine le_of_eq (Eq.trans ?_ (expect_pure ..).symm); simp only [g₀]; split <;> rfl
    refine (keach_plain (h := h) (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (a := fun e => (job w e).made.asExperimentStep.bind fun a => .done [a]) (fun e κ => ?_) _).trans ?_
    · simp only [plain, Job.made, Ride.run_bind, Ride.run_step, PMF.pure_bind, evaluate_bind, RandomizedOracleAlgorithm.run, expect_pure, le_refl]
    rw [each_map (h := h) (f := fun e => (job w e).made.asExperimentStep) (fun _ a => [a]) fun _ => Ride.run_map .., expect_map]
    refine expect_mono _ fun y => ?_
    rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
  have len : (states m (M + 1)).length = N := by simp [states, List.length_product, N]
  have bad := labels_apart (states m (M + 1)) (fun a u => by obtain ⟨e, j, le, rfl⟩ := mem_states.1 u; exact mem_box.1 j le) fun _ => false
  rw [event_eq, len] at bad
  refine le_trans ?_ ((add_le_add (add_le_add ((Keyed.ahead_le (B := box m (M + 1)) _ E).trans real) (le_refl (2 * (Q * (N * (1 / 2 ^ 256))) : ℝ≥0∞))) bad).trans_eq (by push_cast; ring))
  rw [← expect_const (labLaw (box m (M + 1))) (2 * _), ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ a ∈ states m (M + 1), (L a ≠ fun _ => false) ∧ ∀ b ∈ states m (M + 1), L a = L b → a = b
  swap; · exact (FlashProve.Proof.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_self)
  refine le_trans ((moved ((states m (M + 1)).map L) (q := Q) (few' L) (Keyed.run_bound _ _ _ _ _ (qb_mono _ ?_ few.2.2.2)) (fun u => let ⟨a, u, e⟩ := List.mem_map.1 u; (apart a u).1 e) fun h off => ?_).trans_eq (by rw [List.length_map, len])) le_self_add
  · rw [Keyed.plain_lift]
    refine ManyProofsKit.qb_bind few.1 fun w => keach_bound (fun e κ p u => ?_) _ fun _ => keach_bound (fun e κ p u => ?_) _ fun _ => by rw [Keyed.plain_lift]; exact qb_done (few.2.2.1 ..) _
    · simp only [g₀]; split; exacts [Nat.add_comm .. ▸ fun _ => u _, qb_mono _ (u _) (Nat.le_add_left ..)]
    rw [plain, Nat.add_assoc]
    exact ManyProofsKit.qb_bind (FewAlg.queryBound (few_chain ..)) fun _ => ManyProofsKit.qb_bind (FewAlg.queryBound (few.2.1 ..)) fun _ => u _
  let ok y := ¬ ((∃ l ∈ labels, ∃ d, y = chainInput zeros l d) ∨ ∃ e, ∃ j ≤ 2 * (M + 1), At (L (e, .inl j)) y)
  have zero : digestBytes (fun _ => false) = zeros := congrArg (littleEndian 32) (Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_ofBits])
  have first {label d e j} (le : j ≤ 2 * (M + 1)) : ¬ At (L (e, .inl j)) (chainInput zeros label d) := fun a => (apart _ (mem_states.2 ⟨e, j, le, rfl⟩)).1 (a.eq (zero ▸ at_chain ..))
  have form {y} (o : ¬ ok y) : ∃ u ∈ [2, 3, 8, 12], ∃ b, y = hashInput u b := by
    obtain ⟨_, -, d, rfl⟩ | ⟨e, j, -, u, m, _, rfl⟩ := not_not.1 o
    exacts [⟨2, by simp, _, rfl⟩, ⟨u, m, _, rfl⟩]
  have use u (m : u < 128 ∧ u ∉ [2, 3, 8, 12]) x : ok (bitsOfBytes (tagged u x)) := by_contra fun o => by
    obtain ⟨v, m', b, e⟩ := form o; exact m.2 ((hashInput_inj m.1 (by simp at m'; omega) e).1 ▸ m')
  have new {y x e j} (le : j ≤ 2 * (M + 1)) (a : At (h y) x) : ¬ At (L (e, .inl j)) x := fun b => off y (List.mem_map.2 ⟨_, mem_states.2 ⟨e, j, le, rfl⟩, b.eq a⟩)
  have inner : ∀ a ∈ innerLabels, Ride.Fit a := by simp [Ride.Fit, innerLabels]; decide
  have clear : Clear labels h ok := ⟨⟨fun b even => by_contra fun o => let ⟨_, _, _, e⟩ := form o; HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by simp at m ⊢; omega),
    fun y label m data o => o.elim (fun ⟨l, k, d, u⟩ => (fit l k).2 ((chainInput_inj (length_digestBytes _) length_zeros (inner _ m) (fit l k).1 u).2.1 ▸ m))
      fun ⟨_, j, le, a⟩ => new le (at_chain ..) a,
    fun y u m x o => o.elim (fun ⟨_, _, d, v⟩ => by have := (hashInput_inj (by simp at m; omega) (by norm_num) v).1; simp [this] at m) fun ⟨_, j, le, a⟩ => new le ⟨u, .tail _ m, x, rfl⟩ a⟩,
    fun u m => use u (by simp at m ⊢; omega), fun l d a n o => o.elim (fun ⟨l', k, _, u⟩ => n ((chainInput_inj length_zeros length_zeros a (fit l' k).1 u).2.1 ▸ k)) fun ⟨_, _, le, a⟩ => first le a⟩
  refine (under L h ok clear).trans ?_
  simp only [event_eq, Keyed.gives]
  refine le_trans (expect_mono _ fun w => iSup₂_le fun y ⟨one, each⟩ => ?_) ((low_lift (U := fun c => c.1.val < 0 ∧ c.2 = .inl 0) nofun _ (avoids h ok clear)).trans (low_le _ nofun nofun))
  generalize are : (fun e => (steps (coins L e) (job w e).a.1 (job w e).b.1 (job w e).s 0 []).evaluate h) = l at one
  have same {e j e' j' x} (u : j ≤ 2 * (M + 1)) (v : j' ≤ 2 * (M + 1)) (a : At (L (e, .inl j)) x) (b : At (L (e', .inl j')) x) : e = e' ∧ j = j' := by
    simpa using (apart _ (mem_states.2 ⟨e, j, u, rfl⟩)).2 _ (mem_states.2 ⟨e', j', v, rfl⟩) (a.eq b)
  let es := heads lead L fun e => (job w e).first
  let next := keach (g w) fun made => Keyed.lift (rest w fun e => (made e).headD default) fun v => .done (some v)
  have starts {e} : ¬ ok (job w e).first := fun n => n (.inl ⟨_, named w e, _, rfl⟩)
  have head z (u : z ∈ es) : ∃ e, lead e = e ∧ z = ((job w e).first, L (e, .inl 0)) := by
    obtain ⟨a, u, v⟩ := List.mem_flatten.1 u; obtain ⟨e, rfl⟩ := (List.mem_ofFn' ..).1 (List.mem_reverse.1 u)
    dsimp only at v; split at v; exacts [⟨e, ‹_›, List.mem_singleton.1 v⟩, nomatch v]
  refine le_trans (le_trans ?_ (show low (box m (M + 1)) L h ok (E.indicator 1) next es (fun c => c.1.val < 0 ∨ c.2 = .inl 0) ≤ _ from ?_)) (keach_low (P := fun _ => True) (fun _ _ => id)
    (a := fun e => DeterministicOracleAlgorithm.asExperimentStep (.done (some ([], if lead e = e then [((job w e).first, L (e, .inl 0))] else [])))) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ lead e = e ∧ z.1 = (job w e).first)
    (U := fun i (c : Key m) => c.1.val < i ∧ c.2 = .inl 0) (fun e old before κ G _ le => ?_) [] nofun _ (fun x => if ∃ e, x e = none then 0 else low (box m (M + 1)) L h ok (E.indicator 1) next ((pack x).2 ++ []) fun c => c.1.val < m ∧ c.2 = .inl 0)
    (fun x u => if_pos (u.resolve_right fun n => n trivial)) fun x _ => by split; exacts [zero_le, le_rfl]); rotate_left
  · rw [each_sure, expect_pure, if_neg nofun, List.append_nil]; exact low_mono fun c u => .inr u.2
  · have up z u := (before z u).imp fun e' k => And.intro (k.1.trans e.val.lt_succ_self) k.2
    rw [Ride.run_step, expect_pure]
    simp only [g₀, DeterministicOracleAlgorithm.evaluate, Option.elim]; split
    · exact (le (_, [_]) (List.forall_mem_cons.2 ⟨⟨e, Nat.lt_succ_self _, ‹_›, rfl⟩, up⟩)).trans (low_mark (mem_box.1 0 (Nat.zero_le _)) (fun u => lt_irrefl _ u.1) starts
        (fun z u c => let ⟨_, lt, a, o⟩ := before z u; lt.ne (congrArg _ (a.symm.trans (((one ..).1.1 (o.symm.trans c)).trans ‹_›)))) fun a u => u.elim (.imp_left (·.trans (Nat.lt_succ_self _))) (· ▸ ⟨Nat.lt_succ_self _, rfl⟩))
    · exact (le (_, []) up).trans (low_mono fun c => .imp_left (·.trans (Nat.lt_succ_self _)))
  let Own e x := (∃ j ≤ 2 * M, At (L (key e (.inl j))) x) ∨ ∃ r, fork (l e) = some r ∧ x = chainInput (digestBytes (L (lead e, .inl 0))) "root" r
  let Q i x := (∃ e, x = (job w e).first) ∨ ∃ e : Fin m, e.val < i ∧ Own e x
  have room {e j} (u : j ≤ 2 * M) : (if j = 0 ∧ solo e then 0 else j + 1) ≤ 2 * (M + 1) := by split <;> omega
  have owns {i x} (o : Q i x) : ¬ ok x := by
    obtain ⟨e, rfl⟩ | ⟨e, -, ⟨j, u, a⟩ | ⟨r, -, rfl⟩⟩ := o
    exacts [starts, fun n => n (.inr ⟨e, _, room u, a⟩), fun n => n (.inr ⟨_, 0, Nat.zero_le _, at_chain ..⟩)]
  refine le_trans ?_ (keach_low (P := fun _ => True) (fun _ _ => id) (a := fun e => DeterministicOracleAlgorithm.asExperimentStep (.done (some ([(y e).1], (y e).2))))
    (I := fun i old => (∀ z ∈ old, Q i z.1) ∧ ∀ e, old.lookup (job w e).first = some (L (lead e, .inl 0))) (U := fun i (c : Key m) => c.1.val < i ∨ c.2 = .inl 0)
    (fun e old before κ G _ le => ?_) es ⟨fun z u => let ⟨e, _, k⟩ := head z u; .inl ⟨e, congrArg Prod.fst k⟩, fun e => ?_⟩ _
    (fun x => if ∃ e, x e = none then 0 else ⨅ _ : ∀ z ∈ (pack x).2 ++ es, ¬ ok z.1, expect ((rest w fun e => ((pack x).1 e).headD default).run (hashWithValues (((pack x).2 ++ es).lookup ·) h)) (E.indicator 1))
    (fun x u => if_pos (u.resolve_right fun n => n trivial)) fun x own => ?_); rotate_left 2
  · have mem : ((job w e).first, L (lead e, .inl 0)) ∈ es := List.mem_flatten.2 ⟨_, List.mem_reverse.2 ((List.mem_ofFn' ..).2 ⟨lead e, rfl⟩), by
      dsimp only; rw [if_pos (leads e)]; exact List.mem_singleton.2 (Prod.ext ((one (lead e) e).1.2 (leads e)).symm rfl)⟩
    cases c : es.lookup (job w e).first
    · exact absurd (List.lookup_eq_none_iff.1 c _ mem) (by simp)
    obtain ⟨e', a, b⟩ := head _ (Twin2.mem_of_lookup _ _ _ c)
    rw [(one e e').1.1 (congrArg Prod.fst b), a]; exact congrArg some (congrArg Prod.snd b)
  · unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
    rw [Keyed.run_last, expect_map]
    split; exacts [zero_le, iInf_le_of_le (fun z u => owns (own.1 z u)) le_rfl]
  · rw [each_sure, expect_pure, if_neg nofun]; rfl
  obtain ⟨given, shapes, opening, even, regular, short, result, opens, made⟩ := each e
  have far x (u : x ∈ old) j (v : j ≤ 2 * M) : ¬ At (L (key e (.inl j))) x.1 := fun a => by
    obtain ⟨e', o⟩ | ⟨e', lt, ⟨j', v', o⟩ | ⟨r, -, o⟩⟩ := before.1 x u
    · exact first (room v) (o ▸ a :)
    · exact lt.ne (congrArg _ (same (room v') (room v) o a).1)
    obtain ⟨p, q⟩ := same (Nat.zero_le _) (room v) (o ▸ at_chain ..) a
    split at q; swap; · omega
    exact lt.ne (congrArg _ ((‹_ ∧ solo e›).2 e' (by rw [← p, leads])))
  let Old (c : Key m) := (c.1.val < e.val ∨ c.2 = .inl 0) ∧ ∀ z, c ≠ key e z
  have ahead : Ahead (box m (M + 1)) L h ok (key e) M Old (Q (e + 1)) := ⟨clear.lets, ⟨by
      rintro (a | a) (b | b) c <;> simp only [key, Sum.map_inl, Sum.map_inr, Prod.mk.injEq, true_and, Sum.inl.injEq, reduceCtorEq, id] at c ⊢
      exacts [by split at c <;> split at c <;> omega, c], fun z o => o.2 z rfl, fun j u => mem_box.1 _ (room u), fun k u => mem_box.2 k (by omega)⟩,
    fun j u j' v c => by have := (same (room u) (room v) (at_chain _ "" []) (Eq.subst (motive := (At · _)) c (at_chain ..))).2; split at this <;> split at this <;> omega, fun _ => owns, fun j u y a => .inr ⟨e, Nat.lt_succ_self _, .inl ⟨j, u, a⟩⟩⟩
  have up z (u : z ∈ old) : Q (e + 1) z.1 := (before.1 z u).imp_right fun ⟨a, b, c⟩ => ⟨a, b.trans (Nat.lt_succ_self _), c⟩
  have used j (c : Key m) (u : c.1.val < e.val ∨ c.2 = .inl 0) : Used (key e) Old j 0 0 c := by
    by_cases k : ∀ z, c ≠ key e z; · exact .inl ⟨u, k⟩
    obtain ⟨z, rfl⟩ : ∃ z, c = key e z := not_forall_not.1 k
    obtain z | z := z; swap; · simp [key] at u
    refine .inr (.inl ⟨z, ?_, rfl⟩)
    simp only [key, Sum.map_inl, lt_irrefl, false_or, Sum.inl.injEq] at u; split at u <;> omega
  rw [Ride.run_step, expect_pure]
  suffices k : (∀ z ∈ (y e).2 ++ old, Q (e + 1) z.1) ∧ low (box m (M + 1)) L h ok (E.indicator 1) (κ [(y e).1]) ((y e).2 ++ old) (fun c => Old c ∨ ∃ z, c = key e z) ≤
      low (box m (M + 1)) L h ok (E.indicator 1) (krun (key e) (κ [·]) (job w e).s 0 [(job w e).a, (job w e).b] [] { state := digestBytes (L (lead e, .inl 0)) } 0) old fun c => c.1.val < e.val ∨ c.2 = .inl 0 by
    refine (le _ ⟨k.1, fun e' => ?_⟩).trans ((low_mono fun c u => u.elim (·.1.imp_left (·.trans (Nat.lt_succ_self _))) fun ⟨_, c⟩ => c ▸ .inl (Nat.lt_succ_self _)).trans (k.2.trans (low_known (before.2 e))))
    obtain ⟨more, a, b⟩ := lay_later (base := []) _ _ _ _ ⟨[], rfl, nofun⟩ made
    rw [List.lookup_append, lookup_none fun z u c => ?_]; · exact before.2 e'
    obtain ⟨d, ⟨label, v, data, o⟩ | ⟨cell, o⟩⟩ := b z (List.append_nil more ▸ a ▸ u)
    exacts [(fit _ (named w e')).2 ((chainInput_inj (length_digestBytes _) length_zeros (inner _ v) (fit _ (named w e')).1 (o.symm.trans c)).2.1 ▸ v), chain_cell cell (c.symm.trans o)]
  rw [show (y e).1 = _ from congrArg (Prod.mk (y e).1.1) result]; clear result
  by_cases alone : solo e
  · have own : lead e = e := alone _ (leads e)
    rw [laid, show state lead L e = fun j => L (key e (.inl j)) from funext fun j => by simp only [state, key, Sum.map_inl, own, eq_true alone, and_true]; split <;> rfl] at made
    have := low_run (f := E.indicator 1) (old := old) ahead (κ [·]) _ [] [] [] ⟨0, 0, [], []⟩ [] _ 0 _ 0 rfl even regular le_rfl short le_rfl (fun z u => ⟨up z u, fun j v _ a => absurd a (far z u j v)⟩) opens made
    refine this.imp_right fun k => k.trans ((low_mono (used 0)).trans_eq ?_)
    simp only [key, Sum.map_inl, eq_true alone, and_self, if_true, own]; rfl
  obtain ⟨e', a, b⟩ : ∃ e', lead e' = lead e ∧ e' ≠ e := by simpa [solo] using alone
  have parts := ((one e e').2 b.symm a.symm).1
  have mine : l e = _ := (congrFun are e).symm
  revert even regular short opens made mine
  generalize (job w e).s = s, (job w e).a = A, (job w e).b = B
  intro even regular short opens made mine
  rw [mine] at parts
  cases s <;> simp only [Star.steps, evaluate_bind, evaluate_pure, fork, ne_eq, not_true] at parts
  rename_i names places marked s
  cases marked <;> cases s <;> simp only [Star.steps, evaluate_bind, evaluate_pure, fork, ne_eq, not_true] at parts
  rename_i name shape leaves s
  let tree := (shape.build leaves).evaluate h; let x := chainInput (digestBytes (L (lead e, .inl 0))) "root" tree.root
  have here := opens names places false _ (kept_moves _ _ s _ _ _ (.head _))
  simp only [laid, Star.steps, evaluate_bind, evaluate_pure, lay, Star.Spot.flush, if_true, Bool.false_eq_true, if_false] at made mine
  rw [lay_congr (σ' := fun j => L (key e (.inl j))) (fun j u => by simp only [state, key, Sum.map_inl, u, false_and, if_false]) _ _ _ _ (Nat.succ_ne_zero _),
    show List.flatMap _ (names.filterMap _) = (names.filterMap ([A, B].lookup ·)).flatMap (·.opening places) by
      simp only [List.flatMap_def, List.map_filterMap]
      refine congrArg _ (List.filterMap_congr fun n m => ?_)
      obtain ⟨a, A⟩ := A; obtain ⟨b, B⟩ := B
      by_cases x : n = a; · subst x; simp [here.1 m]
      by_cases y : n = b; · subst y; simp [x, here.2 m, List.lookup_cons, beq_eq_false_iff_ne.2 x]
      simp [x, y]] at made
  have mem : Q (e + 1) x := .inr ⟨e, Nat.lt_succ_self _, .inr ⟨_, by rw [mine]; rfl, rfl⟩⟩
  have two : 2 ≤ M := (Twin.length_le_play _ _ s [_, _] _).trans short
  have := low_run (f := E.indicator 1) (old := old) ahead (κ [·]) s _ _ [(name, tree)] ⟨1, 0, [], [(x, L (key e (.inl 1)))]⟩ _ _ 0 _ 0 rfl even.2 regular.2.2.2 le_rfl short (by simp)
    (List.forall_mem_cons.2 ⟨⟨mem, fun j v u a => by have := (same (Nat.zero_le _) (room v) (at_chain ..) a).2; rw [if_neg fun c => alone c.2] at this; omega⟩, fun z u => ⟨up z u, fun j v _ a => absurd a (far z u j v)⟩⟩) opens made
  refine this.imp_right fun k => k.trans (le_trans ?_ (low_step (fun z u => owns (before.1 z u)) _ (clear.lets.build even.1)))
  refine low_mark (ahead.keys.2.2.1 1 (by omega)) (by simp [key]) (owns mem) (fun z u c => ?_) fun c u => u.elim (used 1 c) fun u => .inr (.inl ⟨1, le_rfl, u⟩)
  obtain ⟨e', o⟩ | ⟨e', lt, ⟨j', v', o⟩ | ⟨r, f, o⟩⟩ := before.1 z u
  · exact first (Nat.zero_le _) ((c.symm.trans o) ▸ at_chain .. :)
  · obtain ⟨p, q⟩ := same (Nat.zero_le _) (room v') (c ▸ at_chain ..) o
    split at q; swap; · omega
    exact lt.ne' (congrArg _ ((‹_ ∧ solo e'›).2 e (by rw [← p, leads])))
  obtain ⟨p, -, q⟩ := chainInput_inj (length_digestBytes _) (length_digestBytes _) (inner _ (by decide)) (inner _ (by decide)) (c.symm.trans o)
  exact ((one e e').2 (fun k => lt.ne (k ▸ rfl)) (same (Nat.zero_le _) (Nat.zero_le _) (at_chain _ "" []) (Eq.subst (motive := (At · _)) (CodeToy.digestBytes_injective p) (at_chain ..))).1).2 (by rw [f, mine, ← q]; rfl)
end FlashProve.Compiler.Kits.Twice
