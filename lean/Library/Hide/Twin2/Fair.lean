-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Fair.lean: coins that are drawn ahead. If each coin of a table of tosses can be drawn again without changing the law, an attempt is dropped with the probability Strategy.dropped.
-/
import Hide.Twin2.Fresh
import Hide.Twin2.Overload

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {G Name α : Type}

/-- Each of the first 2^97 coins of each of the first K tosses can be drawn again. -/
def Fair (m : G → ℝ≥0∞) (read : G → Tosses) (K : ℕ) : Prop := ∀ k < K, ∀ j < 2 ^ 97, ∃ again : Digest → G → G,
  Stable m (fun g => (PMF.uniformOfFintype Digest).map (again · g)) ∧ ∀ d g, read (again d g) = Function.update (read g) k (Function.update (read g k) j d)

/-- Labels by address are fair at distinct addresses inside the set. -/
theorem fair_labels {A : Type} (S : Finset A) (cell : ℕ → ℕ → A) (apart : ∀ k j k' j', cell k j = cell k' j' → k = k' ∧ j = j') {K : ℕ}
    (inside : ∀ k < K, ∀ j < 2 ^ 97, cell k j ∈ S) : Fair (HashCore.Hide.Twin2.Addr.labLaw S) (fun ω k j => ω (cell k j)) K := fun k hk j hj =>
  ⟨fun d ω => Function.update ω (cell k j) d, labLaw_stable (inside k hk j hj), fun d ω => by
    funext k' j'
    dsimp only
    by_cases e : cell k' j' = cell k j
    · obtain ⟨rfl, rfl⟩ := apart _ _ _ _ e
      simp
    · rw [Function.update_of_ne e]
      by_cases ek : k' = k
      · subst ek
        rw [Function.update_self, Function.update_of_ne fun ej => e (by rw [ej])]
      · rw [Function.update_of_ne ek]⟩

theorem uniform_snoc {D : Type} [Fintype D] [Nonempty D] (n : ℕ) : PMF.uniformOfFintype (Fin (n + 1) → D) =
    (PMF.uniformOfFintype D).bind fun d => (PMF.uniformOfFintype (Fin n → D)).map fun ds => Fin.snoc (α := fun _ => D) ds d := by
  ext choice
  rw [PMF.bind_apply, tsum_eq_single (choice (Fin.last n)) fun d ne => ?_, PMF.map_apply, tsum_eq_single (Fin.init choice) fun rest ne => ?_]
  · simp [PMF.uniformOfFintype_apply, pow_succ', ENNReal.mul_inv]
  · exact if_neg fun e => ne (by rw [e]; simp)
  · rw [PMF.map_apply]
    exact mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun rest => if_neg fun e => ne (by rw [e]; simp))

def setRow (τ : Tosses) (k : ℕ) {count : ℕ} (ds : Fin count → Digest) : Tosses := Function.update τ k fun j => if h : j < count then ds ⟨j, h⟩ else τ k j

theorem avg_const {β : Type} (p : PMF β) (x : ℝ≥0∞) : avg p (fun _ => x) = x := by rw [avg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem Fair.row {m : G → ℝ≥0∞} {read K} (fair : Fair m read K) {k : ℕ} (hk : k < K) : ∀ count ≤ 2 ^ 97, ∀ H : Tosses → ℝ≥0∞,
    ∑' g, m g * H (read g) = ∑' g, m g * avg (PMF.uniformOfFintype (Fin count → Digest)) fun ds => H (setRow (read g) k ds)
  | 0, _, H => by
    have same (τ : Tosses) (ds : Fin 0 → Digest) : setRow τ k ds = τ := by simp [setRow]
    simp only [same, avg_const]
  | count + 1, few, H => by
    obtain ⟨again, stable, reads⟩ := fair k hk count (by omega)
    rw [fair.row hk count (by omega), stable]
    refine tsum_congr fun g => congrArg _ ?_
    rw [uniform_snoc (D := Digest) count, avg_bind, tsum_map]
    refine tsum_congr fun d => congrArg _ ?_
    dsimp only
    rw [avg_map, reads]
    refine congrArg _ (funext fun ds => congrArg H ?_)
    simp only [setRow, Function.update_idem, Function.update_self]
    refine congrArg _ (funext fun j => ?_)
    rcases lt_trichotomy j count with lt | rfl | gt
    · rw [dif_pos lt, dif_pos (by omega)]
      exact (Fin.snoc_castSucc (α := fun _ => Digest) d ds ⟨j, lt⟩).symm
    · rw [dif_neg (lt_irrefl _), dif_pos (by omega), Function.update_self]
      exact (Fin.snoc_last (α := fun _ => Digest) d ds).symm
    · rw [dif_neg (by omega), dif_neg (by omega), Function.update_of_ne (by omega)]

theorem uniform_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (e : A ≃ B) (f : B → ℝ≥0∞) :
    avg (PMF.uniformOfFintype A) (fun a => f (e a)) = avg (PMF.uniformOfFintype B) f := by
  simp only [avg, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun b => (Fintype.card B : ℝ≥0∞)⁻¹ * f b

theorem mean_eq {Label : Type} {labels : List Label} (nodup : labels.Nodup) (value : List Bytes → ℝ≥0∞) :
    mean labels value = avg (PMF.uniformOfFintype (Fin labels.length → Digest)) fun ds => value (List.ofFn fun j => digestBytes (ds j)) := by
  refine (uniform_equiv (Equiv.arrowCongr (List.Nodup.getEquiv labels nodup) (Equiv.refl Digest))
    fun digests => value (labels.attach.map fun name => digestBytes (digests name))).symm.trans (congrArg _ (funext fun ds => congrArg value ?_))
  refine List.ext_getElem (by simp) fun i h _ => ?_
  simp only [List.getElem_map, List.getElem_attach, List.getElem_ofFn, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id]
  exact congrArg (fun x => digestBytes (ds x)) ((List.Nodup.getEquiv labels nodup).symm_apply_eq.2 rfl)

theorem cells_few {cells : List Cell} (nodup : cells.Nodup) {taken : ℕ} (fresh : ∀ cell ∈ cells, cell.Fresh taken) : cells.length ≤ 2 ^ 97 := by
  let code : Cell → ℕ | .coin i => i | .place i => 2 ^ 64 + i | .bits s i => 2 ^ 65 + (2 ^ 64 * s + i)
  have inj : (cells.map code).Nodup := nodup.map_on fun a ha b hb e => by
    have := fresh a ha
    have := fresh b hb
    cases a <;> cases b <;> simp only [code, Cell.Fresh, Cell.coin.injEq, Cell.place.injEq, Cell.bits.injEq] at * <;> omega
  have sub : (cells.map code).toFinset ⊆ Finset.range (2 ^ 97) := fun x mem => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 mem)
    have := fresh a ha
    cases a <;> simp only [code, Cell.Fresh, Finset.mem_range] at * <;> omega
  have := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup inj, List.length_map, Finset.card_range] at this

variable [DecidableEq Name]

def tossesIn (moves : List (Move Name)) : ℕ := moves.countP fun | .coins _ | .draw _ => true | _ => false

theorem play_coins {t t' : Tosses} (given : Oracles Name) (strategy : Strategy Name α) : ∀ moves sent, (∀ k, tossesIn moves ≤ k → t k = t' k) →
    strategy.play t given moves sent = strategy.play t' given moves sent := by
  have later {moves : List (Move Name)} (move) (same : ∀ k, tossesIn moves ≤ k → t k = t' k) k (le : tossesIn (moves ++ [move]) ≤ k) : t k = t' k :=
    same k (le_trans (by simp [tossesIn]) le)
  have values {moves : List (Move Name)} (same : ∀ k, tossesIn moves ≤ k → t k = t' k) count : Strategy.play.values t moves count = Strategy.play.values t' moves count :=
    congrArg (fun values : ℕ → Digest => (List.range count).map fun i => digestBytes (values i)) (same _ le_rfl)
  induction strategy with
  | done => exact fun _ _ _ => rfl
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ same => ih _ _ (later _ same)
  | work _ _ ih => exact fun _ _ same => ih _ _ _ (later _ same)
  | coins _ _ ih | draw _ _ ih =>
    intro moves sent same
    rw [Strategy.play, Strategy.play, values same]
    exact ih _ _ _ (later _ same)

theorem length_le_play (t : Tosses) (given : Oracles Name) (strategy : Strategy Name α) : ∀ moves sent, moves.length ≤ (strategy.play t given moves sent).moves.length := by
  induction strategy with
  | done => exact fun _ _ => le_rfl
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ => le_trans (by simp) (ih _ _)
  | work _ _ ih | coins _ _ ih | draw _ _ ih => exact fun _ _ => le_trans (by simp) (ih _ _ _)

/-- 1 if the attempt is dropped at these coins. -/
def lostAt (strategy : Strategy Name (α × Bool)) (given : Oracles Name) (moves : List (Move Name)) (sent : Oracles Name) (t : Tosses) : ℝ≥0∞ :=
  if (strategy.play t given moves sent).result.2 then 0 else 1

variable {m : G → ℝ≥0∞} {read : G → Tosses} {K : ℕ} (fair : Fair m read K) {given : Oracles Name}
include fair

theorem Fair.toss {count : ℕ} (few : count ≤ 2 ^ 97) {next : List Bytes → Strategy Name (α × Bool)} {moves sent} (move) (counts : tossesIn (moves ++ [move]) = tossesIn moves + 1)
    (small : ∀ t, ((next (Strategy.play.values t moves count)).play t given (moves ++ [move]) sent).moves.length ≤ K)
    (ih : ∀ values, Coins count values → (∀ t, ((next values).play t given (moves ++ [move]) sent).moves.length ≤ K) →
      ∑' g, m g * lostAt (next values) given (moves ++ [move]) sent (read g) = (∑' g, m g) * (next values).dropped) :
    ∑' g, m g * lostAt (next (Strategy.play.values (read g) moves count)) given (moves ++ [move]) sent (read g) =
      (∑' g, m g) * avg (PMF.uniformOfFintype (Fin count → Digest)) fun ds => (next (List.ofFn fun j => digestBytes (ds j))).dropped := by
  have hk : tossesIn moves < K := lt_of_lt_of_le (Nat.lt_succ_of_le List.countP_le_length) (le_trans (by simp) ((length_le_play default given _ _ _).trans (small default)))
  have values (t : Tosses) (ds : Fin count → Digest) : Strategy.play.values (setRow t (tossesIn moves) ds) moves count = List.ofFn fun j => digestBytes (ds j) := by
    show (List.range count).map (fun i => digestBytes (setRow t (tossesIn moves) ds (tossesIn moves) i)) = _
    exact List.ext_getElem (by simp) fun i h _ => by simp [setRow, show i < count by simpa using h]
  have later (t : Tosses) (ds : Fin count → Digest) (s : Strategy Name (α × Bool)) :
      s.play (setRow t (tossesIn moves) ds) given (moves ++ [move]) sent = s.play t given (moves ++ [move]) sent :=
    play_coins _ _ _ _ fun k le => Function.update_of_ne (by omega) _ _
  rw [fair.row hk count few fun t => lostAt (next (Strategy.play.values t moves count)) given (moves ++ [move]) sent t]
  simp only [values, lostAt, later, avg]
  rw [← tsum_swap, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ds => ?_
  rw [mul_left_comm]
  refine congrArg _ (ih _ ⟨by simp, fun coin mem => ?_⟩ fun t => ?_)
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 mem
    simp [digestBytes, littleEndian]
  · have := small (setRow t (tossesIn moves) ds)
    rwa [values, later] at this

/-- **At fair coins an attempt is dropped as Strategy.dropped says.** -/
theorem Fair.dropped (strategy : Strategy Name (α × Bool)) : ∀ moves sent trees taken, strategy.Regular trees taken → (∀ t, (strategy.play t given moves sent).moves.length ≤ K) →
    ∑' g, m g * lostAt strategy given moves sent (read g) = (∑' g, m g) * strategy.dropped := by
  induction strategy with
  | done result => exact fun _ _ _ _ _ _ => ENNReal.tsum_mul_right (a := if result.2 then 0 else 1)
  | message _ _ ih => exact fun _ _ _ _ regular small => ih _ _ _ _ regular small
  | oracle _ _ _ _ ih => exact fun _ _ _ _ regular small => ih _ _ _ _ regular.2.2 small
  | answer _ _ _ _ ih =>
    intro moves sent _ _ regular small
    exact ih _ sent _ _ regular.2 small
  | work _ _ ih => exact fun _ _ _ _ regular small => ih _ _ _ _ _ regular.2 small
  | coins count next ih =>
    intro moves sent trees taken regular small
    have := fair.toss (by have := regular.1; omega) (.coins count) (by simp [tossesIn]) small fun values form => ih values _ sent _ _ (regular.2 values form)
    rw [Strategy.dropped, mean_eq List.nodup_range]
    exact this.trans (congrArg (fun c : ℕ => _ * avg (PMF.uniformOfFintype (Fin c → Digest)) fun ds => (next (List.ofFn fun j => digestBytes (ds j))).dropped) List.length_range.symm)
  | draw cells next ih =>
    intro moves sent trees taken regular small
    rw [Strategy.dropped, mean_eq regular.1]
    exact fair.toss (cells_few regular.1 regular.2.1) (.draw cells) (by simp [tossesIn]) small fun values form => ih values _ sent _ _ (regular.2.2 values form)

end FlashProve.Compiler.Twin
