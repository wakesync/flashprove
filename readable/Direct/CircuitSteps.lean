-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 3 and 4 of the delegation, for both directions. -/
import Direct.CircuitBatch
import Direct.PlanesLaid
import Direct.Sourced
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Books
variable [Setting] {known k T} (B : Books known k T) (x : Meanings → F) {high U : ℕ}
local notation "c" => Setting.parameters.cards
local notation "eq" => Reduced.eq.V
local notation "coef" => Reduced.coef.V

/-! ## Step 4 -/
def onGates (high U : ℕ) (on : List ArrV) (w : ArrV) (f : Values) : F := ∑ card ∈ range c, ∑ s ∈ range 2, ∑ h ∈ range high,
  ∑ l ∈ range U, w [s] * on[0]! [card] * on[1]! [h] * on[2]! [l] * f [card, s, h, l]
theorem partFactors_owes {on coefs : List ArrV} (pairs : List (Values × Values)) (len : coefs.length = pairs.length) (some : pairs ≠ [])
    {source} (src : ∀ i known, Sourced (unknowns.V 2 [c, 2, high, U] known, [pairs[i]!.1, pairs[i]!.2]) (source i)) :
    B.Owes (x · + (coefs.zipWith (onGates high U on) (pairs.map fun p => p.1 * p.2)).sum)
      (lift (V.ghost (Mind.onSecrets [] fun _ => pairs.map fun p => [p.1, p.2])) >>= fun _ => partFactors.V [c, 2, high, U] coefs on source)
      fun b y => b.1.length = 2 * pairs.length ∧ b.2[2]!.shape = [U] ∧
        y = (x · + (b.1.zipWith (onGates high U b.2) (pairs.flatMap fun p => [p.1, p.2])).sum) := by
  unfold partFactors.V
  rw [← bind_assoc, List.map_map]
  refine B.bind (B.cast (B.openly x _ _ _ ?_ ?_) fun μ => congrArg _ (congrArg _ ?_)) ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_of_length_eq_of_get len fun _ _ _ => .byCard le_rfl (by simp)
  · exact List.forall₂_of_length_eq_of_get (by simp [len]) fun i _ m => by simpa [show i < pairs.length by simpa [len] using m] using src i _
  · simp only [List.zipWith_map_left, List.zipWith_map_right]
    refine congrArg (List.zipWith · coefs pairs) (funext₂ fun _ _ => ?_)
    simp [worth, unknowns.V, stacked_sizes, onGates, mul_assoc]
  rintro o _ ⟨⟨-, left⟩, rfl⟩; clear src
  rw [List.forall₂_map_left_iff] at left
  generalize o.left = rs, o.point.length = n at left
  replace len := left.length_eq.symm.trans len
  replace left : ∀ r ∈ rs, Left o.point (Summand.placed.V (unknowns.V 2 [c, 2, high, U] []) n) r := by
    clear len; induction left with
    | nil => nofun
    | cons h _ ih => exact List.forall_mem_cons.2 ⟨{ h with }, ih⟩
  have first := left rs[0]! (by cases rs; exacts [(some (List.length_eq_zero_iff.1 len.symm)).elim, .head _])
  dsimp only; generalize rs[0]! = z at first
  have shapes : z.weights.map (·.shape) = [[c], [2], [high], [U]] := first.shapes
  obtain ⟨a, b, d, e, ws⟩ := List.length_eq_four.1 (show z.weights.length = 4 by simpa using congrArg List.length shapes)
  simp only [ws, List.map, List.cons.injEq, and_true] at shapes ⊢
  refine B.pure (and_left_comm.1 ⟨shapes.2.2.2, And.imp_right (fun h => funext fun _ => congrArg _ h) ?_⟩)
  clear some
  induction rs generalizing pairs with
  | nil => cases pairs; exacts [by simp, nomatch len]
  | cons r rs ih =>
    obtain _ | ⟨p, pairs⟩ := pairs; · cases len
    obtain ⟨i1, i2⟩ := ih pairs (Nat.succ.inj len) fun r m => left r (.tail _ m)
    have g := left r (.head _)
    obtain ⟨u, v, h⟩ := List.length_eq_two.1 g.shape.2
    simp only [List.flatMap_cons, h, List.map, List.cons_append, List.nil_append, List.length_cons, List.zipWith_cons_cons, List.sum_cons] at i1 i2 ⊢
    refine ⟨by omega, ?_⟩
    have side s (lt : s < 2) : eq r 1 s = b [s] := ((g.weights 1 _ rfl s lt).trans (first.weights 1 _ rfl s lt).symm).trans (by simp [Reduced.eq.V, ws])
    rw [i2, ← add_assoc, rest, g.same first rfl]
    simp only [onGates, sum_range_succ _ 1, sum_range_one, onFirst_cons, onNone_nil, side 0 two_pos, side 1 one_lt_two]
    simp [h, atPoint, Reduced.eq.V, ws, Arr.size.V, shapes, mul_sum, mul_add, mul_assoc, mul_left_comm, sum_range_succ _ 1]
theorem onGates_sum (on : List ArrV) : ∀ (coefs : List ArrV) (fs : List Values), (coefs.zipWith (onGates high U on) fs).sum =
    ∑ card ∈ range c, ∑ s ∈ range 2, ∑ h ∈ range high, ∑ l ∈ range U, on[0]! [card] * on[1]! [h] * on[2]! [l] *
      ((coefs.map (· [s])).zipWith (· * ·) (fs.map (· [card, s, h, l]))).sum
  | [], _ | _ :: _, [] => by simp
  | w :: coefs, f :: fs => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, onGates_sum on coefs fs, onGates, mul_add, sum_add_distrib]
    simp only [mul_assoc, mul_left_comm]
def sized (ws : List ArrV) : List (ℕ × (ℕ → F)) := ws.map fun w => (Arr.size.V w, (w [·]))
variable {file : ℕ} {bits : List ℕ}
/-- The rows of the tensor are the one-hot digits of the addresses. -/
def OneHots (T : Values) (file gates : ℕ) (bits : List ℕ) : Prop := ∀ card < c, ∀ i < 2 * gates,
  ∀ q ∈ (bits.zip (starts bits)).zip (starts (bits.map (2 ^ ·))), ∀ v < 2 ^ q.1.1,
    T [card, q.2 + v, i] = if v = Word.digitOf (Setting.files file) q.1.2 q.1.1 (2 * gates * card + i) then 1 else 0
theorem oneHots {T gates} (h : DigitsOf (Setting.files file) gates bits T) : OneHots T file gates bits := fun card a i b q m v lt => by
  obtain ⟨d, u, rfl⟩ := List.mem_iff_getElem.1 m
  have := h card a d (by simpa using u) v
  simp only [List.getElem_zip, starts_at, zero_add] at lt ⊢
  rw [getElem!_pos bits d (by simpa using u)] at this
  exact this lt i b
theorem openAddresses_owes {sigma onSide on} (eight : bits.length = 8) (pos : 0 < high ∧ 0 < U) (hot : OneHots (T 0) file (U * high) bits)
    (rows : ∀ t ∈ k.tensors[0]?, t.rows = (bits.map (2 ^ ·)).sum) :
    B.Owes (x · + onGates high U on onSide (digitFactors file high U bits sigma).prod)
      (openAddresses.V file k high U bits sigma onSide on) fun _ y => y = x := by
  simp only [openAddresses.V, V.define, eqFrom.V, eqArray_eq, lift_pure, pure_bind, List.mapM_pure]
  generalize e : digitFactors file high U bits sigma = f
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, rfl⟩ : ∃ a b d e g h i j, f = [a, b, d, e, g, h, i, j] := by
    have : f.length = 8 := by simp [← e, digitFactors, eight]
    match f, this with | [_, _, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [bind_assoc (_ >>= _), bind_assoc (_ >>= _)]
  refine B.bind (B.cast (partFactors_owes B x (inHalves _ 1) rfl (by simp [inHalves]) fun _ _ => sourced_factors (by rw [e]; rfl)) fun _ => by simp [inHalves, mul_assoc]) ?_
  rintro b _ ⟨len, -, rfl⟩
  rw [len]
  refine B.bind (partFactors_owes B x (inHalves _ 2) len (by simp [inHalves]) fun _ _ => sourced_factors (by rw [e]; rfl)) ?_
  rintro b _ ⟨len, -, rfl⟩
  rw [len]
  refine B.bind (partFactors_owes B x (inHalves _ 4) len (by simp [inHalves]) fun _ _ => sourced_factors (by rw [e]; rfl)) ?_
  rintro ⟨coefs, on⟩ _ ⟨-, shape, rfl⟩
  dsimp only at shape ⊢
  generalize hr : (bits.map (2 ^ ·)).sum = n at rows
  have some : 0 < n := by subst hr; cases bits; exacts [(nomatch eight), by simp]
  rw [show on[2]! = ⟨[U], on[2]!.entry⟩ from shape ▸ rfl]
  refine B.bind (B.cast (B.rows x 0 n _ (2 * high) U _ _ rows (mul_assoc ..) (by have := pos.1; positivity) pos.2) fun _ => congrArg _ ?_)
    fun _ _ u => u ▸ B.close x
  simp only [inHalves, List.flatMap_cons, List.flatMap_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, List.cons_append, List.nil_append]
  rw [← e, onGates_sum]
  refine sum_congr rfl fun card a => .symm ?_
  simp only [sum_range_mul _ 2]
  refine sum_comm.trans (sum_congr rfl fun s b => sum_comm.trans (sum_congr rfl fun h d => sum_comm.trans (sum_congr rfl fun l g => ?_)))
  rw [mem_range] at a b d g
  generalize ht : List.map _ (bits.zip _) = tables
  have sizes : (sized tables).map (·.1) = bits.map (2 ^ ·) := by
    conv_rhs => rw [← List.map_fst_zip (starts_length bits 0).ge]
    simp [← ht, sized]
  have : (digitFactors file high U bits sigma).map (· [card, s, h, l]) = runSums (T 0 [card, ·, U * (high * s + h) + l]) 0 (sized tables) := by
    rw [runSums, sizes, ← ht, sized, List.map_map, List.zip_map_left, List.map_map, digitFactors, List.map_map]
    conv_lhs => rw [← List.map_fst_zip (l₁ := bits.zip _) (l₂ := starts (bits.map (2 ^ ·))) (by simp), List.map_map]
    refine List.map_congr_left fun q m => .symm ?_
    have lt := (Run.below (Run.below b d) g).trans_eq (show _ = 2 * (U * high) by ring)
    simp only [Function.comp, Prod.map, eqArr_size, id]
    rw [sum_congr rfl fun v u => by rw [hot card a _ lt q m v (mem_range.1 u), eqArr_at _ (mem_range.1 u), mul_comm],
      Word.digitOf, sum_same (Nat.mod_lt _ (by positivity)), log2_pow]; rfl
  rw [this, ← onRuns (rows := n) _ _ _ _ (by rw [sizes, hr, zero_add]), mul_sum]
  refine sum_congr rfl fun row m => ?_
  have same row' s' h' (b' : s' < 2) (d' : h' < high) : 2 * high * row + (high * s + h) = high * (2 * row' + s') + h' ↔ h = h' ∧ s = s' ∧ row = row' := by
    rw [show 2 * high * row + (high * s + h) = high * (2 * row + s) + h by ring, digit_eq d d', digit_eq b b']; tauto
  simp only [onFirst_cons, onNone_nil]
  rw [sum_congr rfl fun row' _ => sum_congr rfl fun s' b' => sum_congr rfl fun h' d' => by rw [if_congr (same _ _ _ (mem_range.1 b') (mem_range.1 d')) rfl rfl]]
  simp only [ite_and, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_range, b, d, if_true, m]
  rw [clip_lt _ (by simp [b, mem_range.1 m])]
  simp only [onPlanes.V, sized, List.map_map, List.zip_map_left, Function.comp_def, Prod.map, id, onFirst_cons, onNone_nil, ite_mul, zero_mul, one_mul]
  ring

/-! ## Step 3 -/
variable {X : Circuit} {unit : ℕ} {W : SecretV}
theorem sum_boxed {s : SecretV} {n m μ} (h : s.shape = [c, n]) (g : ℕ → ℕ) (le : ∀ i < m, g i < n) (f : ℕ → ℕ → F) :
    ∑ card ∈ range c, ∑ i ∈ range m, f card i * s.at μ 1 [card, g i] = ∑ card ∈ range c, ∑ i ∈ range m, f card i * s.boxed μ [card, g i] :=
  sum_congr rfl fun _ a => sum_congr rfl fun _ b => congrArg _ (boxed_at h (mem_range.1 a) (le _ (mem_range.1 b))).symm
/-- The sizes that delegate gives. -/
structure Sized (X : Circuit) (unit high : ℕ) : Prop where
  (cards : X.cards = c ∧ 2 ^ log2 c = c) (cells : X.cells = 2 ^ log2 X.wires ∧ 0 < log2 X.wires) (gates : X.gates = 2 ^ unit * high ∧ 0 < high)
/-- Each sheet times the wires beside it. -/
def beside (W : Values) (sheets : List SecretV) (sizes : List ℕ) (μ : Meanings) : F := ((sheets.zip (sizes.zip (starts sizes))).map fun q =>
  ∑ card ∈ range c, ∑ i ∈ range q.2.1, W [card, q.2.2 + i] * q.1.boxed μ [card, i]).sum
theorem Left.rest {point n m r known} (h : Left point (Summand.placed.V (unknowns.V 2 [c, n] known) m) r) (a b) : rest r [a, b] =
    ∑ card ∈ range c, ∑ i ∈ range n, coef r 0 * eq r 0 card * eq r 1 i * a [card, i] +
    ∑ card ∈ range c, ∑ i ∈ range n, coef r 1 * eq r 0 card * eq r 1 i * b [card, i] := by
  obtain ⟨u, v, e⟩ := List.length_eq_two.1 h.shape.2
  simp [IndexEnd.rest, Reduced.coef.V, e, atPoint, h.shape.1, mul_sum, mul_assoc]
theorem Sized.scattered (h : Sized X unit high) (w r) (f : ℕ → ℕ → F) :
    ∑ k ∈ range c, ∑ j ∈ range X.cells, scattered X w r [k, j] * f k j = ∑ card ∈ range c, ∑ s ∈ range 2, ∑ i ∈ range X.gates,
      w [s] * eq r 0 card * eq r 1 i * X.read (wiring X) (fun a => f (a / X.cells) (a % X.cells)) card s i := by
  refine (sum_scattered _ _ _ (fun _ _ => h.cards.1 ▸ Nat.mod_lt _ ?_) f).trans (by simp only [sum_product, h.cards.1]; rfl)
  rw [h.cells.1, h.cards.1, ← h.cards.2]; positivity
theorem Left.digits {point m r known} (h : Left point (Summand.placed.V (unknowns.V 2 [c, 2 ^ unit * high] known) m) r)
    {u i} (hu : u < high) (hi : i < 2 ^ unit) : eq r 1 (2 ^ unit * u + i) = eqArr ((r.points[1]!.drop unit).take (log2 high)) high [u] *
      eqArr ((r.points[1]!.drop 0).take (log2 (2 ^ unit))) (2 ^ unit) [i] := by
  obtain ⟨a, -, b⟩ := h.at 1 rfl
  rw [b _ ((Run.below hu hi).trans_eq (mul_comm ..)), eqArr_at _ hu, eqArr_at _ hi, eqAtV_eq, eqBy_split _ _ _ hi, log2_pow, mul_comm,
    List.take_of_length_le (l := .drop unit _), List.drop_zero]
  rw [a]; simp only [List.length_drop, List.length_take, log2_mul unit (Nat.zero_lt_of_lt hu)]; omega
theorem overGates_owes {onCard onGate : ArrV} {s t : SecretV} {m n} (sized : Sized X unit high) (hW : known W ∧ W.shape = [c, X.wires])
    (hs : known s ∧ s.shape = [c, m]) (ht : known t ∧ t.shape = [c, n]) (fit : m + n ≤ X.wires)
    (hot : OneHots (T 0) X.file X.gates (digitBits (log2 X.wires + log2 c) 8))
    (rows : ∀ t ∈ k.tensors[0]?, t.rows = ((digitBits (log2 X.wires + log2 c) 8).map (2 ^ ·)).sum) :
    B.Owes (fun μ => x μ + (onGatesOf X onCard onGate (W.boxed μ) + beside (W.boxed μ) [s, t] [m, n] μ))
      (overGates.V X unit high X.wires W onCard onGate [s, t] [m, n] k) fun _ y => y = x := by
  simp only [overGates.V, V.define, eqFrom.V, eqArray_eq, lift_pure, pure_bind]
  rw [← bind_assoc]
  refine B.bind (B.cast (B.move x false _ _ _ (by simp [*]) nofun fun _ => ?_) fun μ => congrArg _ ?_) ?_
  · exact .cons (.byCard le_rfl (by simp)) (.cons (.byCard le_rfl nofun) (.cons (.byCard le_rfl nofun) .nil))
  · simp [gateOperands, worth, unknowns.V, stacked_sizes, onGatesOf, beside, sized.gates.1, Circuit.gate, mul_assoc]
  rintro ⟨point, left, _⟩ _ ⟨-, left, rfl⟩
  obtain _ | ⟨hg, _ | ⟨hp, _ | ⟨hq, ⟨⟩⟩⟩⟩ := left
  rename_i g p q
  dsimp only
  generalize hw : (clip (tops [2]) _ : Values) = w
  simp only [starts_cons, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine B.cast (B.bind (B.claim _ _ hW.1 (by linear)) fun _ _ e => e ▸ B.bind (B.claim _ _ hs.1 (by linear)) fun _ _ e => e ▸
    B.bind (B.claim _ _ hW.1 (by linear)) fun _ _ e => e ▸ B.bind (B.claim (fun μ => x μ +
      [worth (unknowns.V 2 [c, 2 ^ log2 X.wires] []) [scattered X w g, W.boxed μ]].sum) _ ht.1 (by linear)) ?_) fun μ => ?_; swap
  · have wire : (fun a => W.boxed μ [a / X.cells, a % X.cells]) = X.byAddress (W.boxed μ) :=
      funext fun a => by unfold Circuit.byAddress; split; exacts [rfl, if_neg (by simp [*])]
    have := sized.scattered w g (W.boxed μ [·, ·])
    rw [wire, sized.cells.1, sized.gates.1] at this
    rw [sum_boxed hW.2 _ (by omega), sum_boxed hW.2 _ (by omega), sum_boxed hs.2 (·) (by omega), sum_boxed ht.2 (·) (by omega)]
    simp [gateOperands, hg.rest, hp.rest, hq.rest, worth, unknowns.V, stacked_sizes, this]
    simp [← hw, sum_range_succ, sum_add_distrib, clip]; ring
  rintro _ _ rfl
  rw [← bind_assoc]
  refine B.bind (B.cast (B.move x false _ _ _ (by simp [*]) nofun fun _ => ?_) fun _ => rfl) ?_
  · exact .cons (.byCard le_rfl nofun) .nil
  rintro ⟨sigma, left, _⟩ _ ⟨len, left, rfl⟩
  obtain _ | ⟨hr, ⟨⟩⟩ := left
  rename_i r
  replace len : sigma.length = log2 X.wires + log2 c := by
    have := sized.cells.2; simp [len, Summand.rounds.V, unknowns.V, stacked]; omega
  refine B.bind (B.cast (B.claim _ _ hW.1 (by linear)) fun μ => ?_) fun _ _ e => e ▸ openAddresses_owes B x (by simp [digitBits])
    ⟨sized.gates.2, by positivity⟩ (sized.gates.1 ▸ hot) rows
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_singleton, hr.rest, add_assoc]
  refine congrArg _ (congrArg₂ _ ?_ (sum_congr rfl fun card a => ?_)); swap
  · rw [← sum_below (le_log2 X.wires)]
    refine sum_congr rfl fun j _ => ?_
    split; exacts [congrArg _ (boxed_at hW.2 (mem_range.1 a) ‹_›), mul_eq_zero_of_right _ (if_neg (by simp [*]))]
  simp only [mul_comm _ (scattered ..)]
  rw [← sized.cells.1, sized.scattered, sized.gates.1, mul_comm]
  refine sum_congr rfl fun card _ => sum_congr rfl fun side _ => (sum_range_mul ..).trans
    (sum_congr rfl fun h a => sum_congr rfl fun l b => ?_)
  rw [hg.digits (mem_range.1 a) (mem_range.1 b), Pi.list_prod_apply]
  have key a : eq r 0 (wiring X a / X.cells) * eq r 1 (wiring X a % X.cells) = eqAtV sigma (Sorting.nat (Setting.files X.file) a) := by
    have whole : X.cells * X.cards = 2 ^ sigma.length := by rw [len, pow_add, sized.cards.2, sized.cells.1, sized.cards.1]
    have lt : wiring X a < X.cells * c := sized.cards.1 ▸ Nat.mod_lt _ (by rw [whole]; positivity)
    obtain ⟨u, -, v⟩ := hr.at 0 rfl; obtain ⟨y, -, z⟩ := hr.at 1 rfl
    rw [v _ (Nat.div_lt_of_lt_mul lt), z _ (sized.cells.1 ▸ Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt))), u, y, eqAtV_eq,
      eqBy_cut _ sigma.length sigma, ← whole, List.take_length, List.drop_length, eqBy_nil, mul_one, eqBy_cut _ (log2 X.wires) sigma, mul_comm]
    simp [len, ← sized.cells.1, wiring, Circuit.addressIn, List.take_of_length_le, show log2 X.cells = _ from sized.cells.1 ▸ log2_pow _]
  have := eqBy_digits (·.val 0) sigma (Sorting.nat (Setting.files X.file) (2 * X.gates * card + (X.gates * side + (2 ^ unit * h + l))))
    (digitBits (log2 X.wires + log2 c) 8) 0
  rw [digitBits_sum _ (by decide), zero_add, ← len, List.drop_length, len] at this
  simp only [Circuit.read, mul_assoc (coef r 0), key, digitFactors, List.map_map, Function.comp_def]
  rw [List.drop_zero, pow_zero, Nat.div_one, eqBy_nil, mul_one] at this
  rw [eqAtV_eq, this, sized.gates.1]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, onFirst_cons, onNone_nil, Word.digitOf, Reduced.eq.V, mul_add (2 ^ unit),
    mul_assoc (2 ^ unit), add_assoc]
  ring
/-- **From the coins on.** -/
theorem wires_owed {file n16 n2 n1 nx m n} {s t : SecretV} {input outputs : LeafV} {tau : List CoinV} {gamma : CoinV} :
    let X := circuitOf file unit n16 n2 n1 nx [m, n].sum; let bits := digitBits (log2 X.wires + log2 c) 8
    c ∣ 512 → 0 < unit → [m, n].sum < 2 ^ unit * n16 → tau.length = log2 X.wires + log2 c → known W ∧ W.shape = [c, X.wires] →
    known s ∧ s.shape = [c, m] → known t ∧ t.shape = [c, n] → DigitsOf (Setting.files file) X.gates bits (T 0) →
    (∀ t ∈ k.tensors[0]?, t.rows = (bits.map (2 ^ ·)).sum) →
    B.Owes (fun μ => x μ + (beside (W.boxed μ) [s, t] [m, n] μ - W.boxed μ [0, [m, n].sum] - gamma.val 0 * ∑ card ∈ range c,
        ∑ j ∈ range X.wires, eqAtV tau (X.cells * card + j) * defect X (input [·]) outputs (W.boxed μ) card j))
      (batchInWires.V unit n16 n2 n1 nx [m, n].sum W input outputs tau gamma >>= fun b =>
        overGates.V X unit (16 * n16 + 2 * n2 + n1) X.wires W b.1 b.2.toArrV [s, t] [m, n] k) fun _ y => y = x := by
  intro X bits cards pos fit len hW hs ht hot rows
  have wires : X.wires = _ := wires_eq ..
  have some := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt fit)
  obtain ⟨e, -, two⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 9)).1 cards
  refine B.bind (B.cast (batchInWires_owes B (fun μ => x μ + beside (W.boxed μ) [s, t] [m, n] μ) file _ _ _ _ _ _ hW
    (Nat.pos_of_dvd_of_pos cards (by decide)) fit len) fun _ => by ring) ?_
  rintro b _ rfl
  refine B.cast (overGates_owes B x ⟨⟨rfl, by rw [two, log2_pow]⟩, ⟨by rw [wires]; rfl, ?_⟩, gates_eq .., by omega⟩ hW hs ht ?_ (oneHots hot) rows)
    fun _ => by ring
  · rw [wires, log2_mul _ (by omega)]; omega
  · rw [wires]; simp only [mul_add, List.sum_cons, List.sum_nil] at fit ⊢; omega
end Readable.IndexEnd
