-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The implicit sums by the tables, and by a world. -/
import Chain.Paired
import Chain.Codes
import Chain.Seats
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 500
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Far Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain Finset
open Bf16 (Frame)
variable [M : Readable.Far]
local notation "Z" => Bfloat.frame
def sumsOf (P : Pairs) (i : ℕ) (seen : (head key d : ℕ) → ℤ) (k n : ℕ) : ℤ := let H := Frame.heads Z
  if k < 2 then P.implicit k i (n % H) (n / H) 1 else P.implicit 0 i (n / 128 % H) (n / 128 / H) (seen (n / 128 % H) · (n % 128))
def sumEx (i : ℕ) : ℕ → Spec.Dy | 0 => Far.total Z slotted i | 1 => revived Z slotted i | _ => mix Z slotted i
def entryOf (k : ℕ) (l : List ℕ) : ℕ := let n := Frame.heads Z * (slotted.rows * (M.slots * l[0]! + l[1]!) + l[2]!) + l[3]!
  if k = 2 then 128 * n + l[4]! else n
def entryAt (k : ℕ) (e : Env) : ℕ := let x := pairAt 0 e; let n := Frame.heads Z * x.row + x.head
  if k = 2 then 128 * n + (2 * e Bf16.pair + e Bf16.side) else n
def Kinds (P : ℕ → Prop) : Prop := P 0 ∧ (isTotal → P 1) ∧ P 2
/-- These are the world's sums. -/
def Spelt {R} [IntCast R] (i : ℕ) (y : ℕ → ℕ → R) (W : Spec.World) : Prop := Kinds fun k => ∀ e, Ok e →
    y k (entryAt k e) = (sumEx i k).ex.val W e
variable {P : Pairs} {i k n : ℕ} {W : Spec.World} {e : Env}
theorem Kinds.mono {P Q} (h : Kinds P) (g : ∀ k, P k → Q k) : Kinds Q := ⟨g _ h.1, fun t => g _ (h.2.1 t), g _ h.2.2⟩
theorem spelt_of {y : ℕ → ℕ → ℤ} (h : ∀ k < 3, W ⟨.long, i, sumKeys[k]!⟩ = (y k <| entryOf k ·)) : Spelt i y W :=
  ⟨fun e _ => .symm ((congrFun (h 0 (by omega)) _).trans (by simp [entryOf, entryAt, pairAt])),
    fun _ e _ => .symm ((congrFun (h 1 (by omega)) _).trans (by simp [entryOf, entryAt, pairAt])),
    fun e _ => .symm ((congrFun (h 2 (by omega)) _).trans (by simp [entryOf, entryAt, pairAt, Bf16.channel]))⟩
theorem implicit_le (f : Framed) {head row y} (h : ∀ a, |y a| ≤ 2 ^ 274) : |P.implicit k i head row y| ≤ 2 ^ 480 := by
  have low x j : P.low x j ≤ 4096 := by
    unfold Pairs.low; split; swap; · simp
    cases P.label x 0; · simp
    dsimp only [Option.elim]; split; exacts [(curve_in _ (Nat.mod_lt _ (by omega))).2.le, by simp]
  have high : (curves[k]!).length ≤ 168 ∧ ∀ j : ℕ, (curves[k]!)[j]! ≤ 2 ^ 167 := by
    have : ∀ l ∈ curves, l.length ≤ 168 ∧ ∀ a ∈ l, a ≤ 2 ^ 167 := by unfold curves; cases isTotal <;> decide +kernel
    simp only [List.getElem!_eq_getElem?_getD]
    cases u : curves[k]?; · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
    rename_i l; refine (this l (List.mem_of_getElem? u)).imp_right fun a j => ?_
    rw [Option.getD_some]; cases v : l[j]?; exacts [Nat.zero_le _, a _ (List.mem_of_getElem? v)]
  have weight x : P.weight x k ≤ 168 * (2 ^ 167 * 4096) := (sum_le_card_nsmul _ _ _ fun j _ => Nat.mul_le_mul (high.2 j)
      (low ..)).trans
    (Nat.mul_le_mul_right _ (by simpa using high.1))
  rw [Pairs.implicit, (framed_volumes f).2.2.2.2.2]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (168 * (2 ^ 167 * 4096) * 2 ^ 274) fun j _ =>
      ?_).trans (by norm_num))
  rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (by exact_mod_cast weight _) (h j) (abs_nonneg _) (by positivity)
theorem sums_le (f : Framed) {seen} (h : ∀ a b c, |seen a b c| ≤ 2 ^ 274) : |sumsOf P i seen k n| ≤ 2 ^ 480 := by
  unfold sumsOf; dsimp only; split; exacts [implicit_le f fun _ => one_le_pow₀ one_le_two, implicit_le f fun _ => h ..]
variable [S : Lengthy]
theorem summed_pairs {seen} (lt : i < layers) (h : ∀ e, Ok e → let x := pairAt i e; let c := 2 * e Bf16.pair + e Bf16.side
    seen x.head x.row c = seenIn W i x.head c x.row) : P.Summed W i ↔ Spelt i (sumsOf P i seen) W := by
  have at' e (o : Ok e) : let x := pairAt i e; let f k := P.implicit k i x.head x.row
      sumsOf P i seen 0 (entryAt 0 e) = f 0 1 ∧ sumsOf P i seen 1 (entryAt 1 e) = f 1 1 ∧
      sumsOf P i seen 2 (entryAt 2 e) = f 0 (seenIn W i x.head (2 * e Bf16.pair + e Bf16.side)) := by
    have a := (inside_at o lt).2.1; have : e Bf16.pair ≤ 63 := o _; have : e Bf16.side ≤ 1 := o _
    have c : 2 * e Bf16.pair + e Bf16.side < 128 := by omega
    simp only [sumsOf, entryAt, show (pairAt 0 e).head = (pairAt i e).head from rfl, show (pairAt 0 e).row = (pairAt i e).row
        from rfl]
    simp [Nat.mul_add_div, Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt, Nat.mod_eq_of_lt, a, c]
    refine sum_congr rfl fun t m => congrArg _ ?_
    simpa [pairAt, atKey, keyed, withKey, Nemotron.row, Nat.div_add_mod] using h _ (atKey_ok (B :=
        slotted) (keyed_ok o (mem_range.1 m)))
  exact ⟨fun s => ⟨fun e o => (at' e o).1.trans (s e o).1.symm, fun t e o => (at' e o).2.1.trans ((s e o).2.1 t).symm,
    fun e o => (at' e o).2.2.trans (s e o).2.2.symm⟩, fun s e o => ⟨(s.1 e o).symm.trans (at' e o).1,
    fun t => (s.2.1 t e o).symm.trans (at' e o).2.1, (s.2.2 e o).symm.trans (at' e o).2.2⟩⟩
theorem exists_spelt (i W) : ∃ y : List ℕ → Dya, (∀ l, l.length = 5 → y l = 0) ∧ Spelt i (wholeAt y) W := by
  let at' (n : ℕ) := let t := n / Frame.heads Z; [t / slotted.rows / M.slots, t / slotted.rows % M.slots, t % slotted.rows,
      n % Frame.heads Z]
  refine ⟨fun | [0, n] => W ⟨.long, i, "pairs/total"⟩ (at' n) | [4, n] => W ⟨.long, i, "pairs/other"⟩ (at' n)
              | [8, n] => W ⟨.long, i, "pairs/mix"⟩ (at' (n / 128) ++ [n % 128]) | _ => 0, fun | [_, _, _, _, _], _ => by simp,
    fun e o => ?_, fun _ e o => ?_, fun e o => ?_⟩
  all_goals
    obtain ⟨a, -, -, b, -, -, c, -⟩ := rows_lt Chain.Seated.ok o; have : e Bf16.pair ≤ 63 := o _; have : e Bf16.side ≤ 1 := o _
    have : 2 * e Bf16.pair + e Bf16.side < 128 := by omega
    simp [wholeAt, sum_range_succ, at', entryAt, pairAt, sumEx, Far.total, revived, mix, Bf16.long, Spec.Dy.leaf, Bf16.channel,
        Nat.mul_add_div,
      Nat.zero_lt_of_lt a, Nat.zero_lt_of_lt b, Nat.zero_lt_of_lt c, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, *]
theorem Match.row' {D η} (m : Match D η e) (s : (Frame.head Z, Bfloat.heads) :: tokDict ⊆ D) :
    index tokens η = (pairAt i e).row ∧ index Bfloat.heads η = (pairAt i e).head := by
  replace m := m.mono s
  refine ⟨show index [card, slot, span, Model.pos] η = _ from ?_, (m.get (by simp)).symm⟩
  simp only [index, m.one batch.card card, m.one batch.slot slot, m.one batch.span span, m.one Spec.pos Model.pos]
  simp [pairAt, Nemotron.row, Far.Seats.rows, slot, span, Model.pos, axis, Outline.slots, Outline.spans]; ring
theorem Match.coordinate {D η v A} (m : Match D η e) (s : channelDict v A ⊆ D) : index coordinates η = 2 * e Bf16.pair + e
    Bf16.side := by
  replace m := m.mono s
  rw [coordinates, index_append, m.get (v := Bf16.pair) (A := pairs) (by simp), index_one, m.one Bf16.side side]; rfl
variable [Setting] {x : Both}
theorem makes_sum {number} (k) : Makes (implicitSum.V k number) fun a => ∀ x : Both,
    (∀ e, Ok e → wholeAt (x.θ number) k (entryAt k e) = (sumEx i k).ex.val x.W e) → (sumEx i k).point = unitOf k →
    Equals x (if k = 2 then channelDict (Frame.head Z) Bfloat.heads else (Frame.head Z, Bfloat.heads) :: tokDict) a
        ((sumEx i k).val x.W) :=
  makes_implicitSum.mono fun a ⟨G, ax, _, _, v⟩ x h p => ⟨good_atom.2 ⟨G, by
    rw [ax, axesOf]; split <;> exact fun v m => (Names.bare v m).1⟩, fun η e m => by
    have : index a.axes η = entryAt k e := by
      have H : Readable.volume Bfloat.heads = Frame.heads Z := volume_splitAxis (by simp)
      rw [ax, axesOf, entryAt]; split <;> rename_i c <;> simp only [c, if_true, if_false] at m <;>
        simp only [index_append, List.append_nil, m.row' (i := 0) (by amid), H]
      rw [m.coordinate fun _ => id]; rfl
    rw [Tensor.V.rat, val_atom, v _ η m.range, this, impliedAt, h e m.ok, ← p]; simp [div_eq_mul_inv, Spec.Dy.val]⟩
variable [Booked] {r : Dy.Chain.Region.V} {values : Tensor.V} {θ : Tabs F}
theorem sums_eq {B : ℕ → Chain.Bits} (e : B i = r.toP.bits (tabsP θ)) : r.sums values θ = Readable.Chain.imp (sumsOf (pairsOf B)
    i (r.seen values θ)) := by
  rw [Chain.Region.V.sums, ← e]; rfl
theorem seen_sum (g : r.Paired values) (head key d) : let η := Readable.Chain.spot [(tokens, key), (Bfloat.heads, head),
    (coordinates, d)]
    r.seen values θ head key d = ⌊∑ s ∈ range (Frame.sources Z),
        let ξ := Function.update η source s; r.picked.rat θ ξ * (values.rat θ ξ * 2 ^ 133)⌋ := by
  rw [Chain.Region.V.seen, Tensor.V.rat, (((Has.self g.picked).mul (.self g.good.1)).summed (by simp) Names.bare).2 _ spot_range]
  simp [sumOn, sum_mul, mul_assoc, Tensor.V.rat]; rfl
theorem seen_le (g : r.Paired values) (t : Tame θ) (head key d) : |r.seen values θ head key d| ≤ 2 ^ 274 := by
  have few : (Frame.sources Z : ℚ) ≤ 256 := by exact_mod_cast Chain.Seated.ok.2.2.2.1
  rw [seen_sum g]; generalize e : (Finset.sum _ _ : ℚ) = q
  have : |q| ≤ 2 ^ 274 := e ▸ (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (2 ^ 266) fun s m =>
      ?_).trans (by simp; linarith))
  · rw [abs_le] at this ⊢; exact ⟨Int.le_floor.2 (by exact_mod_cast this.1),
      Int.floor_le_iff.2 (by push_cast at this ⊢; linarith)⟩
  obtain ⟨a, n, le, b⟩ := g.whole θ t _ ((spot_range (l := [(tokens, key), (Bfloat.heads, head), (coordinates, d)])).update
    (v := Bfloat.source) (mem_range.1 m))
  have := congrArg Dya.rat b; simp only [map_mul, map_pow, map_ofNat, map_intCast] at this
  rcases a with a | a <;> simp only [Tensor.V.rat, a, this] <;> simp; exact_mod_cast le
theorem seen_eq (f : Framed) (h : r.Is i x) (g : r.Paired values) (v : Titled x ((Far.values Z slotted i).name "value")
    sourceGroups 133 values)
    (e) (o : Ok e) : let y := pairAt i e; let c := 2 * e Bf16.pair + e Bf16.side
    r.seen values x.θ y.head y.row c = seenIn x.W i y.head c y.row := by
  have V := Dict.valid ((Frame.source Z, [source]) :: channelDict (Frame.head Z) Bfloat.heads)
  obtain ⟨η, m⟩ := V.tail.place o; have p := framed_proper f
  have a := ((h.picked.equals.mono (by amid)).mul (v.equals (spells_tok (by amid) (spells_channel (v := Frame.source Z) (u :=
      Bf16.side)
    (.head _) (by simp) (by simp) .nil)))).sum _ V
  intro y c
  rw [Chain.Region.V.seen, ← (m.row' (by amid)).1, ← (m.row' (by amid)).2, show c = _ from (m.coordinate fun _ => id).symm,
      Tensor.V.rat, val_congr (ξ := η) ?_]
  · rw [show Dya.rat _ = _ from a.2 η e m, sum_mul, (m.row' (i := i) (by amid)).1, (m.row' (i := i) (by amid)).2,
      m.coordinate fun _ => id,
      ← Int.floor_intCast (R := ℚ) (seenIn ..), seenIn]
    obtain ⟨u, -, -, w, -⟩ := rows_lt Chain.Seated.ok o; have := f.sources
    push_cast; refine congrArg _ (sum_congr (congrArg _ (Nat.sub_add_cancel this)) fun s _ => ?_)
    simp [val_picked, Spec.Dy.val_leaf, pairAt, Bf16.channel, Nat.mul_add_div (Nat.zero_lt_of_lt u),
        Nat.mul_add_div (Nat.zero_lt_of_lt w),
      Nat.div_eq_of_lt, Nat.mod_eq_of_lt, u, w, mul_assoc]
  have q : Proper [tokens, Bfloat.heads, coordinates].flatten := p.of_sub (p.1.sublist (by simp)) (by simp; amid)
  refine fun u k => spot_index q.1 m.range q.2.2 u ?_
  have := ((mem_summed Names.bare).1 k).imp_left fun k => (mem_mul.1 k).imp (g.fine.picked.2 ·) (g.good.2 ·)
  simp [tokens] at this ⊢; tauto
end Readable.Direct.Dy
