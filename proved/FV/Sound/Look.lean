-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Look.lean is sound. -/
import FV.Lower.Look
import FV.Sound.Draws
import FV.Sound.Lay
import FV.Sound.Lot
import FV.Sound.Picks
import FV.Sound.Words
namespace FV.Low
open KL (Var Env Ok sumOver Aff In clip)
open KL.Bin (view)
variable {R : Base} {ν : Values} {k : Known} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

def Look.Is (R : Base) (ν : Values) (value : List ℕ → (R.on ν).K) (args : List KL.Aff) : Look → Prop
  | .factors fs => ∀ e, Ok e → value (args.map (·.val e)) = product R ν fs e
  | .jobs js => ∀ e, Ok e → value (args.map (·.val e)) = total R ν js (args.map fun a => (a.val e : ℤ))

theorem Look.Is.congr {f g args} {l : Look} (h : l.Is R ν f args) (same : ∀ e, Ok e → g (args.map (·.val e)) = f (args.map (·.val e))) : l.Is R ν g args := by
  cases l <;> exact fun e he => (same e he).trans (h e he)

namespace View
variable {shape l : List ℕ} {args : List Aff} {leaf : Leaf} {x : List ℕ → Z}

theorem clip_in {K : Type} [CommRing K] {f : List ℕ → K} (h : In l shape) : clip shape f l = f l := if_pos h

theorem flat_val {e : Env} : ∀ {shape} {as : List Lin} {l : List ℕ}, as.map (·.val e) = l.map Nat.cast → (flat shape as).val e = KL.flat shape l
  | [], _, _, _ => by simp [flat, KL.flat]
  | _ :: _, [], [], _ => by simp [flat, KL.flat]
  | _ :: _, _ :: _, _ :: _, h => by
    obtain ⟨first, rest⟩ := List.cons.inj h
    simp only [flat, KL.flat, Lin.val_add, flat_val rest, first]; push_cast; ring

theorem fits_ok : (fits shape args).Post ν fun _ => ∀ e, Ok e → In (args.map (·.val e)) shape := need_ok.mono fun _ h _ he => KL.Run.in_most he h

theorem index_ok : (index shape args).Post ν fun a => ∀ e, Ok e → In (args.map (·.val e)) shape ∧ a.val e = KL.flat shape (args.map (·.val e)) :=
  fits_ok.bind fun _ h => .pure fun e he => ⟨h e he, flat_val (by simp [Lin.val_ofAff he])⟩

theorem one_ok {value kind as} (h : ∀ e, Ok e → value (args.map (·.val e)) = Kind.val R ν kind (as.map (·.val e))) :
    (one kind as).Post ν (Look.Is R ν value args) := .pure fun e he => (h e he).trans (mul_one _).symm

theorem laid_ok {js} : (laid R shape js).Post ν fun r => ∀ l, In l shape → (ν r).tab (R.on ν) (KL.flat shape l) = total R ν js (l.map Nat.cast) := by
  mb need_ok => _ bounded
  refine lay_ok.mono fun r lays l hl => (lays _ (KL.flat_lt hl)).trans ?_
  rw [total, total, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j hj => congrArg ((j.coef : (R.on ν).K) * ·) (KL.sumOver_congr _ ok_zero fun e he _ => if_congr ?_ rfl rfl))
  have natural {as shape} (h : List.Forall₂ (fun (a : Lin) (n : ℕ) => 0 ≤ a.lo ∧ a.hi ≤ n) as shape) :
      ∃ l : List ℕ, In l shape ∧ as.map (·.val e) = l.map Nat.cast := by
    induction h with
    | nil => exact ⟨[], .nil, rfl⟩
    | @cons a n _ _ h _ ih =>
      obtain ⟨l, hl, same⟩ := ih
      have := a.lo_le he; have := a.le_hi he
      exact ⟨(a.val e).toNat :: l, .cons (by omega) hl, congrArg₂ _ (by simp; omega) same⟩
  obtain ⟨l', hl', same⟩ := natural (bounded j hj)
  simp only [List.map_cons, List.map_nil, flat_val same, same, List.cons.injEq, and_true, Nat.cast_inj, List.map_inj_right fun _ _ => (Nat.cast_inj (R := ℤ)).1]
  exact ⟨fun h => by rw [← KL.Run.unflat_flat hl', h, KL.Run.unflat_flat hl], congrArg _⟩
end View
open View

theorem View.lifted_entry {r q t n g i} (h : ν r = OpGroup.late.eval 6 ([q, t].map ν) [n, g]) (hi : i < n) :
    (ν r).f i = (ZMod.val ((if g = 1 then 2 ^ 128 else 1) * (ν t).tab (.late (ν q).half) i) : Z) := by
  rw [h]; exact Val.f_table _ hi

theorem View.scales_ok {q} : (emit .late 12 [q] []).Post ν fun s => (ν s).tab (.late (ν q).half) 0 = Op.Late.unit _ ∧ (ν s).tab (.late (ν q).half) 1 = 2 ^ 128 :=
  emit_ok.mono fun _ e => e ▸ ⟨Val.tab_table (R := .late (ν q).half) _ two_pos, Val.tab_table (R := .late (ν q).half) _ one_lt_two⟩

theorem View.in_pair {l own : List ℕ} (hl : In l (own ++ [1])) : ∃ front w, In front own ∧ w ≤ 1 ∧ l = front ++ [w] := by
  obtain ⟨w, _, hw, _ | _, last⟩ := List.forall₂_cons_right_iff.1 (List.forall₂_drop_append _ _ _ hl)
  exact ⟨_, w, List.forall₂_take_append _ _ _ hl, hw, by rw [← last, List.take_append_drop]⟩

section
variable {shape : List ℕ} {t r : Reg} {y : List ℕ → KL.Gf} (same : ∀ l, In l shape → (ν t).tab .G (KL.flat shape l) = y l)
include same

theorem View.words_is (h : ν r = OpGroup.far.eval 34 ([t].map ν) [2 * KL.volume shape]) :
    (Leaf.table (shape ++ [1]) r).Is ν (KL.storeG (shape ++ [1]) y) := KL.clip_congr fun l hl => by
  obtain ⟨front, w, hf, hw, rfl⟩ := in_pair hl
  have := KL.flat_lt hf
  rw [h, KL.Late.flat_last _ _ hf, List.dropLast_concat, List.getLastD_concat, ← same _ hf]
  refine .trans ?_ (Val.f_table (n := 2 * KL.volume shape) (fun i => ((KL.Gf.toNat ((ν t).tab .G (i / 2)) / 2 ^ (64 * (i % 2)) % 2 ^ 64 : ℕ) : Z)) (by omega)).symm
  exact congrArg₂ (fun i j => ((KL.Gf.toNat ((ν t).tab .G i) / 2 ^ (64 * j) % 2 ^ 64 : ℕ) : Z)) (by omega) (by omega)

theorem View.binary_is (h : ν r = OpGroup.far.eval 33 ([t].map ν) [KL.volume shape]) :
    (Leaf.binary shape r).Is ν (KL.storeG (shape ++ [1]) y) := KL.clip_congr fun l hl => by
  obtain ⟨front, w, hf, hw, rfl⟩ := in_pair hl
  have entry : (ν r).e (KL.flat shape front) = Base.ofWord .E (y front).toNat := by
    rw [h, ← same _ hf]; exact Val.e_table (fun i => Base.ofWord .E (KL.Gf.toNat ((ν t).tab .G i))) (KL.flat_lt hf)
  simp only [List.dropLast_concat, List.getLastD_concat, entry]
  refine congrArg Nat.cast ?_
  interval_cases w
  exacts [(congrArg (· % 2 ^ 64) (Nat.div_one _)).trans UInt64.toNat_ofNat'.symm, UInt64.toNat_ofNat'.symm]
end

theorem dense_ok {leaf : Leaf} {x} (h : leaf.Is ν x) : (dense leaf).Post ν fun q => (Leaf.table q.1 q.2).Is ν x := by
  unfold dense; split
  · exact .pure h
  · exact .pure h.1
  · refine emit_ok.bind fun r same => .pure (Eq.trans h (KL.clip_congr fun l hl => ?_))
    have lt := KL.flat_lt hl
    rw [same]; refine .trans ?_ (Val.f_table _ lt).symm
    simp [Op.Sum.nestsOf, Op.Sum.readNests, Op.Sum.readNest, Op.Sum.readLoop, Op.Sum.readAt, Op.Sum.added, Op.Sum.Nest.val, Op.Sum.through, Op.Sum.term, lt]
  · mb need_ok => _ _
    mb emit_ok => r same
    exact .pure (Eq.trans h (KL.clip_congr fun l hl => by rw [same]; exact (Val.f_table (fun j => (Op.View.entry _ _ j : Z)) (KL.flat_lt hl)).symm))
  · mb laid_ok => r same
    exact .pure (h.2.trans (h.1.symm.trans (KL.clip_congr fun l hl => (same l hl).symm)))
  · mb const_ok => r same
    refine .pure (Eq.trans h (KL.clip_congr fun l hl => ((same _ (by simpa using KL.flat_lt hl)).trans ?_).symm))
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (KL.flat_lt hl)]
    simp only [Option.map_some, Option.getD_some, Base.ofWord, ZMod.natCast_zmod_val]
  · mb emit_ok => r same
    exact .pure (Eq.trans h (KL.clip_congr fun l hl => by rw [lifted_entry same (KL.flat_lt hl), if_neg zero_ne_one, one_mul]))
  · mb scales_ok => s ⟨small, -⟩
    mb laid_ok => t lays
    mb emit_ok => r same
    refine .pure (h.2.trans (KL.clip_congr fun l hl => ?_))
    rw [lifted_entry same (KL.flat_lt hl), if_pos rfl]
    refine congrArg (fun a => (ZMod.val a : Z)) (Eq.symm ?_)
    erw [lays l hl]
    simp only [total, List.map_map, Function.comp_def, Polys.times_val, Polys.value, List.map_singleton, List.prod_singleton, Int.cast_one, one_mul, List.sum_map_mul_left]
    erw [small]; exact Op.Late.cancel ..
  · exact emit_ok.bind fun _ e => .pure (Eq.trans h (words_is (fun _ _ => rfl) e))
  · exact laid_ok.bind fun _ lays => emit_ok.bind fun _ e => .pure (h.2.trans (words_is lays e))
  · exact .throw

theorem binaryOf_ok {leaf : Leaf} {x} (h : leaf.Is ν x) : (binaryOf leaf).Post ν (·.Is ν x) := by
  unfold binaryOf; split
  · exact .map (emit_ok.mono fun _ e => Eq.trans h (binary_is (fun _ _ => rfl) e))
  · exact laid_ok.bind fun _ lays => .map (emit_ok.mono fun _ e => h.2.trans (binary_is lays e))
  · exact .pure h

theorem View.ite_bit {K : Type} [CommRing K] (b : Bool) : (if b then 1 else 0 : K) = (b.toNat : ℕ) := by cases b <;> simp

theorem bitsOf_ok {leaf : Leaf} {x shape} (h : leaf.Is ν x) : (bitsOf leaf shape).Post ν (·.Is ν (KL.binaryF x shape 64)) := by
  unfold bitsOf; extract_lets ofTable
  have table {own r} {y : List ℕ → KL.E} (stored : x = KL.Bin.store (own ++ [KL.extTop]) y) (same : ∀ l, In l own → (ν r).e (KL.flat own l) = y l) :
      (ofTable own r).Post ν (·.Is ν (KL.binaryF x shape 64)) := by
    mb need_ok => _ rfl
    mb written_ok => b bits
    refine .pure (KL.clip_congr fun l whole => ?_)
    obtain ⟨i, l, hi, hl, rfl⟩ := List.forall₂_cons_right_iff.1 whole
    obtain ⟨front, w, hf, hw, rfl⟩ := in_pair hl
    rw [ite_bit, List.headD_cons, List.tail_cons, KL.Late.flat_last _ _ hf, bits _ (KL.flat_lt hf) _ hw _ (by omega), same _ hf, stored,
      KL.Bin.store, clip_in (shape := own ++ [KL.extTop]) hl, List.dropLast_concat, List.getLastD_concat, val_word (KL.Bin.co_lt ..)]
  split
  · exact table h fun _ _ => rfl
  · exact laid_ok.bind fun _ => table h.2
  · exact .throw

theorem anyBits_ok {leaf : Leaf} {x shape} (h : leaf.Is ν x) : (anyBits leaf shape).Post ν (·.Is ν (KL.binaryF x shape 64)) := by
  unfold anyBits; split; swap; exact (binaryOf_ok h).bind fun _ => bitsOf_ok
  rename_i own js
  mb need_ok => _ rfl
  refine .map ((M.Post.mapM fun _ _ => Switch.bitsJob_ok).mono fun ks each l whole => ?_)
  obtain ⟨n, l, hn, hl, rfl⟩ := List.forall₂_cons_right_iff.1 whole
  obtain ⟨front, w, -, hw, rfl⟩ := in_pair hl
  have sum : total .E ν ks ((n :: (front ++ [w])).map Nat.cast) = Switch.bitIn (n + 64 * w) (total .G ν js (front.map Nat.cast)) := by
    clear h
    induction each with
    | nil => exact (map_zero _).symm
    | cons one _ ih => rw [total_cons, total_cons, Pi.add_apply, Pi.add_apply, map_add, ih, ← one n hn w hw]; simp
  rw [sum, KL.binaryF, clip_in whole, List.tail_cons, h.2, KL.storeG, clip_in hl, val_word (Nat.mod_lt _ (by decide))]
  simp only [List.dropLast_concat, List.getLastD_concat, List.headD_cons, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.lt_succ_of_le hn, decide_true, Bool.true_and]
  change _ = if Nat.testBit _ _ then 1 else 0
  split <;> simp [KL.least_one]

namespace View
variable {shape l : List ℕ} {args : List Aff} {leaf : Leaf} {x : List ℕ → Z}

theorem columns_ok {b n} : (emit .view 3 [b] [n]).Post ν fun r => ∀ j < n,
    (ν r).e j = KL.Bin.coinE 128 fun k => (FlashProve.Compiler.number (ν b).bytes).testBit (KL.lane k j) :=
  emit_ok.mono fun _ same _ lt => by rw [same]; exact Val.e_table _ lt

/-- into is how the field reads the leaf's numbers. -/
theorem flags_ok (h : leaf.Is ν x) (into : Z → (R.on ν).K) (zero : into 0 = 0) (unit : into 1 = 1) :
    (flags leaf args).Post ν (Look.Is R ν (fun l => into (x l)) args) := by
  have bit (v : Val) (i : ℕ) : into (v.bit i) = v.bit i := by rw [bit_eq]; cases Nat.testBit .. <;> simpa
  have flag (c : Prop) [Decidable c] : into (if c then 1 else 0) = if c then 1 else 0 := by split <;> assumption
  unfold flags; split
  · mb index_ok => i hi
    refine one_ok fun e he => ?_
    rw [show x = _ from h, clip_in (hi e he).1]; simp [Kind.val, bit, (hi e he).2]
  · rename_i b _ _
    mb fits_ok => _ first
    mb index_ok => i hi
    refine one_ok fun e he => ?_
    rw [show x = _ from h, List.map_cons, clip_in (.cons (List.forall₂_cons.1 (first e he)).1 (hi e he).1), bit]
    refine congrArg (fun i => (((ν b).bit i : ℕ) : (R.on ν).K)) ?_
    simp [Lin.val_ofAff he, (hi e he).2]; omega
  · rename_i top b a c
    mb fits_ok => _ fit
    mb columns_ok => r columns
    mb written_ok => w bits
    refine one_ok fun e he => ?_
    rw [show x = _ from h, clip_in (fit e he), bit]
    obtain ⟨ha, hc⟩ : a.val e ≤ 127 ∧ c.val e ≤ top := by simpa using fit e he
    have place : ((a.val e : ℤ) + 128 * c.val e).toNat = a.val e % 64 + 64 * (2 * c.val e + a.val e / 64) := by omega
    simp only [Kind.val, List.map_cons, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, Lin.val_add, Lin.val_ofAff he, place]
    rw [bits _ (by omega) _ (by omega) _ (by omega), columns _ (by omega), KL.Bin.coinE, co_ofBits _ (by omega) (by omega), dif_pos (by omega), bit_eq]
    simp only [Nat.div_add_mod]
  · rename_i count n r a c
    mb fits_ok => _ fit
    refine one_ok fun e he => ?_
    have small := h.2.1 (a.val e) (Nat.lt_of_le_sub_one h.1 (List.forall₂_cons.1 (fit e he)).1)
    rw [h.2.2, clip_in (fit e he), flag]; simp [Kind.val, Lin.val_ofAff he, Nat.mod_eq_of_lt small]
  · rename_i count n r a c
    mb fits_ok => _ fit
    refine one_ok fun e he => ?_
    have small := h.2.1 (a.val e) (Nat.lt_of_le_sub_one h.1 (List.forall₂_cons.1 (fit e he)).1)
    rw [h.2.2, clip_in (fit e he), flag]; simp [Kind.val, Lin.val_ofAff he, Nat.mod_eq_of_lt small]
  · mb fits_ok => _ fit
    refine one_ok fun e he => ?_
    rw [show x = _ from h, clip_in (fit e he), flag]; simp [Kind.val, Lin.val_ofAff he]
  · mb fits_ok => _ fit
    mb need_ok => _ sized
    refine .pure fun e he => ?_
    dsimp only
    rw [show x = _ from h, clip_in (fit e he), flag]
    exact (Lot.jobs_val sized (List.forall₂_cons.1 (fit e he)).1).symm
  · mb fits_ok => _ fit
    refine .map ((Picks.jobs_ok (R := R)).mono fun js same e he => ?_)
    dsimp only
    rw [show x = _ from h, clip_in (fit e he), flag]
    exact (same _ (List.forall₂_cons.1 (fit e he)).1 _).symm
  · exact .throw

theorem leafF_ok (h : leaf.Is ν x) : (leafF args leaf).Post ν (Look.Is .F ν x args) := by
  fun_induction leafF args leaf generalizing x with
  | case1 shape leaf ih => exact fits_ok.bind fun _ fit => (ih h).mono fun _ g => g.congr fun e he => (clip_in (fit e he)).symm
  | case2 => exact .pure fun e _ => by rw [h.2]; simp [Function.comp_def]
  | case3 =>
    refine index_ok.bind fun i hi => one_ok fun e he => ?_
    rw [show x = _ from h, clip_in (hi e he).1]; exact congrArg _ (by simp [(hi e he).2]; omega)
  | case4 =>
    refine fits_ok.bind fun _ fit => one_ok fun e he => ?_
    rw [show x = _ from h, clip_in (fit e he)]; cases args <;> simp [Kind.val, Base.point, Lin.val_ofAff he]
  | case5 =>
    refine fits_ok.bind fun _ fit => one_ok fun e he => ?_
    rw [h.2.2, clip_in (fit e he)]; rcases args with _ | ⟨_, _ | _⟩ <;> simp [Kind.val, Lin.val_ofAff he]
  | case6 =>
    mb dense_ok h => ⟨shape, r⟩ (same : x = _)
    refine index_ok.bind fun i hi => one_ok fun e he => ?_
    rw [same, clip_in (hi e he).1]; simp [Kind.val, (hi e he).2]
  | case7 => exact flags_ok (R := .F) h id rfl rfl

theorem powerF_ok {a} (h : leaf.Is ν x) : (powerF a args leaf).Post ν (Look.Is .F ν (fun l => x l.tail ^ l.headD 0) (a :: args)) := by
  fun_induction powerF a args leaf generalizing x with
  | case1 shape leaf ih =>
    exact fits_ok.bind fun _ fit => (ih h).mono fun _ g => g.congr fun e he => congrArg (· ^ _) (clip_in (fit e he)).symm
  | case2 =>
    refine fits_ok.bind fun _ fit => one_ok fun e he => ?_
    rw [show x = _ from h, List.map_cons, List.tail_cons, clip_in (fit e he)]; cases args <;> simp [Kind.val, Base.point, Lin.val_ofAff he]
  | case3 =>
    mb dense_ok h => ⟨shape, r⟩ (same : x = _)
    refine index_ok.bind fun i hi => one_ok fun e he => ?_
    rw [same, List.map_cons, List.tail_cons, clip_in (hi e he).1]; simp [Kind.val, (hi e he).2, Lin.val_ofAff he]

theorem denseE_ok {i v} (which : i % 8 = v) (h : leaf.Is ν (σ (i / 8))) :
    (denseE v leaf).Post ν fun q => ∀ l, In l q.1 → view σ i l = (ν q.2).e (KL.flat q.1 l) := by
  have raw {shape l b} (hl : In l shape) : (KL.readAt 8 shape b l : Z).val = Op.View.entry b 8 (KL.flat shape l) := by
    rw [KL.readAt, clip_in hl]; exact val_entry ..
  unfold denseE; split <;> simp only [view, which]
  · refine emit_ok.bind fun r same => .pure fun l hl => ?_
    rw [same, show σ _ = _ from h, raw hl]; exact (Val.e_table (fun j => KL.Bin.word (Op.View.entry _ 8 j)) (KL.flat_lt hl)).symm
  · rename_i shape b
    generalize shape.dropLast = own
    mb need_ok => _ rfl
    refine emit_ok.bind fun r same => .pure fun l hl => ?_
    rw [same, show σ _ = _ from h]
    refine Eq.trans ?_ (Val.e_table _ (KL.flat_lt hl)).symm
    have word {w} (le : w ≤ 1) : In (l ++ [w]) (own ++ [1]) := List.rel_append hl (.cons le .nil)
    simp [KL.Bin.ext, KL.extTop, Finset.sum_range_succ, raw (word le_rfl), raw (word zero_le_one), KL.Late.flat_last _ _ hl]
  · exact .pure fun l hl => by rw [show σ _ = _ from h, KL.ext_store hl]
  · exact laid_ok.bind fun r same => .pure fun l hl => by rw [h.2, KL.ext_store hl]; exact (same l hl).symm
  · refine columns_ok.bind fun r same => .pure fun l hl => ?_
    obtain ⟨j, _, hj, _ | _, rfl⟩ := List.forall₂_cons_right_iff.1 hl
    rw [show KL.flat [_] [j] = j by simp [KL.flat, KL.volume], same j (by omega), ← column_sum fun k => Nat.testBit _ (KL.lane k j)]
    refine Finset.sum_congr rfl fun k hk => congrArg (· * _) ?_
    rw [show σ _ = _ from h, clip_in (.cons (Finset.mem_range_succ_iff.1 hk) hl), bit_eq]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
    cases Nat.testBit .. <;> simp [KL.least_one]
  · exact .throw

theorem leafOf_ok (h : k.Holds ν σ ρ) {i} : (leafOf k i).Post ν (·.Is ν (σ i)) := found_ok.mono fun _ => h.leaves

theorem generator_ok {i} (h : i % 8 = 5 ∨ i % 8 = 6) : (generator (i % 8)).Post ν fun r => ∀ l, view σ i l = (ν r).e 0 :=
  const_ok.mono fun r same l => by
    rw [← Val.tab_E, same 0 Nat.one_pos]
    rcases h with h | h <;> simp only [view, h] <;> rfl

/-- Outside the shape both sides are 0. -/
theorem ext_stored {y : List ℕ → KL.E} (l) : KL.Bin.ext (KL.Bin.store (shape ++ [KL.extTop]) y : _ → Z) l = clip shape y l := by
  by_cases hl : In l shape
  · rw [KL.ext_store hl, clip_in hl]
  refine (Finset.sum_eq_zero fun w _ => ?_).trans (if_neg hl).symm
  have out : ¬In (l ++ [w]) (shape ++ [KL.extTop]) := fun h => by
    have := List.rel_reverse h
    rw [List.reverse_concat', List.reverse_concat', List.forall₂_cons, List.forall₂_reverse_iff] at this
    exact hl this.2
  rw [KL.Bin.store, clip, if_neg out, ZMod.val_zero]; exact mul_zero _

theorem basis_short {n most} (h : n ≤ most) (v : KL.E) : basis 0 (min (most.log2 + 1) 32) n v = KL.Bin.basis n v := by
  rw [← basis_eq]
  refine Finset.prod_subset (Finset.range_mono (min_le_right ..)) fun l lt ge => if_neg ?_
  rw [Finset.mem_range] at lt ge
  rw [Nat.testBit_lt_two_pow ((h.trans_lt Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; nofun

theorem leafE_ok (h : k.Holds ν σ ρ) {i} : (leafE k i args).Post ν (Look.Is .E ν (view σ i) args) := by
  refine .ite (fun which => ?_) fun _ => .ite (fun which => ?_) fun _ => ?_
  · exact (generator_ok (σ := σ) which).bind fun r same => one_ok fun _ _ => same _
  · refine one_ok fun e he => ?_
    rcases args with _ | ⟨_, _ | _⟩ <;> simp [view, which, Kind.val, basis_eq, Base.point, Lin.val_ofAff he]
  mb leafOf_ok h => leaf is
  split
  · rename_i which
    exact fits_ok.bind fun _ fit => .pure fun e he => by simp only [view, which]; rw [is _ (fit e he), List.map_map]; rfl
  · have which : i % 8 = 0 := ‹_›
    exact (flags_ok (R := .E) is (fun a => (a.valMinAbs : KL.E)) (by simp) (by simp [KL.least_one])).mono fun _ g => g.congr fun _ _ => by simp only [view, which]
  · rename_i which
    refine .pure fun e _ => ?_
    simp only [view, which]
    rw [is.2, ext_stored, is.1]; simp [Function.comp_def]
  · rename_i a args which
    have same : (8 * (i / 8) + 2) / 8 = i / 8 := by omega
    mb denseE_ok (σ := σ) (i := 8 * (i / 8) + 2) (by omega) (same.symm ▸ is) => ⟨shape, r⟩ table
    refine index_ok.bind fun j hj => one_ok fun e he => ?_
    have := table _ (hj e he).1
    simp only [view, same, Nat.mul_add_mod] at this
    simp [view, which, Kind.val, Lin.val_ofAff he, (hj e he).2, this, basis_short (a.val_le he)]
  · mb denseE_ok rfl is => ⟨shape, r⟩ table
    exact index_ok.bind fun j hj => one_ok fun e he => (table _ (hj e he).1).trans (by simp [Kind.val, (hj e he).2])

theorem powerE_ok (h : k.Holds ν σ ρ) {i a} : (powerE k i a args).Post ν (Look.Is .E ν (fun l => view σ i l.tail ^ l.headD 0) (a :: args)) := by
  refine .ite (fun which => ?_) fun _ => ?_
  · exact (generator_ok (σ := σ) which).bind fun r same => one_ok fun _ he => by simp [same, Kind.val, Lin.val_ofAff he]
  mb leafOf_ok h => leaf is
  mb denseE_ok rfl is => ⟨shape, r⟩ table
  exact index_ok.bind fun j hj => one_ok fun e he => by simp [table _ (hj e he).1, Kind.val, (hj e he).2, Lin.val_ofAff he]

/-! ## Modulo a late prime -/

variable {q : Reg}
local notation "Q" => ZMod (2 * Val.half (ν q) + 1)
local notation "τ" => KL.residues σ (2 * Val.half (ν q) + 1)

/-- A residue comes back from its number modulo p. -/
theorem back (a : Q) : (((a.val : Z).valMinAbs : ℤ) : Q) = a := by
  have := a.val_lt; have := (ν q).half_lt; have := HashCore.F128.p128_gt
  rw [ZMod.valMinAbs_natCast_of_le_half (by omega)]; simp

theorem converted_ok (h : leaf.Is ν x) : (converted q leaf).Post ν fun t =>
    ∀ l, In l t.1 → ((x l).valMinAbs : Q) = (ν t.2).tab (.late (ν q).half) (KL.flat t.1 l) := by
  mb dense_ok h => ⟨shape, t⟩ table
  mb limbs_ok => r entries
  exact .pure fun l hl => by rw [entries _ (KL.flat_lt hl), show x = _ from table, clip_in hl]; simp

theorem denseL_ok (h : leaf.Is ν x) : (denseL q leaf).Post ν fun t =>
    ∀ l, In l t.1 → ((x l).valMinAbs : Q) = (ν t.2).tab (.late (ν q).half) (KL.flat t.1 l) := by
  unfold denseL; split; swap; exact converted_ok h
  refine .ite ?_ fun _ => converted_ok h
  rintro rfl
  exact .pure fun l hl => by rw [show x = _ from h, clip_in hl, back]

theorem trimmed_ok {a rows stride n run place} : (trimmed q a rows stride n run place).Post ν fun fs => ∀ e (i : ℕ), place.val e = i →
    product (.late q) ν fs e = ((∑ j ∈ Finset.range n, ((a.getD (stride * i + j) 0 : ℤ) : Z).valMinAbs * 2 ^ (64 * j) : ℤ) : Q) := by
  unfold trimmed; extract_lets first count; clear_value count first
  mb need_ok => _ ⟨few, -, zeros⟩
  mb const_ok => r words
  mb limbs_ok => t entries
  refine .pure fun e i here => ?_
  simp only [product_cons, product_nil, Fac.val_within, Fac.val_table, Lin.val_add, Lin.val_const, here, mul_one]
  split_ifs with within
  · obtain ⟨k, rfl⟩ : ∃ k, i = first + k := ⟨i - first, by omega⟩
    rw [one_mul, show ((first + k : ℕ) + -1 * (first : ℤ)).toNat = k by omega]
    refine (entries k (by omega)).trans (congrArg _ (Finset.sum_congr rfl fun j hj => ?_))
    have lt : stride * k + j < stride * count := by have := Finset.mem_range.1 hj; have := Nat.mul_le_mul_left stride (show k + 1 ≤ count by omega); rw [Nat.mul_succ] at this; omega
    rw [show (ν r).f _ = _ from words _ (by simpa using lt)]; simp [lt, Base.ofWord, mul_add, add_assoc]
  · rw [zero_mul, Finset.sum_eq_zero fun j hj => ?_, Int.cast_zero]
    have := Finset.mem_range.1 hj
    rw [Array.getD_eq_getD_getElem?]; cases there : a[stride * i + j]?; simp
    obtain rfl | ⟨low, high⟩ := zeros _ (Array.mk_mem_zipIdx_iff_getElem?.2 there); simp
    have := Nat.lt_of_mul_lt_mul_left (a := stride) (show stride * first < stride * (i + 1) by rw [Nat.mul_succ]; omega)
    have := Nat.lt_of_mul_lt_mul_left (a := stride) (show stride * i < stride * (first + count) by omega)
    omega

theorem placedL_ok (h : leaf.Is ν x) : (placedL q leaf).Post ν fun t =>
    ∀ l, In l t.1 → ((x l).valMinAbs : Q) = (ν t.2.1).tab (.late (ν q).half) (t.2.2 + KL.flat t.1 l) := by
  unfold placedL; split; swap; exact .map ((denseL_ok h).mono fun _ g l hl => by simpa using g l hl)
  mb need_ok => _ le
  mb limbs_ok => r entries
  exact .pure fun l hl => by rw [entries _ ((Nat.add_lt_add_left (KL.flat_lt hl) _).trans_le le), show x = _ from h, clip_in hl]; simp

theorem tableL_ok (h : leaf.Is ν x) : (tableL q args leaf).Post ν (Look.Is (.late q) ν (fun l => ((x l).valMinAbs : Q)) args) := by
  mb placedL_ok h => ⟨shape, r, first⟩ same
  mb index_ok => a place
  exact one_ok fun e he => (same _ (place e he).1).trans (congrArg _ (by simp [(place e he).2]; omega))

theorem twoOrHalf_ok {i} (h : i % 8 = 5 ∨ i % 8 = 6) : (twoOrHalf q (i % 8)).Post ν fun r => ∀ l, τ i l = (ν r).tab (.late (ν q).half) 0 := by
  rcases h with h | h <;> simp only [twoOrHalf, KL.residues, KL.ints, h, show (2 * (ν q).half + 1) / 2 = (ν q).half by omega]
  · rw [if_pos trivial]
    exact (const_ok (R := .late q) (words := [2])).mono fun r e _ => Eq.trans (by simp [Base.ofWord]) (e 0 Nat.one_pos).symm
  · exact emit_ok.mono fun r e _ => e ▸ (Val.tab_table (R := .late (ν q).half) (fun _ => (((ν q).half + 1 : ℕ) : Q)) one_pos).symm

theorem whole_view {i} (h : i % 8 = 0) : τ i = fun l => ((σ (i / 8) l).valMinAbs : Q) := funext fun _ => by simp only [KL.residues, KL.ints, h]

theorem unit_size : (1 : Z).valMinAbs = 1 := by simpa using ZMod.valMinAbs_natCast_of_le_half (n := HashCore.F128.p128) (a := 1) (by have := HashCore.F128.p128_gt; omega)

theorem ones_ok {a} (h : (Leaf.ints shape a).Is ν x) : (ones shape a args).Post ν (Look.Is (.late q) ν (fun l => ((x l).valMinAbs : Q)) args) := by
  mb need_ok => _ ⟨single, -, -, each⟩
  mb fits_ok => _ inside
  refine .pure fun e he => ?_
  have hl := inside e he
  obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 single
  obtain ⟨i, same⟩ := List.length_eq_one_iff.1 hl.length_eq
  rw [show args.map (fun a => (a.val e : ℤ)) = [(i : ℤ)] from (List.map_map ..).symm.trans (congrArg (List.map Nat.cast) same), show x = _ from h]
  dsimp only
  rw [clip_in hl, same, total, List.map_map, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  simp only [Function.comp, Job.val, KL.sumOver_nil, List.map_cons, List.map_nil, Lin.val_const, List.cons.injEq, and_true, Nat.cast_inj, product_nil, Int.cast_one, one_mul,
    Finset.sum_ite_eq', show KL.flat [n] [i] = i by simp [KL.flat, KL.volume]]
  by_cases lt : i < a.size
  · rcases each _ (Array.getElem_mem lt) with g | g <;> simp [lt, g, unit_size]
  · simp [lt]

theorem shrunk_ok (h : leaf.Is ν x) : (shrunk q args leaf).Post ν (Look.Is (.late q) ν (fun l => ((x l).valMinAbs : Q)) args) := by
  mb dense_ok h => ⟨shape, t⟩ table
  mb index_ok => a place
  mb emit_ok => r entries
  mb scales_ok => s ⟨-, large⟩
  refine .pure fun e he => ?_
  obtain ⟨hl, place⟩ := place e he
  simp only [product_cons, product_nil, Fac.val_table, place, Int.toNat_natCast, Lin.val_const, Int.toNat_one, mul_one]
  erw [large, entries, Val.tab_table (R := .late (ν q).half) _ (KL.flat_lt hl), show x = _ from table, clip_in hl]
  exact (show ∀ a : Q, a = a * Op.Late.unit (ν q).half * 2 ^ 128 from fun a => by rw [mul_comm (a * _), mul_comm a, Op.Late.cancel]) _

theorem wholeL_ok (h : leaf.Is ν x) : (wholeL q args leaf).Post ν (Look.Is (.late q) ν (fun l => ((x l).valMinAbs : Q)) args) := by
  unfold wholeL; split
  · refine .ite ?_ fun _ => shrunk_ok h
    rintro rfl
    refine .pure fun e _ => .trans ?_ ((congrFun h.1 (args.map (·.val e))).trans (congrArg _ (List.map_map ..)))
    rw [h.2]; dsimp only [clip]; split_ifs
    exacts [back _, by simp]
  iterate 2 exact .ite (fun _ => shrunk_ok h) fun _ => tableL_ok h
  · refine .tryCatch (ones_ok h) fun _ => .tryCatch (.map (index_ok.bind fun _ place => trimmed_ok.mono fun _ g e he => ?_)) fun _ => tableL_ok h
    rw [g e _ (place e he).2, show x = _ from h]; simp [clip_in (place e he).1]
  · refine .tryCatch (flags_ok (R := .late q) h (fun a => (a.valMinAbs : Q)) (by simp) (by simp [unit_size])) fun _ => tableL_ok h

theorem flat_concat {top j} (h : In l shape) : KL.flat (shape ++ [top]) (l ++ [j]) = (top + 1) * KL.flat shape l + j := by
  induction h with
  | nil => simp [KL.flat, KL.volume]
  | cons _ _ ih => simp only [List.cons_append, KL.flat, ih]; simp [KL.volume]; ring

theorem longL_ok {i n g} (two : i % 8 = 2) (h : leaf.Is ν (σ (i / 8))) :
    (longL q args n g leaf).Post ν (Look.Is (.late q) ν (τ i) (args ++ [KL.num n, KL.num g])) := by
  mb (dense_ok h).and (show (dense leaf).Post ν fun t => ∀ s a, leaf = .ints s a → s = t.1 from .all fun _ => .all fun _ => .all fun e => e ▸ .bind .any fun _ _ => .pure rfl) => ⟨all, t⟩ ⟨table, ints⟩
  dsimp only at table ints ⊢
  generalize all.dropLast = shape, all.getLastD 0 = top
  mb need_ok => _ ⟨rfl, few⟩
  mb index_ok => a place
  have limbed {e} {f : ℕ → Z} (he : Ok e) (table : σ (i / 8) = clip (shape ++ [top]) fun l => f (KL.flat (shape ++ [top]) l)) : KL.limbed (σ (i / 8)) (args.map (·.val e)) n =
      ∑ j ∈ Finset.range n, (f ((top + 1) * KL.flat shape (args.map (·.val e)) + j)).valMinAbs * 2 ^ (64 * j) := Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [table, clip_in (List.rel_append (place e he).1 (.cons (by omega) .nil)), flat_concat (place e he).1]
  have plain : (([.table · a]) <$> limbs q t (KL.volume shape) (top + 1) n).Post ν fun fs => ∀ e, Ok e → product (.late q) ν fs e = (KL.limbed (σ (i / 8)) (args.map (·.val e)) n : Q) :=
    .map (limbs_ok.mono fun _ entries e he => by rw [limbed he table, ← entries _ (KL.flat_lt (place e he).1)]; simp [(place e he).2])
  refine M.Post.bind (P := fun fs => ∀ e, Ok e → product (.late q) ν fs e = (KL.limbed (σ (i / 8)) (args.map (·.val e)) n : Q)) ?_ fun fs whole => ?_
  · split; swap; exact plain
    obtain rfl := ints _ _ rfl
    exact .tryCatch (trimmed_ok.mono fun _ g e he => by rw [g e _ (place e he).2, limbed he (f := fun i => (Array.getD _ i 0 : ℤ)) h]) fun _ => plain
  mb twoOrHalf_ok (σ := σ) (i := 6) (.inr rfl) => s half
  refine .pure fun e he => ?_
  have : τ i (args.map (·.val e) ++ [n] ++ [g]) = (KL.limbed (σ (i / 8)) (args.map (·.val e)) n : Q) * τ 6 [] ^ g := by
    simp only [KL.residues, KL.ints, two, List.dropLast_concat, List.getLastD_concat]
  refine .trans (congrArg _ (by simp [KL.num, KL.Aff.val])) (this.trans ?_)
  rw [product_append, whole e he, half]
  split_ifs with none <;> simp [Fac.val, Kind.val, *]

theorem leafL_ok (h : k.Holds ν σ ρ) {i} : (leafL q k i args).Post ν (Look.Is (.late q) ν (τ i) args) := by
  refine .ite (fun which => ?_) fun _ => .ite (fun zero => ?_) fun _ => ?_
  · exact (twoOrHalf_ok (σ := σ) which).bind fun r same => one_ok fun e _ => same _
  · exact (leafOf_ok h).bind fun _ is => whole_view zero ▸ wholeL_ok is
  · mb need_ok => _ ⟨two, same⟩
    mb leafOf_ok h => leaf is
    exact (longL_ok two is).mono fun _ => by rw [← same]; exact id

theorem powerL_ok (h : k.Holds ν σ ρ) {i a} : (powerL q k i a args).Post ν (Look.Is (.late q) ν (fun l => τ i l.tail ^ l.headD 0) (a :: args)) := by
  refine .ite (fun which => ?_) fun _ => ?_
  · mb twoOrHalf_ok (σ := σ) which => r same
    exact one_ok fun e he => by simp [Kind.val, same, Lin.val_ofAff he]
  · mb need_ok => _ zero
    mb leafOf_ok h => leaf is
    mb denseL_ok is => ⟨shape, r⟩ same
    mb index_ok => b place
    exact one_ok fun e he => by simp [Kind.val, whole_view zero, same _ (place e he).1, (place e he).2, Lin.val_ofAff he]

/-! ## In G, and modulo l -/

variable {logs : Bool}

theorem pair_stored {y : List ℕ → KL.Gf} (l) : KL.pairOf (KL.storeG (shape ++ [1]) y : _ → Z) l = clip shape y l := by
  by_cases hl : In l shape
  · have word {w} (le : w ≤ 1) : In (l ++ [w]) (shape ++ [1]) := List.rel_append hl (.cons le .nil)
    have := (y l).toNat_lt
    rw [KL.pairOf, KL.storeG, clip_in (word le_rfl), clip_in (word zero_le_one), clip_in hl, val_word (Nat.mod_lt _ (by decide)), val_word (Nat.mod_lt _ (by decide))]
    refine KL.Gf.ext_toNat ?_
    simp only [KL.Gf.ofWords, KL.Gf.toNat_ofNat, List.dropLast_concat, List.getLastD_concat]; omega
  have out (w) : ¬In (l ++ [w]) (shape ++ [1]) := fun h => by
    obtain ⟨_, _, hf, -, e⟩ := in_pair h
    exact hl (List.append_inj_left' e rfl ▸ hf)
  simp only [KL.pairOf, KL.storeG, clip, if_neg (out _), if_neg hl, ZMod.val_zero]; rfl

theorem singly_ok (h : leaf.Is ν x) (R : Base) {code} (into : Z → R.K) (op : ∀ v n, OpGroup.far.eval code [v] [n] = .table R n fun i => into (v.f i)) :
    (singly code leaf).Post ν fun t => ∀ l, In l t.1 → into (x l) = (ν t.2).tab R (KL.flat t.1 l) := by
  mb dense_ok h => ⟨shape, t⟩ table
  mb emit_ok => r entries
  exact .pure fun l hl => by rw [entries.trans (op ..), Val.tab_table _ (KL.flat_lt hl), show x = _ from table, clip_in hl]

theorem paired_ok (h : leaf.Is ν x) (R : Base) {code} (into : Z → Z → R.K) (op : ∀ v n, OpGroup.far.eval code [v] [n] = .table R n fun i => into (v.f (2 * i)) (v.f (2 * i + 1))) :
    (paired code leaf).Post ν fun t => ∀ l, In l t.1 → into (x (l ++ [0])) (x (l ++ [1])) = (ν t.2).tab R (KL.flat t.1 l) := by
  mb dense_ok h => ⟨all, t⟩ table
  dsimp only at table ⊢
  generalize all.dropLast = shape
  mb need_ok => _ rfl
  mb emit_ok => r entries
  refine .pure fun l hl => ?_
  have word {w} (le : w ≤ 1) : In (l ++ [w]) (shape ++ [1]) := List.rel_append hl (.cons le .nil)
  rw [entries.trans (op ..), Val.tab_table _ (KL.flat_lt hl), show x = _ from table, clip_in (word le_rfl), clip_in (word zero_le_one), flat_concat hl, flat_concat hl]; rfl

theorem denseFar_ok {i v} (which : i % 8 = v) (h : leaf.Is ν (σ (i / 8))) :
    (denseFar logs v leaf).Post ν fun q => ∀ l, In l q.1 → leavesIn σ ((far logs).on ν) i l = (ν q.2).tab ((far logs).on ν) (KL.flat q.1 l) := by
  unfold denseFar; split
  all_goals first
    | change M.Post _ ν fun q : List ℕ × Reg => ∀ l, In l q.1 → KL.viewG σ i l = (ν q.2).tab .G (KL.flat q.1 l); simp only [KL.viewG, which]
    | change M.Post _ ν fun q : List ℕ × Reg => ∀ l, In l q.1 → KL.viewL σ i l = (ν q.2).tab .L (KL.flat q.1 l); simp only [KL.viewL, which]
    | exact .throw
  · exact .pure fun l hl => by rw [show σ _ = _ from h, pair_stored, clip_in hl]
  · exact laid_ok.bind fun r same => .pure fun l hl => by rw [h.2, pair_stored, clip_in hl]; exact (same l hl).symm
  · exact paired_ok h .G (fun a b => KL.Gf.ofWords a.val b.val) fun _ _ => rfl
  · exact singly_ok h .G (fun a => (a.valMinAbs : KL.Gf)) fun _ _ => rfl
  · exact singly_ok h .L (fun a => (a.valMinAbs : ZMod KL.ell)) fun _ _ => rfl
  · exact paired_ok h .L (fun a b => (a.valMinAbs + 2 ^ 64 * b.valMinAbs : ZMod KL.ell)) fun _ _ => rfl

theorem tableFar_ok {i} (h : leaf.Is ν (σ (i / 8))) : (tableFar logs (i % 8) args leaf).Post ν (Look.Is (far logs) ν (leavesIn σ ((far logs).on ν) i) args) := by
  mb denseFar_ok rfl h => q table
  exact index_ok.bind fun j hj => one_ok fun e he => (table _ (hj e he).1).trans (by simp [Kind.val, (hj e he).2])

theorem two_ok {i} (h : i % 8 = 5) : (const (far logs) [2]).Post ν fun r => ∀ l, leavesIn σ ((far logs).on ν) i l = (ν r).tab ((far logs).on ν) 0 :=
  const_ok.mono fun r same l => by
    rw [same 0 Nat.one_pos]
    cases logs
    · show KL.viewG σ i l = KL.Gf.ofNat 2; simp only [KL.viewG, h]; rfl
    · show KL.viewL σ i l = ((2 : ℕ) : ZMod KL.ell); simp [KL.viewL, h]

theorem flagsFar_ok {i} (h : i % 8 = 0) (is : leaf.Is ν (σ (i / 8))) : (flags leaf args).Post ν (Look.Is (far logs) ν (leavesIn σ ((far logs).on ν) i) args) := by
  refine (flags_ok is (fun a => (a.valMinAbs : ((far logs).on ν).K)) (by simp) (by simp [KL.least_one])).mono fun _ g => g.congr fun _ _ => ?_
  cases logs
  · show KL.viewG σ i _ = _; simp only [KL.viewG, h]
  · show KL.viewL σ i _ = _; simp only [KL.viewL, h]

theorem leafFar_ok (logs) (h : k.Holds ν σ ρ) {i} : (leafFar logs k i args).Post ν (Look.Is (far logs) ν (leavesIn σ ((far logs).on ν) i) args) := by
  refine .ite (fun which => ?_) fun _ => .ite ?_ fun _ => ?_
  · exact (two_ok (σ := σ) which).bind fun r same => one_ok fun _ _ => same _
  · rintro ⟨rfl, which⟩
    refine M.Post.any.bind fun _ _ => emit_ok.bind fun r same => one_ok (R := .L) fun e he => ?_
    have lt := Nat.lt_succ_of_le ((args.headD (KL.num 0)).val_le he)
    have first : (args.map (·.val e)).headD 0 = (args.headD (KL.num 0)).val e := by cases args <;> rfl
    show KL.viewL σ i _ = (ν r).tab .L ((Lin.ofAff (args.headD (KL.num 0))).val e).toNat
    rw [Lin.val_ofAff he, Int.toNat_natCast, same]
    exact .trans (by simp only [KL.viewL, which, first]) (Val.tab_table (R := .L) Nat.cast lt).symm
  mb leafOf_ok h => leaf is
  split
  · exact .tryCatch (flagsFar_ok ‹_› is) fun _ => tableFar_ok is
  · refine .pure fun e _ => ?_
    show KL.viewG σ i _ = total .G ν _ _
    simp only [KL.viewG, ‹i % 8 = 2›]
    rw [is.2, pair_stored, is.1]; simp [Function.comp_def]
  · exact tableFar_ok is

theorem powerFar_ok (logs) (h : k.Holds ν σ ρ) {i a} :
    (powerFar logs k i a args).Post ν (Look.Is (far logs) ν (fun l => leavesIn σ ((far logs).on ν) i l.tail ^ l.headD 0) (a :: args)) := by
  refine .ite (fun which => ?_) fun _ => ?_
  · exact (two_ok (σ := σ) which).bind fun r same => one_ok fun _ he => by simp [same, Kind.val, Lin.val_ofAff he]
  mb leafOf_ok h => leaf is
  mb denseFar_ok rfl is => q table
  exact index_ok.bind fun j hj => one_ok fun e he => by simp [table _ (hj e he).1, Kind.val, (hj e he).2, Lin.val_ofAff he]

theorem coinFar_ok (logs) (h : k.Holds ν σ ρ) {name top} : (coinFar logs k name top).Post ν fun q =>
    ∀ j ≤ top, leavesIn σ ((far logs).on ν) name.2 [j] = (ν q.1).tab ((far logs).on ν) (q.2 + j) := by
  mb leafOf_ok h => leaf is
  mb denseFar_ok rfl is => ⟨shape, r⟩ table
  refine fits_ok.bind fun _ fit => .pure fun j le => ?_
  obtain ⟨n, _, hn, _ | _, rfl⟩ := List.forall₂_cons_left_iff.1 (fit _ ok_zero)
  exact (table [j] (.cons (le.trans hn) .nil)).trans (by simp [KL.flat, KL.volume])

theorem coin_ok (h : k.Holds ν σ ρ) {name top} : (coin k name top R).Post ν fun q => ∀ j ≤ top, coinsIn σ ρ (R.on ν) name j = (ν q.1).tab (R.on ν) (q.2 + j) := by
  cases R
  · mb coins_ok h => ⟨r, first, count⟩ same
    exact need_ok.bind fun _ lt => .pure fun j le => same j (le.trans_lt lt)
  · mb leafOf_ok h => leaf is
    mb denseE_ok rfl is => ⟨shape, r⟩ table
    refine fits_ok.bind fun _ fit => .pure fun j le => ?_
    obtain ⟨n, _, hn, _ | _, rfl⟩ := List.forall₂_cons_left_iff.1 (fit _ ok_zero)
    exact (table [j] (.cons (le.trans hn) .nil)).trans (by simp [KL.flat, KL.volume])
  · mb need_ok => _ zero
    mb leafOf_ok h => leaf is
    mb placedL_ok is => ⟨shape, r⟩ table
    refine fits_ok.bind fun _ fit => .pure fun j le => ?_
    obtain ⟨n, _, hn, _ | _, rfl⟩ := List.forall₂_cons_left_iff.1 (fit _ ok_zero)
    exact (congrFun (whole_view zero) _).trans ((table [j] (.cons (le.trans hn) .nil)).trans (by simp [KL.flat, KL.volume]))
  exacts [coinFar_ok false h, coinFar_ok true h]
end View

theorem look_ok (h : k.Holds ν σ ρ) {f} : (look R k f).Post ν (Look.Is R ν (f.1.val (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν))) f.2) := by
  unfold look; split
  · exact .pure fun e he => by simp [KL.Head.val, Lin.val_ofAff he]
  · mb coin_ok h => ⟨r, first⟩ same
    refine one_ok fun e he => (same _ (KL.Aff.val_le he _)).trans (congrArg _ ?_)
    simp [Lin.val_ofAff he]; omega
  · mb coin_ok h => q same
    exact one_ok fun e he => by simp [KL.Head.val, Kind.val, same 0 le_rfl, Lin.val_ofAff he, Nat.testBit_eq_decide_div_mod_eq]
  · refine .ite (fun _ => ?_) fun _ => ?_
    · mb coin_ok h => ⟨r, first⟩ same
      exact .pure fun e _ => by simp [KL.Head.val, product, same 0 le_rfl]
    · mb need_ok => _ ⟨rfl, rfl⟩
      mb inverseCoin_ok h => ⟨r, place⟩ same
      exact one_ok fun e _ => by simpa [KL.Head.val, Kind.val, coinsIn] using same
  · cases R; exacts [(leafOf_ok h).bind fun _ => leafF_ok, leafE_ok h, leafL_ok h, leafFar_ok false h, leafFar_ok true h]
  · cases R; exacts [(leafOf_ok h).bind fun _ => powerF_ok, powerE_ok h, powerL_ok h, powerFar_ok false h, powerFar_ok true h]
  · exact .throw
end FV.Low
