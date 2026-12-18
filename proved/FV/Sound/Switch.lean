-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Switch.lean is sound. -/
import FV.Lower.Switch
import FV.Sound.Bits
namespace FV.Low
open KL (Var Env Ok sumOver Gf)
open Op.Far (image)
open Finset (range)
open Function (update)
variable {R : Base} {ν : Values}

namespace Switch
variable {j : Job} {ts : Tables} {gone : List Var} {on off : List Fac} {e : Env}

/-! ## Additive maps -/

noncomputable def bitIn (n : ℕ) : Gf →+ KL.E := .mk' (fun a => if a.bit n then 1 else 0) fun a b => by
  rw [Gf.bit_add]; cases a.bit n <;> cases b.bit n <;> simp [CharTwo.add_self_eq_zero]
theorem image_eq (map : Val) (a : Gf) : image map a = ∑ n ∈ range 128, map.e n * bitIn n a := Finset.sum_congr rfl fun _ _ => (mul_boole ..).symm

/-- An additive map is known by its values at the powers of T. -/
theorem image_of {map : Val} (f : Gf → KL.E) (add : ∀ a b, f (a + b) = f a + f b) (h : ∀ k < 128, map.e k = f (Gf.T ^ k)) (a : Gf) : image map a = f a := by
  rw [image, Finset.sum_range_succ, a.bit_ge le_rfl, if_neg Bool.false_ne_true, add_zero]
  refine .trans (Finset.sum_congr rfl fun k hk => ?_) ((map_sum (AddMonoidHom.mk' f add) _ _).symm.trans (congrArg f a.eq_bits.symm))
  split; exacts [h k ((Finset.mem_range.1 hk).trans (by decide)), (map_zero _).symm]

theorem map_sumOver (f : Gf →+ KL.E) (g : Env → Gf) : ∀ (vs : List Var) (e : Env), f (sumOver vs g e) = sumOver vs (fun e => f (g e)) e
  | [], _ => rfl
  | v :: vs, e => by simp only [KL.sumOver_cons, map_sum, map_sumOver f g vs]

/-! ## Factors -/

theorem product_zip : ∀ (rs : List Reg) (args : List Lin), productG ν rs (args.map (·.val e)) = product .G ν (facs (rs.zip args)) e
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: rs, _ :: args => congrArg (_ * ·) (product_zip rs args)
theorem image_val {map rs args} : Fac.val .E ν ⟨.image map rs, args⟩ e = image (ν map) (product .G ν (facs (rs.zip args)) e) := by
  simp only [Fac.val, Kind.val, product_zip]
theorem imageOf_val {map} : (imageOf map ts).val .E ν e = image (ν map) (product .G ν (facs ts) e) := by
  rw [imageOf, image_val, ← List.zip_of_prod rfl rfl]
theorem bit_val {rs bit args} : Fac.val .E ν ⟨.productBit rs, bit :: args⟩ e = bitIn (bit.val e).toNat (product .G ν (facs (rs.zip args)) e) :=
  congrArg (bitIn _) (product_zip ..)
theorem product_congr {e' : Env} (h : ∀ t ∈ ts, t.2.val e' = t.2.val e) : product .G ν (facs ts) e' = product .G ν (facs ts) e := by
  simp only [product, facs, List.map_map]
  exact congrArg _ (List.map_congr_left fun t ht => by simp only [Function.comp, Fac.val_table, h t ht])

theorem bitsJob_ok : (bitsJob j).Post ν fun k => ∀ n ≤ 63, ∀ h ≤ 1, ∀ l, k.val .E ν ((n : ℕ) :: (l ++ [((h : ℕ) : ℤ)])) = bitIn (n + 64 * h) (j.val .G ν l) := by
  unfold bitsJob
  mb M.Post.mapM (R := fun (f : Fac) t => ∀ e, f.val .G ν e = (Fac.table t.1 t.2).val .G ν e) (fun f _ => by unfold tableOf; split; exacts [.pure fun _ => rfl, .throw]) => ts each
  extract_lets b w
  mb need_ok => _ ⟨odd, free⟩
  refine .pure fun n hn h hh l => ?_
  have same (e) : product .G ν j.fs e = product .G ν (facs ts) e := by
    clear free; generalize j.fs = fs at each
    induction each with
    | nil => rfl
    | cons h _ ih => rw [product_cons, ih, h]; rfl
  have one : (j.coef : Gf) = 1 := by rw [CharP.intCast_eq_intCast_mod Gf 2, Nat.cast_ofNat, odd, Int.cast_one]
  rw [Job.val, Job.val, show ((j.coef : ℤ) : (Base.G.on ν).K) = 1 from one, Int.cast_one, one_mul, one_mul, KL.sumOver_append]
  refine .trans (KL.sumOver_congr _ ok_zero fun e he _ => ?_) (map_sumOver ..).symm
  have at' (x) (hx : x ∈ range 64) (y) (hy : y ∈ range 2) : let e' := update (update e b x) w y
      (Lin.var b).val e' = x ∧ (Lin.var w).val e' = y ∧ ∀ a ∈ j.out ++ ts.map (·.2), a.val e' = a.val e := by
    have ok : Ok (update (update e b x) w y) := (he.update (Finset.mem_range_succ_iff.1 hx)).update (Finset.mem_range_succ_iff.1 hy)
    exact ⟨by rw [Lin.val_var ok]; simp [b, w], by simp [Lin.val_var ok], fun a ha => by rw [Bits.val_update (free a ha).2, Bits.val_update (free a ha).1]⟩
  refine .trans (b := ∑ x ∈ range 64, ∑ y ∈ range 2, if x = n then if y = h then
    bitIn (x + 64 * y) (if j.out.map (·.val e) = l then product .G ν j.fs e else 0) else 0 else 0) ?_ (by simp [Nat.lt_succ_of_le hn, Nat.lt_succ_of_le hh])
  simp only [KL.sumOver_cons, KL.sumOver_nil]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨first, last, others⟩ := at' x hx y hy
  rw [product_cons, product_nil, mul_one, bit_val, ← List.zip_of_prod rfl rfl, product_congr fun t ht => others _ (List.mem_append_right _ (List.mem_map_of_mem ht)), ← same]
  simp only [List.map_cons, List.map_append, List.map_nil, Lin.val_add, first, last, List.map_congr_left fun a ha => others a (List.mem_append_left _ ha),
    List.cons.injEq, List.append_singleton_inj, Nat.cast_inj, show ((x : ℤ) + 64 * y).toNat = x + 64 * y by omega]
  by_cases x = n <;> by_cases y = h <;> by_cases j.out.map (·.val e) = l <;> simp only [*, and_self, and_false, false_and, if_true, if_false, map_zero]

/-! ## The rules -/

/-- A sum of products with f at a, by the values of a. -/
theorem weights_ok {a : Lin} {n : ℕ} (lo : 0 ≤ a.lo) (hi : a.hi < n) : (scattered .E on gone [] a n).Post ν fun r => ∀ e, Ok e → ∀ f : ℕ → KL.E,
    ∑ i ∈ range n, (ν r).e i * f i = sumOver gone (fun e => f (a.val e).toNat * product .E ν on e) e := by
  refine scattered_ok.mono fun r table e he f => ?_
  have linear (g : ℕ → Env → KL.E) : ∀ vs e, ∑ i ∈ range n, sumOver vs (g i) e * f i = sumOver vs (fun e => ∑ i ∈ range n, g i e * f i) e := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih => intro e; simp only [KL.sumOver_cons, Finset.sum_mul, ← ih]; exact Finset.sum_comm
  refine (Finset.sum_congr rfl fun i hi => ?_).trans ((linear (fun i e => if a.val e = i then product .E ν on e else 0) _ _).trans (KL.sumOver_congr _ he fun e' he' _ => ?_))
  · exact congrArg (· * f i) (.trans (by simp [KL.flat, KL.tops]) (table e he i (Finset.mem_range.1 hi)))
  · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (lo.trans (Lin.lo_le he' _))
    have : y < n := by have := Lin.le_hi he' a; omega
    simp [hy, this, mul_comm]

theorem overBits_ok {rs bit args} (parts : j.fs.Perm (⟨.productBit rs, bit :: args⟩ :: (on ++ off))) :
    (overBits j bit (rs.zip args) gone on off).Post ν fun k => k.val .E ν = j.val .E ν := by
  mb need_ok => _ ⟨lo, hi, free⟩
  mb weights_ok (n := 128) lo hi => map sum
  refine Job.summed_ok (on := _ :: on) parts fun e he => ?_
  rw [product_cons, product_nil, mul_one, imageOf_val, image_eq, sum e he]
  exact KL.sumOver_congr _ he fun e' _ same => by rw [product_cons, bit_val, product_congr (e' := e') fun t ht => Lin.val_congr fun v hv => same v (free t ht v hv)]

theorem overTable_ok {map rs args r a} (parts : j.fs.Perm (⟨.image map rs, args⟩ :: (on ++ off))) (tables : (rs.zip args).Perm ((r, a) :: ts)) :
    (overTable j map r a ts gone on off).Post ν fun k => k.val .E ν = j.val .E ν := by
  mb need_ok => _ ⟨lo, free⟩
  mb weights_ok lo (by omega) => weights sum
  mb emit_ok => next made
  refine Job.summed_ok (on := _ :: on) parts fun e he => ?_
  have composed := image_of (map := ν next) (fun x => ∑ i ∈ range (a.hi.toNat + 1), (ν weights).e i * image (ν map) ((ν r).tab .G i * x))
    (fun _ _ => by simp only [image_eq, mul_add, map_add, Finset.sum_add_distrib]) fun k hk => by rw [made]; exact Val.e_table _ hk
  rw [product_cons, product_nil, mul_one, imageOf_val, composed, sum e he]
  refine KL.sumOver_congr _ he fun e' _ same => ?_
  rw [product_cons, image_val, ← product_congr (e' := e') fun t ht => Lin.val_congr fun v hv => same v (free t ht v hv)]
  exact congrArg (image (ν map) · * _) ((tables.map _).map (Fac.val .G ν · e')).prod_eq.symm

theorem laid_ok {map rs args kept} (parts : j.fs.Perm (⟨.image map rs, args⟩ :: off)) :
    (laid j map (rs.zip args) kept off).Post ν fun k => k.val .E ν = j.val .E ν := by
  mb need_ok => _ _
  mb tabled_ok => products table
  mb emit_ok => r made
  refine Job.summed_ok (on := [_]) parts fun e he => ?_
  simp only [KL.sumOver_nil, product_cons, Fac.val_table, Lin.val_radix he, Int.toNat_natCast, image_val, made]
  refine congrArg (· * _) (.trans ?_ (congrArg (image (ν map)) (table e he)))
  exact Val.e_table (fun i => image (ν map) ((ν products).tab .G i)) (KL.flat_lt (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v _ => he v))))

theorem all_ok : ∀ fuel (j : Job), (all fuel j).Post ν fun k => k.val .E ν = j.val .E ν
  | 0, _ => .pure rfl
  | fuel + 1, j => by
    have parts := Bits.divide_perm (j.fs.map isOurs) j.fs
    have more (k : Job) (same : k.val .E ν = j.val .E ν) : (all fuel k).Post ν fun k => k.val .E ν = j.val .E ν := same ▸ all_ok fuel k
    unfold all
    split
    · rw [‹Bits.divide _ _ = _›] at parts
      exact (overBits_ok (parts.trans ((Bits.divide_perm ..).cons _))).bind more
    · rw [‹Bits.divide _ _ = _›] at parts
      split; swap; exact laid_ok parts
      rename_i same
      exact (overTable_ok (parts.trans ((Bits.divide_perm ..).cons _)) ((Bits.divide_perm ..).trans (.of_eq (congrArg (fun q => q.1 ++ q.2) same)))).bind more
    · exact .pure rfl
end Switch

theorem switched_ok : (switched R).Sound R ν := fun j =>
  .ite (by rintro ⟨rfl, -⟩; exact .map ((Switch.all_ok _ j).mono fun _ h => by simp [h])) fun _ => .pure (by simp)
end FV.Low
