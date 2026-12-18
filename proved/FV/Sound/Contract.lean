-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Contract.lean is sound. -/
import FV.Lower.Contract
import FV.Sound.Sum
import FV.Sound.Solve
namespace FV.Low
open KL (Var Env Ok sumOver flat tops)
variable {R : Base} {ν : Values}

/-- The variables that the index doesn't read can be summed first. -/
theorem Job.val_parts {c kept gone out fs l} (h : ∀ v ∈ gone, ∀ a ∈ out, v ∉ Lin.vars a) : Job.val R ν ⟨c, kept ++ gone, out, fs⟩ l =
    sumOver kept (fun e => if out.map (·.val e) = l then (c : (R.on ν).K) * sumOver gone (product R ν fs) e else 0) fun _ => 0 := by
  rw [Job.val, KL.sumOver_append, ← KL.sumOver_mul]
  refine KL.sumOver_ext _ _ fun e _ => ?_
  rw [KL.sumOver_ext (g := fun e' => if out.map (·.val e) = l then product R ν fs e' else 0) gone e fun e' same => by
    rw [show out.map (·.val e') = out.map (·.val e) from
      List.map_congr_left fun a ha => Lin.val_congr fun v hv => same v fun g => h v g a ha hv]]
  split_ifs <;> simp

theorem flat_lt_vol {e : Env} (he : Ok e) (vs : List Var) : flat (tops vs) (vs.map e) < vol vs := KL.val_radix e vs ▸ KL.radix_lt he vs

namespace Contract

theorem digits_inj {n a b x y : ℤ} (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n) (h : x + n * a = n * b + y) : a = b := by
  rcases lt_trichotomy a b with g | g | g <;> first | exact g | nlinarith

theorem tableJob_ok {fs gone others place n} : (tableJob fs gone others place n).Post ν fun j => ∀ e, Ok e → ∀ x < n,
    j.val R ν [((n * flat (tops others) (others.map e) + x : ℕ) : ℤ)] = sumOver gone (fun e => if place.val e = x then product R ν fs e else 0) e := by
  mb need_ok => _ ⟨nodup, closed, lo, hi⟩
  refine .pure fun e he x hx => ?_
  simp only [Job.val, Int.cast_one, one_mul, List.map_cons, List.map_nil, List.cons.injEq, and_true, Lin.val_add]
  let g (e' : Env) : (R.on ν).K :=
    if place.val e' + n * flat (tops others) (others.map e') = n * flat (tops others) (others.map e) + x then product R ν fs e' else 0
  have range {e'} (h : Ok e') : 0 ≤ place.val e' ∧ place.val e' < n := ⟨lo.trans (Lin.lo_le h _), (Lin.le_hi h _).trans_lt hi⟩
  have stay {a b : Env} (h : ∀ v ∉ gone, a v = b v) : others.map a = others.map b :=
    List.map_congr_left fun v hv => h v (List.disjoint_of_nodup_append nodup hv)
  calc _ = sumOver (others ++ gone) g fun _ => 0 := KL.sumOver_congr _ ok_zero fun e' he' _ => by simp only [g, Lin.val_radix he', Nat.cast_add, Nat.cast_mul]
    _ = sumOver (others ++ gone) g e := by
      refine KL.sumOver_env (others ++ gone) (fun a b same => ?_) _ _ _ fun _ yes no => absurd yes no
      simp only [g]
      rw [Lin.val_congr (e := a) (e' := b) fun v hv => same v (closed v (List.mem_append_left _ hv)),
        product_congr (e := a) (e' := b) fun f hf v hv => same v (closed v (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hv⟩))),
        show others.map a = others.map b from List.map_congr_left fun v hv => same v (List.mem_append_left _ hv)]
    _ = sumOver gone g e := by
      rw [KL.sumOver_append]
      refine KL.sumOver_single nodup.of_append_left he fun a ha _ ⟨v, hv, differs⟩ => KL.sumOver_eq_zero _ ha fun b hb same => if_neg fun eq => differs ?_
      refine KL.radix_inj ha he ?_ v hv
      rw [KL.val_radix, KL.val_radix, ← stay same]
      exact Nat.cast_injective (digits_inj (range hb) (y := x) (by omega) eq)
    _ = _ := KL.sumOver_ext _ _ fun a same => if_congr (by rw [stay same]; omega) rfl rfl

/-- A register that lays the job holds the table. -/
theorem table_ok {lay : ℕ → List Job → M Reg} (lays : ∀ size js, (lay size js).Post ν (Lays R ν size js)) {fs gone others place n size}
    (room : n * vol others ≤ size) : (tableJob fs gone others place n >>= fun j => lay size [j]).Post ν fun r => ∀ e, Ok e → ∀ x < n,
    (ν r).tab (R.on ν) (n * flat (tops others) (others.map e) + x) = sumOver gone (fun e => if place.val e = x then product R ν fs e else 0) e := by
  mb (tableJob_ok (R := R)) => j hj
  refine (lays _ _).mono fun r hr e he x hx => ?_
  have := flat_lt_vol he others
  rw [hr _ (by nlinarith), ← hj e he x hx, total_cons, total_nil, add_zero]

theorem temp_ok {fs gone} : (temp R fs gone).Post ν fun f => ∀ e, Ok e → f.val R ν e = sumOver gone (product R ν fs) e := by
  unfold temp
  extract_lets sorted kept
  rw [← bind_assoc]
  mb (table_ok (R := R) (lay := nests R) (fun _ _ => nests_ok) (one_mul _).le) => r hr
  refine .pure fun e he => ?_
  have order : product R ν sorted = product R ν fs := funext fun _ => product_perm (List.mergeSort_perm ..)
  have := hr e he 0 one_pos
  rw [KL.sumOver_perm _ (List.mergeSort_perm ..), order] at this
  simpa [Lin.val_radix he] using this

theorem occurs_iff {fs v} : occurs fs v ↔ ∃ f ∈ fs, v ∈ f.vars := by simp [occurs, Fac.vars, Lin.vars]

/-- The factors off come out of the sum over the variables that they lack. -/
theorem sum_apart (off : List Fac) (gone : List Var) (g : Env → (R.on ν).K) (e : Env) : sumOver gone (fun e => product R ν off e * g e) e =
    sumOver (gone.filter (occurs off)) (fun e => product R ν off e * sumOver (gone.filter (!occurs off ·)) g e) e := by
  rw [← KL.sumOver_perm _ (List.filter_append_perm (occurs off) gone), KL.sumOver_append]
  refine KL.sumOver_ext _ _ fun a _ => KL.sumOver_mul_left _ _ _ _ fun b same => product_congr fun f hf v hv => same v ?_
  simp [occurs_iff.2 ⟨f, hf, hv⟩]

theorem follow_ok : ∀ {steps next fs gone}, (follow R steps next fs gone).Post ν fun q =>
    ∀ e, Ok e → sumOver q.2 (product R ν q.1) e = sumOver gone (product R ν (fs.map (·.1))) e
  | [], _, _, _ => .pure fun _ _ => rfl
  | picked :: steps, next, fs, gone => by
    rw [follow]
    mb temp_ok => f hf
    refine follow_ok.mono fun q hq e he => (hq e he).trans ?_
    have parts : product R ν (fs.map (·.1)) = fun e =>
        product R ν ((fs.filter (!picked.contains ·.2)).map (·.1)) e * product R ν ((fs.filter (picked.contains ·.2)).map (·.1)) e := funext fun e => by
      rw [mul_comm, ← product_append, ← List.map_append]; exact product_perm ((List.filter_append_perm ..).symm.map _)
    rw [parts, sum_apart]
    exact KL.sumOver_congr _ he fun a ha _ => by rw [List.map_cons, product_cons, hf a ha, mul_comm]

theorem reduce_ok {fs gone n} : (reduce R fs gone n).Post ν fun q => ∀ e, Ok e → sumOver q.2 (product R ν q.1) e = sumOver gone (product R ν fs) e :=
  follow_ok.mono fun _ h => by simpa only [List.zipIdx_map_fst] using h

theorem ofWord_one : (R.on ν).ofWord 1 = 1 := Base.ofWord_one _
theorem ofWord_zero : (R.on ν).ofWord 0 = 0 := Base.ofWord_zero _
theorem ofWord_word (c : ℤ) (known : ∀ q, R = .late q → word R c < 2) : (R.on ν).ofWord (word R c) = c := by
  cases R
  · show (((c % 340282366920938463463374607393113505793).toNat : ℕ) : Z) = (c : Z)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ← ZMod.intCast_mod c]
    rfl
  · have two : (2 : KL.E) = 0 := CharTwo.two_eq_zero
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' c
    · rw [show word .E (2 * k) = 0 by simp [word], ofWord_zero]; simp [two]
    · rw [show word .E (2 * k + 1) = 1 by simp [word], ofWord_one]; simp [two]
  · have known := known _ rfl
    simp only [word] at known ⊢
    split_ifs at known ⊢ with sign
    · lift c to ℕ using sign; simp [Base.ofWord]
    · omega
  · have two : (2 : KL.Gf) = 0 := CharTwo.two_eq_zero
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' c
    · rw [show word .G (2 * k) = 0 by simp [word], ofWord_zero]; simp [two]
    · rw [show word .G (2 * k + 1) = 1 by simp [word], ofWord_one]; simp [two]
  · show (((c % 170141183460469231731687303715884105727).toNat : ℕ) : ZMod KL.ell) = (c : ZMod KL.ell)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ← ZMod.intCast_mod c]
    rfl

theorem constant_ok {c} : (constant c R).Post ν fun r => (ν r).tab (R.on ν) 0 = c := by
  cases R
  · exact (const_ok (R := .F) (words := [word .F c])).mono fun r h => (h 0 Nat.one_pos).trans (ofWord_word (R := .F) (ν := ν) c (by simp))
  · exact (const_ok (R := .E) (words := [word .E c])).mono fun r h => (h 0 Nat.one_pos).trans (ofWord_word (R := .E) (ν := ν) c (by simp))
  case G => exact (const_ok (R := .G) (words := [word .G c])).mono fun r h => (h 0 Nat.one_pos).trans (ofWord_word (R := .G) (ν := ν) c (by simp))
  case L => exact (const_ok (R := .L) (words := [word .L c])).mono fun r h => (h 0 Nat.one_pos).trans (ofWord_word (R := .L) (ν := ν) c (by simp))
  unfold constant; extract_lets words
  mb need_ok => _ same
  mb const_ok => t entries
  refine limbs_ok.mono fun r h => (h 0 one_pos).trans (congrArg _ (.trans (Finset.sum_congr rfl fun j hj => ?_) same))
  rw [zero_mul, zero_add, show (ν t).f j = _ from entries j (Finset.mem_range.1 hj)]; rfl

theorem scaled_ok {c fs} : (scaled R c fs).Post ν fun gs => product R ν gs = fun e => (c : (R.on ν).K) * product R ν fs e := by
  refine .ite (fun h => .pure ?_) fun _ => .map (constant_ok.mono fun r hr => funext fun e => ?_)
  · simp only [← ofWord_word c fun _ _ => h.1.trans_lt one_lt_two, h.1, ofWord_one, one_mul]
  · simp [hr]

theorem sum_one (vs : List Var) (e : Env) : sumOver vs (fun _ => (1 : (R.on ν).K)) e = vol vs := by
  induction vs generalizing e with
  | nil => simp [vol, KL.volume, tops]
  | cons v vs ih => simp only [KL.sumOver_cons, ih]; simp [vol, KL.volume, tops]

theorem sumsFirst_ok : (sumsFirst R).Sound R ν := by
  intro j
  unfold sumsFirst
  extract_lets stays
  refine .ite (fun _ => .pure (by simp)) fun _ => ?_
  mb reduce_ok => q hq
  refine .pure ?_
  split_ifs with summed; swap; simp
  funext l
  have order : j.val R ν l = Job.val R ν ⟨j.coef, j.vars.filter stays ++ j.vars.filter (!stays ·), j.out, j.fs⟩ l := by
    simp only [Job.val]; rw [KL.sumOver_perm _ (List.filter_append_perm ..)]
  rw [total_cons, total_nil, add_zero, order, Job.val_parts fun v hv => by have := (List.mem_filter.1 hv).2; simp [stays] at this; exact this.1]
  refine (KL.sumOver_mul ..).symm.trans (KL.sumOver_congr _ ok_zero fun e he _ => ?_)
  simp only [← hq e he, summed, KL.sumOver_nil, mul_ite, mul_zero]

theorem ready_ok : (ready R).Sound R ν := by
  intro j
  unfold ready
  extract_lets stays gone c
  have apart : ∀ v ∈ gone, ∀ a ∈ j.out, v ∉ a.vars := fun v hv => by simpa [stays] using (List.mem_filter.1 hv).2
  have value (l) : j.val R ν l = sumOver (j.vars.filter stays) (fun e =>
      if j.out.map (·.val e) = l then (c : (R.on ν).K) * sumOver (gone.filter (occurs j.fs)) (product R ν j.fs) e else 0) fun _ => 0 := by
    have order : j.val R ν l = Job.val R ν ⟨j.coef, j.vars.filter stays ++ gone, j.out, j.fs⟩ l := by
      simp only [Job.val]; rw [KL.sumOver_perm _ (List.filter_append_perm ..)]
    have idle (e) := sum_apart (R := R) (ν := ν) j.fs gone (fun _ => 1) e
    simp only [one_mul, sum_one, mul_comm (product R ν j.fs _), KL.sumOver_mul] at idle
    rw [order, Job.val_parts apart]
    simp only [idle, c, Int.cast_mul, Int.cast_natCast, mul_assoc]
  refine .ite (fun zero => .pure (funext fun l => ?_)) fun _ => ?_
  · simp [value, ← ofWord_word c fun _ _ => zero.trans_lt two_pos, zero, ofWord_zero]
  mb scaled_ok => fs hfs
  mb reduce_ok => q hq
  mb need_ok => _ left
  refine .pure (funext fun l => ?_)
  rw [total_cons, total_nil, add_zero, value, Job.val_parts fun v hv => apart v (left v hv)]
  exact KL.sumOver_congr _ ok_zero fun e he _ => by simp only [hq e he, hfs, KL.sumOver_mul, Int.cast_one, one_mul]

theorem copied_ok {size js r} (h : copied size js = some r) : Lays R ν size js r := by
  intro i hi
  unfold copied at h
  split at h
  · obtain ⟨short, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain rfl : i = 0 := by omega
    simp [Job.val, Fac.val, Kind.val]
  · obtain ⟨⟨rfl, rfl, short⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    simp [Job.val, Fac.val, Kind.val, KL.sumOver_cons, Lin.val, Nat.le_of_lt_succ (hi.trans_le short)]
  · cases h
end Contract

theorem layPlain_ok {size js} : (layPlain R size js).Post ν (Lays R ν size js) := by
  mb Contract.ready_ok.all js => ks same
  rw [show Lays R ν size js = Lays R ν size ks by unfold Lays; rw [same]]
  split
  exacts [.pure (Contract.copied_ok ‹_›), nests_ok]
theorem merged_ok {fs} : (merged R fs).Post ν fun f => ∀ e, Ok e → f.val R ν e = product R ν fs e := by
  mb Contract.scaled_ok => gs hgs
  mb Contract.reduce_ok => q hq
  split
  · exact .pure fun e he => by simpa [hgs] using hq e he
  · exact .throw
theorem scattered_ok {fs gone others place n} : (scattered R fs gone others place n).Post ν fun r => ∀ e, Ok e → ∀ x < n,
    (ν r).tab (R.on ν) (n * KL.flat (KL.tops others) (others.map e) + x) = sumOver gone (fun e => if place.val e = x then product R ν fs e else 0) e :=
  Contract.table_ok (fun _ _ => layPlain_ok) le_rfl
theorem tabled_ok {fs gone kept} : (tabled R fs gone kept).Post ν fun r => ∀ e, Ok e →
    (ν r).tab (R.on ν) (KL.flat (KL.tops kept) (kept.map e)) = sumOver gone (product R ν fs) e :=
  scattered_ok.mono fun r h e he => by simpa using h e he 0 one_pos

namespace Contract
theorem timesVector_ok {j : Job} {m x y on off gone} (parts : j.fs.Perm (⟨.matrix m, [x, y]⟩ :: on ++ off)) :
    (timesVector j m x y on off gone).Post ν fun k => k.val .F ν = j.val .F ν := by
  mb need_ok => _ ⟨row, lo, hi, apart⟩
  mb scattered_ok => w hw
  mb m.times_ok ν _ _ w => r hr
  refine Job.summed_ok parts fun e he => ?_
  have entries (t) (ht : t ∈ Finset.range m.columns) : m.entry ν (x.val e).toNat t * (ν w).f t =
      sumOver gone (fun a => m.entry ν (x.val e).toNat t * if y.val a = t then product .F ν on a else 0) e := by
    rw [KL.sumOver_mul, ← hw e he t (Finset.mem_range.1 ht)]; simp [flat, tops]
  have := Lin.le_hi he x; have := Lin.lo_le he x
  rw [product_cons, product_nil, mul_one, Fac.val_table, Val.tab_F, hr _ (by omega) (by omega), Finset.sum_congr rfl entries, ← KL.sumOver_sum]
  refine KL.sumOver_congr _ he fun a ha same => ?_
  have := Lin.le_hi ha y; have := Lin.lo_le ha y
  rw [Finset.sum_eq_single_of_mem (y.val a).toNat (Finset.mem_range.2 (by omega)) fun t _ ne => by rw [if_neg (by omega), mul_zero], if_pos (by omega),
    ← Lin.val_congr (a := x) fun v hv => same v (apart v hv)]
  rfl

theorem unmatrix_ok : ∀ fuel, (unmatrix fuel).Sound .F ν
  | 0, _ => .throw
  | fuel + 1, j => by
    rw [unmatrix]
    split; swap; exact .pure (by simp)
    rename_i m x y more first
    extract_lets rest barred test on off gone
    split
    · refine (timesVector_ok ?_).bind fun k same => same ▸ unmatrix_ok fuel k
      refine (List.filter_append_perm isMatrix j.fs).symm.trans ?_
      rw [first]
      exact (List.filter_append_perm test rest).symm.cons _
    · exact .ite (fun _ => cutAt_ok.andThen (unmatrix_ok fuel) j) fun _ => .throw
end Contract

theorem matrices_ok : (matrices R).Sound R ν := by
  cases R; exact Contract.unmatrix_ok _
  all_goals exact fun j => .pure (by simp)
end FV.Low
