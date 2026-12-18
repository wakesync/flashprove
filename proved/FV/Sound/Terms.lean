-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Terms.lean is sound. -/
import FV.Lower.Terms
import FV.Sound.Look
import FV.Sound.Exp
import KL.RunTermOk
namespace FV.Low
open KL (Var Env Ok sumOver In clip flat tops)
variable {R : Base} {ν : Values} {k : Known} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

namespace Terms
variable {e e' : Env}

/-! ## Sums over variables -/

section
variable {K : Type} [CommRing K]

theorem sumOver_rename {φ : Var → Var} (top : ∀ v, (φ v).top = v.top) (f : Env → K) :
    ∀ (vs : List Var) (e : Env), (∀ v ∈ vs, ∀ u, φ u = φ v → u = v) → sumOver (vs.map φ) (fun e => f (e ∘ φ)) e = sumOver vs f (e ∘ φ)
  | [], _, _ => rfl
  | v :: vs, e, h => by
    simp only [List.map_cons, KL.sumOver_cons, top]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumOver_rename top f vs _ fun u hu => h u (by simp [hu])]
    congr 1; funext u
    by_cases same : u = v
    · simp [same]
    · simp [same, mt (h v (by simp) u) same]

theorem sumOver_named (n vs) (f : Env → K) (e : Env) :
    sumOver (vs.map (named n vs)) (fun e => f (e ∘ named n vs)) e = sumOver vs f (e ∘ named n vs) :=
  sumOver_rename (φ := named n vs) (fun _ => rfl) f vs e fun v hv u h => ((List.idxOf_inj hv).1 (Nat.add_left_cancel (congrArg Var.name h).symm)).symm

theorem sumOver_live (f : Env → K) : ∀ (vs : List Var) {e}, Ok e → sumOver (vs.filter (·.top ≠ 0)) f e = sumOver vs f e
  | [], _, _ => rfl
  | v :: vs, e, he => by
    by_cases z : v.top = 0
    · have : Function.update e v 0 = e := Function.update_eq_self_iff.2 (Nat.le_zero.1 (z ▸ he v)).symm
      rw [List.filter_cons_of_neg (by simpa), sumOver_live f vs he, KL.sumOver_cons, z, Finset.sum_range_one, this]
    · rw [List.filter_cons_of_pos (by simpa), KL.sumOver_cons, KL.sumOver_cons]
      exact Finset.sum_congr rfl fun i hi => sumOver_live f vs (he.update (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- Summing over the parameters, under the condition that they are l, reads the value at l. -/
theorem sumOver_params {ps : List Var} (nodup : ps.Nodup) (f : Env → K) (l : List ℕ) :
    sumOver ps (fun e => if ps.map e = l then f e else 0) (fun _ => 0) = clip (tops ps) (fun xs => f (KL.envAt ps xs)) l := by
  refine (KL.sumOver_ext (g := fun e => if ps.map e = l then f (KL.envAt ps (ps.map e)) else 0) _ _ fun e zero => ?_).trans ?_
  · congr 2; funext v
    by_cases h : v ∈ ps
    · exact (KL.envAt_map e h).symm
    · simp [zero v h, KL.envAt, List.idxOf_eq_length h]
  · rw [KL.sumOver_box nodup fun xs => if xs = l then f (KL.envAt ps xs) else 0, ← List.sum_toFinset _ (KL.box_nodup _), Finset.sum_ite_eq']
    exact if_congr (List.mem_toFinset.trans KL.mem_box) rfl rfl
end

/-! ## Names -/

theorem ok_named (h : Ok e) (n vs) : Ok (e ∘ named n vs) := fun v => h (named n vs v)
theorem val_renameLin (h : Ok e) (φ a) : (renameLin φ a).val e = a.val (e ∘ φ) := by
  rw [renameLin, Lin.val_of h, List.map_map]; rfl
theorem vals_renameLin (h : Ok e) (φ) (l : List Lin) : (l.map (renameLin φ)).map (·.val e) = l.map (·.val (e ∘ φ)) := by
  simp [val_renameLin h]
theorem product_rename (h : Ok e) (φ) (fs : List Fac) : product R ν (fs.map (renameFac φ)) e = product R ν fs (e ∘ φ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, product_cons, ih, Fac.val, renameFac, vals_renameLin h]

theorem lt_fresh {j : Job} {v} (h : v ∈ j.vars ++ j.out.flatMap Lin.vars ++ j.fs.flatMap Fac.vars) : v.name < j.fresh := by
  unfold Job.fresh
  generalize j.vars ++ _ ++ _ = l at h
  induction l using List.reverseRecOn with
  | nil => cases h
  | append_singleton l u ih => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; grind

/-! ## The factors eq -/

def eqFacs (gs : Eqs) : List Fac := gs.map fun g => ⟨.eq g.1, g.2⟩
theorem product_addEq (bits args) : ∀ gs, product R ν (eqFacs (addEq bits args gs)) e = Fac.val R ν ⟨.eq bits, args⟩ e * product R ν (eqFacs gs) e
  | [] => rfl
  | g :: gs => by
    have ih := product_addEq bits args gs
    unfold addEq; split_ifs with h <;> simp only [eqFacs, List.map_cons, product_cons] at ih ⊢
    · simp only [Fac.val, Kind.val, h.1, List.map_append, List.prod_append, mul_assoc]
    · rw [ih, mul_left_comm]
theorem product_mergeEqs : ∀ fs gs, product R ν (mergeEqs fs gs) e = product R ν fs e * product R ν (eqFacs gs) e
  | [], gs => by
    rw [product_nil, one_mul]
    simp only [mergeEqs, eqFacs, product, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g _ => ((List.mergeSort_perm ..).map _).prod_eq)
  | ⟨kind, args⟩ :: fs, gs => by
    unfold mergeEqs; split
    · rename_i same; cases same
      rw [product_mergeEqs, product_addEq, product_cons]; ring
    · rw [product_cons, product_cons, product_mergeEqs, mul_assoc]

/-! ## Unlaid leaves, written out -/

variable (R ν) in
noncomputable def pending (ps : Pending) (e : Env) : (R.on ν).K := (ps.map fun p => total R ν p.2 (p.1.map (·.val e))).prod
variable (R ν) in
/-- The job's value with one more factor. -/
noncomputable def times (j : Job) (g : Env → (R.on ν).K) (l : List ℤ) : (R.on ν).K :=
  j.coef * sumOver j.vars (fun e => (if j.out.map (·.val e) = l then product R ν j.fs e else 0) * g e) fun _ => 0

theorem meets_of_eq (h : Ok e) (h' : Ok e') : ∀ {l m : List Lin}, l.map (·.val e) = m.map (·.val e') → meets l m
  | [], [], _ => rfl
  | a :: l, b :: m, same => by
    obtain ⟨first, rest⟩ := List.cons.inj same
    have := a.lo_le h; have := a.le_hi h; have := b.lo_le h'; have := b.le_hi h'
    simp only [meets, meets_of_eq h h' rest, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; grind
theorem product_ties (he : Ok e) (φ) : ∀ {l m : List Lin}, meets l m →
    product R ν (List.zipWith Fac.tie l (m.map (renameLin φ))) e = if m.map (·.val (e ∘ φ)) = l.map (·.val e) then 1 else 0
  | [], [], _ => by simp
  | a :: l, b :: m, h => by
    simp only [meets, Bool.and_eq_true] at h
    simp only [List.map_cons, List.zipWith_cons_cons, product_cons, Fac.val_tie, val_renameLin he, product_ties he φ h.2, ite_zero_mul_ite_zero, mul_one,
      List.cons.injEq, eq_comm (a := a.val e)]

theorem val_of_not_meets {j : Job} {args} (h : ¬meets args j.out) (he : Ok e) : j.val R ν (args.map (·.val e)) = 0 := by
  rw [Job.val, KL.sumOver_eq_zero _ ok_zero fun _ he' _ => if_neg fun same => h (meets_of_eq he he' same.symm), mul_zero]

theorem narrowed_val (a fs) (h : product R ν fs e ≠ 0) : (narrowed a fs).val e = a.val e := by
  fun_induction narrowed a fs with
  | case1 => rfl
  | case2 a x fs b ih =>
    have zero : x.val e = 0 := by
      by_contra g; exact left_ne_zero_of_mul h ((Fac.val_within 1 x).trans (if_neg (by omega)))
    rw [ih (right_ne_zero_of_mul h)]; split_ifs <;> simp [b, zero]
  | case3 _ _ _ _ ih => exact ih (right_ne_zero_of_mul h)

/-- g reads only the variables with names under n. -/
def Under {α : Type} (n : ℕ) (g : Env → α) : Prop := ∀ e e' : Env, (∀ v : Var, v.name < n → e v = e' v) → g e = g e'
theorem under_vals {n} {l : List Lin} (h : ∀ a ∈ l, ∀ v ∈ a.vars, v.name < n) : Under n fun e => l.map (·.val e) :=
  fun _ _ same => List.map_congr_left fun a ha => Lin.val_congr fun v hv => same v (h a ha v hv)

theorem times_join {j m : Job} {args n g l} (vars : ∀ v ∈ j.vars, v.name < n) (out : Under n fun e => j.out.map (·.val e)) (fs : Under n (product R ν j.fs))
    (own : Under n fun e => args.map (·.val e)) (rest : Under n g) (h : meets args m.out) :
    times R ν (join j args (renumber n m)) g l = times R ν j (fun e => m.val R ν (args.map (·.val e)) * g e) l := by
  simp only [times, join, renumber, KL.sumOver_append, Int.cast_mul, mul_assoc]
  rw [← KL.sumOver_mul _ (m.coef : (R.on ν).K)]
  refine congrArg ((j.coef : (R.on ν).K) * ·) (KL.sumOver_congr _ ok_zero fun e he zero => ?_)
  have start : (fun _ => 0) = e ∘ named n m.vars := funext fun v => (zero _ fun hv => by simpa [named] using vars _ hv).symm
  rw [Job.val, start, ← sumOver_named, mul_assoc, mul_left_comm, mul_comm _ (g e), ← KL.sumOver_mul _ (g e), ← KL.sumOver_mul _ (ite ..)]
  refine congrArg ((m.coef : (R.on ν).K) * ·) (KL.sumOver_congr _ he fun e' he' off => ?_)
  have same (v : Var) (hv : v.name < n) : e' v = e v := off v fun hm => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hm
    simp [named] at hv
  have out := out _ _ same; have own := own _ _ same
  dsimp only at out own
  simp only [product_append, product_rename he', product_ties he' _ h, out, own, fs _ _ same, rest _ _ same]
  split_ifs <;> ring

theorem total_writeOut (l) : ∀ (ps : Pending) (j : Job), total R ν (writeOut ps j) l = times R ν j (pending R ν ps) l
  | [], j => by simp [writeOut, times, pending, Job.val]
  | (args, ms) :: ps, j => by
    rw [writeOut]
    have under := @lt_fresh { j with out := j.out ++ ((args, ms) :: ps).flatMap Prod.fst }
    generalize Job.fresh _ = n at under
    simp only [List.mem_append, List.mem_flatMap, List.flatMap_cons] at under
    have rest : Under n (pending R ν ps) := fun e e' same => congrArg List.prod <| List.map_congr_left fun p hp =>
      congrArg (total R ν p.2) (under_vals (fun a ha v hv => under (.inl (.inr ⟨a, .inr (.inr ⟨p, hp, ha⟩), hv⟩))) e e' same)
    have one (m : Job) : total R ν (if meets (args.map (narrowed · j.fs)) m.out ∧ meets args m.out then writeOut ps (join j args (renumber n m)) else []) l =
        times R ν j (fun e => m.val R ν (args.map (·.val e)) * pending R ν ps e) l := by
      split_ifs with h
      · rw [total_writeOut]
        exact times_join (fun v hv => under (.inl (.inl hv))) (under_vals fun a ha v hv => under (.inl (.inr ⟨a, .inl ha, hv⟩)))
          (fun _ _ same => product_congr fun f hf v hv => same v (under (.inr ⟨f, hf, hv⟩)))
          (under_vals fun a ha v hv => under (.inl (.inr ⟨a, .inr (.inl ha), hv⟩))) rest h.2
      · rw [times, KL.sumOver_eq_zero _ ok_zero fun e he _ => ?_]; simp
        by_cases none : product R ν j.fs e = 0; simp [none]
        have : m.val R ν (args.map (·.val e)) = 0 := (not_and_or.1 h).elim
          (fun g => by simpa only [List.map_map, Function.comp_def, narrowed_val _ _ none] using val_of_not_meets (R := R) (ν := ν) g he) (val_of_not_meets · he)
        rw [this, zero_mul, mul_zero]
    clear under
    change _ = times R ν j (fun e => total R ν ms (args.map (·.val e)) * pending R ν ps e) l
    dsimp only
    induction ms with
    | nil => simp [times]
    | cons m ms ih => simp only [List.flatMap_cons, total_append, total_cons, Pi.add_apply, ih, one, times, add_mul, mul_add, KL.sumOver_add]

theorem times_renumber (j : Job) (ps : Pending) (l) :
    times R ν (renumber 0 j) (pending R ν (ps.map fun p => (p.1.map (renameLin (named 0 j.vars)), p.2))) l = times R ν j (pending R ν ps) l := by
  refine congrArg ((j.coef : (R.on ν).K) * ·) (.trans (KL.sumOver_congr _ ok_zero fun e he _ => ?_) (sumOver_named 0 j.vars _ fun _ => 0))
  simp only [renumber, vals_renameLin he, product_rename he]
  rw [pending, List.map_map]
  simp only [Function.comp_def (g := fun p : List Lin × List Job => (p.1.map (renameLin (named 0 j.vars)), p.2)), vals_renameLin he, pending]

/-! ## Terms -/

theorem lookAll_ok (h : k.Holds ν σ ρ) : ∀ fs, (lookAll R k fs).Post ν fun q =>
    ∀ e, Ok e → KL.prodF (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν)) fs e = product R ν q.1 e * pending R ν q.2 e
  | [] => .pure fun _ _ => by simp [KL.prodF, pending]
  | f :: fs => by
    mb look_ok h => first hf
    mb lookAll_ok h fs => rest hr
    refine .pure fun e he => ?_
    rw [KL.prodF, List.map_cons, List.prod_cons, ← KL.prodF, hr e he]
    cases first <;> refine (congrArg (· * _) (hf e he)).trans ?_
    · simp only [product_append, mul_assoc]
    · simp only [pending, List.map_cons, List.prod_cons, List.map_map, Function.comp_def, Lin.val_ofAff he]; ring

theorem expand_ok (h : k.Holds ν σ ρ) {params : List Var} (nodup : params.Nodup) {more} {t : KL.Term} {g : Env → (R.on ν).K}
    (value : ∀ e, Ok e → g e = t.coef * sumOver t.bound (fun e => KL.prodF (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν)) t.fs e * product R ν more e) e) :
    (expand R k params more t).Post ν fun js => ∀ l : List ℕ, total R ν js (l.map Nat.cast) = clip (tops params) (fun xs => g (KL.envAt params xs)) l := by
  mb need_ok => _ apart
  mb lookAll_ok h _ => q hq
  refine .pure fun l => ?_
  rw [total_writeOut, times_renumber, times, sumOver_live _ _ ok_zero, KL.sumOver_append, ← KL.sumOver_mul, ← sumOver_params nodup g]
  refine KL.sumOver_congr _ ok_zero fun e he _ => ?_
  rw [value e he, ← mul_ite_zero, ← boole_mul, ← KL.sumOver_mul _ (ite ..)]
  refine congrArg ((t.coef : (R.on ν).K) * ·) (KL.sumOver_congr _ he fun e' he' off => ?_)
  have out : (params.map (Lin.var ·)).map (·.val e') = (params.map e).map Nat.cast := by
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => by simp [Lin.val_var he', off v (apart v hv)]
  simp only [out, List.map_inj_right (fun _ _ => Int.ofNat_inj.1), product_append, product_mergeEqs, hq e' he']
  simp only [eqFacs, List.map_nil, product_nil]; split_ifs <;> ring

theorem fits_val (h : Ok e) : ∀ {out shape}, fits out shape →
    ∃ l, In l shape ∧ out.map (·.val e) = l.map Nat.cast ∧ (flatLin shape out).val e = flat shape l
  | [], [], _ => ⟨[], .nil, rfl, rfl⟩
  | a :: out, n :: shape, f => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at f
    obtain ⟨l, hl, vals, number⟩ := fits_val h f.2
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (f.1.1.trans (a.lo_le h))
    have := a.le_hi h
    exact ⟨i :: l, .cons (by omega) hl, by simp [hi, vals], by simp [flatLin, flat, number, hi]; ring⟩

theorem layShaped_ok {shape js} : (layShaped R shape js).Post ν fun r => ∀ l, In l shape → (ν r).tab (R.on ν) (flat shape l) = total R ν js (l.map Nat.cast) := by
  mb need_ok => _ all
  refine lay_ok.mono fun r lays l hl => (lays _ (KL.flat_lt hl)).trans ?_
  rw [total, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j hj => congrArg ((j.coef : (R.on ν).K) * ·) (KL.sumOver_congr _ ok_zero fun e he _ => if_congr ?_ rfl rfl))
  obtain ⟨m, hm, vals, number⟩ := fits_val he (List.all_eq_true.1 all j hj)
  simp only [vals, List.map_cons, List.map_nil, number, List.cons.injEq, and_true, Nat.cast_inj, List.map_inj_right (fun _ _ => Int.ofNat_inj.1)]
  exact ⟨fun same => by rw [← KL.Run.unflat_flat hm, same, KL.Run.unflat_flat hl], congrArg _⟩

theorem lumped_ok (h : k.Holds ν σ ρ) {params : List Var} (nodup : params.Nodup) (t) : (lumped R k params t).Post ν fun js => ∀ l : List ℕ,
    total R ν js (l.map Nat.cast) = clip (tops params) (fun xs => t.val (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν)) (KL.envAt params xs)) l := by
  have whole {ps : List Var} (nodup : ps.Nodup) (t : KL.Term) := expand_ok (R := R) h nodup (more := []) (t := t)
    (g := fun e => t.val (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν)) e) fun _ _ => by simp [KL.Term.val]
  unfold lumped; extract_lets gone reads part kept off
  refine .ite (fun _ => ?_) fun _ => whole nodup t
  rw [bind_assoc]
  mb whole (List.nodup_dedup _) part => js same
  mb layShaped_ok => r lays
  refine expand_ok h nodup (g := fun e => t.val _ _ e) fun e he => congrArg ((t.coef : (R.on ν).K) * ·) ?_
  rw [← KL.sumOver_perm _ (List.filter_append_perm (· ∉ gone) t.bound), KL.sumOver_append]
  refine KL.sumOver_congr _ he fun a ha _ => ?_
  have fits : In (kept.map a) (tops kept) := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v _ => ha v))
  rw [product_cons, product_nil, mul_one, Fac.val_table, Lin.val_radix ha, Int.toNat_natCast, lays _ fits, same, clip, if_pos fits,
    part.val_env (e' := a) fun v hv => KL.envAt_map a (List.mem_dedup.2 hv), KL.Term.val, Int.cast_one, one_mul, ← KL.sumOver_mul]
  simp only [decide_not, Bool.not_not]
  refine KL.sumOver_ext _ _ fun b agree => ?_
  rw [← KL.prodF_perm (List.filter_append_perm reads t.fs), KL.prodF_append, mul_comm]
  refine congrArg (· * _) (KL.prodF_env _ fun v hv => agree v fun mem => ?_)
  obtain ⟨f, hf, x⟩ := KL.mem_varsOf.1 hv
  have : reads f := List.any_eq_true.2 ⟨v, KL.mem_varsOf.2 ⟨f, by simp, x⟩, (List.mem_filter.1 mem).2⟩
  simpa [this] using (List.mem_filter.1 hf).2

theorem expanded_ok (h : k.Holds ν σ ρ) {params body} : (expanded R k params body).Post ν fun js =>
    (fun l : List ℕ => total R ν js (l.map Nat.cast)) = KL.bodyVal (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν)) params [] body := by
  mb need_ok => _ nodup
  refine .map ((M.Post.mapM fun t _ => lumped_ok h nodup t).mono fun all each => funext fun l => ?_)
  simp only [KL.bodyVal, KL.cube, KL.sumT]
  induction each with
  | nil => simp [clip]
  | cons first _ ih =>
    rw [List.flatten_cons, total_append, Pi.add_apply, ih, first]
    unfold clip; split_ifs <;> simp

theorem stretch_ok {js} : (stretch R js).Post ν fun j => j.val R ν = total R ν js := by
  unfold stretch; extract_lets out first v
  mb need_ok => _ all
  mb lay_ok => r lays
  refine .pure (funext fun l => ?_)
  have entry (i : ℕ) (hi : i ≤ v.top) : (ν r).tab (R.on ν) i = total R ν js [first + i] := by
    rw [lays i (by omega), total, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j hj => congrArg ((j.coef : (R.on ν).K) * ·) (KL.sumOver_congr _ ok_zero fun e he _ => if_congr ?_ rfl rfl))
    rw [(all j hj).1]; simp only [List.map_cons, List.map_nil, Lin.val_add, Lin.val_const, List.cons.injEq, and_true]; omega
  by_cases there : ∃ i : ℕ, i ≤ v.top ∧ [first + i] = l
  · obtain ⟨i, hi, rfl⟩ := there
    simp [Job.val, KL.sumOver_cons, Lin.val, hi, ← entry i hi]
  · trans 0
    · simp only [Job.val, KL.sumOver_cons, Lin.val]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => if_neg fun h => there ⟨i, by simpa [Nat.lt_succ_iff] using hi, by simpa using h⟩)
    · refine (List.sum_eq_zero fun _ h => ?_).symm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      refine mul_eq_zero_of_right _ ((KL.sumOver_congr _ ok_zero fun e he _ => if_neg fun same => there ⟨((out j).val e - first).toNat, ?_, ?_⟩).trans (by simp))
      · have := (out j).le_hi he; have := (all j hj).2.2; omega
      · have := (out j).lo_le he; have := (all j hj).2.1
        rw [← same, (all j hj).1]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]; omega
theorem stretches_ok {params js} : (stretches R params js).Post ν fun ks => total R ν ks = total R ν js := by
  have whole {parts ks} (each : List.Forall₂ (fun js (j : Job) => j.val R ν = total R ν js) parts ks) : total R ν ks = total R ν parts.flatten := by
    induction each <;> simp [*]
  exact .ite (fun _ => (M.Post.mapM fun _ _ => stretch_ok).mono fun _ each => by rw [whole each, List.flatten_splitBy]) fun _ => .pure rfl

theorem filled_ok {params js} : (filled params js).Post ν fun ks => total R ν ks = total R ν js := by
  unfold filled; split; swap; exact .pure rfl
  refine .ite (fun _ => (cutAt_ok (R := R) _).bind fun ks cut => .pure ?_) fun _ => .pure rfl
  split_ifs with each; swap; rfl
  have named (j : Job) : (renumber 0 j).val R ν = j.val R ν := funext fun l => by simpa [times, pending, Job.val] using times_renumber (R := R) (ν := ν) j [] l
  rw [total_cons, total_nil, add_zero, ← cut]
  refine funext fun l => .trans (congrArg List.sum (Tables.map_eq each fun j k h => ?_)) ((List.mergeSort_perm ..).map _).sum_eq
  rw [← named j, ← named k, Polys.same_eq h]

theorem jobsOf_ok (h : k.Holds ν σ ρ) {params body} : (jobsOf R k params body).Post ν fun js =>
    (fun l : List ℕ => total R ν js (l.map Nat.cast)) = KL.bodyVal (leavesIn σ (R.on ν)) (coinsIn σ ρ (R.on ν)) params [] body :=
  (expanded_ok h).bind fun unsolved same => .bind (P := (total R ν · = total R ν unsolved))
    (((untied_ok.all _).bind fun _ a => filled_ok.mono fun _ b => b.trans a).bind fun _ solved => gathered_ok.mono fun _ again => again.trans solved)
    fun _ again => .ite (fun _ => (passes_ok.all _).bind fun _ a => gathered_ok.mono fun _ b => (b.trans (a.trans again)) ▸ same) fun _ => stretches_ok.mono fun _ parted => parted ▸ (by split_ifs; exacts [again ▸ same, same])

/-! ## Laid or unlaid -/

theorem raised_ok {js j} : (raised js j).Post ν fun p => ∀ l, p.val .G ν l = KL.Gf.exp (total .L ν js l) * j.val .G ν l := by
  unfold raised; extract_lets vs
  mb need_ok => _ nodup
  rw [bind_assoc]
  mb lay_ok => t lays
  mb exponentiated_ok => r powers
  refine .pure fun l => ?_
  have entry (e) (he : Ok e) : (Fac.table r (.radix vs)).val .G ν e = KL.Gf.exp (total .L ν js (j.out.map (·.val e))) := by
    have lt := flat_lt_vol he vs
    let g (a : Env) := if flat (tops vs) (vs.map a) = flat (tops vs) (vs.map e) then total .L ν js (j.out.map (·.val a)) else 0
    rw [Fac.val_table, Lin.val_radix he, Int.toNat_natCast, powers _ lt, lays _ lt, total_writeOut, times, Int.cast_one, one_mul]
    refine congrArg _ ((KL.sumOver_congr (g := g) _ ok_zero fun a ha _ => by simp [g, pending, Lin.val_radix ha]).trans
      ((KL.sumOver_env (g := g) vs (fun a b same => ?_) _ _ e fun _ yes no => absurd yes no).trans
      ((KL.sumOver_single nodup he fun a ha _ ⟨v, hv, differs⟩ => if_neg fun eq => differs (KL.radix_inj ha he (by simpa only [KL.val_radix] using eq) v hv)).trans (if_pos rfl))))
    simp only [g, List.map_congr_left same, show j.out.map (·.val a) = j.out.map (·.val b) from
      List.map_congr_left fun x hx => Lin.val_congr fun v hv => same v (List.mem_flatMap.2 ⟨x, hx, hv⟩)]
  simp only [Job.val]
  rw [mul_left_comm, ← KL.sumOver_mul _ (KL.Gf.exp _)]
  refine congrArg _ (KL.sumOver_congr _ ok_zero fun e he _ => ?_)
  split_ifs with h
  · rw [product_cons, entry e he, h]
  · simp

theorem clip_bodyVal {K : Type} [CommRing K] (τ : KL.Leaves K) (c params body) :
    clip (tops params) (KL.bodyVal τ c params [] body) = KL.bodyVal τ c params [] body :=
  funext fun l => by unfold KL.bodyVal clip; split_ifs <;> rfl
theorem in_dropLast {l shape : List ℕ} {n} (h : In l (shape ++ [n])) : In l.dropLast shape := by
  simpa [List.dropLast_eq_take, h.length_eq] using List.forall₂_take shape.length h
end Terms
open Terms

theorem define_ok (h : k.Holds ν σ ρ) {params body} : (define .F k params body).Post ν (·.Is ν (KL.bodyVal σ ρ params [] body)) := by
  mb jobsOf_ok h => js same
  refine .ite (fun _ => .pure ⟨?_, same.symm⟩) fun _ => .map (layShaped_ok.mono fun r lays => ?_)
  · rw [same]; exact clip_bodyVal ..
  · exact (clip_bodyVal ..).symm.trans (funext fun l => ite_congr rfl (fun hl => ((lays l hl).trans (congrFun same l)).symm) fun _ => rfl)

theorem ghostSum_ok (h : k.Holds ν σ ρ) {params body} : (define .E k params body).Post ν (·.Is ν ((KL.Ghost.sum params body).val σ)) := by
  mb jobsOf_ok h => js same
  refine .ite (fun _ => .pure ⟨?_, congrArg (KL.Bin.store _) same.symm⟩) fun _ => .map (layShaped_ok.mono fun r lays => ?_)
  · rw [same]; exact clip_bodyVal ..
  · refine funext fun l => ite_congr rfl (fun hl => ?_) fun _ => rfl
    exact congrArg (fun a : KL.E => ((a.co (l.getLastD 0)).toNat : Z)) ((lays _ (in_dropLast hl)).trans (congrFun same _)).symm

theorem residue_ok (h : k.Holds ν σ ρ) {q params body} : (residue k q params body).Post ν (·.Is ν ((KL.Ghost.residue q params body).val σ)) := by
  mb View.leafOf_ok h => leaf is
  mb dense_ok is => ⟨shape, t⟩ table
  mb need_ok => _ rfl
  mb emit_ok => m modulus
  have odd : KL.oddPart (σ q [0]) = 2 * (ν m).half + 1 := by
    have : σ q [0] = (ν t).f 0 := by rw [show σ q = _ from table]; simp [clip, flat]
    rw [this, modulus]
    simp only [KL.oddPart, OpGroup.eval, Op.Late.eval, Val.half, List.map_cons, List.getD_cons_zero]; omega
  simp only [KL.Ghost.val, KL.Ghost.shape]
  rw [odd]
  mb jobsOf_ok h => js same
  refine .ite (fun _ => .pure ⟨?_, ?_⟩) fun _ => .map (layShaped_ok.mono fun r lays => ?_)
  · rw [same]; exact clip_bodyVal ..
  · exact congrArg (fun y : List ℕ → ZMod (2 * (ν m).half + 1) => clip _ fun l => ((y l).val : Z)) same.symm
  · refine funext fun l => ite_congr rfl (fun hl => ?_) fun _ => rfl
    exact congrArg (fun a : ZMod (2 * (ν m).half + 1) => (a.val : Z)) ((lays l hl).trans (congrFun same l)).symm

theorem sumG_ok (h : k.Holds ν σ ρ) {params body} : (define .G k params body).Post ν (·.Is ν ((KL.Ghost.sumG params body).val σ)) := by
  mb jobsOf_ok h => js same
  refine .ite (fun _ => .pure ⟨?_, congrArg (KL.storeG _) same.symm⟩) fun _ => .map (layShaped_ok.mono fun r lays => ?_)
  · rw [same]; exact clip_bodyVal ..
  · refine funext fun l => ite_congr rfl (fun hl => ?_) fun _ => rfl
    exact congrArg (fun a : KL.Gf => ((a.toNat / 2 ^ (64 * l.getLastD 0) % 2 ^ 64 : ℕ) : Z)) ((lays _ (in_dropLast hl)).trans (congrFun same _)).symm

theorem exps_ok (h : k.Holds ν σ ρ) {params body} : (exps k params body).Post ν (·.Is ν ((KL.Ghost.exp params body).val σ)) := by
  mb jobsOf_ok h => js same
  have word (l) (hl : In l (tops params ++ [1])) {a} (e : a = KL.Gf.exp (total .L ν js (l.dropLast.map Nat.cast))) :
      (KL.Ghost.exp params body).val σ l = ((a.toNat / 2 ^ (64 * l.getLastD 0) % 2 ^ 64 : ℕ) : Z) := by
    rw [e, congrFun same]; exact if_pos hl
  refine .ite (fun _ => .map ?_) fun _ => .map ?_
  · mb layShaped_ok => t lays
    exact exponentiated_ok.mono fun r e => funext fun l => (em _).elim (fun hl => (word l hl
      ((e _ (KL.flat_lt (in_dropLast hl))).trans (congrArg _ (lays _ (in_dropLast hl))))).trans (if_pos hl).symm) fun hl => (if_neg hl).trans (if_neg hl).symm
  rw [bind_assoc]
  mb expanded_ok (R := .G) h => whole ones
  mb Pass.Sound.all (R := .G) (fun j => cutAt_ok j) _ => pieces cut
  refine (M.Post.mapM fun _ _ => raised_ok).mono fun ks each => ?_
  have all (l : List ℕ) : total .G ν ks (l.map Nat.cast) = clip (tops params) (fun l => KL.Gf.exp (total .L ν js (l.map Nat.cast))) l := by
    trans KL.Gf.exp (total .L ν js (l.map Nat.cast)) * total .G ν pieces (l.map Nat.cast)
    · clear cut; induction each <;> simp [*, mul_add]
    · rw [cut, congrFun ones l]; simp [KL.bodyVal, clip, KL.cube, KL.sumT, KL.Term.val, KL.prodF]
  refine ⟨funext fun l => by simp only [all, clip]; split_ifs <;> rfl, funext fun l => (em _).elim (fun hl => ?_) fun hl => (if_neg hl).trans (if_neg hl).symm⟩
  exact (word l hl ((all _).trans (if_pos (in_dropLast hl)))).trans (if_pos hl).symm

theorem residual_ok (h : k.Holds ν σ ρ) {c} : (residual k c).Post ν fun q => c.check σ ρ ↔ ∀ i < q.2, (ν q.1).f i = 0 := by
  mb jobsOf_ok h => js same
  refine .map (layShaped_ok.mono fun r lays => ?_)
  simp only [KL.Claim.check, List.all_eq_true, KL.mem_box, decide_eq_true_eq]
  generalize (c.terms.flatMap KL.Term.free).dedup = free at *
  have entry {l} (hl : In l (tops free)) : (ν r).f (flat (tops free) l) = KL.sumT σ (KL.envAt free l) c.terms ρ :=
    (lays l hl).trans ((congrFun same l).trans (if_pos hl))
  refine ⟨fun zero i hi => ?_, fun zero l hl => entry hl ▸ zero _ (KL.flat_lt hl)⟩
  obtain ⟨hl, number⟩ := KL.Run.flat_unflat hi
  rw [← number, entry hl, zero _ hl]
end FV.Low
