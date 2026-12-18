-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Sums.lean: helper lemmas on affine forms, sums, products, terms and the cube. -/
import KL.Syntax
set_option linter.unusedSectionVars false
namespace KL
open Finset Function

theorem pull_perm {α : Type} {i : ℕ} {l : List α} {q : α × List α} (h : pull i l = some q) : l.Perm (q.1 :: q.2) := by
  induction l generalizing i q with
  | nil => simp [pull] at h
  | cons x l ih =>
    cases i with
    | zero => simp only [pull, Option.some.injEq] at h; subst h; exact .refl _
    | succ i =>
      simp only [pull, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact ((ih hq).cons x).trans (.swap _ _ _)

theorem le_foldr_max {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, h => (List.mem_cons.1 h).elim (fun h => h ▸ le_max_left _ _) fun h => (le_foldr_max h).trans (le_max_right _ _)

/-! ## Affine forms -/

section
variable {e e' : Env}
theorem Ok.update (h : Ok e) {v : Var} {i : ℕ} (hi : i ≤ v.top) : Ok (update e v i) := fun u => by
  by_cases hu : u = v
  · subst hu; simpa using hi
  · simpa [update_of_ne hu] using h u
theorem ok_zero : Ok fun _ => 0 := fun _ => Nat.zero_le _
@[simp] theorem val_var (e : Env) (v : Var) : (var v).val e = e v := by simp [var, Aff.val]
@[simp] theorem val_num (e : Env) (n : ℕ) : (num n).val e = n := by simp [num, Aff.val]
@[simp] theorem val_shift (e : Env) (n : ℕ) (v : Var) : (shift n v).val e = n + e v := by simp [shift, Aff.val]
@[simp] theorem vars_var (v : Var) : (var v).vars = [v] := rfl
@[simp] theorem vars_num (n : ℕ) : (num n).vars = [] := rfl
@[simp] theorem vars_shift (n : ℕ) (v : Var) : (shift n v).vars = [v] := rfl
@[simp] theorem most_var (v : Var) : (var v).most = v.top := val_var _ _
@[simp] theorem most_num (n : ℕ) : (num n).most = n := val_num _ _
@[simp] theorem most_shift (n : ℕ) (v : Var) : (shift n v).most = n + v.top := val_shift _ _ _
@[simp] theorem Aff.val_add (e : Env) (a b : Aff) : (a.add b).val e = a.val e + b.val e := by
  simp only [Aff.add, Aff.val, List.map_append, List.sum_append]; omega
@[simp] theorem Aff.val_scale (e : Env) (n : ℕ) (a : Aff) : (a.scale n).val e = n * a.val e := by
  simp only [Aff.scale, Aff.val, mul_add, List.map_map, ← List.sum_map_mul_left, comp_def, mul_assoc]
@[simp] theorem val_comp_var (e : Env) : Aff.val e ∘ var = e := funext (val_var e)
@[simp] theorem map_val_var (e : Env) (vs : List Var) : (vs.map var).map (Aff.val e) = vs.map e := by simp [comp_def]
theorem Aff.congr (a : Aff) (h : ∀ v ∈ a.vars, e v = e' v) : a.val e = a.val e' :=
  congrArg (a.c + List.sum ·) (List.map_congr_left fun m hm => by rw [h m.2 (List.mem_map_of_mem hm)])
theorem Aff.val_update (a : Aff) {v : Var} (h : v ∉ a.vars) (i : ℕ) : a.val (update e v i) = a.val e :=
  a.congr fun _ hu => update_of_ne (ne_of_mem_of_not_mem hu h) _ _
theorem Aff.val_le (he : Ok e) (a : Aff) : a.val e ≤ a.most :=
  Nat.add_le_add_left (List.sum_le_sum fun m _ => Nat.mul_le_mul_left _ (he m.2)) _
theorem Aff.c_le (e : Env) (a : Aff) : a.c ≤ a.val e := Nat.le_add_right _ _
theorem Aff.val_sub (s : Var → Aff) (e : Env) (a : Aff) : (a.sub s).val e = a.val fun v => (s v).val e := by
  obtain ⟨c, ms⟩ := a
  induction ms with
  | nil => simp [Aff.sub, Aff.val]
  | cons m ms ih =>
    simp only [Aff.sub, Aff.val, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, List.map_map] at ih ⊢
    have : ((s m.2).ms.map ((fun n : ℕ × Var => n.1 * e n.2) ∘ fun n => (m.1 * n.1, n.2))).sum = m.1 * ((s m.2).ms.map fun n => n.1 * e n.2).sum := by
      rw [← List.sum_map_mul_left]; simp [comp_def, mul_assoc]
    rw [this, mul_add]; omega
theorem Aff.val_weight (e : Env) (a : Aff) (S : Finset Var) (h : ∀ v ∈ a.vars, v ∈ S) : a.val e = a.c + ∑ v ∈ S, a.weight v * e v := by
  obtain ⟨c, ms⟩ := a
  simp only [Aff.val, Aff.weight, Aff.vars, add_right_inj] at h ⊢
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have (v : Var) : (((m :: ms).filter fun x => x.2 = v).map Prod.fst).sum * e v
        = (if m.2 = v then m.1 * e v else 0) + ((ms.filter fun x => x.2 = v).map Prod.fst).sum * e v := by
      by_cases hv : m.2 = v <;> simp [hv, add_mul]
    simp only [this, sum_add_distrib, sum_ite_eq, h m.2 (by simp), if_true, List.map_cons, List.sum_cons]
    rw [ih fun v hv => h v (by simp only [List.map_cons, List.mem_cons]; exact .inr hv)]
theorem Aff.same_val {a b : Aff} (h : a.same b) (e : Env) : a.val e = b.val e := by
  simp only [Aff.same, decide_eq_true_eq] at h
  rw [a.val_weight e (a.vars ++ b.vars).toFinset (by simp +contextual), b.val_weight e (a.vars ++ b.vars).toFinset (by simp +contextual), h.1]
  exact congrArg _ (sum_congr rfl fun v hv => by rw [h.2 v (List.mem_toFinset.1 hv)])
theorem parts_val {base : ℕ} {a a1 a2 : Aff} (h : parts base a a1 a2) (he : Ok e) : a.val e = base * a1.val e + a2.val e ∧ a2.val e < base := by
  simp only [parts, decide_eq_true_eq] at h
  exact ⟨by simpa using Aff.same_val h.1 e, (a2.val_le he).trans_lt h.2⟩
theorem val_update_var (e : Env) (w : Var) (a : Aff) : (fun u => (update var w a u).val e) = update e w (a.val e) :=
  funext fun u => by by_cases hu : u = w <;> simp [hu]
@[simp] theorem volume_nil : volume [] = 1 := rfl
@[simp] theorem volume_cons (n : ℕ) (ns : List ℕ) : volume (n :: ns) = (n + 1) * volume ns := rfl
@[simp] theorem tops_nil : tops [] = [] := rfl
@[simp] theorem tops_cons (v : Var) (vs : List Var) : tops (v :: vs) = v.top :: tops vs := rfl
theorem volume_pos (ns : List ℕ) : 0 < volume ns := by induction ns <;> simp_all
theorem radix_c (vs : List Var) : (radix vs).c = 0 := by cases vs <;> rfl
@[simp] theorem val_radix_nil (e : Env) : (radix []).val e = 0 := rfl
@[simp] theorem val_radix_cons (e : Env) (v : Var) (vs : List Var) : (radix (v :: vs)).val e = volume (tops vs) * e v + (radix vs).val e := by
  simp [radix, Aff.val, radix_c]
@[simp] theorem vars_radix (vs : List Var) : (radix vs).vars = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simpa [radix, Aff.vars] using ih
theorem radix_lt (he : Ok e) (vs : List Var) : (radix vs).val e < volume (tops vs) := by
  induction vs with
  | nil => simp
  | cons v vs ih => have := Nat.mul_le_mul_left (volume (tops vs)) (he v); simp only [val_radix_cons, tops_cons, volume_cons]; nlinarith
theorem digit_eq {n a b c d : ℕ} (hb : b < n) (hd : d < n) : n * a + b = n * c + d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · have := congrArg (· / n) h
    simpa [Nat.mul_add_div (by omega : n > 0), Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd] using this
  · have := congrArg (· % n) h
    simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using this
theorem radix_inj (he : Ok e) (he' : Ok e') {vs : List Var} (h : (radix vs).val e = (radix vs).val e') : ∀ v ∈ vs, e v = e' v := by
  induction vs with
  | nil => simp
  | cons w vs ih =>
    rw [val_radix_cons, val_radix_cons, digit_eq (radix_lt he vs) (radix_lt he' vs)] at h
    simpa using ⟨h.1, ih h.2⟩
theorem subBy_ok {ps : List (Var × Aff)} (h : ∀ p ∈ ps, p.2.most ≤ p.1.top) (he : Ok e) : Ok fun u => (subBy ps u).val e := fun u => by
  unfold subBy
  induction ps with
  | nil => simpa using he u
  | cons p ps ih =>
    obtain ⟨v, a⟩ := p
    by_cases hu : u = v
    · subst hu; simpa using (a.val_le he).trans (h (u, a) (by simp))
    · simpa [List.lookup, beq_false_of_ne hu] using ih fun p hp => h p (by simp [hp])
theorem getD_idxOf (e : Env) (v : Var) : ∀ ps : List Var, v ∈ ps → (ps.map e).getD (ps.idxOf v) 0 = e v
  | p :: ps, h => by
    by_cases hp : p = v
    · simp [hp]
    · simpa [List.idxOf_cons_ne _ hp] using getD_idxOf e v ps (by simpa [Ne.symm hp] using h)
theorem envAt_map (e : Env) {ps : List Var} {v : Var} (h : v ∈ ps) : envAt ps (ps.map e) v = e v := getD_idxOf e v ps h
end

/-! ## Sums over variables -/

section
variable {R : Type} [AddCommMonoid R] {f g : Env → R}
@[simp] theorem sumOver_nil (f : Env → R) (e : Env) : sumOver [] f e = f e := rfl
theorem sumOver_cons (v : Var) (vs : List Var) (f : Env → R) (e : Env) : sumOver (v :: vs) f e = ∑ i ∈ range (v.top + 1), sumOver vs f (update e v i) := rfl
theorem sumOver_inv (p : Env → Prop) (vs : List Var) (hp : ∀ e, p e → ∀ v ∈ vs, ∀ i ≤ v.top, p (update e v i))
    (h : ∀ e, p e → f e = g e) : ∀ e, p e → sumOver vs f e = sumOver vs g e := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    exact fun e he => sum_congr rfl fun i hi => ih (fun e he u hu => hp e he u (by simp [hu])) _ (hp e he v (by simp) i (by simpa [Nat.lt_succ_iff] using hi))
theorem sumOver_congr (bs : List Var) {e : Env} (he : Ok e) (h : ∀ e', Ok e' → (∀ v ∉ bs, e' v = e v) → f e' = g e') : sumOver bs f e = sumOver bs g e :=
  sumOver_inv (fun e' => Ok e' ∧ ∀ v ∉ bs, e' v = e v) bs
    (fun _ h v hv _ hi => ⟨h.1.update hi, fun u hu => by rw [update_of_ne (ne_of_mem_of_not_mem hv hu).symm, h.2 u hu]⟩)
    (fun e' h' => h e' h'.1 h'.2) e ⟨he, fun _ _ => rfl⟩
theorem sumOver_ext (bs : List Var) (e : Env) (h : ∀ e', (∀ v ∉ bs, e' v = e v) → f e' = g e') : sumOver bs f e = sumOver bs g e :=
  sumOver_inv (fun e' => ∀ v ∉ bs, e' v = e v) bs
    (fun _ h v hv _ _ u hu => by rw [update_of_ne (ne_of_mem_of_not_mem hv hu).symm, h u hu]) h e fun _ _ => rfl
theorem sumOver_add (vs : List Var) (f g : Env → R) (e : Env) : sumOver vs (fun e => f e + g e) e = sumOver vs f e + sumOver vs g e := by
  induction vs generalizing e <;> simp_all [sumOver, sum_add_distrib]
@[simp] theorem sumOver_zero (vs : List Var) (e : Env) : sumOver vs (fun _ => (0 : R)) e = 0 := by
  induction vs generalizing e <;> simp_all [sumOver]
theorem sumOver_eq_zero (bs : List Var) {e : Env} (he : Ok e) (h : ∀ e', Ok e' → (∀ v ∉ bs, e' v = e v) → f e' = 0) : sumOver bs f e = 0 :=
  (sumOver_congr bs he h).trans (sumOver_zero _ _)
theorem sumOver_append (us vs : List Var) (f : Env → R) (e : Env) : sumOver (us ++ vs) f e = sumOver us (sumOver vs f) e := by
  induction us generalizing e <;> simp_all [sumOver]
theorem sumOver_perm (f : Env → R) {bs bs' : List Var} (h : bs.Perm bs') : ∀ e, sumOver bs f e = sumOver bs' f e := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih => intro e; simp only [sumOver, ih]
  | swap x y l =>
    intro e
    by_cases hxy : y = x
    · rw [hxy]
    · simp only [sumOver]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [update_comm hxy]
  | trans _ _ ih ih' => exact fun e => (ih e).trans (ih' e)
/-- Functions that read V alone. -/
theorem sumOver_env (V : List Var) (hf : ∀ e e', (∀ u ∈ V, e u = e' u) → f e = g e') :
    ∀ (bs : List Var) (e e' : Env), (∀ u ∈ V, u ∉ bs → e u = e' u) → sumOver bs f e = sumOver bs g e'
  | [], e, e', h => hf _ _ fun u hu => h u hu (by simp)
  | w :: bs, e, e', h => sum_congr rfl fun i _ => sumOver_env V hf bs _ _ fun u hu hu' => by
    by_cases huw : u = w
    · simp [huw]
    · rw [update_of_ne huw, update_of_ne huw]; exact h u hu (by simp [huw, hu'])
/-- A sum with one live index. -/
theorem sumOver_single {vs : List Var} (hn : vs.Nodup) {e : Env} (he : Ok e)
    (h : ∀ e', Ok e' → (∀ v ∉ vs, e' v = e v) → (∃ v ∈ vs, e' v ≠ e v) → f e' = 0) : sumOver vs f e = f e := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    have hw := (List.nodup_cons.1 hn).1
    rw [sumOver, sum_eq_single (e w), update_eq_self, ih hn.of_cons fun e' h1 h2 ⟨v, hv, h3⟩ =>
      h e' h1 (fun u hu => h2 u fun x => hu (by simp [x])) ⟨v, by simp [hv], h3⟩]
    · refine fun i hi hne => sumOver_eq_zero _ (he.update (Nat.lt_succ_iff.1 (mem_range.1 hi))) fun e' h1 h2 => h e' h1 (fun u hu => ?_) ⟨w, by simp, by simpa [h2 w hw] using hne⟩
      rw [h2 u fun x => hu (by simp [x]), update_of_ne fun x => hu (by simp [x])]
    · exact fun hi => absurd (mem_range.2 (Nat.lt_succ_of_le (he w))) hi
theorem sumOver_sum {ι : Type} (s : Finset ι) (vs : List Var) (f : ι → Env → R) (e : Env) :
    sumOver vs (fun e => ∑ i ∈ s, f i e) e = ∑ i ∈ s, sumOver vs (f i) e := by
  induction vs generalizing e with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; exact sum_comm
theorem sum_range_mul (f : ℕ → R) (a b : ℕ) : ∑ i ∈ range (a * b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (b * i + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_mul, one_mul, sum_range_add, sum_range_succ, ih, mul_comm]
end

variable {F : Type} [CommRing F] {σ σ' : Leaves F} {ρ ρ' : Coins F} {e e' : Env} {now : ℕ}

theorem sumOver_mul (vs : List Var) (c : F) (f : Env → F) (e : Env) : sumOver vs (fun e => c * f e) e = c * sumOver vs f e := by
  induction vs generalizing e <;> simp_all [sumOver, mul_sum]
theorem sumOver_neg (vs : List Var) (f : Env → F) (e : Env) : sumOver vs (fun e => -f e) e = -sumOver vs f e := by
  simpa using sumOver_mul vs (-1) f e
theorem sumOver_sub (vs : List Var) (f g : Env → F) (e : Env) : sumOver vs (fun e => f e - g e) e = sumOver vs f e - sumOver vs g e := by
  simp only [sub_eq_add_neg, sumOver_add, sumOver_neg]
/-- A factor that the bound variables leave alone. -/
theorem sumOver_mul_left (bs : List Var) (g f : Env → F) (e : Env) (h : ∀ e', (∀ v ∉ bs, e' v = e v) → g e' = g e) :
    sumOver bs (fun e => g e * f e) e = g e * sumOver bs f e := by
  rw [← sumOver_mul]; exact sumOver_ext _ _ fun e' he' => by rw [h e' he']

/-! ## Products -/

@[simp] theorem Head.val_leaf (id : ℕ) (xs : List ℕ) : (Head.leaf id).val σ ρ xs = σ id xs := rfl
@[simp] theorem Head.val_pow (k : Name) (i : ℕ) (xs : List ℕ) : (Head.pow k i).val σ ρ xs = ρ k 0 ^ i := rfl
@[simp] theorem Head.val_vec (k : Name) (x : ℕ) : (Head.vec k).val σ ρ [x] = ρ k x := rfl
@[simp] theorem Head.val_power (id x : ℕ) (xs : List ℕ) : (Head.power id).val σ ρ (x :: xs) = σ id xs ^ x := rfl
@[simp] theorem Head.val_bit (k : Name) (b x : ℕ) : (Head.bit k b).val σ ρ [x] = if x / 2 ^ b % 2 = 1 then ρ k 0 else 1 - ρ k 0 := rfl
@[simp] theorem Head.val_tie (b x y : ℕ) : (Head.tie b).val σ ρ [x, y] = if x / 2 ^ b = y / 2 ^ b then 1 else 0 := rfl
theorem Head.congr (f : Head) (h1 : ∀ i ∈ f.ids, σ i = σ' i) (h2 : ∀ k ∈ f.names, ρ k = ρ' k) (xs) : f.val σ ρ xs = f.val σ' ρ' xs := by
  cases f <;> simp_all [Head.val, Head.ids, Head.names]
@[simp] theorem prodF_nil : prodF σ ρ [] e = 1 := rfl
@[simp] theorem prodF_cons (f : Factor) (fs : List Factor) : prodF σ ρ (f :: fs) e = f.1.val σ ρ (f.2.map (Aff.val e)) * prodF σ ρ fs e := by simp [prodF]
@[simp] theorem prodF_append (fs gs : List Factor) : prodF σ ρ (fs ++ gs) e = prodF σ ρ fs e * prodF σ ρ gs e := by simp [prodF]
theorem prodF_cons_fun (f : Factor) (fs : List Factor) : prodF σ ρ (f :: fs) = fun e => f.1.val σ ρ (f.2.map (Aff.val e)) * prodF σ ρ fs e := funext fun _ => prodF_cons ..
theorem prodF_append_fun (fs gs : List Factor) : prodF σ ρ (fs ++ gs) = fun e => prodF σ ρ fs e * prodF σ ρ gs e := funext fun _ => prodF_append ..
@[simp] theorem val_leaf (id : ℕ) (args : List Var) : (leaf id args).1.val σ ρ ((leaf id args).2.map (Aff.val e)) = σ id (args.map e) := by simp [leaf]
@[simp] theorem val_coin (k : Name) (i : ℕ) (xs) : (coin k i).1.val σ ρ xs = ρ k 0 ^ i := rfl
theorem prodF_perm {fs gs : List Factor} (h : fs.Perm gs) : prodF σ ρ fs e = prodF σ ρ gs e := (h.map _).prod_eq
theorem mem_varsOf {fs : List Factor} {v : Var} : v ∈ varsOf fs ↔ ∃ f ∈ fs, ∃ a ∈ f.2, v ∈ a.vars := by simp only [varsOf, List.mem_flatMap]
@[simp] theorem varsOf_nil : varsOf [] = [] := rfl
@[simp] theorem varsOf_cons (f : Factor) (fs) : varsOf (f :: fs) = f.2.flatMap Aff.vars ++ varsOf fs := rfl
@[simp] theorem varsOf_append (fs gs) : varsOf (fs ++ gs) = varsOf fs ++ varsOf gs := List.flatMap_append
theorem prodF_congr (fs : List Factor) (h1 : ∀ i ∈ fs.flatMap (·.1.ids), σ i = σ' i) (h2 : ∀ k ∈ fs.flatMap (·.1.names), ρ k = ρ' k)
    (h3 : ∀ v ∈ varsOf fs, e v = e' v) : prodF σ ρ fs e = prodF σ' ρ' fs e' := by
  refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
  rw [List.map_congr_left fun a ha => a.congr fun v hv => h3 v (mem_varsOf.2 ⟨f, hf, a, ha, hv⟩)]
  exact f.1.congr (fun i hi => h1 i (List.mem_flatMap.2 ⟨f, hf, hi⟩)) (fun i hi => h2 i (List.mem_flatMap.2 ⟨f, hf, hi⟩)) _
theorem prodF_env (fs : List Factor) (h : ∀ v ∈ varsOf fs, e v = e' v) : prodF σ ρ fs e = prodF σ ρ fs e' :=
  prodF_congr fs (fun _ _ => rfl) (fun _ _ => rfl) h
theorem prodF_coins (fs : List Factor) (h : ∀ k ∈ fs.flatMap (·.1.names), ρ k = ρ' k) : prodF σ ρ fs e = prodF σ ρ' fs e :=
  prodF_congr fs (fun _ _ => rfl) h fun _ _ => rfl
theorem prodF_sub (s : Var → Aff) (fs : List Factor) (e : Env) : prodF σ ρ (subAll s fs) e = prodF σ ρ fs fun v => (s v).val e := by
  simp [prodF, subAll, comp_def, Aff.val_sub]
theorem prodF_same {fs gs : List Factor} (h : sameFactors fs gs) (e : Env) : prodF σ ρ fs e = prodF σ ρ gs e := by
  refine congrArg List.prod ?_
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.Forall₂.imp (fun f g ⟨h1, h2⟩ => h1 ▸ congrArg _ ?_) h
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h2.imp fun a b h => Aff.same_val h e
theorem prodF_reid (r : ℕ → ℕ) (fs : List Factor) : prodF σ ρ (fs.map fun f => (f.1.reid r, f.2)) e = prodF (σ ∘ r) ρ fs e := by
  simp only [prodF, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun ⟨f, _⟩ _ => by cases f <;> rfl)
theorem prodF_ones (ks : List Name) : prodF σ ρ (ones ks) e = (ks.map (ρ · 0)).prod := by
  induction ks <;> simp_all [ones]

/-! ## Terms -/

theorem Term.mem_free {t : Term} {v : Var} : v ∈ t.free ↔ v ∈ t.vars ∧ v ∉ t.bound := by simp [Term.free]
theorem Term.congr (t : Term) (h1 : ∀ i ∈ t.fs.flatMap (·.1.ids), σ i = σ' i) (h2 : ∀ k ∈ t.fs.flatMap (·.1.names), ρ k = ρ' k)
    (h3 : ∀ v ∈ t.free, e v = e' v) : t.val σ ρ e = t.val σ' ρ' e' :=
  congrArg _ (sumOver_env t.vars (fun _ _ h => prodF_congr _ h1 h2 h) _ _ _ fun v hv hv' => h3 v (Term.mem_free.2 ⟨hv, hv'⟩))
theorem Term.val_env (t : Term) (h : ∀ v ∈ t.free, e v = e' v) : t.val σ ρ e = t.val σ ρ e' := t.congr (fun _ _ => rfl) (fun _ _ => rfl) h
theorem Term.val_update (t : Term) {k : Name} (h : k ∉ t.fs.flatMap (·.1.names)) (w : ℕ → F) : t.val σ (update ρ k w) e = t.val σ ρ e :=
  t.congr (fun _ _ => rfl) (fun _ hk => update_of_ne (ne_of_mem_of_not_mem hk h) _ _) fun _ _ => rfl
@[simp] theorem Term.val_neg (t : Term) : t.neg.val σ ρ e = -t.val σ ρ e := by simp [Term.val, Term.neg]
@[simp] theorem Term.val_flat (c : ℤ) (fs : List Factor) : Term.val σ ρ e ⟨c, [], fs⟩ = c * prodF σ ρ fs e := rfl
@[simp] theorem val_one (f : Factor) (c : ℤ) : (one f c).val σ ρ e = c * f.1.val σ ρ (f.2.map (Aff.val e)) := by simp [one]
@[simp] theorem Term.val_reid (r : ℕ → ℕ) (t : Term) : (t.reid r).val σ ρ e = t.val (σ ∘ r) ρ e := by
  simp only [Term.val, Term.reid]; congr 2; funext e; exact prodF_reid ..
theorem Term.val_inside (c t : Term) (h : ∀ v ∈ c.vars, v ∉ t.bound) :
    (c.inside t).val σ ρ e = c.coef * sumOver c.bound (fun e => prodF σ ρ c.fs e * t.val σ ρ e) e := by
  simp only [Term.inside, Term.val, sumOver_append, prodF_append_fun, Int.cast_mul, mul_assoc]
  rw [← sumOver_mul _ (t.coef : F)]
  congr 2
  funext e'
  rw [sumOver_mul_left _ _ _ _ fun x hx => prodF_env _ fun v hv => hx v (h v hv), mul_left_comm]
theorem Term.val_times' (t : Term) (f : Factor) (c : ℤ) (h : ∀ a ∈ f.2, ∀ v ∈ a.vars, v ∉ t.bound) :
    (t.times f c).val σ ρ e = c * f.1.val σ ρ (f.2.map (Aff.val e)) * t.val σ ρ e := by
  have := Term.val_inside (σ := σ) (ρ := ρ) (e := e) ⟨c, [], [f]⟩ t (by simpa [Term.vars] using fun v a ha hv => h a ha v hv)
  exact this.trans (by simp [mul_assoc])
@[simp] theorem Term.val_times (t : Term) (k : Name) (i : ℕ) (c : ℤ) : (t.times (coin k i) c).val σ ρ e = c * ρ k 0 ^ i * t.val σ ρ e :=
  t.val_times' _ _ (by simp [coin])
theorem Term.val_inst (t : Term) {ps : List (Var × Aff)} {n : ℕ} (h : ∀ u ∈ t.free, ∀ v ∈ (subBy ps u).vars, v.name < n) (e : Env) :
    (t.inst ps n).val σ ρ e = t.val σ ρ fun u => (subBy ps u).val e := by
  suffices ∀ bs : List Var, bs ⊆ t.bound → ∀ e e' : Env, (∀ u ∈ t.vars, u ∉ bs → e' u = if u ∈ t.bound then e (moved n u) else (subBy ps u).val e) →
      sumOver (bs.map (moved n)) (prodF σ ρ (subAll (fun u => if u ∈ t.bound then var (moved n u) else subBy ps u) t.fs)) e = sumOver bs (prodF σ ρ t.fs) e' from
    congrArg _ (this _ (fun _ h => h) e _ fun _ _ hu => by rw [if_neg hu])
  intro bs; induction bs with
  | nil => exact fun _ e e' he => (prodF_sub ..).trans (prodF_env _ fun v hv => by rw [he v hv (by simp)]; split_ifs <;> simp)
  | cons w bs ih =>
    refine fun hb e e' he => sum_congr rfl fun i _ => ih (fun w hw => hb (by simp [hw])) _ _ fun u hu hub => ?_
    by_cases huw : u = w
    · subst huw; simp [hb List.mem_cons_self]
    · rw [update_of_ne huw, he u hu (by simp [huw, hub]), update_of_ne fun x => huw (by cases u; cases w; simpa [moved] using x)]
      split_ifs with hu'
      exacts [rfl, (Aff.val_update _ (fun x => by have := h u (Term.mem_free.2 ⟨hu, hu'⟩) _ x; simp [moved] at this) _).symm]

/-! ## Lists of terms -/

@[simp] theorem ids_nil : ids [] = [] := rfl
@[simp] theorem names_nil : names [] = [] := rfl
theorem ids_cons (t : Term) (ts) : ids (t :: ts) = t.fs.flatMap (·.1.ids) ++ ids ts := rfl
theorem names_cons (t : Term) (ts) : names (t :: ts) = t.fs.flatMap (·.1.names) ++ names ts := rfl
@[simp] theorem ids_append (ts us) : ids (ts ++ us) = ids ts ++ ids us := List.flatMap_append
@[simp] theorem names_append (ts us) : names (ts ++ us) = names ts ++ names us := List.flatMap_append
@[simp] theorem ids_neg (ts : List Term) : ids (ts.map Term.neg) = ids ts := by simp [ids, List.flatMap_map, Term.neg]
@[simp] theorem names_neg (ts : List Term) : names (ts.map Term.neg) = names ts := by simp [names, List.flatMap_map, Term.neg]
theorem mem_ids {ts : List Term} {i} : i ∈ ids ts ↔ ∃ t ∈ ts, ∃ f ∈ t.fs, i ∈ f.1.ids := by simp only [ids, List.mem_flatMap]
theorem mem_names {ts : List Term} {k} : k ∈ names ts ↔ ∃ t ∈ ts, ∃ f ∈ t.fs, k ∈ f.1.names := by simp only [names, List.mem_flatMap]
theorem not_named {k : Name} {ts : List Term} (h : k ∉ names ts) {t : Term} (ht : t ∈ ts) : k ∉ t.fs.flatMap (·.1.names) :=
  fun h' => h (List.mem_flatMap.2 ⟨t, ht, h'⟩)
theorem sumT_congr (ts : List Term) (h1 : ∀ i ∈ ids ts, σ i = σ' i) (h2 : ∀ k ∈ names ts, ρ k = ρ' k) (h3 : ∀ t ∈ ts, ∀ v ∈ t.free, e v = e' v) :
    sumT σ e ts ρ = sumT σ' e' ts ρ' :=
  congrArg List.sum (List.map_congr_left fun t ht => t.congr (fun i hi => h1 i (List.mem_flatMap.2 ⟨t, ht, hi⟩))
    (fun i hi => h2 i (List.mem_flatMap.2 ⟨t, ht, hi⟩)) (h3 t ht))
@[simp] theorem sumT_nil : sumT σ e [] ρ = 0 := rfl
@[simp] theorem sumT_cons (t : Term) (ts : List Term) : sumT σ e (t :: ts) ρ = t.val σ ρ e + sumT σ e ts ρ := by simp [sumT]
@[simp] theorem sumT_append (ts us : List Term) : sumT σ e (ts ++ us) ρ = sumT σ e ts ρ + sumT σ e us ρ := by simp [sumT]
@[simp] theorem sumT_neg (ts : List Term) : sumT σ e (ts.map Term.neg) ρ = -sumT σ e ts ρ := by
  induction ts <;> simp_all [add_comm]
@[simp] theorem sumT_reid (r : ℕ → ℕ) (ts : List Term) : sumT σ e (ts.map (Term.reid r)) ρ = sumT (σ ∘ r) e ts ρ := by
  induction ts <;> simp_all
@[simp] theorem sumT_times (k : Name) (i : ℕ) (c : ℤ) (ts : List Term) : sumT σ e (ts.map (Term.times (coin k i) c)) ρ = c * ρ k 0 ^ i * sumT σ e ts ρ := by
  induction ts <;> simp_all [mul_add]
@[simp] theorem sumT_equal (f : Factor) (ts : List Term) : sumT σ e (equal f ts).terms ρ = f.1.val σ ρ (f.2.map (Aff.val e)) - sumT σ e ts ρ := by
  simp [equal, sub_eq_add_neg]
@[simp] theorem pending_equal (f : Factor) (ts : List Term) : (equal f ts).pending = [] := rfl
theorem sumT_perm {ts us : List Term} (h : ts.Perm us) : sumT σ e ts ρ = sumT σ e us ρ := (h.map _).sum_eq
theorem sumT_map (ts : List Term) (g : Term → Term) (h : ∀ t ∈ ts, (g t).val σ ρ e = t.val σ' ρ' e') : sumT σ e (ts.map g) ρ = sumT σ' e' ts ρ' := by
  simp only [sumT, List.map_map]
  exact congrArg List.sum (List.map_congr_left h)
theorem sumT_update {ts : List Term} {k : Name} (h : k ∉ names ts) (w : ℕ → F) : sumT σ e ts (update ρ k w) = sumT σ e ts ρ :=
  sumT_congr ts (fun _ _ => rfl) (fun _ hk => update_of_ne (ne_of_mem_of_not_mem hk h) _ _) fun _ _ _ _ => rfl
theorem sumT_inside (c : Term) (ts : List Term) (h : ∀ t ∈ ts, ∀ v ∈ c.vars, v ∉ t.bound) :
    sumT σ e (ts.map c.inside) ρ = c.coef * sumOver c.bound (fun e => prodF σ ρ c.fs e * sumT σ e ts ρ) e := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, sumT_cons, mul_add, sumOver_add, ih fun t ht => h t (by simp [ht]), c.val_inside t (h t (by simp))]
theorem sumT_inst (ts : List Term) {ps : List (Var × Aff)} {n : ℕ} (h : ∀ t ∈ ts, ∀ u ∈ t.free, ∀ v ∈ (subBy ps u).vars, v.name < n) :
    sumT σ e (ts.map (Term.inst ps n)) ρ = sumT σ (fun u => (subBy ps u).val e) ts ρ := sumT_map _ _ fun t ht => t.val_inst (h t ht) e

/-! ## The cube -/

section
variable {f g : Coins F → F}
@[simp] theorem cube_nil (f : Coins F → F) (ρ : Coins F) : cube [] f ρ = f ρ := rfl
theorem cube_add (ks : List Name) (f g : Coins F → F) (ρ : Coins F) : cube ks (fun r => f r + g r) ρ = cube ks f ρ + cube ks g ρ := by
  induction ks generalizing ρ with
  | nil => rfl
  | cons k ks ih => simp only [cube, ih]; ring
theorem cube_mul (ks : List Name) (c : F) (f : Coins F → F) (ρ : Coins F) : cube ks (fun r => c * f r) ρ = c * cube ks f ρ := by
  induction ks generalizing ρ <;> simp_all [cube, mul_add]
theorem cube_neg (ks : List Name) (f : Coins F → F) (ρ : Coins F) : cube ks (fun r => -f r) ρ = -cube ks f ρ := by
  simpa using cube_mul ks (-1) f ρ
@[simp] theorem cube_zero (ks : List Name) (ρ : Coins F) : cube ks (fun _ => (0 : F)) ρ = 0 := by
  induction ks generalizing ρ <;> simp_all [cube]
theorem cube_append (ks ks' : List Name) (f : Coins F → F) (ρ : Coins F) : cube (ks ++ ks') f ρ = cube ks (cube ks' f) ρ := by
  induction ks generalizing ρ <;> simp_all [cube]
theorem cube_sum {ι : Type} (s : Finset ι) (ks : List Name) (f : ι → Coins F → F) (ρ : Coins F) :
    cube ks (fun r => ∑ i ∈ s, f i r) ρ = ∑ i ∈ s, cube ks (f i) ρ := by
  induction ks generalizing ρ <;> simp_all [cube, sum_add_distrib]
theorem cube_sumOver (ks : List Name) (vs : List Var) (f : Env → Coins F → F) (e : Env) (ρ : Coins F) :
    cube ks (fun r => sumOver vs (f · r) e) ρ = sumOver vs (fun e => cube ks (f e) ρ) e := by
  induction ks generalizing ρ <;> simp_all [cube, sumOver_add]
theorem cube_congr : ∀ (ks : List Name) (ρ : Coins F),
    (∀ r, (∀ k ∉ ks, r k = ρ k) → (∀ k ∈ ks, r k 0 = 0 ∨ r k 0 = 1) → f r = g r) → cube ks f ρ = cube ks g ρ
  | [], ρ, h => h ρ (fun _ _ => rfl) (by simp)
  | k :: ks, ρ, h => by
    have key (x : F) (hx : x = 0 ∨ x = 1) : cube ks f (update ρ k fun _ => x) = cube ks g (update ρ k fun _ => x) :=
      cube_congr ks _ fun r h1 h2 => h r
        (fun j hj => by rw [h1 j fun hb => hj (List.mem_cons_of_mem _ hb), update_of_ne fun hw => hj (by simp [hw])])
        fun j hj => by
          by_cases hjk : j ∈ ks
          · exact h2 j hjk
          · obtain rfl : j = k := by simpa [hjk] using hj
            rw [h1 j hjk]; simpa using hx
    simp only [cube, key 0 (.inl rfl), key 1 (.inr rfl)]
theorem cube_rel (P : Coins F → Coins F → Prop) (hP : ∀ a b k w, P a b → P (update a k w) (update b k w)) (h : ∀ a b, P a b → f a = g b)
    (ks : List Name) : ∀ a b, P a b → cube ks f a = cube ks g b := by
  induction ks with
  | nil => exact h
  | cons k ks ih => intro a b hab; simp only [cube, ih _ _ (hP _ _ k _ hab)]
theorem cube_ext (V : List Name) (hf : ∀ a b, (∀ k ∈ V, a k = b k) → f a = g b) :
    ∀ (ks : List Name) (a b), (∀ k ∈ V, k ∉ ks → a k = b k) → cube ks f a = cube ks g b
  | [], a, b, h => hf a b fun k hk => h k hk (by simp)
  | j :: ks, a, b, h => by
    have key (x : F) := cube_ext V hf ks (update a j fun _ => x) (update b j fun _ => x) fun k hk hk' => by
      by_cases hj : k = j
      · simp [hj]
      · simpa [hj] using h k hk (by simp [hj, hk'])
    simp only [cube, key]
theorem cube_update (f : Coins F → F) {k : Name} (w : ℕ → F) : ∀ (ks : List Name) (ρ : Coins F), k ∉ ks →
    cube ks f (update ρ k w) = cube ks (fun r => f (update r k w)) ρ
  | [], _, _ => rfl
  | j :: ks, ρ, h => by
    have hj : k ≠ j := fun h' => h (by simp [h'])
    simp only [cube, update_comm hj, cube_update f w ks _ fun h' => h (List.mem_cons_of_mem _ h')]
theorem cube_mul_left (ks : List Name) (g f : Coins F → F) (ρ : Coins F) (h : ∀ r, (∀ k ∉ ks, r k = ρ k) → g r = g ρ) :
    cube ks (fun r => g r * f r) ρ = g ρ * cube ks f ρ := by
  rw [← cube_mul]; exact cube_congr _ _ fun r hr _ => by rw [h r hr]
end

theorem cube_sumT_congr (ks : List Name) (ts : List Term) (h1 : ∀ i ∈ ids ts, σ i = σ' i) (h2 : ∀ k ∈ names ts, k ∉ ks → ρ k = ρ' k)
    (h3 : ∀ t ∈ ts, ∀ v ∈ t.free, e v = e' v) : cube ks (sumT σ e ts) ρ = cube ks (sumT σ' e' ts) ρ' :=
  cube_ext (names ts) (fun _ _ h => sumT_congr ts h1 h h3) ks _ _ h2
@[simp] theorem cube_sumT_nil (ks : List Name) : cube ks (sumT σ e []) ρ = 0 := cube_zero ks ρ
theorem cube_app (ks : List Name) (ts us : List Term) : cube ks (sumT σ e (ts ++ us)) ρ = cube ks (sumT σ e ts) ρ + cube ks (sumT σ e us) ρ := by
  rw [← cube_add]; congr 1; funext a; exact sumT_append _ _
theorem cube_cons (ks : List Name) (t : Term) (us : List Term) : cube ks (sumT σ e (t :: us)) ρ = cube ks (t.val σ · e) ρ + cube ks (sumT σ e us) ρ := by
  rw [← cube_add]; exact congrFun (congrArg _ (funext fun _ => sumT_cons _ _)) _
theorem cube_sumT_neg (ks : List Name) (ts : List Term) : cube ks (sumT σ e (ts.map Term.neg)) ρ = -cube ks (sumT σ e ts) ρ := by
  rw [← cube_neg]; congr 1; funext a; exact sumT_neg _
theorem cube_perm (ks : List Name) {ts us : List Term} (h : ts.Perm us) : cube ks (sumT σ e ts) ρ = cube ks (sumT σ e us) ρ := by
  congr 1; funext a; exact sumT_perm h
theorem cube_times {ks : List Name} {k : Name} (h : k ∉ ks) (i : ℕ) (c : ℤ) (ts : List Term) :
    cube ks (sumT σ e (ts.map (Term.times (coin k i) c))) ρ = c * ρ k 0 ^ i * cube ks (sumT σ e ts) ρ := by
  rw [← cube_mul]; exact cube_congr _ _ fun r hr _ => by rw [sumT_times, hr k h]
theorem cube_ones : ∀ {ks : List Name} (ρ : Coins F), ks.Nodup → cube ks (fun r => prodF σ r (ones ks) e) ρ = 1
  | [], _, _ => rfl
  | k :: ks, ρ, h => by
    have key (x : F) : cube ks (fun r => prodF σ r (ones (k :: ks)) e) (update ρ k fun _ => x) = x := by
      rw [cube_congr (g := fun r => x * prodF σ r (ones ks) e) _ _ fun r hr _ => by
        simp [ones, hr k (List.nodup_cons.1 h).1], cube_mul, cube_ones _ h.of_cons, mul_one]
    simp only [cube, key, zero_add]
theorem cube_leaf {ks : List Name} (h : ks.Nodup) (c : ℤ) (id : ℕ) (ps : List Var) :
    cube ks (fun r => Term.val σ r e ⟨c, [], leaf id ps :: ones ks⟩) ρ = c * σ id (ps.map e) := by
  simp only [Term.val_flat, prodF_cons, val_leaf, cube_mul, cube_ones ρ h, mul_one]
/-- Terms inside a term that has none of the pending coins. -/
theorem cube_inside (ks : List Name) (c : Term) (ts : List Term) (h : ∀ t ∈ ts, ∀ v ∈ c.vars, v ∉ t.bound) (hk : ∀ k ∈ names [c], k ∉ ks) :
    cube ks (sumT σ e (ts.map c.inside)) ρ = c.coef * sumOver c.bound (fun e => prodF σ ρ c.fs e * cube ks (sumT σ e ts) ρ) e := by
  rw [show sumT σ e (ts.map c.inside) = _ from funext fun r => sumT_inside c ts h, cube_mul,
    cube_sumOver ks c.bound fun e r => prodF σ r c.fs e * sumT σ e ts r]
  congr 2
  funext e
  exact cube_mul_left _ (prodF σ · c.fs e) _ _ fun r hr => prodF_coins _ fun k hk' => hr k (hk k (by simpa [names] using hk'))

theorem Ext.refl (now : ℕ) (ρ : Coins F) : Ext now ρ ρ := fun _ _ => rfl
theorem Ext.trans {ρ'' : Coins F} (h : Ext now ρ ρ') (h' : Ext now ρ' ρ'') : Ext now ρ ρ'' := fun k hk => (h' k hk).trans (h k hk)
theorem Ext.update (h : Ext now ρ ρ') {k : Name} (hk : now ≤ k.1) (w : ℕ → F) : Ext now ρ (update ρ' k w) :=
  fun j hj => by rw [update_of_ne fun h' => by subst h'; omega, h j hj]
/-- A claim that holds for all values of a coin still to come holds at a chosen one. -/
theorem holds_at {ks : List Name} {ts : List Term} (h : Claim.Holds σ ρ now ⟨ks, ts⟩) {k : Name}
    (hk : now ≤ k.1) (hp : k ∉ ks) (he : Ok e) (hρ : Ext now ρ ρ') (w : ℕ → F) : cube ks (fun r => sumT σ e ts (update r k w)) ρ' = 0 := by
  rw [← cube_update _ _ _ _ hp]; exact h e he _ (hρ.update hk w)
theorem holds_equal {f : Factor} {ts : List Term} : (equal f ts).Holds σ ρ now ↔
    ∀ e, Ok e → ∀ ρ', Ext now ρ ρ' → f.1.val σ ρ' (f.2.map (Aff.val e)) = sumT σ e ts ρ' := by
  simp only [Claim.Holds, pending_equal, cube_nil, sumT_equal, sub_eq_zero]
theorem holds_nil (ks : List Name) : Claim.Holds σ ρ now ⟨ks, []⟩ := fun _ _ _ _ => cube_sumT_nil ks
theorem holds_perm {ks : List Name} {ts us : List Term} (h : ts.Perm us) : Claim.Holds σ ρ now ⟨ks, ts⟩ ↔ Claim.Holds σ ρ now ⟨ks, us⟩ := by
  simp only [Claim.Holds, cube_perm ks h]

end KL
