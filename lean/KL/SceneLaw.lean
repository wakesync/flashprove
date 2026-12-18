-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SceneLaw.lean: the laws that pass the check are true. -/
import KL.SceneOk
set_option linter.unusedSectionVars false
namespace KL.Even
open Finset Function
variable {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {e : Env} {G : Guide} {b : ℕ → ℤ}

theorem Form.bounds (hb : ∀ k, b k = 0 ∨ b k = 1) (f : Form) : f.lo ≤ f.val b ∧ f.val b ≤ f.hi := by
  obtain ⟨c, l⟩ := f
  simp only [lo, hi, val, add_le_add_iff_left]
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons]; rcases hb q.1 with h | h <;> rw [h] <;> omega
theorem Form.val_set (j) (f : Form) : (f.set j (b j)).val b = f.val b := by
  obtain ⟨c, l⟩ := f
  simp only [set, val, add_assoc, add_right_inj]
  induction l with
  | nil => simp
  | cons q l ih => by_cases h : q.1 = j <;> simp [h, ← ih] <;> ring
theorem nonneg_ok (hb : ∀ k, b k = 0 ∨ b k = 1) : ∀ n known (f g : Form), nonneg n known f g → (∀ q ∈ known, q.1.val b * q.2.val b = 0) → 0 ≤ f.val b * g.val b
  | 0, _, _, _, h, _ => by cases h
  | n + 1, known, f, g, h, k => by
    have x := f.bounds hb; have y := g.bounds hb
    simp only [nonneg, decide_eq_true_eq, List.any_eq_true, Option.any_eq_true, List.all_eq_true] at h
    rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨q, m, h⟩ | ⟨j, -, h⟩
    · exact mul_nonneg (by omega) (by omega)
    · rw [show f.val b = 0 by omega, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · rw [show g.val b = 0 by omega, mul_zero]
    · have : |f.val b - g.val b| ≤ 1 := by simpa [Form.val, h] using h'
      rw [abs_le] at this
      rcases le_total 0 (f.val b + g.val b) with c | c
      exacts [mul_nonneg (by omega) (by omega), mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]
    · have := q.1.bounds hb; have := q.2.bounds hb; have := mul_eq_zero.1 (k q m)
      simp only [Form.never, decide_eq_true_eq] at h; omega
    · rw [← f.val_set j, ← g.val_set j]
      refine nonneg_ok hb n _ _ _ (h (b j) (by have := hb j; simp; omega)) fun q m => ?_
      obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
      simpa only [Form.val_set] using k q m'
theorem lowest_le (hb : ∀ k, b k = 0 ∨ b k = 1) (l : List (Form × Form)) : (l.map lowest).sum ≤ (l.map fun q => q.1.val b * q.2.val b).sum := List.sum_le_sum fun q _ => by
  have x := q.1.bounds hb; have y := q.2.bounds hb
  simp only [lowest, min_le_iff]
  rcases le_total 0 (q.2.val b) with c | c
  · left; rcases le_total 0 q.1.lo with d | d; exacts [.inl (by nlinarith), .inr (by nlinarith)]
  · right; rcases le_total 0 q.1.hi with d | d; exacts [.inl (by nlinarith), .inr (by nlinarith)]
theorem nonnegBy_ok (hb : ∀ k, b k = 0 ∨ b k = 1) : ∀ n known zero (f g : Form), nonnegBy n known zero f g → (∀ q ∈ known, q.1.val b * q.2.val b = 0) → (zero.map fun q => q.1.val b * q.2.val b).sum = 0 → 0 ≤ f.val b * g.val b
  | 0, _, _, _, _, h, _, _ => by cases h
  | n + 1, known, zero, f, g, h, k, z => by
    simp only [nonnegBy, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true] at h
    rcases h with (h | h) | ⟨j, -, h⟩; exacts [nonneg_ok hb _ _ _ _ h k, absurd (h.trans_le (lowest_le hb _)) z.not_gt, by
      simpa only [Form.val_set] using nonnegBy_ok hb n _ _ _ _ (h (b j) (by have := hb j; simp; omega)) (by simpa only [List.forall_mem_map, Form.val_set] using k) (by simpa [comp_def, Form.val_set] using z)]
theorem nonnegs_ok (hb : ∀ k, b k = 0 ∨ b k = 1) (n known l) (h : nonnegs n known l) (k : ∀ q ∈ known, q.1.val b * q.2.val b = 0) : 0 ≤ (l.map fun q => q.1.val b * q.2.val b).sum := by
  fun_induction nonnegs n known l
  · simpa using nonneg_ok hb _ _ _ _ h k
  · cases h
  rename_i ih' ih
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with (h | ⟨q, m, h⟩) | h
  · exact h.trans (lowest_le hb _)
  · have := q.1.bounds hb; have := q.2.bounds hb; have := mul_eq_zero.1 (k q m)
    simp only [Form.never, decide_eq_true_eq] at h; omega
  split at h
  · rename_i g c
    have c' := List.find?_some c
    obtain ⟨a, -, n, pos⟩ := of_decide_eq_true c'
    have zero := (mul_eq_zero.1 (k g (List.mem_of_find?_eq_some c))).resolve_left (by have := g.1.bounds hb; simp only [Form.never, decide_eq_true_eq] at n; omega)
    rw [Form.val, a, zero_add] at zero
    have off (f : Form) : (g.2.off f).val b = f.val b := by
      obtain ⟨c, l⟩ := f
      simp only [Form.off, Form.val, add_right_inj]
      induction l with
      | nil => rfl
      | cons x l ih =>
        cases y : g.2.has x.1 <;> simp [y, ih]
        obtain ⟨z, m, e⟩ := List.any_eq_true.1 y
        have := List.all_zero_of_le_zero_le_of_sum_eq_zero (List.forall_mem_map.2 fun x m => mul_nonneg (pos x m).le (by have := hb x.1; omega)) zero (List.mem_map_of_mem m)
        exact .inr (of_decide_eq_true e ▸ (mul_eq_zero.1 this).resolve_left (pos z m).ne')
    simpa [comp_def, off] using ih' g h (by simpa only [List.forall_mem_map, Prod.map_fst, Prod.map_snd, off] using k)
  simp only [Option.any_eq_true, List.all_eq_true] at h
  obtain ⟨j, -, h⟩ := h
  simpa [comp_def, Form.val_set] using ih j (b j) (h (b j) (by have := hb j; simp; omega)) (by simpa only [List.forall_mem_map, Form.val_set] using k)

theorem sumOver_int (h : Env → ℤ) {M : ℤ} (hM : ∀ x, Ok x → 0 ≤ h x ∧ h x ≤ M) : ∀ (vs : List Var) (e : Env), Ok e →
    sumOver vs (fun x => (h x : ZMod p)) e = (sumOver vs h e : ℤ) ∧ h e ≤ sumOver vs h e ∧ sumOver vs h e ≤ volume (tops vs) * M
  | [], e, he => by simpa [sumOver, volume, tops] using (hM e he).2
  | v :: vs, e, he => by
    have ih (i) (hi : i ∈ range (v.top + 1)) := sumOver_int h hM vs _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))
    refine ⟨by simp only [sumOver_cons, Int.cast_sum]; exact sum_congr rfl fun i hi => (ih i hi).1, ?_, ?_⟩
    · have := single_le_sum (fun i hi => (hM _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))).1.trans (ih i hi).2.1) (mem_range.2 (he.lt v))
      exact le_trans (by simpa using (ih _ (mem_range.2 (he.lt v))).2.1) this
    · simpa [volume, tops, mul_assoc, sumOver_cons] using sum_le_card_nsmul _ _ _ fun i hi => (ih i hi).2.2

def Spot.bit (s : Spot) (σ : Leaves (ZMod p)) (e : Env) (k : ℕ) : ℤ := if prodF σ 0 [s.at (num k)] e = 1 then 1 else 0
def Spot.on (s : Spot) (σ : Leaves (ZMod p)) (e : Env) : ℤ := if prodF σ 0 s.live e = 1 then 1 else 0
def Spot.Bits (s : Spot) (σ : Leaves (ZMod p)) : Prop := ∀ e, Ok e → prodF σ 0 s.live e = s.on σ e ∧ ∀ k ≤ s.plane.top, prodF σ 0 [s.at (num k)] e = s.bit σ e k
variable {s : Spot} {S : Scene}
theorem Spot.form_val (h : s.Bits σ) (he : Ok e) : ∀ ts f, s.form ts = some f → sumT σ e ts 0 = f.val (s.bit σ e)
  | [], _, c => by cases c; simp [Form.val]
  | t :: ts, _, c => by
    obtain ⟨f, a, c⟩ := Option.bind_eq_some_iff.1 c
    rw [sumT_cons, form_val h he ts f a]
    dsimp only at c
    split_ifs at c with x y <;> cases c
    · simp [Form.val, Term.val, x, add_assoc]
    · rw [Term.val, y.1, sumOver, y.2.1, (h e he).2 _ y.2.2, ← y.2.1]; simp [Form.val, add_left_comm]
theorem Spot.strip_val (h : s.Bits σ) (he : Ok e) {ts us} (c : s.strip ts = some us) : sumT σ e ts 0 = s.on σ e * sumT σ e us 0 := by
  have := mapM_rel c; clear c
  induction this with
  | nil => simp
  | cons a _ ih =>
    split_ifs at a with x; cases a
    rw [sumT_cons, sumT_cons, ih, mul_add, ← (h e he).1, val_perm (.refl _) x.2, Term.val, Term.val, x.1, sumOver, sumOver, mul_left_comm, ← prodF_append]
theorem Scene.linear_val (hS : S.Good σ 0) (h : s.Bits σ) (he : Ok e) {f a} (c : S.linear G p s f = some a) : f.1.val σ 0 (f.2.map (Aff.val e)) = a.val (s.bit σ e) := by
  rw [← Spot.form_val h he _ _ c, collect_val, sumT_tidy]
  simpa using (grow_val (G := G) hS.defs (cond := none) ⟨he, by simp⟩ 400 [one f] []).symm
theorem Scene.entry_ok (hS : S.Good σ 0) (h : s.Bits σ) {total goal ps known zero l} (c : S.entry G p s total goal ps known zero = some l) (hk : ∀ e, Ok e → s.on σ e = 1 → ∀ q ∈ known, q.1.val (s.bit σ e) * q.2.val (s.bit σ e) = 0)
    (hz : ∀ e, Ok e → s.on σ e = 1 → (zero.map fun q => q.1.val (s.bit σ e) * q.2.val (s.bit σ e)).sum = 0) (x) (hx : Ok x) :
    (s.on σ x = 1 → (l.map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum = 0) ∧ sumT σ (fun v => (subBy ps v).val x) goal 0 = 0 := by
  simp only [entry, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at c
  obtain ⟨t, ⟨u, h1, h2⟩, q, h3, ⟨us, h5, h4⟩, c0, c1, c2, c3, c4⟩ := c
  generalize t.terms.headD _ = w at c1 c2 c3
  have bits (x k) : s.bit σ x k = 0 ∨ s.bit σ x k = 1 := by unfold Spot.bit; split_ifs <;> simp
  have val (x) (hx : Ok x) : sumT σ x q.terms 0 = (s.on σ x * (l.map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum : ℤ) := by
    rw [s.strip_val h hx h5, Int.cast_mul]; congr 1
    have := mapM_rel h4; clear * - this hS h hx
    induction this with
    | nil => simp
    | cons a _ ih =>
      split at a; swap; · cases a
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at a
      obtain ⟨_, ha, _, hb, rfl⟩ := a
      simp [ih, linear_val hS h hx ha, linear_val hS h hx hb]
  have box (x) (hx : Ok x) (o : s.on σ x = 1) : 0 ≤ (l.map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum ∧ (l.map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum ≤ (l.map fun x => x.1.size * x.2.size).sum := ⟨if z : zero ≠ [] then List.sum_nonneg (List.forall_mem_map.2 fun q m => nonnegBy_ok (bits x) _ _ _ _ _ ((if_pos z).mp c4 q m) (hk x hx o) (hz x hx o)) else
    nonnegs_ok (bits x) _ _ _ ((if_neg z).mp c4) (List.forall_mem_map.2 fun q m => by have := hk x hx o q (List.mem_of_mem_filter m); split_ifs; exacts [(mul_comm ..).trans this, this]), List.sum_le_sum fun ⟨a, b⟩ _ => (le_abs_self _).trans (by
    have y := a.bounds (bits x); have z := b.bounds (bits x)
    rw [abs_mul]; unfold Form.size; dsimp only
    exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by omega))⟩
  replace box (x) (hx : Ok x) : 0 ≤ s.on σ x * (l.map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum ∧ s.on σ x * (l.map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum ≤ (l.map fun x => x.1.size * x.2.size).sum := by
    by_cases o : s.on σ x = 1; · simpa only [o, one_mul] using box x hx o
    rw [show s.on σ x = 0 by unfold Spot.on at *; omega, zero_mul]
    exact ⟨le_rfl, List.sum_nonneg (List.forall_mem_map.2 fun q _ => by have := q.1.bounds (bits x); have := q.2.bounds (bits x); unfold Form.size; exact mul_nonneg (by omega) (by omega))⟩
  obtain ⟨y, z, v⟩ := sumOver_int (p := p) _ box w.bound x hx
  have := (taken_nil hS.hyps h1).inst h2 x ⟨hx, by simp [c0]⟩
  rw [Nil, c1, sumT_inside _ _ (by simp [Term.vars]), mul_eq_zero, or_iff_right (cast_ne c2)] at this
  rw [sumOver_congr _ hx fun u hu _ => by rw [prodF_nil, one_mul, val u hu], y, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt ((box x hx).1.trans z) (v.trans_lt c3) this
  have zero := le_antisymm (this ▸ z) (box x hx).1
  exact ⟨fun o => by simpa only [o, one_mul] using zero, by rw [← (Eqn.sub_at (σ := σ) (i := 0) (Option.ite_none_right_eq_some.1 h3).2 x).2.2, val x hx, zero, Int.cast_zero]⟩
theorem at_own (r : Var) : (fun v => (subBy [(r, num (e r))] v).val e) = e := funext fun v => by unfold subBy; rw [List.lookup_cons]; split <;> simp_all
theorem Scene.binary_ok (hS : S.Good σ 0) (h : s.Bits σ) {goal known} (c : S.binary G p s goal known) (he : Ok e) (hk : s.on σ e = 1 → ∀ q ∈ known, q.1.val (s.bit σ e) * q.2.val (s.bit σ e) = 0) : sumT σ e goal 0 = 0 := by
  unfold binary at c; split at c; swap; · cases c
  rename_i r _ _
  obtain ⟨q, a, c⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 c _ (List.mem_range.2 (he.lt r)))
  rw [← at_own (e := e) r, ← (Eqn.sub_at (σ := σ) (i := 0) (Option.ite_none_right_eq_some.1 a).2 e).2.2]
  split at c; swap; · cases c
  rw [s.strip_val h he ‹s.strip q.terms = _›]
  by_cases o : s.on σ e = 1; swap; · rw [show s.on σ e = 0 by unfold Spot.on at *; omega]; simp
  simp only [decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨rfl, rfl, x, b, c⟩ := c
  have := nonneg_ok (fun k => by unfold Spot.bit; split_ifs <;> simp) _ _ _ _ c (hk o)
  rw [show Form.val (s.bit σ e) (1 - x.1, _) = 1 - x.val (s.bit σ e) by simp [Form.val, comp_def, List.sum_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]] at this
  rcases show x.val (s.bit σ e) = 0 ∨ x.val (s.bit σ e) = 1 by by_contra! n; rcases lt_or_gt_of_ne n.1 with l | l <;> [skip; have := lt_of_le_of_ne l n.2.symm] <;> nlinarith with v | v <;> simp [*, linear_val hS h he b]
theorem Scene.entries_ok (hS : S.Good σ 0) (h : s.Bits σ) {total goal r sums} : ∀ ks known, S.entries G p s total goal r sums ks known = [] →
    (∀ e, Ok e → s.on σ e = 1 → ∀ q ∈ known, q.1.val (s.bit σ e) * q.2.val (s.bit σ e) = 0) → ∀ e, Ok e → (e r ∈ ks → sumT σ e goal 0 = 0) ∧ ∀ c ∈ sums, sumT σ e c.terms 0 = 0
  | [], _, c, hk => fun e he => ⟨nofun, fun x m => by
    obtain ⟨k, a, rfl⟩ := List.getElem_of_mem m
    refine (of_decide_eq_true (need_nil.1 (List.flatMap_eq_nil_iff.1 c (sums[k], k) (by simp [List.mem_zipIdx_iff_getElem?, a])))).elim (fun b => ?_) (binary_ok hS h · he (hk e he))
    obtain ⟨l, b⟩ := Option.isSome_iff_exists.1 b
    simpa [subBy] using (entry_ok hS h b hk (fun _ _ _ => rfl) e he).2⟩
  | k :: ks, known, c, hk => fun e he => by
    unfold entries at c
    split at c
    swap; · cases c
    rename_i q u
    have one (x) (hx : Ok x) : (s.on σ x = 1 → ([q].map fun q => q.1.val (s.bit σ x) * q.2.val (s.bit σ x)).sum = 0) ∧ sumT σ (fun v => (subBy [(r, num k)] v).val x) goal 0 = 0 := by
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff, Option.bind_eq_some_iff] at u
      rcases u with u | ⟨-, z, ⟨_, -, a⟩, u⟩
      exacts [entry_ok hS h u hk (fun _ _ _ => rfl) x hx, entry_ok hS h u hk (fun y hy => (entry_ok hS h a hk (fun _ _ _ => rfl) y hy).1) x hx]
    refine (entries_ok hS h ks _ c (fun x hx o => List.forall_mem_cons.2 ⟨by simpa only [List.map_singleton, List.sum_singleton] using (one x hx).1 o, hk x hx o⟩) e he).imp_left fun a m => (List.mem_cons.1 m).elim (fun m => ?_) a
    have := (one e he).2
    rwa [← m, at_own] at this
theorem lawFaults_ok {pub D L r how} (hp : Pub σ pub) (hD : Defs.Hold σ 0 D) (c : lawFaults G p pub D L r how = []) {Gr : Ground p} (h : L.needs.Holds Gr σ 0 0) : L.gives.Holds Gr σ 0 0 := by
  have hS := scene_good (G := G) (hyps := (said pub L.needs).toArray) (said_true hp h) hD (laid := []) (named := []) nofun nofun r
  simp only [lawFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.flatMap_eq_nil_iff, Props.names] at c
  refine ⟨fun x m e he ρ _ => ?_, by simp [c.1.1]⟩
  rw [(c.1.2.1 x m).1, cube, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [(c.1.2.1 x m).2]) fun _ _ _ _ => rfl]
  replace c := c.2; replace m := List.mem_append_right (how.elim [] (·.1.first)) m
  split at c; swap
  · replace c := List.flatMap_eq_nil_iff.1 c x m
    split_ifs at c with k z d
    · obtain ⟨n, a, b⟩ := byValues_at hp k he; rw [b, cast_eq (by simpa using a)]
    · exact Scene.zero_ok hS z e ⟨he, by simp⟩
    · refine (Eqn.opened_iff (G := G) (q := ⟨none, [], x.terms⟩) (P := Nil) hS.defs).1 (fun e he => ?_) e ⟨he, by simp⟩
      rw [parAll_eq, List.all_map] at d
      obtain ⟨u, a, b⟩ := Option.any_eq_true _ _ |>.1 (List.all_eq_true.1 d _ (List.mem_range.2 (he.1.lt _)))
      have s := Eqn.sub_at (σ := σ) (i := 0) a e; rw [at_own] at s
      have := (Eqn.opened_iff (G := G) (q := u) (P := Nil) hS.defs).1 (fun e he => by obtain ⟨n, a, b⟩ := byDeep_at hp b he.1; rw [Nil, b, cast_eq (by simpa using a)]) e ⟨he.1, s.1.2 he.2⟩
      rwa [Nil, s.2.2] at this
    · exact absurd c z
  rename_i s total v y sums all
  simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  rw [all] at m
  refine List.forall_mem_cons (p := fun c : Claim => sumT σ e c.terms 0 = 0).2 ((Scene.entries_ok hS (fun x hx => ⟨?_, fun k hk => ?_⟩) _ _ c.2 (by simp) e he).imp_left (· (List.mem_range.2 (he.lt v)))) x m
  · have l := c.1.2; split_ifs at l with z; · simp [Spot.on, z]
    obtain ⟨n, a, b, d⟩ := Scene.ranged_ok hS l _ ⟨hx, by simp⟩
    rw [Spot.on, show prodF σ 0 s.live x = n by simpa using d]
    rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
  obtain ⟨n, a, b, d⟩ := Scene.ranged_ok hS c.1.1.2 _ ⟨hx.update hk, by simp⟩
  have f : s.plane ∉ s.a.vars ∧ s.plane ∉ s.b.vars ∧ s.plane ∉ s.row.vars ∧ s.plane ∉ s.lane.vars := by simpa [varsOf, Spot.at, Aff.add, num, Aff.vars] using c.1.1.1
  have : prodF σ 0 [s.at (num k)] x = n := by simpa [Spot.at, Aff.val_update, f] using d
  rw [Spot.bit, this]
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
end KL.Even
