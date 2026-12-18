-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeRead.lean: reads multiply, and sums over variables are runs. -/
import KL.TapeTerm
namespace KL.Tape
open Classical Finset
variable {Z : Type} [CommRing Z] {φ : Ex → Z} {S : Alg} {e : Env} {l : At}

def spot (l : List ℕ) : At := fun a => l.getD a 0
theorem shifted_cons (a i l) (b) : shifted a (spot (i :: l)) b = if b < a then 0 else if b = a then ↑i else shifted (a + 1) (spot l) b := by
  simp only [shifted_at, spot]; split_ifs <;> first | rfl | omega | rw [show b - a = b - (a + 1) + 1 by omega, List.getD_cons_succ] | simp [*]
theorem shifted_zero (x) : shifted 0 x = x := rfl
theorem place_get : ∀ l a, (place l a).get = shifted a (spot l)
  | [], _ => by ext; simp [place, shifted_at, spot]
  | i :: l, a => by ext b; rw [place, Ix.get_put, Ix.get, place_get l, shifted_cons]
theorem inside_nil (x : At) : (inside .nil x : Z) = if x = 0 then 1 else 0 := if_congr ⟨fun h => funext fun a => by have := h a; simp at this ⊢; omega, fun h a => by simp [h]⟩ rfl rfl
theorem unit_den (h : Hom S φ) (off o g) : Mono.den φ { unit with off } o g = g (off.get + o) := by simp [Mono.den, unit, h.one, lists, den]
theorem Ix.past {a} : ∀ {x : Ix}, x.width ≤ a → x.get a = 0
  | .nil, _ => rfl
  | .cons .., h => by rw [width, max_le_iff] at h; rw [get, if_neg (by omega), if_neg (by omega), past h.2]
theorem fold_max {α : Type} (f : α → ℕ) : ∀ (l : List α) w, w ≤ l.foldl (max · <| f ·) w ∧ ∀ x ∈ l, f x ≤ l.foldl (max · <| f ·) w
  | [], _ => ⟨le_rfl, nofun⟩
  | x :: l, w => have := fold_max f l (max w (f x)); ⟨(le_max_left ..).trans this.1, List.forall_mem_cons.2 ⟨(le_max_right ..).trans this.1, this.2⟩⟩
/-- Nothing lies on the axes from n on. -/
def Mono.Below (n : ℕ) (p : Mono) : Prop := ∀ a ≥ n, p.off.get a = 0 ∧ p.win.get a = 0 ∧ ∀ f ∈ p.fs, ¬f.has a
theorem Mono.below (p : Mono) {n} (h : p.width ≤ n) : p.Below n := fun a k => by
  have := fold_max (fun f : Fac => max f.lo.width f.hi.width) p.fs (max p.off.width p.win.width)
  unfold width at h
  exact ⟨Ix.past (by omega), Ix.past (by omega), fun f m => by have := this.2 f m; simp [Fac.has, Ix.past (x := f.lo) (a := a) (by omega), Ix.past (x := f.hi) (a := a) (by omega)]⟩
theorem reach_level {a} : ∀ {fs : List Fac} {r}, Reach (lists fs) r → (∀ f ∈ fs, ¬f.has a) → r a = 0
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons m k, h => by rw [Pi.add_apply, Fac.level (h _ (.head _)) _ m, reach_level k fun f m => h f (.tail _ m), add_zero]
theorem den_shift (n c g) : ∀ (fs : List Fac) o, den φ (lists (fs.map (·.shift n))) (c + shifted n o) g = den φ (lists fs) o (g <| c + shifted n ·)
  | [], _ => rfl
  | f :: fs, o => by
    have this (G) : weigh φ (f.shift n).body.all G = weigh φ f.body.all (G <| shifted n ·) := by
      unfold Fac.shift; split; · subst n; rfl
      simpa [weigh, Function.comp_def] using congrArg (fun l => (l.map fun q : At × Ex => φ q.2 * G q.1).sum) (f.body.all_shift n)
    refine (this _).trans (weigh_congr fun x _ => ?_)
    rw [add_assoc, ← map_add]; exact den_shift n c g fs _

def aims (e : Env) (args : List (Ix × Aff)) : At := (args.map fun q => (q.2.val e : ℤ) • q.1.get).sum
noncomputable def Read.val (φ : Ex → Z) (e : Env) (l : At) (r : Read) : Z := worth φ (l + aims e r.args) r.ps
structure Read.Ok (vs : List Var) (r : Read) : Prop where
  ps : ∀ p ∈ r.ps, p.Below r.width
  args : ∀ q ∈ r.args, q.2.vars ⊆ vs ∧ ∀ a ≥ r.width, q.1.get a = 0
theorem aims_axes (c : ℤ) {α : Type} (f : α → Aff) : ∀ (as : List α) k, aims e (as.mapIdx fun i a => (.one (i + k) c, f a)) = c • shifted k (spot (as.map fun a => (f a).val e))
  | [], _ => by ext; simp [aims, shifted_at, spot]
  | a :: as, k => by
    have := aims_axes c f as (k + 1)
    simp only [aims, List.mapIdx_cons, List.map_cons, List.sum_cons, Nat.add_assoc, Nat.add_comm 1] at this ⊢
    ext b; simp only [this, Pi.add_apply, Pi.smul_apply, shifted_cons, Ix.get_one, shifted_at (k + 1)]; split_ifs <;> first | omega | simp [mul_comm]
theorem axes_ok {c} {α : Type} {f : α → Aff} {as : List α} {vs n} (h : ∀ a ∈ as, (f a).vars ⊆ vs) (k : as.length ≤ n) : ∀ q ∈ as.mapIdx fun i a => (Ix.one i c, f a), q.2.vars ⊆ vs ∧ ∀ a ≥ n, q.1.get a = 0 := fun q m => by
  obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 m
  exact ⟨h _ (List.getElem_mem _), fun a _ => by rw [Ix.get_one, if_neg (by omega)]⟩
theorem Read.of_ok (ps) {as vs} (h : ∀ a ∈ as, Aff.vars a ⊆ vs) : (of ps as).Ok vs ∧ ∀ e, (of ps as).val φ e 0 = worth φ (spot (as.map (Aff.val e))) ps :=
  have := fold_max Mono.width ps as.length
  ⟨⟨fun p m => p.below (this.2 p m), axes_ok h this.1⟩, fun _ => congrArg (worth φ · ps) ((zero_add _).trans ((aims_axes 1 id as 0).trans (one_smul ..)))⟩
theorem Read.scalar_ok (h : Hom S φ) (x vs) : (scalar x).Ok vs ∧ ∀ e, (scalar x).val φ e 0 = φ x :=
  ⟨⟨by simp [scalar, Mono.Below, unit], nofun⟩, fun _ => by simp [val, scalar, worth, Mono.val, Mono.den, unit, h.one, lists, den, aims, inside_nil]⟩
theorem Read.mul_ok {a b : Read} {vs} (ha : a.Ok vs) (hb : b.Ok vs) : (b.mul S a).Ok vs where
  ps := List.forall_mem_flatMap.2 fun q m => List.forall_mem_map.2 fun p k x (le : a.width + b.width ≤ x) => by
    have u := ha.ps p k x (by omega); have v := hb.ps q m (x - a.width) (by omega)
    refine ⟨by simp [Ix.get_shift, shifted_at, u, v], by simp [Ix.get_shift, shifted_at, u, v], List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun f m => ?_, u.2.2⟩⟩
    have := v.2.2 f m
    unfold Fac.shift; split <;> simp_all [Fac.has, Ix.get_shift, shifted_at]
  args := List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => ⟨(hb.args q m).1, fun x (le : a.width + b.width ≤ x) => by simp [Ix.get_shift, shifted_at, (hb.args q m).2 (x - a.width) (by omega)]⟩,
    fun q m => ⟨(ha.args q m).1, fun x (le : a.width + b.width ≤ x) => (ha.args q m).2 x (by omega)⟩⟩
theorem Read.mul_val (h : Hom S φ) {a : Read} (b : Read) {vs} (ha : a.Ok vs) (hl : ∀ x ≥ a.width, l x = 0) : (b.mul S a).val φ e l = b.val φ e 0 * a.val φ e l := by
  have u : aims e (b.mul S a).args = shifted a.width (aims e b.args) + aims e a.args := by simp [mul, aims, map_list_sum, Function.comp_def, Ix.get_shift, -zsmul_eq_mul, -natCast_zsmul]
  have v : ∀ x ≥ a.width, (l + aims e a.args) x = 0 := fun x k => by
    rw [Pi.add_apply, hl x k, aims, Pi.list_sum_apply, List.map_map, List.sum_eq_zero (List.forall_mem_map.2 fun q m => by simp [(ha.args q m).2 x k]), add_zero]
  rw [val, u, val, val, zero_add, add_left_comm]
  generalize l + _ = y, aims e b.args = z at v
  rw [mul, worth, worth, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_map_mul_right]
  refine congrArg _ (List.map_congr_left fun q _ => ?_)
  rw [Function.comp, List.map_map, worth, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun p m => ?_)
  have w := ha.ps p m
  have deep s x y : φ (deeper S s x y).1 * φ (deeper S s x y).2 = φ s * φ x * φ y := by unfold deeper; split <;> simp only [h.prod]; ring
  simp only [Function.comp, Mono.val, Mono.den, deep, h.prod, Ix.add_get, Ix.get_shift, one_smul]
  rw [lists, List.map_append, den_append, show _ + -(_ + y) = p.off.get + -y + shifted a.width (q.off.get + -z) by rw [map_add, map_neg]; abel]
  refine (congrArg _ ((den_shift ..).trans ((den_congr (g' := fun x => den φ (lists p.fs) (p.off.get + -y) (inside p.win) * inside q.win x) fun r _ => ?_).trans (den_mul ..)))).trans (by ring)
  generalize _ + r = s
  rw [mul_comm, ← den_mul]
  refine den_congr fun r k => ?_
  have z x (le : a.width ≤ x) : (p.off.get + -y + shifted a.width s + r) x = s (x - a.width) ∧ (p.off.get + -y + r) x = 0 := by simp [shifted_at, le, v x le, w x le, reach_level k (w x le).2.2]
  rw [inside, inside, inside, ite_zero_mul_ite_zero, one_mul]
  refine if_congr ⟨fun f => ⟨fun x => ?_, fun x => ?_⟩, fun f x => ?_⟩ rfl rfl
  · have := f (a.width + x); rw [(z _ (by omega)).1] at this; simpa [Ix.get_shift, shifted_at, w (a.width + x) (by omega)] using this
  · by_cases c : a.width ≤ x; · rw [(z x c).2, (w x c).2.1]; simp
    simpa [Ix.get_shift, shifted_at, c] using f x
  · by_cases c : a.width ≤ x; · rw [(z x c).1]; simpa [Ix.get_shift, shifted_at, c, w x c] using f.1 _
    simpa [Ix.get_shift, shifted_at, c] using f.2 x
theorem Read.close_val (h : Hom S φ) {r : Read} {vs} (hr : r.Ok vs) (hn : vs.Nodup) (e) : worth φ l (r.close S vs) = sumOver vs (r.val φ · l) e := by
  have along (f : Aff → ℕ) (args : List (Ix × Aff)) (d : Ix) : (args.foldl (fun d q => d.add (-f q.2) q.1) d).get = d.get - (args.map fun q => (f q.2 : ℤ) • q.1.get).sum := by
    induction args generalizing d <;> simp [*, Ix.add_get, -zsmul_eq_mul, -natCast_zsmul]; abel
  have runs (dir : Var → Ix) (p : Mono) (g) {us : List Var} (n : us.Nodup) (o e) : ((us.map fun v => Body.run (v.top + 1) (dir v)).foldr (fun b q => q.times S b) p).den φ o g =
      sumOver us (fun e => p.den φ (o + ∑ v ∈ us.toFinset, (e v : ℤ) • (dir v).get) g) e := by
    induction us generalizing o e with
    | nil => simp
    | cons v us ih =>
      rw [List.nodup_cons] at n
      rw [List.map_cons, List.foldr_cons, Mono.den_times h, weigh_run h]
      exact sum_congr rfl fun i _ => (ih n.2 ..).trans (sumOver_ext _ _ fun e' k => by rw [List.toFinset_cons, sum_insert (by simpa using n.1), k v n.1, Function.update_self, add_assoc])
  have win (bs : List Body) (p : Mono) : (bs.foldr (fun b q => q.times S b) p).win = p.win := by induction bs <;> simp [*]
  simp only [val, worth, ← Run.sumOver_list, close, List.map_map, Function.comp_def, Mono.val, win, runs _ _ _ hn _ e, Mono.den_off, along]
  congr! 6 with p e
  have := hr.args
  simp only [fun v => along (·.weight v), Ix.get_nil, zero_sub, smul_neg, sum_neg_distrib, one_smul, add_assoc, aims, ← neg_add]
  generalize r.args = args at this
  congr 2
  induction args with
  | nil => simp
  | cons q args ih =>
    simp only [List.map_cons, List.sum_cons, ← ih fun x m => this x (.tail _ m), smul_add, sum_add_distrib, q.2.val_weight e vs.toFinset fun v m => List.mem_toFinset.2 ((this q (.head _)).1 m)]
    push_cast; simp only [add_smul, sum_smul, smul_smul, mul_comm]; abel

theorem weigh_grid (he : Ok e) (G : At → Z) : ∀ (as : List Aff) (f) (k) (X : At), (∀ i < as.length, X (k + i) = spot (as.map (Aff.val e)) i) →
    weigh φ (grid f as k) (fun y => if ∀ b ≥ k, y b = X b then 1 else 0) = let q := f (as.map (Aff.val e)); φ q.2 * if ∀ b ≥ k + as.length, q.1.get b = X b then 1 else 0
  | [], _, _, _, _ => by simp [grid]
  | a :: as, f, k, X, h => by
    have h0 : X k = a.val e := h 0 (by simp)
    have (L : List ℕ) : weigh φ (L.flatMap fun i => (grid (f <| i :: ·) as (k + 1)).map fun e => (.put k i e.1, e.2)) (fun y => if ∀ b ≥ k, y b = X b then 1 else 0) =
        L.count (a.val e) * weigh φ (grid (f <| a.val e :: ·) as (k + 1)) fun y => if ∀ b ≥ k + 1, y b = X b then 1 else 0 := by
      induction L with
      | nil => simp
      | cons i L ih =>
        have u (y : Ix) : (∀ b ≥ k, (Ix.put k i y).get b = X b) ↔ i = a.val e ∧ ∀ b ≥ k + 1, y.get b = X b := by
          simp only [Ix.get_put, Ix.get]
          exact ⟨fun u => ⟨by simpa [h0] using u k le_rfl, fun b c => by have := u b (by omega); rwa [if_neg (by omega), if_neg (by omega)] at this⟩,
            fun u b c => by rw [if_neg (by omega)]; split; exacts [by simp [*], u.2 b (by omega)]⟩
        rw [List.flatMap_cons, weigh_append, ih, weigh_map (.put k i), List.count_cons]
        simp only [u]; by_cases c : i = a.val e <;> simp [weigh, c, add_mul, add_comm]
    have l1 := a.val_le he; have l2 := a.c_le e
    rw [grid, this, List.count_eq_one_of_mem List.nodup_range' (List.mem_range'_1.2 (by omega)), weigh_grid he G as _ _ _ fun i c => by rw [add_right_comm]; exact h (i + 1) (by simpa)]
    simp [add_assoc, add_comm 1]
theorem worth_grid (h : Hom S φ) (he : Ok e) (as f) {X : At} (k : ∀ i < as.length, X i = spot (as.map (Aff.val e)) i) :
    worth φ X [unit.times S (.list (grid f as 0))] = let q := f (as.map (Aff.val e)); φ q.2 * if ∀ b ≥ as.length, q.1.get b = X b then 1 else 0 := by
  have := weigh_grid (φ := φ) he 0 as f 0 X (by simpa)
  simp only [zero_add] at this
  simp only [worth, List.map_singleton, List.sum_singleton, Mono.val, Mono.den_times h, Mono.times_win, ← this]
  exact weigh_congr fun x _ => (unit_den h ..).trans ((inside_nil _).trans (if_congr (by simp [funext_iff, neg_add_eq_zero, eq_comm]) rfl rfl))

theorem digits_win (w n b p) : (digits S w n b p).win = p.win := by induction n generalizing b <;> simp [digits, *]
def bitWeight (φ : Ex → Z) (x i : ℕ) (w : Option (Ex × Ex)) : Z := w.elim 1 fun q => if x / 2 ^ i % 2 = 1 then φ q.2 else φ q.1
theorem den_digits (h : Hom S φ) (w) {p : Mono} {o g c} (hp : ∀ u : ℤ, p.den φ (o - u • (Ix.one 0).get) g = if u = 0 then c else 0) (x : ℕ) : ∀ n b,
    (∀ u : ℤ, ¬2 ^ b ∣ u → (digits S w n b p).den φ (o - u • (Ix.one 0).get) g = 0) ∧
    (x < 2 ^ (b + n) → (digits S w n b p).den φ (o - ((2 ^ b * (x / 2 ^ b) : ℕ) : ℤ) • (Ix.one 0).get) g = c * ∏ i ∈ Ico b (b + n), bitWeight φ x i (w i))
  | 0, b => ⟨fun u k => (hp u).trans (if_neg (by rintro rfl; simp at k)), fun k => (hp _).trans (by simp [Nat.div_eq_of_lt (show x < 2 ^ b from k)])⟩
  | n + 1, b => by
    obtain ⟨ih, ih'⟩ := den_digits h w hp x n (b + 1)
    have step (u : ℤ) : (digits S w (n + 1) b p).den φ (o - u • (Ix.one 0).get) g = (w b).elim 1 (φ ·.1) * (digits S w n (b + 1) p).den φ (o - u • (Ix.one 0).get) g +
        (w b).elim 1 (φ ·.2) * (digits S w n (b + 1) p).den φ (o - (u - 2 ^ b) • (Ix.one 0).get) g := by
      have : o - u • (Ix.one 0).get + (Ix.one 0 (2 ^ b)).get = o - (u - 2 ^ b) • (Ix.one 0).get := by ext; simp; split <;> ring
      rw [digits, Mono.den_times h, ← this]; cases w b
      · simp only [weigh_run h]; simp [sum_range_succ]
      · simp [Body.all]
    have up {u : ℤ} : 2 ^ (b + 1) ∣ u → 2 ^ b ∣ u := (pow_dvd_pow _ (by omega)).trans
    refine ⟨fun u k => by rw [step, ih _ (mt up k), ih _ (mt up (by simpa))]; simp, fun k => ?_⟩
    rw [add_right_comm] at ih'
    replace ih' := ih' k
    have odd (t : ℤ) (s : ℤ) (k : s = 1 ∨ s = -1) : ¬2 ^ (b + 1) ∣ 2 ^ b * (2 * t + s) := by rw [pow_succ, mul_dvd_mul_iff_left (by positivity)]; omega
    rw [step, prod_eq_prod_Ico_succ_bot (by omega), mul_left_comm, ← add_assoc, ← ih', pow_succ 2 b, ← Nat.div_div_eq_div_mul, bitWeight]
    generalize x / 2 ^ b = y
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' y
    · rw [ih (_ - _) (by convert odd t _ (.inr rfl) using 2; push_cast; ring)]; simp [mul_assoc]
    · rw [ih _ (by exact_mod_cast odd t _ (.inl rfl)), show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega]
      simp only [if_true, mul_zero, zero_add]; congr 4; push_cast; ring
theorem worth_digits (h : Hom S φ) (w n) (m : List ℕ) {x : ℕ} (k : x < 2 ^ n) (xs) : (digits S w n 0 { unit with off := place m 1 }).val φ (spot (x :: xs)) =
    (if spot m = spot xs then 1 else 0) * ∏ i ∈ range n, bitWeight φ x i (w i) := by
  have := (den_digits h w (p := { unit with off := place m 1 }) (o := -shifted 1 (spot xs)) (g := inside .nil) (c := if spot m = spot xs then 1 else 0) (fun u => by
    rw [unit_den h, inside_nil, ← ite_and, place_get]
    refine if_congr ⟨fun f => ⟨by simpa [shifted_at] using congrFun f 0, funext fun a => by simpa [shifted_at, add_neg_eq_zero] using congrFun f (a + 1)⟩, fun f => by simp [f]⟩ rfl rfl) x n 0).2 (by simpa)
  rw [Mono.val, digits_win, range_eq_Ico]
  rw [zero_add] at this
  exact (congrArg (Mono.den φ _ · _) (by ext a; cases a <;> simp [shifted_at, spot])).trans this
end KL.Tape
