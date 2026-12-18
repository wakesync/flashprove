-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SceneOk.lean: what a scene finds is true. -/
import KL.Scene
import KL.RulesKit
set_option linter.unusedSectionVars false
namespace KL.Even
open Finset Function
variable {p : ℕ} [IsDomain (ZMod p)] {σ : Leaves (ZMod p)} {e : Env} {i : ℕ} {G : Guide}

@[simp] theorem need_nil {c why} : need c why = [] ↔ c = true := by unfold need; split_ifs <;> simp [*]
@[simp] theorem parAll_eq {α β : Type} (f : α → β) (l : List α) : parAll f l = l.map f := by simp [parAll, comp_def, Task.spawn]
@[simp] theorem parIdx_eq {α β : Type} (f : ℕ → α → β) (l : List α) : parIdx f l = l.mapIdx f := by simp [parIdx, List.mapIdx_eq_zipIdx_map]
theorem forall_foldl {α β : Type} {P : β → Prop} {f : β → α → β} : ∀ (l : List α) {b}, P b → (∀ b, ∀ a ∈ l, P b → P (f b a)) → P (l.foldl f b)
  | [], _, h, _ => h
  | a :: l, b, h, k => forall_foldl l (k b a (by simp) h) fun b x m => k b x (by simp [m])
def Within (lo hi : ℤ) (_ : List ℕ) (x : ZMod p) : Prop := ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ x = n
def Nil (_ : List ℕ) (x : ZMod p) : Prop := x = 0
theorem within_zero : Within (p := p) 0 0 = Nil := by
  ext l x; exact ⟨fun ⟨n, a, b, c⟩ => by rw [Nil, c, le_antisymm b a]; simp, fun h => ⟨0, le_rfl, le_rfl, by simpa [Nil] using h⟩⟩
def True' (σ : Leaves (ZMod p)) (i : ℕ) (hyps : List Said) : Prop := ∀ h ∈ hyps, h.1.Holds σ i (Within h.2.1 h.2.2)
def Pub (σ : Leaves (ZMod p)) (pub : Public) : Prop := ∀ id f, pub[id]? = some f → σ id = fun l => ((f l : ℤ) : ZMod p)
def All (σ : Leaves (ZMod p)) (i : ℕ) (l : List (ℕ × Eqn)) : Prop := ∀ q ∈ l, q.2.Holds σ i (σ q.1 · = ·)

/-! ## By values -/
variable {pub : Public}
theorem mapM_rel {α β : Type} {g : α → Option β} : ∀ {l us}, l.mapM g = some us → List.Forall₂ (g · = some ·) l us
  | [], _, h => by cases h; exact .nil
  | t :: ts, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact .cons ha (mapM_rel hb)
theorem termZ_val (hp : Pub σ pub) {t g} (h : termZ pub t = some g) : t.val σ 0 e = (g e : ℤ) := by
  simp only [termZ, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨a, l, b, rfl⟩ := h
  simp only [Term.val, a, sumOver, Int.cast_mul]
  congr 1
  have := mapM_rel b; clear b; generalize t.fs = fs at this
  induction this with
  | nil => simp
  | cons h _ ih =>
    rw [prodF_cons, ih, List.map_cons, List.prod_cons, Int.cast_mul]; congr 1
    unfold factorZ at h; split at h
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Head.val, hp _ _ hf]
    · cases h; simp [Head.val]
    · cases h
theorem allEnv_at (he : Ok e) {f} : ∀ (vs : List Var) (x : Env), allEnv vs f x → ∃ y, f y ∧ ∀ v, v ∈ vs ∨ x v = e v → y v = e v
  | [], x, h => ⟨x, h, by simp⟩
  | v :: vs, x, h => by
    obtain ⟨y, a, b⟩ := allEnv_at he vs _ (List.all_eq_true.1 h (e v) (List.mem_range.2 (he.lt v)))
    refine ⟨y, a, fun u hu => b u ?_⟩
    by_cases c : u = v <;> simp_all
theorem byValues_at (hp : Pub σ pub) {ts P} (h : byValues pub ts P) (he : Ok e) : ∃ n : ℤ, P n ∧ sumT σ e ts 0 = n := by
  obtain ⟨l, a, b⟩ := Option.any_eq_true _ _ |>.1 h
  obtain ⟨y, c, d⟩ := allEnv_at he _ _ b
  refine ⟨_, c, ?_⟩
  rw [sumT_congr (e' := y) ts (fun _ _ => rfl) (fun _ _ => rfl) fun t ht v hv => (d v (.inl (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, ht, (Term.mem_free.1 hv).1⟩)))).symm]
  have := mapM_rel a; clear * - this hp
  induction this with
  | nil => simp
  | cons h _ ih => simp [ih, termZ_val hp h]
theorem factorZ_val (hp : Pub σ pub) {f g} (h : factorZ pub f = some g) (e) : f.1.val σ 0 (f.2.map (Aff.val e)) = (g e : ℤ) := by
  unfold factorZ at h; split at h
  · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Head.val, hp _ _ hf]
  · cases h; simp [Head.val]
  · cases h
theorem allEnv_ok (he : Ok e) {f} : ∀ (vs : List Var) (x : Env), Ok x → allEnv vs f x → ∃ y, Ok y ∧ f y ∧ ∀ v, v ∈ vs ∨ x v = e v → y v = e v
  | [], x, o, h => ⟨x, o, h, by simp⟩
  | v :: vs, x, o, h => by
    obtain ⟨y, c, a, b⟩ := allEnv_ok he vs _ (fun u => by split; exacts [‹u = v› ▸ he v, o u]) (List.all_eq_true.1 h (e v) (List.mem_range.2 (he.lt v)))
    refine ⟨y, c, a, fun u hu => b u ?_⟩
    by_cases c : u = v <;> simp_all
theorem termD_val (hp : Pub σ pub) {t g} (h : termD pub t = some g) (he : Ok e) : t.val σ 0 e = (g e : ℤ) := by
  obtain ⟨l, b, rfl⟩ := Option.map_eq_some_iff.1 h
  have r : List.Forall₂ (fun (f : Factor) q => q.1 = f.2.flatMap Aff.vars ∧ ∀ e, f.1.val σ 0 (f.2.map (Aff.val e)) = (q.2 e : ℤ)) t.fs l := (mapM_rel b).imp fun f q k => by
    obtain ⟨g, a, rfl⟩ := Option.map_eq_some_iff.1 k; exact ⟨rfl, factorZ_val hp a⟩
  clear b h; dsimp only; generalize is : t.bound.mergeSort _ = bound
  rw [Term.val, Int.cast_mul, ← sumOver_perm _ (is ▸ List.mergeSort_perm t.bound _ : bound.Perm t.bound)]; congr 1; clear is
  induction bound generalizing e with
  | nil => rw [deep, sumOver]; generalize t.fs = fs at r; induction r with
    | nil => simp
    | cons h _ ih => rw [prodF_cons, ih, List.map_cons, List.prod_cons, Int.cast_mul, h.2]
  | cons v vs ih =>
    rw [deep, sumOver_cons, Int.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl fun k hk => ?_
    have o : Ok (update e v k) := he.update (Nat.le_of_lt_succ (mem_range.1 hk))
    simp only [comp]; split_ifs with c; swap; · exact ih o
    rcases Bool.or_eq_true_iff.1 c with c | c
    · obtain ⟨⟨a, b⟩, m, c⟩ := List.any_eq_true.1 c; obtain ⟨f, mf, is⟩ := List.mem_filterMap.1 m
      split at is <;> cases is
      rw [Int.cast_zero]; refine sumOver_eq_zero _ o fun x ox same => List.prod_eq_zero (List.mem_map.2 ⟨_, mf, ?_⟩)
      have mono (a : Aff) {y z : Env} (h : ∀ v, y v ≤ z v) : a.val y ≤ a.val z := Nat.add_le_add_left (List.sum_le_sum fun m _ => Nat.mul_le_mul_left _ (h m.2)) _
      have lo (a : Aff) := mono a (y := fun u => if u ∈ vs then 0 else update e v k u) (z := x) fun u => by split; exacts [Nat.zero_le _, (same u ‹_›).ge]
      have hi (a : Aff) := mono a (y := x) (z := fun u => if u ∈ vs then u.top else update e v k u) fun u => by split; exacts [ox u, (same u ‹_›).le]
      have := lo a; have := lo b; have := hi a; have := hi b
      simp only [parted, Bool.or_eq_true, decide_eq_true_eq] at c
      simp only [Head.val, List.map_cons, List.map_nil]; simp; omega
    obtain ⟨q, m, c⟩ := List.any_eq_true.1 c; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m; have a := (List.forall₂_iff_get.1 r).2 n (r.length_eq ▸ hn) hn
    rw [Int.cast_zero]
    refine (sumOver_ext (g := fun _ => 0) _ _ fun x same => ?_).trans (sumOver_zero ..)
    refine List.prod_eq_zero (List.mem_map.2 ⟨_, List.get_mem _ ⟨n, r.length_eq ▸ hn⟩, ?_⟩)
    rw [List.map_congr_left fun y u => Aff.congr y fun w z => same w (c.1 w (a.1 ▸ List.mem_flatMap.2 ⟨y, u, z⟩)), a.2]; exact_mod_cast congrArg (Int.cast (R := ZMod p)) c.2
theorem byDeep_at (hp : Pub σ pub) {ts P} (h : byDeep pub ts P) (he : Ok e) : ∃ n : ℤ, P n ∧ sumT σ e ts 0 = n := by
  obtain ⟨l, a, b⟩ := Option.any_eq_true _ _ |>.1 (Bool.and_eq_true_iff.1 h).2
  obtain ⟨y, o, c, d⟩ := allEnv_ok he _ _ (fun _ => Nat.zero_le _) b
  refine ⟨_, c, ?_⟩
  rw [sumT_congr (e' := y) ts (fun _ _ => rfl) (fun _ _ => rfl) fun t ht v hv => (d v (.inl (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, ht, hv⟩)))).symm]
  have := mapM_rel a; clear * - this hp o
  induction this with
  | nil => simp
  | cons h _ ih => simp [ih, termD_val hp h o]
theorem diff_holds {id} {d : Eqn} (h : (d.diff id).Holds σ i Nil) : d.Holds σ i (σ id · = ·) := fun e he => by
  simpa [Eqn.diff, Nil, Head.val, neg_add_eq_zero] using h e he
theorem Defs.Hold.addAll {D : Defs} (h : D.Hold σ i) {l} (hl : All σ i l) : (D.addAll l).Hold σ i := forall_foldl l h fun _ q m k => k.add (hl q m)
theorem byRows_holds (hp : Pub σ pub) {q} (h : byRows pub q) : q.2.Holds σ i (σ q.1 · = ·) := fun e he => by
  unfold byRows at h; split at h; swap; · cases h
  rename_i id _ x k A c v ms
  simp only [Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨f, hf, a, -, ⟨rfl, h1, h2⟩, h⟩ := h
  obtain ⟨y, s, t⟩ := allEnv_at he.1 _ _ h
  have u (B : Aff) (m : ∀ v ∈ B.vars, v ∈ x.vars ++ A.vars ++ Aff.vars ⟨c, ms⟩) : B.val y = B.val e := B.congr fun v k => t v (.inl (List.mem_eraseDups.2 (m v k)))
  rw [decide_eq_true_eq, u x (by simp +contextual), u A (by simp +contextual), u ⟨c, ms⟩ (by simp +contextual)] at s
  have := (x.val_le he.1).trans h1; have := (he.1 v).trans h2
  simp only [List.map, hp _ _ hf, val_var, a.2, sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, Head.val, ← s]
  have : Aff.val e ⟨c, (1, v) :: ms⟩ = e v + Aff.val e ⟨c, ms⟩ := by simp only [Aff.val, List.map, List.sum_cons]; omega
  simp only [this, List.getD_cons_zero, List.getD_cons_succ]
  split_ifs <;> first | (simp; done) | omega
theorem publicDefs_all (hp : Pub σ pub) (l) : All σ i (publicDefs pub l) := fun q hq => by
  simp only [publicDefs, parAll_eq, List.mem_filterMap, List.mem_map, id] at hq
  obtain ⟨_, ⟨x, -, rfl⟩, h⟩ := hq
  obtain ⟨h, ⟨rfl⟩⟩ := Option.ite_none_right_eq_some.1 h
  refine (Bool.or_eq_true_iff.1 h).elim (byRows_holds hp) fun h => diff_holds fun e he => ?_
  obtain ⟨n, a, b⟩ := byValues_at hp h he.1
  simp_all [Nil]

/-! ## What the file says -/
theorem saidBy_true {cond ts} (h : ∀ e, At i cond e → sumT σ e ts 0 = 0) : True' σ i (saidBy cond ts) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rw [within_zero]; exact h
  split at hx
  swap; · cases hx
  split_ifs at hx with c
  swap; · cases hx
  obtain rfl := List.mem_singleton.1 hx
  intro e he
  have := h e he
  rw [c] at this
  simp only [sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, val_one] at this ⊢
  generalize Head.val σ _ _ _ = y at *
  rcases mul_eq_zero.1 (show y * (y - 1) = 0 by rw [← this]; push_cast; ring) with a | a
  exacts [⟨0, by simp [a]⟩, ⟨1, by simp [sub_eq_zero.1 a]⟩]
theorem roots_val (f : Factor) (l : List ℤ) : (∀ t ∈ roots f l, t.bound = []) ∧ sumT σ e (roots f l) 0 = (l.map fun x : ℤ => f.1.val σ 0 (f.2.map (Aff.val e)) - x).prod := by
  induction l with
  | nil => simp [roots]
  | cons x l ih =>
    refine ⟨by simp [roots]; rintro _ _ _ (rfl | rfl) <;> rfl, ?_⟩
    rw [roots, List.map_cons, List.prod_cons, ← ih.2]; have := ih.1
    generalize roots f l = ts at this; induction ts with
    | nil => simp
    | cons t ts k => rw [List.flatMap_cons, sumT_append, k fun u m => this u (by simp [m])]; simp [Term.val, this t (by simp)]; ring
theorem tops_box (s : List ℕ) : tops (s.mapIdx fun i n => ⟨n, i⟩) = s := List.ext_getElem (by simp [tops]) (by simp [tops])
theorem rooted_iff (hp : Pub σ pub) {a s V top q} (h : rooted pub a s V top = some q) (e) : q.cond = none ∧
    (sumT σ e q.terms 0 = 0 ↔ ∃ v ≤ top, σ a ((s.mapIdx fun i n => ⟨n, i⟩).map e) = σ V [v]) := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
  simp [(roots_val _ _).2, hp _ _ hf, leaf, Head.val, sub_eq_zero]
theorem boxed_holds {p} [Big p] {σ : Leaves (ZMod p)} {a s lo hi} (h : withinF (σ a) s lo hi) : (boxed a s).Holds σ i (Within lo hi) := fun e he => by
  have := In.env he.1 (s.mapIdx fun i n => ⟨n, i⟩)
  rw [tops_box] at this
  simpa [boxed, leaf, Head.val, Within] using h _ this
theorem fold_min (l : List ℤ) : ∀ a, l.foldl min a ≤ a ∧ a ≤ l.foldl max a ∧ ∀ x ∈ l, l.foldl min a ≤ x ∧ x ≤ l.foldl max a := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro a; have b := ih (min a y); have c := ih (max a y)
    refine ⟨by simp; omega, by simp; omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [by simp; omega, ⟨(b.2.2 x hx).1, (c.2.2 x hx).2⟩]
theorem said_true {p} [Big p] {σ : Leaves (ZMod p)} (hp : Pub σ pub) {Gr : Ground p} {R : Props} (h : R.Holds Gr σ 0 0) : True' σ i (said pub R) := by
  intro x hx
  simp only [said, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨c, m, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with k
    swap; · cases hx
    exact saidBy_true (fun e he => by simpa [k, cube] using h.1 c m e he.1 0 (.refl _ _)) x hx
  · obtain ⟨d, m, hx⟩ := List.mem_filterMap.1 hx
    split at hx
    rotate_left; rotate_left; · cases hx
    swap
    · obtain ⟨⟨rfl, rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hx
      rw [within_zero]; intro e he; obtain ⟨n, a, b, c⟩ := boxed_holds (i := i) (h.2 _ m) e he
      simp only [boxed, leaf, Head.val, sumT_cons, sumT_nil, val_one, add_zero, List.mapIdx_cons, List.mapIdx_nil] at c
      show sumT σ e _ 0 = 0; rw [(roots_val _ _).2]; simp only [leaf, Head.val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.cast_one, one_mul] at c ⊢; rw [c]; obtain rfl | rfl : n = 0 ∨ n = 1 := (by omega) <;> simp
    obtain ⟨q, k, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [within_zero]; exact fun e he => (rooted_iff hp k e).2.2 (h.2 _ m _ (by simpa only [tops_box] using In.env he.1 (List.mapIdx (fun i n => ⟨n, i⟩) _)))
  obtain ⟨d, m, hx⟩ := List.mem_filterMap.1 hx
  have := h.2 d m
  split at hx
  · cases hx; exact boxed_holds this
  · rename_i a s V top
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨_, _, k, -⟩ := List.lookup_eq_some_iff.1 hy
    obtain ⟨q, -, k⟩ := List.mem_filterMap.1 (show ((V, top), y) ∈ spans pub R.debts by simp [k])
    obtain ⟨f, hf, k⟩ := Option.map_eq_some_iff.1 k
    cases k
    refine boxed_holds fun l hl => ?_
    obtain ⟨v, hv, k⟩ := this l hl
    have := (fold_min _ (f [0])).2.2 _ (List.mem_map_of_mem (f := (f [·])) (List.mem_range.2 (Nat.lt_succ_of_le hv)))
    exact ⟨_, this.1, this.2, by rw [k, hp _ _ hf]⟩
  · cases hx

/-! ## Scenes -/
variable {hyps : Array Said}
theorem taken_nil (h : True' σ i hyps.toList) {u q} (c : taken hyps u = some q) : q.Holds σ i Nil := by
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨z, b⟩ := Option.ite_none_right_eq_some.1 b
  have := h x (Array.mem_toList_iff.2 (Array.mem_of_getElem? a))
  rw [z, within_zero] at this
  split_ifs at b
  exacts [by cases b; exact this, this.inst b]
theorem learn_hold (h : True' σ i hyps.toList) {D : Defs} (hD : D.Hold σ i) (us) : (learn G p hyps D us).Hold σ i := hD.addAll fun q hq => by
  simp only [par_eq, List.mem_flatten, List.mem_map] at hq
  obtain ⟨_, ⟨u, -, rfl⟩, k⟩ := hq
  simp only [List.mem_flatMap, Option.mem_toList, Option.bind_eq_some_iff, List.mem_cons, List.not_mem_nil, or_false] at k
  obtain ⟨d, ⟨x, a, b⟩, k⟩ := k
  suffices d.2.Holds σ i (σ d.1 · = ·) by rcases k with rfl | rfl; exacts [(Eqn.opened_iff hD).2 this, this]
  intro e he; clear k
  unfold Eqn.asDef at b; split at b <;> cases b
  rename_i c
  simpa [Nil, c, Head.val, add_eq_zero_iff_eq_neg] using taken_nil h a e he
structure Scene.Good (σ : Leaves (ZMod p)) (i : ℕ) (S : Scene) : Prop where
  hyps : True' σ i S.hyps.toList
  first : S.first.Hold σ i
  defs : S.defs.Hold σ i
  pool : ∀ k, ∀ h ∈ S.pool.getD k [], h.Holds σ i Nil
theorem nil_of_terms {q : Eqn} (h : q.terms = []) : q.Holds σ i Nil := fun e _ => by simp [h, Nil]
theorem cast_ne {c : ℤ} (h : c % p ≠ 0) : (c : ZMod p) ≠ 0 := fun k => h (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 k))
theorem cast_eq {c : ℤ} (h : c % p = 0) : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (Int.dvd_of_emod_eq_zero h)
theorem alike_nil {g h : List Term} (c : alike p g h) (k : sumT σ e h 0 = 0) : sumT σ e g 0 = 0 := by
  obtain ⟨a, b⟩ := of_decide_eq_true c
  generalize Term.coef (g.headD _) = x, Term.coef (h.headD _) = y at a b
  refine (mul_eq_zero.1 ?_).resolve_left (cast_ne a)
  rw [← mul_zero (x : ZMod p), ← k]; clear k c
  induction b with
  | nil => simp
  | cons c _ ih =>
    have := cast_eq c.2.2; push_cast at this
    simp only [sumT_cons, mul_add, ih, Term.val, c.1, c.2.1, ← mul_assoc]; rw [mul_comm (y : ZMod p), sub_eq_zero.1 this, mul_comm _ (x : ZMod p)]
theorem scene_good (h : True' σ i hyps.toList) {D : Defs} (hD : D.Hold σ i) {laid named} (h1 : All σ i laid) (h2 : All σ i named) (r) : (scene G p hyps D laid named r).Good σ i := by
  have a : (scene G p hyps D laid named r).first.Hold σ i := forall_foldl _ (hD.addAll h1) fun _ _ _ k => learn_hold h k _
  have drop {D : Defs} (hD : D.Hold σ i) {x : Eqn} (z : x.Holds σ i Nil) {q} (k : (x.even G p D).absorbing G p = some q) : q.2.Holds σ i (σ q.1 · = ·) := by
    replace z := (Eqn.settle_iff (G := G)).2 ((Eqn.even_iff (G := G) hD).2 z)
    unfold Eqn.absorbing at k
    split at k <;> first | cases k | (obtain ⟨y, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; exact diff_holds (Eqn.settle_iff.1 fun e he => alike_nil y (z e he)))
  have more {D : Defs} (hD : D.Hold σ i) : (D.addAll (r.absorb.filterMap fun u => (taken hyps u).bind fun q => (q.even G p D).absorbing G p)).Hold σ i := hD.addAll fun q hq => by
    obtain ⟨u, -, k⟩ := List.mem_filterMap.1 hq
    obtain ⟨x, k', k⟩ := Option.bind_eq_some_iff.1 k
    exact drop hD (taken_nil h k') k
  have under {l : List (Use × Factor)} {D : Defs} (hD : D.Hold σ i) : (D.addAll (par (fun u => ((taken hyps u.1).bind (·.off u.2)).bind fun q => (q.even G p D).absorbing G p) l).reduceOption).Hold σ i := hD.addAll fun q hq => by
    simp only [par_eq, List.reduceOption_mem_iff, List.mem_map, Option.bind_eq_some_iff, Eqn.off, Option.ite_none_right_eq_some, Option.some.injEq] at hq
    obtain ⟨u, -, _, ⟨x, a, y, rfl⟩, k⟩ := hq
    exact drop hD (fun e he => by have : sumT σ e x.terms 0 = 0 := taken_nil h a e he; simp [Nil, sumT_inside _ _ y, this]) k
  have b : (scene G p hyps D laid named r).defs.Hold σ i := under <| under <| more <| forall_foldl _ (hD.addAll fun q hq => (List.mem_append.1 hq).elim (h2 q) fun hq => by
    simp only [par_eq, List.mem_filterMap, List.mem_map, id] at hq
    obtain ⟨_, ⟨x, -, rfl⟩, k⟩ := hq
    obtain ⟨k, ⟨rfl⟩⟩ := Option.ite_none_right_eq_some.1 k
    exact diff_holds ((Eqn.opened_iff a).1 ((Eqn.opened_iff a).1 (nil_of_terms k)))) fun _ _ _ k => learn_hold h k _
  refine ⟨h, a, b, forall_foldl (P := fun P : Std.HashMap UInt64 (List Eqn) => ∀ k, ∀ h ∈ P.getD k [], h.Holds σ i Nil) _ (by simp) fun P x m c k y hy => ?_⟩
  rw [Std.HashMap.getD_insert] at hy
  split_ifs at hy
  swap; · exact c _ _ hy
  rcases List.mem_cons.1 hy with rfl | hy
  swap; · exact c _ _ hy
  simp only [par_eq, List.mem_filterMap, List.mem_map, id] at m
  obtain ⟨_, ⟨u, -, rfl⟩, k⟩ := m
  obtain ⟨z, k', rfl⟩ := Option.map_eq_some_iff.1 k
  exact (Eqn.even_iff (by simpa [scene] using b)).2 (taken_nil h k')
theorem under_at {h g : Eqn} (c : h.under g) (he : At i g.cond e) : At i h.cond e := by
  rcases of_decide_eq_true c with c | c <;> rw [c]
  exacts [⟨he.1, by simp⟩, he]
theorem radix_one {e e' : Env} (he : Ok e) (he' : Ok e') : ∀ {ws}, (radix ws).val e = (radix ws).val e' → ∀ v ∈ ws, e v = e' v
  | [], _ => nofun
  | w :: ws, h => by
    have a := radix_lt he ws; have b := radix_lt he' ws; rw [radix_cons, radix_cons] at h
    have k : e w = e' w := by simpa [Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, Nat.div_eq_of_lt b] using congrArg (· / volume (tops ws)) h
    exact List.forall_mem_cons.2 ⟨k, radix_one he he' (by rw [k] at h; omega)⟩
theorem sumOver_off {f : Env → ZMod p} : ∀ (vs : List Var) {e e' : Env}, (∀ u ∉ vs, e u = e' u) → sumOver vs f e = sumOver vs f e'
  | [], _, _, h => congrArg f (funext fun u => h u nofun)
  | w :: vs, _, _, h => sum_congr rfl fun _ _ => sumOver_off vs fun u m => by by_cases c : u = w; exacts [by simp [c], by simp [update_of_ne c, h u (by simp [c, m])]]
theorem peel_ok {g q : Eqn} {lo hi vs fs a b f} (ts : g.terms = [⟨1, vs, fs⟩]) (c : lo ≤ 0 ∧ 0 ≤ hi) (m : f ∈ fs) (tie : ∀ x, prodF σ 0 [f] x = if a.val x = b.val x then 1 else 0) (k : Scene.peel g vs fs a b f = some q)
    (h : q.Holds σ i (Within lo hi)) : g.Holds σ i (Within lo hi) := fun e he => by
  obtain ⟨⟨-, c', far⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
  let us := vs.filter (· ∈ a.vars); let ws := vs.filter (· ∉ a.vars); let F := sumOver ws (prodF σ 0 (fs.erase f))
  have eq x : sumOver ws (prodF σ 0 fs) x = (if a.val x = b.val x then 1 else 0) * F x := (sumOver_ext ws x fun y n => by
    rw [prodF_perm (List.perm_cons_erase m), show f :: fs.erase f = [f] ++ fs.erase f from rfl, prodF_append, tie, a.congr fun v u => n v fun w => by simpa [u] using (List.mem_filter.1 w).2,
      b.congr fun v u => n v fun w => far v (List.mem_filter.1 w).1 u]).trans (sumOver_mul ..)
  suffices Within lo hi [] (sumOver us (sumOver ws (prodF σ 0 fs)) e) by
    rw [← sumOver_append, sumOver_perm _ (show (us ++ ws).Perm vs by simpa [us, ws] using List.filter_append_perm (fun v => decide (v ∈ a.vars)) vs)] at this; simpa [ts, sumT, Term.val, Within] using this
  obtain ⟨nd, sub, same, off⟩ := of_decide_eq_true c'
  by_cases some : ∃ x, Ok x ∧ (∀ v ∉ us, x v = e v) ∧ a.val x = b.val x; swap
  · exact ⟨0, c.1, c.2, (sumOver_eq_zero us he.1 fun x o m => by rw [eq, if_neg fun y => some ⟨x, o, m, y⟩, zero_mul]).trans Int.cast_zero.symm⟩
  obtain ⟨x, o, m, y⟩ := some
  rw [sumOver_off us fun u n => (m u n).symm, sumOver_single nd o fun z o' m' ⟨v, n, ne⟩ => ?_, eq, if_pos y, one_mul]
  · simpa [sumT, Term.val, Within, F, ws] using h x ⟨o, fun d n => (d.congr fun v u => m v fun w => (off v w).2 d n u).trans (he.2 d n)⟩
  rw [eq, if_neg fun u => ne (radix_one o' o ?_ v (sub n)), zero_mul]
  rw [← Aff.same_val same, ← Aff.same_val same, u, y]; exact b.congr fun v u => m' v fun w => (off v w).1 u
theorem peeled_ok {g : Eqn} {lo hi} (h : (Scene.peeled g lo hi).Holds σ i (Within lo hi)) : g.Holds σ i (Within lo hi) := by
  unfold Scene.peeled at h; split at h; swap; · exact h
  rename_i ts; split_ifs at h with c; swap; · exact h
  cases k : List.findSome? _ _ <;> rw [k] at h; · exact h
  obtain ⟨f, m, k⟩ := List.exists_of_findSome?_eq_some k
  split at k; swap; cases k
  exact (Option.or_eq_some_iff.1 k).elim (peel_ok ts c m (fun x => by simp [prodF, Head.val]) · h) fun k => peel_ok ts c m (fun x => by simp [prodF, Head.val, eq_comm]) k.2 h
variable {S : Scene} (hS : S.Good σ i)
include hS
theorem Scene.zero_ok {g} (h : S.zero G p g = []) : g.Holds σ i Nil := by
  have k {g} (h : S.found p g) : g.Holds σ i Nil := by
    simp only [Scene.found, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨x, m, a, b⟩
    exacts [nil_of_terms h, fun e he => alike_nil b (hS.pool _ _ m e (under_at a he))]
  refine (Eqn.even_iff (G := G) hS.defs).1 ?_
  simp only [Scene.zero, need_nil, Bool.or_eq_true, Option.any_eq_true, Option.bind_eq_some_iff] at h
  rcases h with h | ⟨u, ⟨_, -, c⟩, h⟩
  exacts [k h, (Eqn.cut_iff c).1 ((Eqn.even_iff hS.defs).1 (k h))]
theorem Scene.ranged_ok {g lo hi} (h : S.ranged G p g lo hi = []) : g.Holds σ i (Within lo hi) := by
  simp only [Scene.ranged, need_nil, decide_eq_true_eq, List.any_eq_true, Option.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨g', n, u, -, x, m, a, b, z, -, y, c, d⟩ := h
  suffices g'.Holds σ i (Within lo hi) from (Eqn.opened_iff (G := G) hS.defs).1 ((List.mem_pair.1 n).elim (· ▸ this) fun n => peeled_ok (by rw [n] at this; split at this; exacts [this, (Eqn.opened_iff hS.defs).1 this]))
  have hx := hS.hyps x (Array.mem_toList_iff.2 (Array.mem_of_getElem? m))
  have hy := Eqn.Holds.inst (P := Within x.2.1 x.2.2) (by cases z; exacts [hx, (Eqn.even_iff hS.defs).2 hx]) c
  have k {y : Eqn} (hy : y.Holds σ i (Within x.2.1 x.2.2)) (d : y.under g' ∧ y.terms = g'.terms) : g'.Holds σ i (Within lo hi) := fun e he =>
    let ⟨n, k⟩ := hy e (under_at d.1 he); ⟨n, by omega, by omega, d.2 ▸ k.2.2⟩
  exact d.elim (k hy) fun d => k ((Eqn.opened_iff hS.defs).2 hy) d.2
theorem Scene.word_ok {w d} (h : S.word G p w d = []) (he : Ok e) : sumT σ e w 0 = d := by
  simp only [Scene.word, need_nil, decide_eq_true_eq] at h
  have a := (Eqn.opened_iff hS.first).1 (nil_of_terms h.2) _ ⟨he, by simp⟩
  have b : ((S.route.word.bind (taken S.hyps)).getD ⟨none, [], []⟩).Holds σ i Nil := by
    cases c : S.route.word.bind (taken S.hyps) with
    | none => exact nil_of_terms rfl
    | some q => obtain ⟨u, -, c⟩ := Option.bind_eq_some_iff.1 c; exact taken_nil hS.hyps c
  have b := b _ ⟨he, by simp [h.1]⟩
  simp only [Nil] at a b
  symm; simpa [b, neg_add_eq_zero] using a
end KL.Even
