-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Raw
import Lots.Held
/- Published entries that pass hold what the normal form holds. -/
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
variable {p : ℕ} [Big p] {C : Site} {W : World} {e : Env} {w : List ℕ → ℤ} {τ : Leaves (ZMod p)}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
theorem word_val {fs G f} (h : word fs = some (G, f)) (out : ∀ v ∈ varsOf [f], v ∉ G) (he : Ok e) : sumOver G (prodF τ 0 (fs.take 4)) e = prodF τ 0 [f] e := by
  unfold word at h; split at h; swap; · cases h
  rename_i x K a b _ N c _ _ _ _ i k d r M g f _
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, c0, g0, lt, le⟩, nd⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  replace out (y : Env) (u : ∀ v ∉ [a, b, c, d, f, g], y v = e v) : x.val y = x.val e := x.congr fun v m => u v (out v (by simpa [varsOf, Aff.vars, num] using m))
  have X := x.val_le he
  have q : x.val e / (b.top + 1) ≤ a.top := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (X.trans_lt lt))
  have ok := (((((he.update q).update (v := b) (Nat.le_of_lt_succ (Nat.mod_lt (x.val e) b.top.succ_pos))).update (v := c) (Nat.zero_le _)).update (v := d) (X.trans le)).update (v := f) (Nat.zero_le _)).update (v := g) (Nat.zero_le _)
  have ne := nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  generalize hy : update (update (update (update (update (update e a (x.val e / (b.top + 1))) b (x.val e % (b.top + 1))) c 0) d (x.val e)) f 0) g 0 = y at ok
  have off : ∀ v ∉ [a, b, c, d, f, g], y v = e v := fun v n => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n; simp [← hy, n]
  obtain ⟨ya, yb, yc, yd, yf, yg⟩ : y a = x.val e / (b.top + 1) ∧ y b = x.val e % (b.top + 1) ∧ y c = 0 ∧ y d = x.val e ∧ y f = 0 ∧ y g = 0 := by simp [← hy, ne]
  have val (z : Env) (A B : ℕ) (u v : Var) (k) : Aff.val z ⟨k, [(A, u), (B, v)]⟩ = k + A * z u + B * z v := by simp [Aff.val, add_assoc]
  rw [Even.sumOver_off _ (e' := y) fun v n => (off v n).symm, sumOver_single nd ok fun z hz u ⟨v, m, n⟩ => ?_]
  · have : Aff.val e ⟨k + x.c, x.ms⟩ = k + x.val e := by simp [Aff.val, add_assoc]
    simp [Head.val, val, out y off, ya, yb, yc, yd, yf, yg, Nat.div_add_mod, this]; simp [Aff.val, yd]
  have := hz c; have := hz g; have := hz b
  simp only [List.take, prodF_cons, Head.val, List.map, val, out z fun v n => (u v n).trans (off v n), val_var, show z c = 0 by omega, show z g = 0 by omega]
  by_contra! o; simp at o; obtain ⟨o3, o2, o1, -⟩ := o
  have := (Nat.div_mod_unique (a := x.val e) (c := z b) (d := z a) b.top.succ_pos).2 ⟨by rw [Nat.succ_eq_add_one]; omega, by omega⟩
  rw [Nat.succ_eq_add_one, ← ya, ← yb] at this; clear ya yb q
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem strip_val {c} : ∀ n bs done fs {e}, Ok e → (strip c n bs done fs).val τ 0 e = Term.val τ 0 e ⟨c, bs, done ++ fs⟩
  | 0, _, _, _, _, _ | _ + 1, _, _, [], _, _ => rfl
  | n + 1, bs, done, f :: fs, e, he => by
    rw [strip]; split; swap; · rw [strip_val n _ _ _ he]; exact val_perm .rfl List.perm_middle.symm
    rename_i q h; obtain ⟨G, g⟩ := q; obtain ⟨h, k⟩ := Option.filter_eq_some_iff.1 h; obtain ⟨own, k⟩ := of_decide_eq_true k
    generalize (fun v : Var => _ && _) = P at own k; dsimp only at own k ⊢
    have out : ∀ v ∈ varsOf (g :: done ++ fs.drop 3), v ∉ G := fun v m j => by
      obtain ⟨x, a, y, b, m⟩ := mem_varsOf.1 m; obtain ⟨z, d, rfl⟩ := List.mem_map.1 m
      simpa [(List.mem_filter.1 (own ▸ j)).2] using List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 k x a) y b) z d
    have perm : bs.Perm (bs.filter (· ∉ G) ++ G) := by
      have := List.filter_append_perm (· ∉ G) bs; rw [List.filter_congr (q := P) (p := fun v => !decide (v ∉ G)) fun v m => by rw [← own]; simp [m], own] at this; exact this.symm
    rw [strip_val n _ _ _ he, val_perm perm (fs' := (done ++ fs.drop 3) ++ (f :: fs).take 4) (by rw [List.append_assoc]; exact .append_left _ (List.perm_append_comm.trans (.of_eq (List.take_append_drop 4 (f :: fs)))).symm)]
    simp only [Term.val, sumOver_append]; refine congrArg _ (sumOver_congr _ he fun y hy _ => ?_)
    rw [prodF_append_fun _ (List.take ..), sumOver_mul_left _ _ _ _ fun z u => prodF_env _ fun v m => u v (out v (by rw [List.cons_append, varsOf_cons]; exact List.mem_append_right _ m)),
      word_val h (fun v m => out v (by rw [List.cons_append, varsOf_cons]; exact List.mem_append_left _ (by simpa [varsOf] using m))) hy]
    simp [mul_comm]
theorem bare_val (ts) (he : Ok e) : sumT τ e (bare ts) 0 = sumT τ e ts 0 := sumT_map _ _ fun _ _ => strip_val _ _ _ _ he
namespace Site
attribute [local irreducible] nil rounds bare
theorem run_val {a b y t q} (h : run a b y t = some q) : q.2 ∉ y :: a.vars ++ b.vars ∧ t.val (σ w) 0 e = if q.1 ≤ e y ∧ e y ≤ q.1 + q.2.top then (w [a.val e, b.val e] : ZMod p) else 0 := by
  unfold run at h; split at h; swap; · cases h
  rename_i u u' hf; obtain ⟨⟨⟨one, m, out⟩, tie, form⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; refine ⟨out, ?_⟩
  generalize u.c + u'.c = c, t.bound.headD _ = v at *; simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at out
  rw [show t.val _ 0 e = Term.val _ 0 e ⟨t.coef, t.bound, _⟩ from val_perm .rfl (List.perm_cons_erase m), one, hf]
  have k x : prodF (σ w) 0 [(.leaf wts, [a, b]), (.tie 0, [u, u'])] x = if x y = (if u = var y then u' else u).val x then (w [a.val x, b.val x] : ZMod p) else 0 := by
    by_cases r : u = var y; exacts [by simp [r, Head.val], by simp [r, tie.resolve_left r, Head.val, eq_comm]]
  obtain ⟨hb, z⟩ | ⟨hb, z, top⟩ := form <;> rw [z] at k <;> rw [hb]; swap
  · simp only [Term.val_flat, k, val_num, top, Int.cast_one, one_mul]; split_ifs <;> first | rfl | omega
  have : ∀ i, prodF (σ w) 0 [(.leaf wts, [a, b]), (.tie 0, [u, u'])] (update e v i) = if i = e y - c then if c ≤ e y then (w [a.val e, b.val e] : ZMod p) else 0 else 0 := fun i => by
    simp [k, a.val_update out.2.1, b.val_update out.2.2, update_of_ne (Ne.symm out.1), -prodF_cons]; split_ifs <;> first | rfl | omega
  simp only [Term.val, sumOver_cons, sumOver_nil, this, sum_ite_eq', mem_range, Int.cast_one, one_mul]; split_ifs <;> first | rfl | omega
theorem none_hold : Ev.Defs.Hold τ 0 ([] : List _) := Ev.Defs.hold (D := []) fun _ m => absurd m List.not_mem_nil
theorem filed_kind {ones uses q} (c : C.Passes p ones uses) (h : C.filed p q) : q.1.n.kind = .weight := by
  unfold filed at h; split at h; · exact (of_decide_eq_true h).1
  obtain ⟨x, m, k⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true h).2; exact (of_decide_eq_true k).1.1 ▸ (of_decide_eq_true (Tree.all_mem c.lots x (Tree.last_mem m))).1.1.1
theorem paired_ok (S : C.Sorted) (h : C.M.Hold w) (he : Ok e) : ∀ {l l'}, C.paired p l l' → sumT (σ w) e l 0 = sumT (σ w) e l' 0
  | [], [], _ => rfl
  | a :: _, b :: _, c => by
    obtain ⟨c, d⟩ := Bool.and_eq_true_iff.1 c
    have := rounds_at (Q := (· = 0)) S h (fun _ _ => rfl) none_hold _ _ (fun _ => nil_at S h (fun _ _ => rfl) none_hold c) e he
    rw [sumT_cons, sumT_cons, paired_ok S h he d]; simpa [add_neg_eq_zero] using this
theorem mem_map {α : Type} {f : α → α} {y} : ∀ {T : Tree α}, y ∈ (T.map f).toList → ∃ x ∈ T.toList, f x = y
  | .nil, m => nomatch m
  | .node .., m => by
    obtain m | rfl | m := Tree.mem_node.1 m
    exacts [(mem_map m).imp fun _ => .imp_left (Tree.mem_node.2 <| .inl ·), ⟨_, Tree.mem_node.2 (.inr (.inl rfl)), rfl⟩, (mem_map m).imp fun _ => .imp_left (Tree.mem_node.2 <| .inr <| .inr ·)]
theorem loose_hold (h : C.M.Hold w) : C.loose.M.Hold w := ⟨List.forall_mem_map.2 fun _ m => let ⟨_, a, b⟩ := mem_map m; b ▸ ⟨(h.1 _ (List.mem_map_of_mem a)).1, nofun⟩, nofun⟩
/-- A published entry reads what its lot reads. -/
theorem alike_at (S : C.loose.Sorted) (h : C.loose.M.Hold w) {y k E} (c : C.alike p y k) (f : List.find? (·.n = y.n) E = some y) : ∃ x ∈ C.look y.n, (x.n = y.n ∧ tops (C.entry x).axes = tops y.axes) ∧
    ∀ e, Ok e → Bridge.read E (σ w) y.n ((x.groups.map radix).map (Aff.val e)) = sumT (σ w) e (C.entry x).body 0 := by
  simp only [alike, Option.any_eq_true, decide_eq_true_eq] at c; obtain ⟨x, m, ⟨n, t, fr, low⟩, us, cut, c⟩ := c
  refine ⟨x, m, ⟨n, t⟩, fun e he => ?_⟩
  let τ : Leaves (ZMod p) := fun i => if i < far then fun l => w l else Bridge.read E (σ w) y.n
  have same (ts) (k : ∀ i ∈ ids ts, i < far) e : sumT τ e ts 0 = sumT (σ w) e ts 0 := sumT_congr _ (fun i m => if_pos (k i m)) (fun _ _ => rfl) fun _ _ _ _ => rfl
  simp only [ids, List.flatMap_append, List.forall_mem_append] at low
  have := nil_at S h (τ := τ) (fun _ k => if_pos k) (Ev.Defs.hold (List.forall_mem_singleton.2 fun e he => by
    rw [same _ low.1, bare_val _ he.1, ← read_at f fr he.1]; exact congrFun (if_neg (lt_irrefl _)) _)) c he
  rw [sumT_cons, sumT_neg, sumT_mapM (fun _ _ => re_var) cut, same _ low.2, add_neg_eq_zero] at this
  rw [← this]; simp [τ, Head.val]
/-- A published line on labels says what a line of the plan says. -/
theorem kept_iff (S : C.loose.Sorted) (h : C.loose.M.Hold w) {q : Said} {k cs} (c : C.kept p q k cs) (o : cs ≠ []) : ∃ z ∈ pick C.labelled k, (z.1.cond = none ∧ z.2 = q.2) ∧
    ∀ Q : ZMod p → Prop, (∀ e, Ok e → Q (sumT (σ w) e z.1.terms 0)) ↔ ∀ e, Ok e → Q (sumT (σ w) e q.1.terms 0) := by
  rw [kept, if_pos o] at c; simp only [Option.any_eq_true, decide_eq_true_eq] at c; obtain ⟨z, m, no, r, u, cut, c⟩ := c
  refine ⟨z, m, ⟨no, r⟩, fun Q => ?_⟩
  have s e (he : Ok e) : sumT (σ w) e u.terms 0 = sumT (σ w) e z.1.terms 0 := by have := paired_ok S h he c; rwa [sumT_perm (List.perm_insertionSort ..), sumT_perm (List.perm_insertionSort ..)] at this
  have k := Ev.Eqn.cut_iff («σ» := σ w) (i := 0) (P := fun _ => Q) cut
  have n : u.cond = none := by obtain ⟨-, d⟩ := Option.ite_none_right_eq_some.1 cut; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 d; rfl
  exact ⟨fun a e he => (congrArg Q (bare_val _ he)).mp (k.1 (fun e he => (congrArg Q (s e he.1)).mpr (a e he.1)) e ⟨he, nofun⟩),
    fun a e he => (congrArg Q (s e he)).mp (k.2 (fun e he => (congrArg Q (bare_val _ he.1)).mpr (a e he.1)) e ⟨he, n ▸ nofun⟩)⟩
variable (S : C.loose.Sorted) (h : C.Holds p W w)
include S h
theorem runs_ok {ts lo hi} (c : C.runs' p ts lo hi) (he : Ok e) : ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ sumT (σ w) e ts 0 = n := by
  rw [show sumT _ e ts 0 = sumT (σ w) e (ts.flatMap fun t => (Ev.grow quick ([] : List _) none 99 [] t).map Ev.tidy) 0 by
    clear c; induction ts with | nil => rfl | cons t ts ih => rw [List.flatMap_cons, sumT_append, ← ih, Ev.sumT_tidy, sumT_cons]; simpa using (Ev.grow_val («σ» := σ w) (G := quick) (cond := none) none_hold ⟨he, nofun⟩ 99 [t] []).symm]
  simp only [runs', Option.any_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at c
  obtain ⟨⟨a, b⟩, -, y, -, l, k, z, up, c⟩ := c; generalize List.flatMap _ ts = o at k ⊢; dsimp only at k c
  let f (q : ℕ × Var) : ZMod p := if q.1 ≤ e y ∧ e y ≤ q.1 + q.2.top then w [a.val e, b.val e] else 0
  obtain ⟨s, out⟩ : sumT (σ w) e o 0 = (l.map f).sum ∧ ∀ q ∈ l, q.2 ∉ y :: a.vars ++ b.vars := by
    clear up c; induction o generalizing l with
    | nil => cases k; simp
    | cons t o ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k; obtain ⟨q, r, l, k, rfl⟩ := k
      exact ⟨by rw [sumT_cons, (ih l k).1, (run_val r).2]; rfl, List.forall_mem_cons.2 ⟨(run_val (w := w) (p := p) (e := e) r).1, (ih l k).2⟩⟩
  have perm := List.perm_insertionSort (fun x y : ℕ × Var => x.1 ≤ y.1) l
  have one q (m : q ∈ l.insertionSort (·.1 ≤ ·.1)) (i : q.1 ≤ e y ∧ e y ≤ q.1 + q.2.top) : ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ (w [a.val e, b.val e] : ZMod p) = n := by
    have u := out q (perm.subset m); simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at u
    have v (x : Aff) (n : q.2 ∉ x.vars) : (x.sub (update var y (shift q.1 q.2))).val (update e q.2 (e y - q.1)) = x.val e := by
      rw [Aff.val_sub, val_update_var]; exact x.congr fun t j => by by_cases r : t = y <;> simp [r, update_of_ne (ne_of_mem_of_not_mem j n)]; omega
    simpa [Line.said, Head.val, v a u.2.1, v b u.2.2] using h.lines _ (c q (perm.subset m)) _ ⟨he.update (v := q.2) (i := e y - q.1) (by omega), nofun⟩
  rw [s, ← (perm.map f).sum_eq]; replace up := (rising_ok up).2; generalize l.insertionSort (·.1 ≤ ·.1) = l at up one; clear * - up one z
  induction up with
  | nil => exact ⟨0, z.1, z.2, by simp⟩
  | cons n _ ih =>
    rw [List.map_cons, List.sum_cons]; unfold f; split_ifs with i; swap; · rw [zero_add]; exact ih fun q m => one q (.tail _ m)
    rw [List.sum_eq_zero (List.forall_mem_map.2 fun q m => if_neg (by have := n q m; omega)), add_zero]; exact one _ (.head _) i
theorem kept_ok {q : Said} {k cs} (c : C.kept p q k cs) (he : Ok e) : ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ sumT (σ w) e q.1.terms 0 = n := by
  by_cases o : cs ≠ []
  · obtain ⟨z, m, ⟨no, r⟩, k⟩ := kept_iff S (loose_hold h.masks) c o
    exact (k fun s => ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ s = n).1 (fun e he => r ▸ h.labels z (by simpa [labelled, Plan.lines, List.flatMap, H, P] using picked m) e ⟨he, no ▸ nofun⟩) e he
  rw [← bare_val _ he]; unfold kept at c; generalize bare _ = ts at c; dsimp only at c
  have line {l} (c) := h.lines l c e ⟨he, by cases l <;> nofun⟩
  rw [if_neg o] at c; split at c; · exact line c
  · obtain ⟨z, d⟩ := of_decide_eq_true c; rw [z]; split_ifs at d with u; swap; · exact line d
    rw [u.2, u.1]; exact line d
  split_ifs at c with z; exacts [z ▸ line c, runs_ok S h c he]
theorem alike_ok {y k E} (c : C.alike p y k) (f : List.find? (·.n = y.n) E = some y) : ∃ x ∈ C.look y.n, tops (C.entry x).axes = tops y.axes ∧ ∀ l, List.Forall₂ (· ≤ ·) l (tops y.axes) → (Bridge.read E (σ w) y.n l).valMinAbs = W y.n l := by
  obtain ⟨x, m, ⟨n, t⟩, k⟩ := alike_at S (loose_hold h.masks) c f
  refine ⟨x, m, t, fun l hl => ?_⟩; obtain ⟨nd, is⟩ := h.lots x (Tree.last_mem m)
  obtain ⟨e, he, rfl⟩ := exists_groups (axes_iff.1 (t ▸ hl)) nd
  exact (congrArg _ (k e he)).trans (n ▸ is e he)
/-- **The published layout**, beside a safeguard's. -/
theorem filed_ok {all : List (Entry × ℕ × Cuts)} {more : List Entry} (c : all.all (C.filed p) = true) (other : ∀ y ∈ more, y.n.kind ≠ .weight) : let laid := all.map (·.1) ++ more; let x : List ℕ → ZMod p := fun l => w l
    clip [C.columns, C.rows] x = x ∧ Bridge.Tidy (neat laid) x ∧ Agree (proper laid) (tensors .weight laid x) W.weights := by
  intro laid x
  have own {y} (m : y ∈ laid) (k : y.n.kind = .weight) : ∃ z, C.filed p (y, z) := by
    obtain m | m := List.mem_append.1 m; swap; · exact absurd k (other y m)
    obtain ⟨q, a, rfl⟩ := List.mem_map.1 m; exact ⟨_, List.all_eq_true.1 c q a⟩
  refine ⟨funext fun l => ite_eq_left_iff.2 fun n => by simp only [x, h.clipped l n, Int.cast_zero], fun q m e he => ?_, fun y m l hl => ?_⟩
  · obtain ⟨y, a, k⟩ := List.mem_filterMap.1 m; have u := (Option.ite_none_right_eq_some.1 k).1; obtain ⟨z, c⟩ := own a u.1
    rw [filed, if_pos u.2.1] at c; exact kept_ok S h (List.all_eq_true.1 (of_decide_eq_true c).2 q (List.mem_filterMap.2 ⟨y, .head _, k⟩)) he
  simp only [freed, proper, List.mem_filter, decide_eq_true_eq] at m; obtain ⟨⟨m, t⟩, k, -⟩ := m
  obtain ⟨y', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun z : Entry => z.n = y.n).2 ⟨_, m, decide_eq_true rfl⟩); have n := of_decide_eq_true (List.find?_some f :)
  obtain ⟨_, a⟩ := own m k; obtain ⟨_, b⟩ := own (List.mem_of_find?_eq_some f) (n ▸ k); rw [filed, if_neg t] at a; rw [filed, if_neg (n ▸ t)] at b
  obtain ⟨u, i, s, -⟩ := alike_ok S h (E := [y]) (of_decide_eq_true a).2 (by simp); obtain ⟨u', i', s', b⟩ := alike_ok S h (of_decide_eq_true b).2 (n ▸ f)
  dsimp only at i i' s s' b; rw [n] at i' b; cases i.symm.trans i'
  have := b l (s' ▸ s ▸ hl); rwa [show y.n = ⟨.weight, y.n.layer, y.n.key⟩ by rw [← k]] at this
end Site
end KL.Lots
