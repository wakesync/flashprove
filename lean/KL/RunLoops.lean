-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunLoops.lean: the nests of loops compute plain nested sums. -/
import KL.RunTens
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F]

theorem prodAt_cons (c : Cur F) (cs i) : prodAt (c :: cs) i = c.get i * prodAt cs i := by simp [prodAt_eq]
theorem prodAt_append (cs ds : List (Cur F)) (i) : prodAt (cs ++ ds) i = prodAt cs i * prodAt ds i := by simp [prodAt_eq]
theorem move_get (c : Cur F) (i j) : (c.move i).get j = c.get (i + j) := by simp [Cur.get, Cur.move, Cur.dx, Cur.dy, mul_add, add_assoc]
theorem move_at (c : Cur F) (i j) : (c.move i).at j = c.at (i + j) := by simp [Cur.at, Cur.move, Cur.dx, Cur.dy, mul_add, add_assoc]
theorem prodAt_move (cs : List (Cur F)) (i j) : prodAt (cs.map (Cur.move i)) j = prodAt cs (i + j) := by simp [prodAt_eq, Function.comp_def, move_get]
theorem prodAt_parts (p) (cs : List (Cur F)) (i) : prodAt cs i = prodAt (cs.partition p).1 i * prodAt (cs.partition p).2 i := by
  rw [← prodAt_append, prodAt_eq, prodAt_eq, List.partition_eq_filter_filter]; exact ((List.filter_append_perm p cs).map _).prod_eq.symm
theorem dead_zero : ∀ {cs : List (Cur F)} {i}, dead cs i → prodAt cs i = 0
  | c :: cs, i, h => by
    rw [dead, Bool.or_eq_true] at h
    rw [prodAt_cons]
    refine h.elim (fun h => mul_eq_zero_of_left ?_ _) fun h => mul_eq_zero_of_right _ (dead_zero h)
    split at h <;> simp_all [Cur.get, Kind.at]
theorem dotT_eq (d : Array F) (x dx t y dy e z dz n) : dotT d x dx t y dy e z dz n = ∑ i ∈ range n, d.getD (x + dx * i) 0 * t.getD (y + dy * i) 0 * e.getD (z + dz * i) 0 :=
  dotWith_eq (g := fun x y => d.getD x 0 * t.getD y 0) (fun h h' _ _ _ _ => by rw [rd_eq h, rd_eq h']) x dx y dy e z dz n
theorem inner_eq (n) (cs : List (Cur F)) : inner n cs = ∑ i ∈ range n, prodAt cs i := by
  unfold inner
  split
  rotate_right
  · rw [some_eq]; exact sum_congr rfl fun i _ => by cases h : dead cs i <;> simp [dead_zero, h]
  all_goals simp [prodAt_eq, Cur.get, Cur.dx, Cur.dy, Kind.at, dotA_eq, dotC_eq, dotT_eq, dotV_eq, sumK_eq, sumB_eq, sum_eq, dot_eq, Loops.Ok.keep, some_eq, series_eq, Vec.dot_ok, sumFrom_zero, powers_eq, power_eq, mul_sum, pow_add, pow_mul, mul_assoc]
theorem prodAt_every (cs : List (Cur F)) (L i j) : prodAt (cs.map (Cur.every L i)) j = prodAt cs (i + L * j) := by
  simp [prodAt_eq, Function.comp_def, Cur.get, Cur.every, Cur.dx, Cur.dy, mul_add, add_assoc, mul_assoc]
theorem sum_phases (f : ℕ → F) {L : ℕ} (h : 0 < L) (n) : ∑ w ∈ range L, ∑ j ∈ range ((n - w + L - 1) / L), f (w + L * j) = ∑ i ∈ range n, f i := by
  rw [sum_sigma']
  have c (w j) := (ceil_le (a := n) (y := w) (i := j) h).not
  refine sum_bij' (fun q _ => q.1 + L * q.2) (fun i _ => ⟨i % L, i / L⟩) (fun q hq => ?_) (fun i hi => ?_) (fun q hq => ?_) (fun i _ => Nat.mod_add_div ..) fun _ _ => rfl
  · simpa using (c ..).1 (by simpa using (mem_sigma.1 hq).2)
  · exact mem_sigma.2 ⟨mem_range.2 (Nat.mod_lt _ h), mem_range.2 (not_le.1 ((c ..).2 (by simpa [Nat.mod_add_div] using hi)))⟩
  · have := div_add (q := q.2) (mem_range.1 (mem_sigma.1 hq).1); rw [add_comm, this.1, this.2]
theorem line_eq : ∀ fuel (todo done : List (Cur F)) n, line fuel todo done n = ∑ j ∈ range n, prodAt todo j * prodAt done j
  | 0, _, _, _ => by simp [line, inner_eq, prodAt_append]
  | _ + 1, [], _, _ => by simp [line, inner_eq, prodAt]
  | fuel + 1, c :: todo, done, n => by
    have ih := line_eq fuel
    have plain : ∑ j ∈ range n, prodAt todo j * prodAt (c :: done) j = ∑ j ∈ range n, prodAt (c :: todo) j * prodAt done j := sum_congr rfl fun l _ => by simp only [prodAt_cons]; ring
    rw [line]
    split
    · rename_i t hk
      extract_lets runs
      have : runs () = ∑ j ∈ range n, prodAt (c :: todo) j * prodAt done j := by
        refine (runs_eq (fun j => prodAt todo j * prodAt done j) (fun t x j m => ?_) ..).trans (by simp only [prodAt_cons, Cur.get, hk, Kind.at, zero_add, mul_assoc])
        simp only [ih]
        refine sum_congr rfl fun l _ => ?_
        split <;> simp only [prodAt_append, prodAt_cons, prodAt_move, Cur.get, Kind.at, Tens.at, prodAt, Cur.dx] <;> ring
      split; swap; exact this
      split; swap; exact this
      rename_i h
      simp only [dot_eq, ih, ← sum_phases _ h.1 n, mul_sum, prodAt_cons, prodAt_every, Cur.get, hk, Kind.at, Tens.at, Cur.dx]
      refine sum_congr rfl fun w _ => sum_congr rfl fun j _ => ?_
      rw [mul_add, ← add_assoc c.x, mul_left_comm _ _ j, Nat.add_mul_div_left _ _ h.1, Nat.add_mul_mod_self_left, add_assoc]; ring
    · simp only [ih, prodAt_append, prodAt_cons, prodAt]; exact sum_congr rfl fun l _ => by ring
    · rename_i u hk
      split; · rw [ih, plain]
      rw [cuts_eq (fun _ _ j => prodAt (c :: todo) j * prodAt done j) (fun _ _ j m => ?_) _ _ _ _ _ le_rfl]; · simp
      refine (ih ..).trans (sum_congr rfl fun l hl => ?_)
      simp only [prodAt_append, prodAt_cons, prodAt_move, Cur.get, hk, Kind.at, prodAt, Cur.dx, List.headD_cons, zero_add, one_mul, u.lay_ok, pushAll_get _ (mem_range.1 hl), mul_add, add_assoc]; ring
    · rename_i us hk
      split; swap; rw [ih, plain]
      simp only [ih, prodAt_cons, Cur.get, hk, Kind.at, ‹c.dy = 0›, zero_mul, add_zero]; rfl
    · rw [ih, plain]
theorem long_eq (i n) (cs : List (Cur F)) : long i n cs = ∑ j ∈ range n, prodAt cs (i + j) := by
  unfold long
  split
  rotate_right; split <;> simp [line_eq, prodAt, prodAt_move, *]
  all_goals simp [prodAt_eq, Cur.get, Cur.dx, Cur.dy, Kind.at, pows_eq, pair_eq, Tens.at, mul_add, power_eq, mul_sum, pow_add, pow_mul, mul_assoc, add_assoc]
theorem last_eq (n) (cs : List (Cur F)) : last n cs = ∑ i ∈ range n, prodAt cs i := by
  have := sum_span [] n cs []
  simp only [List.nil_append, ← nest_last] at this
  simp only [last, this]
  split_ifs with h h'
  · simp [h]
  · simp [h']
  rw [long_eq, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [prodAt_parts _ cs, prodAt_eq, prodAt_eq (List.partition ..).1, List.partition_eq_filter_filter]
  congr 2
  exact List.map_congr_left fun c hc => by have := (List.mem_filter.1 hc).2; simp_all [Cur.get]
theorem zip_eq (n m x y) (cs : List (Cur F)) : zip n m x y cs = ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), (if x + i = y + j then 1 else 0) * prodAt (cs.map (Cur.at i)) j := by
  rw [← sum_product']
  simp only [zip, last_eq, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun l _ => (y - x + l, x - y + l)) (by simp; omega) (by simp) (fun q h => ⟨q.1 - (y - x), by simp at h ⊢; omega, by simp at h; ext <;> simp <;> omega⟩) fun l _ => ?_
  simp only [prodAt_eq, List.map_map]
  congr 2; funext c
  simp only [Function.comp, Cur.get, Cur.at, Cur.move, Cur.dx, Cur.dy, List.headD_cons]
  congr 1 <;> ring
theorem nest_perm : ∀ (ns : List ℕ) {cs ds : List (Cur F)}, cs.Perm ds → nest ns cs = nest ns ds
  | [], _, _, h => (h.map _).prod_eq
  | _ :: ns, _, _, h => sum_congr rfl fun _ _ => nest_perm ns (h.map _)
theorem nest_parts (ns i) (more cs : List (Cur F)) : nest ns ((more ++ cs).map (Cur.at i)) =
    prodAt (cs.partition Cur.still).1 i * nest ns ((more ++ (cs.partition Cur.still).2).map (Cur.at i)) := by
  have (l : List (Cur F)) (h : ∀ c ∈ l, c.still) (r) : nest ns (l.map (Cur.at i) ++ r) = prodAt l i * nest ns r := by
    induction l with
    | nil => simp [prodAt]
    | cons c l ih => rw [List.map_cons, List.cons_append, nest_still _ _ _ (by simpa [Cur.at, Cur.still] using h c (.head _)), ih fun c hc => h c (.tail _ hc), at_get, prodAt_cons, mul_assoc]
  rw [List.partition_eq_filter_filter, ← this _ fun c hc => (List.mem_filter.1 hc).2, ← List.map_append]
  exact nest_perm _ (((List.filter_append_perm _ cs).symm.append_left _).trans (List.perm_append_comm_assoc ..) |>.map _)
theorem prodTwo_eq : ∀ (cs : List (Cur F)) i j, prodTwo cs i j = prodAt (cs.map (Cur.at i)) j
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: d :: cs, i, j => by rw [prodTwo, prodTwo_eq (d :: cs), List.map_cons (a := c), prodAt_cons]; simp
theorem decode_eq (p x) (k k' : Kind F) (f : ℕ → ℕ → F) (hf : ∀ a b u v, f a b = k.at a u * k'.at b v) : ∀ ns s sa sb q, digitsOf ns s sa sb = some q → ∀ y a b u v,
    nest ns [⟨.pick p, x, y, s⟩, ⟨k, a, u, sa⟩, ⟨k', b, v, sb⟩] = (if y ≤ p.getD x 0 then decode f 0 q.1 (p.getD x 0 - y) a b else 0) ∧ ∀ r, q.2 < r → decode f 0 q.1 r a b = 0
  | [], _, _, _, _, rfl, y, a, b, u, v => by
    refine ⟨?_, fun r h => if_neg h.ne'⟩
    simp only [nest, List.map, List.prod_cons, List.prod_nil, Cur.get, mul_zero, add_zero, mul_one, decode, ← hf]
    rw [Kind.at]; split_ifs <;> first | omega | simp
  | n :: ns, (0, w) :: s, sa, sb, _, h, y, a, b, u, v => by
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨lt, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    have ih := decode_eq p x k k' f hf ns s _ _ q e
    have dm (r) := Nat.div_add_mod r w; have ml (r) := Nat.mod_lt r (Nat.zero_lt_of_lt lt)
    have dv (r) : (if w = 1 then r else r / w) = r / w := by split <;> simp [*]
    refine ⟨?_, fun r h => ?_⟩
    · simp only [nest, List.map, Cur.at, Cur.dx, Cur.dy, List.headD_cons, List.tail_cons, zero_mul, add_zero, (ih ..).1, decode, dv]
      generalize p.getD x 0 = r
      have := dm (r - y); have := ml (r - y)
      rw [sum_eq_ite ((r - y) / w) fun i _ ne => ite_eq_right_iff.2 fun g => (ih 0 _ _ 0 0).2 _ ?_]
      · simp only [mem_range, Nat.lt_succ_iff, Nat.sub_sub]; split_ifs <;> first | rfl | omega
      · have := Nat.mul_le_mul_left w (lt_of_le_of_ne ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)) ne); rw [Nat.mul_succ] at this; omega
    · rw [decode, dv]; refine ite_eq_right_iff.2 fun g => (ih 0 _ _ 0 0).2 _ ?_
      have := Nat.mul_le_mul_left w g; dsimp only at h; omega
theorem decode_map {α β : Type} (g : α → β) (f z) : ∀ l r a b, g (decode f z l r a b) = decode (fun a b => g (f a b)) (g z) l r a b
  | [], _, _, _ => apply_ite ..
  | _ :: l, _, _, _ => by simp only [decode, apply_ite g, decode_map g f z l]
theorem alike_spec (c a) : ∀ n j, j ≤ alike c a n j ∧ alike c a n j ≤ j + n ∧ ∀ i, j ≤ i → i < alike c a n j → c.getD i 0 / 16777216 = a
  | 0, _ => ⟨le_rfl, le_rfl, fun _ a b => absurd a b.not_ge⟩
  | n + 1, j => by
    have := alike_spec c a n (j + 1)
    rw [alike]; split; swap; · exact ⟨le_rfl, by omega, fun _ a b => absurd a b.not_ge⟩
    exact ⟨by omega, by omega, fun i x y => x.eq_or_lt.elim (· ▸ ‹_›) (this.2.2 i · y)⟩
theorem grouped_eq (d e u : Array F) (c dx) : ∀ fuel x j n acc, n ≤ fuel → grouped d e u c dx fuel x j n acc =
    acc + ∑ i ∈ range n, u.getD (x + dx * i) 0 * (d.getD (c.getD (j + i) 0 / 16777216) 0 * e.getD (c.getD (j + i) 0 % 16777216) 0)
  | 0, _, _, _, _, h => by simp [grouped, Nat.le_zero.1 h]
  | _ + 1, _, _, 0, _, _ => by simp [grouped]
  | fuel + 1, x, j, n + 1, acc, h => by
    have s := alike_spec c (c.getD j 0 / 16777216) (n + 1) j
    have : j < alike c (c.getD j 0 / 16777216) (n + 1) j := by rw [alike, if_pos rfl]; exact (alike_spec ..).1
    rw [grouped, if_neg n.succ_ne_zero, grouped_eq _ _ _ _ _ fuel _ _ _ _ (by omega)]
    generalize alike c _ _ j = k at *
    conv_rhs => rw [show n + 1 = k - j + (n + 1 - (k - j)) by omega, sum_range_add]
    simp only [dot_eq, sum_range_one, sum_mul, mul_add, add_assoc]
    exact congrArg (acc + · + _ ) (sum_congr rfl fun i hi => by rw [s.2.2 (j + i) (by omega) (by have := mem_range.1 hi; omega)]; ring) |> (by simpa only [add_assoc] using ·)
theorem drawn_eq {ns n} {cs : List (Cur F)} {v} (h : drawn ns n cs = some v) : v = ∑ i ∈ range n, nest ns (cs.map (Cur.at i)) := by
  have still : ∀ ns (cs : List (Cur F)) (c : Cur F), c.st.all (· = (0, 0)) → nest ns (cs ++ [c]) = c.get 0 * nest ns cs := fun ns => by
    induction ns with
    | nil => simp [nest, mul_comm]
    | cons _ _ ih => rintro cs ⟨k, x, y, _ | ⟨_, st⟩⟩ h <;> simp_all [nest, mul_sum, Cur.get, Cur.at, Cur.dx, Cur.dy]; exact sum_congr rfl fun _ _ => ih _ _ h.2
  unfold drawn at h
  split at h; swap; · cases h
  rename_i p x y dx s d a _ _ sa e b _ _ sb k z _ dz _ sz
  simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨t, ht, q, hq, ⟨lt, st⟩, rfl⟩ := h
  have kt (x y) : k.at x y = t.at x := by split at ht <;> cases ht <;> rfl
  have get (f : ℕ → ℕ) {i} (h : i < n) : (pushAll f n 0 #[]).getD i 0 = f i := by rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, pushAll_eq]; simp [h]
  generalize hc : decodes _ _ _ _ _ _ _ _ _ _ _ = c
  rw [runs_eq (fun i => d.getD (c.getD i 0 / 16777216) 0 * e.getD (c.getD i 0 % 16777216) 0) fun t x j m => (grouped_eq _ _ _ _ _ _ _ _ _ _ le_rfl).trans ((zero_add _).trans (sum_congr rfl fun i hi => congrArg₂ _ ?_ rfl))]
  · refine sum_congr rfl fun i hi => .trans ?_ (still ns [_, _, _] _ st).symm
    simp only [Cur.at, Cur.get, Cur.dx, Cur.dy, List.headD_cons, List.tail_cons, zero_mul, mul_zero, add_zero, zero_add, kt, (decode_eq _ _ (.look d) (.look e) (fun a b => d.getD a 0 * e.getD b 0) (fun _ _ _ _ => rfl) _ _ _ _ _ hq ..).1,
      ← hc, decodes, Array.mkEmpty_eq, get _ (mem_range.1 hi)]
    congr 1; split; swap; · simp
    rw [decode_map fun c => d.getD (c / 16777216) 0 * e.getD (c % 16777216) 0]
    congr 1; swap; · simp
    ext a b; rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), min_def]; split <;> simp_all [le_of_lt]
  · split; · rfl
    exact pushAll_get _ (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.1 hi).le) _))
theorem fast_eq (ns : List ℕ) (cs : List (Cur F)) : fast ns cs = nest ns cs := by
  induction ns generalizing cs with
  | nil => exact prodAt_eq _ _
  | cons n ns ih =>
    unfold fast
    split <;> cases ‹n :: ns = _›
    · simp only [last_eq, nest_last]; rfl
    iterate 2
      rw [zip_eq]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← nest_last, List.map_cons, prodAt_cons]
      congr 1; simp only [Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at]; simp [eq_comm]
    · rename_i m places x y d cs
      rw [some_eq]
      refine sum_congr rfl fun i _ => .trans ?_ (sum_congr rfl fun j _ => nest_last ..)
      simp only [prodTwo_eq, List.map_cons, prodAt_cons, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, List.headD_cons, List.tail_cons, zero_mul, one_mul, add_zero, ite_mul, decide_eq_true_eq]
      generalize places.getD _ 0 = p
      split
      · rw [sum_eq_single_of_mem (p - y) (mem_range.2 (by omega)) fun j _ _ => if_neg (by omega), if_pos (by omega)]
      · exact (sum_eq_zero fun j hj => if_neg (by have := mem_range.1 hj; omega)).symm
    split; · exact drawn_eq ‹_›
    refine .trans ?_ (sum_span _ _ _ []).symm
    simp only [Loops.Ok.sum, sumFrom_eq, zero_add, ih]
    refine sum_congr rfl fun i _ => ?_
    rw [nest_parts]; split
    · rw [dead_zero ‹_›, zero_mul]
    · rfl
theorem row_eq (n) (cs : List (Cur F)) (acc) : row n cs acc = pushAll (prodAt cs) n 0 acc := by
  have (i : ℕ) : prodAt cs i = prodAt (cs.partition fun c => c.dx = 0 ∧ c.dy = 0).1 0 * prodAt (cs.partition fun c => c.dx = 0 ∧ c.dy = 0).2 i := by
    rw [prodAt_parts _ cs, prodAt_eq, prodAt_eq (List.partition ..).1, List.partition_eq_filter_filter]
    exact congrArg (List.prod · * _) (List.map_congr_left fun c hc => by have := (List.mem_filter.1 hc).2; simp_all [Cur.get])
  simp only [row]; split_ifs; · rfl
  rw [funext this]; split
  · rename_i e; rw [e, ← mul_one (_ * power _ _), ← pow_zero, geo_from]; simp [prodAt, Cur.get, Cur.dx, Cur.dy, Kind.at, power_eq, pow_add, pow_mul, mul_assoc]
  all_goals first | rfl | (rename_i e; rw [e]; rfl)
theorem atPlaces_eq {ns n} {cs : List (Cur F)} {a} (h : atPlaces ns n #[] cs = some a) : a = pushAll (fun i => nest ns (cs.map (Cur.at i))) n 0 #[] := by
  have one : ∀ ns (c d : Cur F), nest ns [c, d] = nest ns [c, d, ⟨.tens .one, 0, 0, []⟩] := fun ns => by induction ns <;> simp [nest, Cur.get, Cur.at, Cur.dx, Cur.dy, Kind.at, Tens.at, *]
  unfold atPlaces at h
  split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;> obtain ⟨q, e, rfl⟩ := h <;> refine congrArg (pushAll · n 0 _) (funext fun i => ?_) <;>
    simp only [List.map, Cur.at, Cur.dx, Cur.dy, List.headD_cons, List.tail_cons, zero_mul, add_zero, one]
  exacts [(decode_eq _ _ _ _ _ (fun _ _ _ _ => (mul_one _).symm) _ _ _ _ _ e ..).1.symm, (decode_eq _ _ _ _ _ (fun _ _ _ _ => rfl) _ _ _ _ _ e ..).1.symm]
theorem growing_eq (s : ℕ → F) (n) : ∀ u (f : ℕ → F) acc, (growing (pushAll s n 0 #[]) n u (pushAll f n 0 #[]) acc).toList = acc.toList ++ (List.range u).map fun i => ∑ j ∈ range n, f j * s j ^ i
  | 0, _, _ => by simp [growing]
  | u + 1, f, acc => by
    rw [growing, Array.mkEmpty_eq, growing_eq s n u, sum_eq, List.range_succ_eq_map, List.map_cons, List.map_map, Array.toList_push, List.append_assoc]
    refine congrArg _ (congrArg₂ List.cons (sum_congr rfl fun j h => ?_) (List.map_congr_left fun i _ => sum_congr rfl fun j h => ?_)) <;> simp only [pushAll_get _ (mem_range.1 h), Nat.succ_eq_add_one] <;> ring
theorem fill_eq (ns us : List ℕ) (cs : List (Cur F)) (acc : Array F) :
    (fill ns us cs acc).toList = acc.toList ++ (box us).map fun l => nest ns (l.foldl (fun cs i => cs.map (Cur.at i)) cs) := by
  have one (u) : box [u] = (List.range (u + 1)).map ([·]) := by rw [box, List.map_eq_flatMap]; rfl
  induction us generalizing cs acc with
  | nil => simp [fill, box, fast_eq]
  | cons u us ih =>
    unfold fill
    split <;> cases ‹u :: us = _›
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at]
    · simp [Vec.lay_ok, pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at]
    · simp [row_eq, pushAll_eq, one, nest_last]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, dotA_eq]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, Vec.dots_ok, sumFrom_zero]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, sumB_eq]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, sum_eq]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, dotV_eq]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, dotC_eq]
    · rw [growing_eq]; simp [one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, power_eq, pow_add, pow_mul, mul_right_comm]
    · simp [pushAll_eq, one, nest, Cur.at, Cur.get, Cur.dx, Cur.dy, Kind.at, sumK_eq]
    · split
      · obtain ⟨e, h⟩ := Option.ite_none_right_eq_some.1 ‹_ = some _›
        obtain rfl := List.isEmpty_iff.1 e
        simp [atPlaces_eq h, pushAll_eq, one]
      clear ‹_ = none›
      simp only [box]
      induction u + 1 with
      | zero => simp
      | succ k ih' => rw [Nat.fold_succ, ih, ih']; simp [List.range_succ, Function.comp_def]
theorem pieces_fold {α β : Type} (n) (f : ℕ → ℕ → α) (g : β → α → β) (all : ℕ → β) (h : ∀ lo top, g (all lo) (f lo top) = all (lo + (top + 1))) :
    (pieces n f).foldl (g · ·.get) (all 0) = all (n + 1) := by
  unfold pieces
  generalize hm : n / 48 + 1 = m
  have (k) (hk : k ≤ n / m + 1) : ((List.range k).map fun j => Task.spawn (prio := .max) fun _ => f (j * m) (min (m - 1) (n - j * m))).foldl (g · ·.get) (all 0) = all (min (k * m) (n + 1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (Nat.le_div_iff_mul_le (show 0 < m by omega)).1 (Nat.le_of_succ_le_succ hk)
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega), min_eq_left (by omega)]
      exact (h ..).trans (congrArg _ (by rw [Nat.succ_mul]; omega))
  rw [this _ le_rfl, min_eq_right (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)))]
theorem team_eq : ∀ (ns us : List ℕ) (cs : List (Cur F)) (acc : Array F), team ns us cs acc = fill ns us cs acc
  | [], [], _, _ => rfl
  | n :: ns, [], cs, acc => by
    rw [team, fill, fast_eq]
    exact congrArg _ (pieces_fold n _ (· + ·) (fun k => ∑ i ∈ range k, nest ns (cs.map (Cur.at i))) fun lo top => by
      simp only [fast_eq, nest, List.map_map, Function.comp_def, move_at, ← sum_range_add fun i => nest ns (cs.map (Cur.at i))])
  | ns, u :: us, cs, acc => by
    have := pieces_fold u (fun lo top => fill ns (top :: us) (cs.map (Cur.move lo)) #[]) (· ++ ·)
      (fun k => acc ++ ((List.range k).flatMap fun i => (box us).map fun l => nest ns (l.foldl (fun cs i => cs.map (Cur.at i)) (cs.map (Cur.at i)))).toArray) fun lo top =>
        Array.toList_inj.1 (by simp [fill_eq, box, List.range_add (n := lo), List.map_flatMap, List.flatMap_map, Function.comp_def, move_at])
    simp only [List.range_zero, List.flatMap_nil, Array.append_empty] at this
    rw [team, this, ← Array.toList_inj, fill_eq]; simp [box, List.map_flatMap, Function.comp_def]
theorem turns_eq {f : ℕ → Array F → Array F} (j : ℕ) (g : ℕ → F) (h : ∀ i acc, (f i acc)[j]? = acc[j]?.map (· + g i)) :
    ∀ n i acc, (turns f n i acc)[j]? = acc[j]?.map (· + ∑ l ∈ range n, g (i + l))
  | 0, _, _ => by simp [turns]
  | n + 1, i, acc => by
    rw [turns, turns_eq j g h n, h, Option.map_map, sum_range_succ']
    congr 1; funext a; simp only [Function.comp, add_assoc, add_comm 1, add_zero]; ring
theorem modify_at (acc : Array F) (o j : ℕ) (a) : (acc.modify o (· + a))[j]? = acc[j]?.map (· + (if o = j then 1 else 0) * a) := by
  rw [Array.getElem?_modify]; split <;> simp
/-- The factor that says where a product lands. -/
def lands (o j : ℕ) (os : List ℕ) : Cur F := ⟨.tie 0, o, j, os.map (·, 0)⟩
theorem lands_at (o j os i) : (lands o j os : Cur F).at i = lands (o + os.headD 0 * i) j os.tail := by cases os <;> simp [lands, Cur.at, Cur.dx, Cur.dy]
theorem strew_eq (j) : ∀ (ns os) (cs : List (Cur F)) o w acc, (strew ns os cs o w acc)[j]? = acc[j]?.map (· + w * nest ns (lands o j os :: cs))
  | [], os, cs, o, w, acc => by simp [strew, modify_at, nest, prodAt_eq, lands, Cur.get, Kind.at]
  | n :: ns, os, cs, o, w, acc => by
    rw [strew]
    split
    · rename_i h
      rw [modify_at, nest_still _ _ _ (by simpa [lands] using h), fast_eq]; simp [lands, Cur.get, Kind.at]
    rw [show nest (n :: ns) (lands o j os :: cs) = _ from sum_span ns (n + 1) cs [_], mul_sum]
    dsimp only
    split <;> refine turns_eq j (fun i => w * nest ns (([lands o j os] ++ cs).map (Cur.at i))) (fun i acc => ?_) ..
    · obtain rfl : ns = [] := List.isEmpty_iff.1 ‹_›
      rw [modify_at, ← nest_last, List.singleton_append, prodAt_cons, ← at_get, lands_at]; simp [lands, Cur.get, Kind.at]
    · rw [nest_parts]
      split
      · rw [dead_zero ‹_›]; simp
      · rw [strew_eq j ns, ← lands_at, mul_assoc]; rfl
end KL.Run
