-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunSound.lean: each step keeps a summand's value. -/
import KL.RunGoOk
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset Function
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F] {e : Env}

theorem factor_at [DecidableEq F] {base y} (h : y < base) : ∀ (t : Tens F) {q}, t.factor base = some q → ∀ x, t.at (base * x + y) = q.1.at x * q.2.at y
  | .one, _, rfl, _ => (one_mul _).symm
  | .last d, _, e, x => by
    obtain ⟨⟨size, all⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    generalize pushAll _ (d.size / base) 0 _ = high at size all ⊢
    by_cases g : x < high.size
    · simpa [Tens.at, div_add h] using List.all_eq_true.1 all (base * x + y) (List.mem_range.2 <| by have := Nat.mul_le_mul_left base g; rw [Nat.mul_succ] at this; omega)
    · have := Nat.mul_le_mul_left base (not_lt.1 g)
      simp [Tens.at, g, show ¬ base * x + y < d.size by omega]
  | .step _ o a t _, _, e, x => by
    obtain ⟨⟨⟨L, rfl⟩, b, rfl⟩, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨q, g, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Tens.at, Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt h), ← Nat.div_div_eq_div_mul, Nat.mod_mul, div_add h, mul_assoc, ← factor_at h t g]
    congr 2; ring
theorem fine_at [DecidableEq F] : ∀ (t : Tens F) x, t.fine.at x = t.at x
  | .step _ o _ t _, _ => congrArg₂ (· * ·) (fine_at o _) (fine_at t _)
  | .one, _ => rfl
  | .last d, x => by
    rw [Tens.fine]; swap; nofun
    split; swap; rfl
    cases e : (Tens.last d).factor 32; rfl
    simpa [Tens.at, Nat.div_add_mod] using (factor_at (Nat.mod_lt x (by decide)) _ e (x / 32)).symm
theorem weight_bounds (he : Ok e) (a : Aff) (v i) :
    a.c + a.weight v * i ≤ a.val (update e v i) ∧ a.val (update e v i) + a.weight v * v.top ≤ a.most + a.weight v * i := by
  have := a.val_le (he.update (v := v) le_rfl); have := a.c_le (update e v 0)
  rw [val_upd] at *; omega
theorem offsets_val (he : Ok e) : ∀ ms, (offsets ms).size = volume (tops (ms.map (·.2))) ∧ (offsets ms).getD (flat (tops (ms.map (·.2))) ((ms.map (·.2)).map e)) 0 = Aff.val e ⟨0, ms⟩
  | [] => ⟨rfl, rfl⟩
  | m :: ms => by
    obtain ⟨a, b⟩ := offsets_val he ms
    have c := flat_lt (In.env he (ms.map (·.2))); have d := flat_lt (In.env he ((m :: ms).map (·.2)))
    simp only [List.map_cons, tops_cons, flat, show ∀ n ns, volume (n :: ns) = (n + 1) * volume ns from fun _ _ => rfl, ← a] at c d ⊢
    rw [offsets, ← Array.length_toList, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, pushAll_eq, List.nil_append, List.getElem?_map, List.getElem?_range d]
    simp only [Option.map_some, Option.getD_some, zero_add, mul_comm (e m.2), (div_add c).1, (div_add c).2, b]; simp [Aff.val]
theorem Go.sound [DecidableEq F] (he : Ok e) {g : Go} {bound} {ns : List (Node F)} {q} (h : g.apply bound ns = some q) : sumOver q.1 (prodN q.2) e = sumOver bound (prodN ns) e := by
  cases g with
  | sum js us vs tasks =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, b, hb, h, rfl⟩ := h
    rw [prodN_pulls hr]
    refine replace he hb _ _ fun e he => ?_
    simp only [Node.val, Kind.at, val_radix, Array.getD_eq_getD_getElem?, table_get he, Option.getD_some]
    exact sumOver_env (us ++ vs) (covers_env h) _ _ _ fun u hu hu' => by simp_all
  | spread js us vs order =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, b, hb, ⟨h1, h2, h3⟩, rfl⟩ := h
    rw [List.isPerm_iff] at h2
    have := List.nodup_append.1 (h2.nodup h3)
    rw [prodN_pulls hr]
    refine replace he hb _ _ fun e he => ?_
    simp only [Node.val, Kind.at, Array.getD_eq_getD_getElem?, scatter_get, Array.getElem?_replicate, radix_lt he, if_true, Option.map_some, Option.getD_some, zero_add]
    rw [← landing he this.1 fun u hu hv => this.2.2 u hu u hv rfl, ← sumOver_perm _ h2]
    refine sumOver_env order (fun e e' h => ?_) _ _ _ fun u hu hu' => absurd hu hu'
    rw [covers_env h1 _ _ h, (radix us).congr fun v hv => h v (h2.mem_iff.2 (by simp_all))]
  | eq js low x =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, cs, h, rfl⟩ := h
    rw [prodN_pulls hr]
    refine sumOver_congr _ he fun e he _ => ?_
    rw [ofTens_val, mul_comm, ← eqCoins_val h, ← eqTens_at cs.length]
    congr 1
    have (h : x.most < 2 ^ (low + cs.length)) : x.val e / 2 ^ low % 2 ^ cs.length = x.val e / 2 ^ low :=
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (pow_add 2 .. ▸ (x.val_le he).trans_lt h))
    split_ifs <;> simp_all [Tens.at]
  | via j js left vs =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, b, hb, h⟩ := h
    split at h
    swap; cases h
    rename_i M x y w hq
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
    rw [prodN_pulls hr]
    refine replace he hb _ _ fun e he => ?_
    simp only [Node.val, Kind.at, M.ok, sumFrom_zero, hq, Array.getD_eq_getD_getElem?, scatter_get, Array.getElem?_replicate]
    rw [sum_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht), Option.map_some, Option.getD_some, zero_add, sumOver_env vs
      (fun e e' h => by rw [covers_env h1 _ _ h, Aff.congr _ fun v hv => h v (h2 hv)]) _ _ e fun u hu hu' => absurd hu hu', ← sumOver_mul], ← sumOver_sum]
    refine sumOver_congr _ he fun e' he' g => ?_
    have := (Aff.val_le he' _).trans_lt h4
    rw [← Aff.congr _ fun v hv => g v (h3 v hv)]
    cases left <;> simp_all [prodN_cons, Node.val, Kind.at]
  | bytes j j' v a g =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, b, hb, h⟩ := h
    split at h
    swap; cases h
    rename_i d x _ w z _ hq
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, rfl⟩ := h
    rw [prodN_pulls hr]
    refine replace he hb _ _ fun e he => ?_
    simp only [Node.val, Kind.at, byteT_eq _ _ _ (Nat.lt_succ_of_le (g.val_le he)) h5, h0, hq, sumOver, prodN, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    refine sum_congr rfl fun i _ => ?_
    simp only [parts, decide_eq_true_eq] at h1 h2
    simp_all [Aff.same_val h1.1, Aff.same_val h2.1, Aff.val_update]
  | tidy =>
    cases h
    rw [sumOver_congr (g := prodN ns) _ he fun e he _ => by simp only [prodN, List.map_map, comp_def, Node.val, norm_val he]; rfl]
    dsimp only
    induction bound generalizing e with
    | nil => rfl
    | cons v vs ih =>
      rw [List.filter_cons]; split
      · exact sum_congr rfl fun i hi => ih (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))
      · have h : v.top = 0 := by simp_all
        rw [ih he, sumOver, h, sum_range_one, ← Nat.le_zero.1 (h ▸ he v), update_eq_self]
  | vanish j =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, h, rfl⟩ := h
    rw [sumOver_eq_zero bound he fun e he _ => by
      have := r.1.val_le he; have := r.2.1.val_le he; have := r.1.c_le e; have := r.2.1.c_le e
      rw [tieAt_val hr, if_neg (by omega), zero_mul]]
    simp [prodN, Node.val, Kind.at]
  | retie j d a b =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, h, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    have := Aff.same_val h.2 e
    simp only [Aff.val_add, Aff.val_scale] at this
    rw [tieAt_val hr, prodN_cons, tied_val, if_congr ((Nat.mul_right_inj h.1.ne').symm.trans (show _ ↔ r.1.val e = r.2.1.val e by omega)) rfl rfl]
  | digits j base a1 a2 b1 b2 =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, h, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    have a := parts_val h.1 he; have b := parts_val h.2 he
    simp only [tieAt_val hr, prodN_cons, tied_val, a.1, b.1, digit_eq a.2 b.2, ite_and_one, mul_assoc]
  | solve j v =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, b, hb, ⟨h1, h2, h3⟩, rfl⟩ := h
    refine b.append_nil ▸ within_last he hb fun _ e he => ?_
    have := Nat.lt_succ_of_le ((Aff.val_le he _).trans h3)
    simp only [sumOver, prodN_put he, tieAt_val hr]
    split_ifs at h2 this ⊢ <;> simp_all [Aff.val_update]
  | narrow j v w lo =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨r, hr, b, hb, ⟨h1, h2, h3, h4⟩, rfl⟩ := h
    refine within_last he hb fun _ e he => ?_
    simp only [sumOver]
    rw [sum_congr rfl fun i hi => by rw [prodN_put (he.update (Nat.le_of_lt_succ (mem_range.1 hi))), val_shift, update_self, prodN_fresh h2],
      ← Nat.add_sub_cancel_left lo (w.top + 1), ← sum_Ico_eq_sum_range fun i => prodN ns (update e v i)]
    refine sum_subset (fun i hi => by simp at hi ⊢; omega) fun i hi hi' => ?_
    have hi := Nat.le_of_lt_succ (mem_range.1 hi)
    have := weight_bounds he r.1 v i; have := weight_bounds he r.2.1 v i
    have := r.1.val_le (he.update hi); have := r.2.1.val_le (he.update hi); have := r.1.c_le (update e v i); have := r.2.1.c_le (update e v i)
    rw [tieAt_val hr, if_neg, zero_mul]
    rw [mem_Ico, not_and_or] at hi'
    rcases hi' with g | g
    · have m (d) := Nat.mul_le_mul_left d (show i ≤ lo - 1 by omega)
      have := m (r.1.weight v); have := m (r.2.1.weight v); split_ifs at h3 <;> omega
    · have m (d) := Nat.mul_le_mul_left d (show lo + w.top + 1 ≤ i by omega)
      have := m (r.1.weight v); have := m (r.2.1.weight v); split_ifs at h4 <;> omega
  | split v v1 v2 =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨b, hb, ⟨h1, h2, h3⟩, rfl⟩ := h
    refine within_last he hb fun _ e he => ?_
    simp only [sumOver, h1, sum_range_mul]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [prodN_put ((he.update (Nat.le_of_lt_succ (mem_range.1 hi))).update (Nat.le_of_lt_succ (mem_range.1 hj))), prodN_fresh fun n hn => (h3 n hn).2, prodN_fresh fun n hn => (h3 n hn).1]
    simp [h2]
  | merge v1 v2 v =>
    simp only [Go.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨b, hb, o, ho, t, ht, ⟨h1, h2, h3⟩, rfl⟩ := h
    refine within_last he hb fun _ e he => ?_
    simp only [sumOver, h1, sum_range_mul]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    have ok := he.update (v := v) (i := (v2.top + 1) * i + j) (by nlinarith)
    rw [ofTens_val, prodN_parts _ ns, prodN_parts _ (List.partition ..).2, asTens_val ho, asTens_val ht, mul_comm, val_var, update_self, update_self, update_of_ne h2, update_self]
    congr 1
    · simp only [prodN, List.map_map, List.partition_eq_filter_filter]
      refine congrArg _ (List.map_congr_left fun n hn => ?_)
      obtain ⟨hn, w⟩ := List.mem_filter.1 hn
      have key (a : Aff) (hv : v ∉ a.vars) (w : a.weight v1 = (v2.top + 1) * a.weight v2) : (a.val fun u => (if u = v2 then var v else if u = v1 then num 0 else var u).val
          (update e v ((v2.top + 1) * i + j))) = a.val (update (update e v1 i) v2 j) := by
        rw [a.congr (e' := update (update e v1 0) v2 ((v2.top + 1) * i + j)) fun u hu => by
          have := ne_of_mem_of_not_mem hu hv
          split_ifs <;> simp_all, val_upd, val_upd _ v2 j, update_comm h2, update_comm h2, val_upd _ v1 i, w]; ring
      have hv := mt has_iff.2 (by simpa using h3 n hn)
      simp only [decide_eq_true_eq, Node.vars, List.mem_append, not_or] at w hv
      rw [comp, sub_val ok, Node.val, key _ hv.1 w.1, key _ hv.2 w.2, Node.val]
    · split
      · rename_i h; rw [List.isEmpty_iff.1 h] at ho ht; cases ho; cases ht; exact (one_mul _).symm
      · rw [Tens.at, (div_add hj).1, (div_add hj).2]
  | peel j a b =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h <;> obtain ⟨h, rfl⟩ := h <;>
      refine sumOver_congr _ he fun e he _ => ?_ <;> rw [prodN_pull hr, ‹r.1 = _›]
    · have := parts_val h he
      simp [ofTens_val, Node.val, Kind.at, Tens.at, this.1, div_add this.2, mul_assoc]
    · simp [prodN_cons, Node.val, Kind.at, Aff.same_val h, power_eq, pow_add, mul_assoc]
  | factor j base a b =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨h, u, hu, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    have := parts_val h he
    rw [prodN_pull hr, ‹r.1 = _›]
    simp [ofTens_val, Node.val, Kind.at, this.1, factor_at this.2 _ hu, mul_assoc]
  | gather j v =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, b, hb, h⟩ := h
    split at h
    swap; cases h
    rename_i places x c u hq
    simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨rfl, h1⟩, l, hl, rfl⟩ := h
    refine b.append_nil ▸ within_last he hb fun _ e he => ?_
    have lt := Nat.lt_succ_of_le (Aff.val_le he ⟨0, x.ms⟩)
    generalize hA : pushAll (fun s => places.getD (x.c + s) 0) _ 0 #[] = A at *
    obtain ⟨hs, hA⟩ : ∃ h, A[Aff.val e ⟨0, x.ms⟩]'h = places.getD (x.val e) 0 := Array.getElem?_eq_some_iff.1 (by
      rw [← hA, ← Array.getElem?_toList, pushAll_eq, List.nil_append, List.getElem?_map, List.getElem?_range lt]; simp [Aff.val])
    have : sumOver [u] (prodN ns) e = (if c ≤ places.getD (x.val e) 0 ∧ places.getD (x.val e) 0 ≤ c + u.top then 1 else 0) * prodN l e := by
      simp only [sumOver, gather_val he hl, prodN_pull hr, hq, Node.val, Kind.at, x.val_update h1, show ∀ e, Aff.val e ⟨c, [(1, u)]⟩ = _ from (val_shift · c u), update_self, ite_mul, one_mul, zero_mul]
      rw [Array.getD_eq_getD_getElem? (i := Aff.val e ⟨0, _⟩), Array.getElem?_map, Array.getElem?_eq_getElem hs, hA]
      split
      · rw [sum_eq_single_of_mem (places.getD (x.val e) 0 - c) (mem_range.2 (by omega)) fun i _ _ => if_neg (by omega), if_pos (by omega)]; rfl
      · exact sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)
    rw [this, sumOver_nil, ← hA]
    split
    · rename_i h; rw [if_pos (of_decide_eq_true (Array.all_eq_true.1 h _ hs)), one_mul]
    · simp [prodN_cons, Node.val, Kind.at, hs]
  | index j a ms =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨h, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    rw [prodN_pull hr, ‹r.1 = _›, prodN_cons]
    simp only [Node.val, Kind.at, viaAt, val_radix, (offsets_val he ms).2, Aff.same_val h, Aff.val_add, one_mul]
  | tile j a b =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨h, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    rw [prodN_pull hr, ‹r.1 = _›, prodN_cons]
    simp [Node.val, Kind.at, Mat.tiles, (parts_val h.1 he).1, div_add ((Aff.val_le he _).trans_lt h.2)]
  | fine j =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    rw [prodN_pull hr, ‹r.1 = _›, prodN_cons]
    simp only [Node.val, Kind.at, fine_at]
  | pad j v w =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, b, hb, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨⟨rfl, h1, h3, h2⟩, rfl⟩ := h
    refine within_last he hb fun _ e he => ?_
    simp only [sumOver]
    rw [sum_congr rfl fun i hi => by rw [prodN_put (he.update (Nat.le_of_lt_succ (mem_range.1 hi))), val_var, update_self, prodN_fresh h2]]
    refine (sum_subset (fun i hi => by simp at hi ⊢; omega) fun i _ hi => ?_).symm
    rw [prodN_pull hr, ‹r.1 = _›]
    simp [Node.val, Kind.at, Array.getElem?_eq_none (h1.trans (not_lt.1 (mt mem_range.2 hi)))]
  | each j js vs s =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, b, hb, h⟩ := h
    split at h
    swap; cases h
    rename_i M x y w hq
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, List.forall_mem_cons] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
    rw [prodN_pulls hr]
    refine replace he hb _ _ fun e he => ?_
    simp only [Node.val, Kind.at, val_var, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, Nat.lt_succ_of_le (he s), if_true, Option.map_some, Option.getD_some, M.ok, sumFrom_zero, hq, scatter_get, Array.getElem?_replicate]
    rw [sum_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht), Option.map_some, Option.getD_some, zero_add, sumOver_congr _ ok_zero fun a ha _ => by rw [prodN_put ha, val_num], sumOver_env vs
      (fun a a' h => by rw [covers_env h1 _ (update a' s (e s)) fun u hu => by by_cases c : u = s <;> simp_all, Aff.congr _ fun v hv => h v (h2 hv)]) _ _ e fun u hu hu' => absurd hu hu', ← sumOver_mul], ← sumOver_sum]
    refine sumOver_congr _ he fun e' he' g => ?_
    have := (Aff.val_le he' _).trans_lt h4
    rw [← Aff.congr _ fun v hv => g v (h3.2 v hv), ← g s h3.1, update_eq_self]
    simp_all [prodN_cons, Node.val, Kind.at]
  | cut j base a b =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    rename_i places x y hq
    obtain ⟨h, rfl⟩ := h
    refine sumOver_congr _ he fun e he _ => ?_
    have a := parts_val h he
    have lt := Nat.lt_succ_of_le (Aff.val_le he ⟨0, x.ms⟩)
    have at' : x.c + Aff.val e ⟨0, x.ms⟩ = x.val e := by simp [Aff.val]
    simp only [prodN_pull hr, hq, prodN_cons, Node.val, Kind.at, pushAll_nat _ lt, at', a.1, ← mul_assoc, ← ite_and_one]
    generalize places.getD _ 0 = w
    refine congrArg (· * _) (if_congr ?_ rfl rfl)
    rw [← digit_eq a.2 (Nat.mod_lt w (by omega)), Nat.div_add_mod]
  | join j j' base =>
    simp only [Go.apply, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    rename_i high x a low x' b hq
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    rw [prodN_pulls hr, hq]
    refine sumOver_congr _ he fun e he _ => ?_
    have lt := Nat.lt_succ_of_le (Aff.val_le he ⟨0, x.ms⟩)
    have at' : x.c + Aff.val e ⟨0, x.ms⟩ = x.val e := by simp [Aff.val]
    have at'' : x'.c + Aff.val e ⟨0, x.ms⟩ = x'.val e := by simp [Aff.val, h1]
    have ha := Aff.val_le he a; have hb := (Aff.val_le he b).trans_lt h2
    rw [prodN_cons, mul_comm]
    simp only [prodN, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Node.val, Kind.at, pushAll_nat _ lt, at', at'', Aff.val_add, Aff.val_scale, ← ite_and_one]
    generalize low.getD _ 0 = l; generalize high.getD _ 0 = w
    refine congrArg (_ * ·) (if_congr ?_ rfl rfl)
    rw [digit_eq hb (Nat.mod_lt _ (by omega))]
    split <;> rename_i g
    · rw [Nat.mod_eq_of_lt g]
    · omega
end KL.Run
