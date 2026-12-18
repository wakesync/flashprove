-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Polys.lean is sound. -/
import FV.Lower.Polys
import FV.Sound.Contract
namespace FV.Low
variable {R : Base} {ν : Values}

namespace Polys
open Op.Polys (step)

theorem steps {K α : Type} [CommRing K] (cell : List K → ℕ → K) (code : α → List ℕ) (sums : List (List α)) (l : List K) :
    (sums.flatMap fun sum => sum.flatMap (fun m => (code m).map (· + 2) ++ [0]) ++ [1]).foldl (step cell) (l, 0, 1) =
      (sums.foldl (fun l sum => l ++ [(sum.map fun m => ((code m).map (cell l)).prod).sum]) l, 0, 1) := by
  have product (m : List ℕ) (l s p) : (m.map (· + 2)).foldl (step cell) (l, s, p) = (l, s, p * (m.map (cell l)).prod) := by
    induction m generalizing p with
    | nil => simp
    | cons c m ih => rw [List.map_cons, List.foldl_cons, step, ih]; simp [mul_assoc]
  have sum (ms : List α) (l s) : (ms.flatMap fun m => (code m).map (· + 2) ++ [0]).foldl (step cell) (l, s, 1) =
      (l, s + (ms.map fun m => ((code m).map (cell l)).prod).sum, 1) := by
    induction ms generalizing s with
    | nil => simp
    | cons m ms ih => rw [List.flatMap_cons, List.foldl_append, List.foldl_append, product, List.foldl_cons, List.foldl_nil, step, ih]; simp [add_assoc]
  induction sums generalizing l with
  | nil => simp
  | cons ms sums ih => rw [List.flatMap_cons, List.foldl_append, List.foldl_append, sum, List.foldl_cons, List.foldl_nil, step, ih]; simp

noncomputable def value (R : Base) (ν : Values) (m : List Cell) : (R.on ν).K := (m.map fun c => (ν c.1).tab (R.on ν) c.2).prod
/-- The entries l, and one more. -/
noncomputable def grown (l : List (R.on ν).K) (sum : List Product) := l ++ [(sum.map fun m => value R ν m.1 * m.2.elim 1 (l.getD · 0)).sum]

theorem cells_val {a m all} (h : cells a m = some all) (more) : value R ν m.1 * m.2.elim 1 ((a.toList.map (value R ν) ++ more).getD · 0) = value R ν all := by
  obtain ⟨m, _ | k⟩ := m; cases h; exact mul_one _
  obtain ⟨_, there, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.1 there
  simp [value, List.getElem?_append_left, lt]
theorem ends_val {b} : ∀ {ends : List Product} {a}, ends.foldlM (fun a m => (cells a m).map a.push) a = some b →
    (ends.map ([·])).foldl grown (a.toList.map (value R ν)) = b.toList.map (value R ν)
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, all, rfl⟩ := Option.map_eq_some_iff.1 first
    rw [← ends_val rest, List.map_cons, List.foldl_cons, grown]; simp [← cells_val all []]
theorem sums_val {a parted} : ∀ {sums : List (List (List Cell))} (more), (∀ m ∈ sums.flatten, cells a (parted m) = some m) →
    (sums.map (·.map parted)).foldl grown (a.toList.map (value R ν) ++ more) = a.toList.map (value R ν) ++ (more ++ sums.map fun sum => (sum.map (value R ν)).sum)
  | [], _, _ => by simp
  | sum :: _, more, h => by
    rw [List.map_cons, List.foldl_cons, grown, List.append_assoc, sums_val _ fun m hm => h m (List.mem_append_right _ hm), List.map_map, Function.comp_def,
      List.map_congr_left (g := value R ν) fun m hm => cells_val (h m (List.mem_append_left _ hm)) more]; simp

theorem table_ok {sums} : (table R sums).Post ν fun r => ∀ i sum, sums[i]? = some sum → (ν r.1).tab (R.on ν) (r.2 + i) = (sum.map (value R ν)).sum := by
  unfold table; extract_lets met key sorted parts all args; clear_value parts key
  mb found_ok => a ends
  mb need_ok => _ ⟨few, parted⟩
  refine .map (emit_ok.mono fun r h i sum there => ?_)
  replace h : ν r = Op.Polys.eval (R.on ν) (args.map ν) (all.flatMap fun sum => sum.flatMap (fun m => (words args m).map (· + 2) ++ [0]) ++ [1]) := by cases R <;> exact h
  have lt := (List.getElem?_eq_some_iff.1 there).1
  rw [h, Op.Polys.eval, Op.Polys.after, steps, List.foldl_ext _ grown, List.foldl_append, show List.foldl grown [] _ = _ from ends_val ends, ← List.append_nil (a.toList.map _), sums_val _ parted,
    Val.tab_table _ (by simpa [sorted] using lt)]
  · simp only [sorted, List.getD_eq_getElem?_getD, List.nil_append, List.map_map]
    rw [List.getElem?_append_right (by simp), List.getElem?_map, show _ - _ = i by simp, there]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun m _ => ((m.mergeSort_perm _).map _).prod_eq))
  refine fun l sum hs => congrArg (l ++ [List.sum ·]) (List.map_congr_left fun m hm => ?_)
  rw [words, List.map_append, List.prod_append, List.map_map]
  refine congrArg₂ _ (congrArg List.prod (List.map_congr_left fun c hc => ?_)) ?_
  · have := List.idxOf_lt_length_of_mem (show c.1 ∈ args from List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_flatMap_of_mem (List.mem_flatten_of_mem hs hm) hc)))
    rw [Function.comp, Op.Polys.cell, show (args.idxOf c.1 + 16384 * c.2) % 16384 = args.idxOf c.1 by omega, if_neg (by omega), show (args.idxOf c.1 + 16384 * c.2) / 16384 = c.2 by omega]
    simp [this]
  · cases m.2 <;> simp [Op.Polys.cell, Nat.add_mul_div_left]

theorem parted_val (e) : ∀ fs, product R ν fs e = value R ν (parted fs).1 * product R ν (parted fs).2 e
  | [] => by simp [parted, value]
  | f :: fs => by
    rw [product_cons, parted_val e fs, parted.eq_def (f :: fs)]; dsimp only; split
    · simp [value, Fac.val, Kind.val, mul_assoc]
    · simp only [product_cons]; ring
theorem sameKind_eq {a b} (h : sameKind a b) : a = b := by unfold sameKind at h; split at h <;> simp_all
theorem sameFactors_eq : ∀ {fs gs}, sameFactors fs gs → fs = gs
  | [], [], _ => rfl
  | ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, h => by
    simp only [sameFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [sameKind_eq h.1.1, h.1.2, sameFactors_eq h.2]
theorem same_eq : ∀ {j k}, same j k → j = k
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by
    simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1, sameFactors_eq h.1.1.2, h.1.2, h.2]

theorem scaled_val {j : Job} {c : ℤ} {a fs} (h : ∀ e, product R ν fs e = a * product R ν j.fs e) (l) :
    Job.val R ν ⟨c * j.coef, j.vars, j.out, fs⟩ l = c * a * j.val R ν l := by
  simp only [Job.val, h, ← mul_ite_zero, KL.sumOver_mul, Int.cast_mul]; ring
theorem times_val (j c cells l) : (times j c cells).val R ν l = c * value R ν cells * j.val R ν l :=
  scaled_val (fun e => by rw [product_append]; simp [product, value, factor, Function.comp_def]) l

noncomputable def weight (R : Base) (ν : Values) (g : Group) : (R.on ν).K := (g.2.map fun m => (m.1 : (R.on ν).K) * value R ν m.2).sum
noncomputable def all (R : Base) (ν : Values) (l : List ℤ) (gs : List Group) : (R.on ν).K := (gs.map fun g => weight R ν g * g.1.val R ν l).sum

theorem enter_val {j m} (l) : ∀ {fuel gs new}, enter j m fuel gs = some new → all R ν l new = m.1 * value R ν m.2 * j.val R ν l + all R ν l gs
  | 0, _, _, h | _ + 1, [], _, h => by simp [enter] at h
  | _ + 1, g :: gs, _, h => by
    rw [enter] at h; split_ifs at h with equal
    · cases h; simp [all, weight, same_eq equal]; ring
    · obtain ⟨rest, later, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (congrArg (_ + ·) (enter_val l later)).trans (add_left_comm ..)
theorem add_val (j gs l) : all R ν l (add j gs) = j.val R ν l + all R ν l gs := by
  have parts := scaled_val (R := R) (ν := ν) (j := ⟨1, j.vars, j.out, (parted j.fs).2⟩) (c := j.coef) (parted_val · j.fs) l
  rw [mul_one] at parts
  rw [show j.val R ν l = _ from parts, add]
  rcases h : enter _ _ _ gs with _ | new
  · simp [all, weight]
  · exact enter_val l h

theorem cellsOf_ok {m} : (cellsOf R m).Post ν fun cells => value R ν cells = m.1 * value R ν m.2 := by
  refine .ite (fun h => .pure ?_) fun _ => .map (Contract.constant_ok.mono fun r h => by simp [value, h])
  rw [← Contract.ofWord_word m.1 fun _ _ => h.trans_lt one_lt_two, h, Contract.ofWord_one, one_mul]
theorem weight_ok {g : Group} : (g.2.mapM (cellsOf R)).Post ν fun sum => (sum.map (value R ν)).sum = weight R ν g := by
  refine (M.Post.mapM fun _ _ => cellsOf_ok).mono fun sum each => ?_
  unfold weight; generalize g.2 = ms at each
  induction each with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.sum_cons, h, ih]
end Polys

open Polys in
theorem gathered_ok {js} : (gathered R js).Post ν fun ks => total R ν ks = total R ν js := by
  have grouped (l) : total R ν js l = all R ν l (js.foldr add []) := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.foldr_cons, add_val, ← ih]; rfl
  unfold gathered; generalize js.foldr add [] = groups at grouped
  refine .ite (fun _ => .pure rfl) fun _ => .tryCatch ?_ fun _ => .pure rfl
  mb M.Post.mapM (fun _ _ => weight_ok) => sums each
  mb table_ok => r entries
  refine .pure (funext fun l => ?_)
  rw [grouped, all, ← ((List.filter_append_perm (worth R) groups).map _).sum_eq, List.map_append, List.sum_append, total_append, Pi.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [total]
    refine congrArg List.sum (List.ext_getElem ?_ fun i _ hi => ?_); simp
    rw [List.length_map] at hi
    have := (entries i _ (List.getElem?_eq_getElem (each.length_eq ▸ hi))).trans (each.get hi _)
    simp only [List.getElem_map, List.getElem_zipIdx, times_val, zero_add]
    simp only [value, List.map_singleton, List.prod_singleton, this, Int.cast_one, one_mul]; rfl
  · induction groups.filter (!worth R ·) with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons, total_append, Pi.add_apply, ih]
      simp [total, Function.comp_def, times_val, weight, List.sum_map_mul_right]
end FV.Low
