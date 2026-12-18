-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublicOps.lean: the public index in a batch's steps, and the steps that open it under a key. -/
import KL.Guard
import KL.Bytes
import KL.PathsRun
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
abbrev Defined := List (ℕ × List Var × List Term)
namespace Public
/-- The definitions up to the answers. -/
def front : Ops → Defined
  | .define id ps ts o => (id, ps, ts) :: if id = indexAns then [] else front o
  | _ => []
/-- The same, read off the moves. -/
def opening : List Move → List ℕ → Defined
  | [], _ | .draw .. :: _, _ | .send .. :: _, _ | .commit .. :: _, _ | .query .. :: _, _ => []
  | .define id ps ts :: l, shown => if ids ts ⊆ shown then (id, ps, ts) :: if id = indexAns then [] else opening l (id :: shown) else opening l shown
  | .ghost f :: l, shown => if (f.told (· ⊆ shown)).isSome then [] else opening l shown
  | _ :: l, shown => opening l shown
def encoding (x : ℕ) (col i r : Var) : Term := ⟨1, [col], [leaf indexRows [col, r], (.power x, [var col, var i])]⟩
/-- Positions, length and rows, if the last three are rows, word and answers, and each leaf is defined once, without coins. -/
def sizes (D : Defined) : Option (ℕ × ℕ × ℕ) := match D.reverse with
  | (_, [a, s], A) :: (w, [i, r], W@(⟨_, [c], _⟩ :: _)) :: (x, [c', r'], _) :: _ =>
      if [w, x] = [indexWord, indexRows] ∧ W = [encoding dom c i r, one (leaf indexErrors [i, r])] ∧ (∃ d ∈ (A.flatMap (·.bound)).head?, A = [encoding indexZ d a s] ∧ d.top = c.top ∧ [d, a, s].Nodup) ∧
        [a.top, s.top, c'.top, r'.top] = [1, r.top, c.top, r.top] ∧ [c, i, r].Nodup ∧ i.top < 2 ^ 35 ∧ (D.map (·.1) ++ [dom, indexZ, indexErrors]).Nodup ∧ (D.map (·.1)).getLast? = some indexAns ∧ ∀ q ∈ D, names q.2.2 = []
      then some (i.top + 1, c.top + 1, r.top + 1) else none
  | _ => none
/-- What the rows read from outside. -/
def reads : Defined → List ℕ
  | [] => []
  | (id, _, ts) :: l => ids ts ++ if id = indexRows then [] else (reads l).filter (· ≠ id)
def spelled (ans : ℕ → ℕ → ℤ) (a s : Var) : List Term :=
  (List.range (a.top + 1)).flatMap fun x => (List.range (s.top + 1)).map fun y => ⟨ans x y, [], [(.tie 0, [var a, num x]), (.tie 0, [var s, num y])]⟩
def spots (n : ℕ) (made : List (ℕ × ℕ × Made)) : List (ℕ × ℕ) := made.filterMap fun q => match q.2.2 with
  | .spots n' t => if n' = n ∧ made.lookup q.1 = some q.2 then some (q.1, t) else none | _ => none
/-- Behind the answers: the columns are opened where no message waits to be hashed. hot lists the leaves of positions. -/
def later (n rows : ℕ) : Ops → List (ℕ × ℕ) → Bool → Option Ops
  | .reject, _, _ => some .reject
  | .check cs, _, _ => some (.check cs)
  | .draw now counts made o, hot, _ => if indexWord ∈ made.map (·.1) then none else (later n rows o (spots n made ++ hot.filter (·.1 ∉ made.map (·.1))) true).map (.draw now counts made)
  | .send id shape o, hot, _ => if id = indexWord then none else (later n rows o (hot.filter (·.1 ≠ id)) false).map (.send id shape)
  | .commit id a b o, hot, _ => if id = indexWord then none else (later n rows o hot true).map (.commit id a b)
  | .query id f M s i r o, hot, _ => if id = indexWord ∨ f = indexWord then none else (later n rows o (hot.filter (·.1 ≠ id)) true).map (.query id f M s i r)
  | .ghost id g o, hot, clear => if id = indexWord then none else (later n rows o (hot.filter (·.1 ≠ id)) clear).map (.ghost id g)
  | .routine id R o, hot, clear => if id = indexWord then none else (later n rows o (hot.filter (·.1 ≠ id)) clear).map (.routine id R)
  | .define id ps ts o, hot, clear => if id = indexWord then none else if id = indexColumns then match ps, ts with
      | [s, r], [⟨1, [i], [(.leaf M, _), _]⟩] => if clear ∧ ts = [⟨1, [i], [leaf M [s, i], leaf indexWord [i, r]]⟩] ∧ (M, s.top + 1) ∈ hot ∧ [i.top + 1, r.top + 1] = [n, rows] ∧ [s, i, r].Nodup
          then (later n rows o (hot.filter (·.1 ≠ id)) true).map (.query id indexWord M s.top i.top r.top) else none
      | _, _ => none
    else (later n rows o (hot.filter (·.1 ≠ id)) clear).map (.define id ps ts)
/-- **The steps under a key**: the answers are the key's, and the columns are opened. -/
def keyed (n rows : ℕ) (ans : ℕ → ℕ → ℤ) : Ops → Option Ops
  | .define id ps ts o => if id = indexAns then match ps with
      | [a, s] => if a ≠ s then (later n rows o [] true).map (.define id ps (spelled ans a s)) else none
      | _ => none
    else (keyed n rows ans o).map (.define id ps ts)
  | _ => none

variable {p : ℕ} [Big p]
/-- The leaves after these definitions. -/
def lay (ρ : Coins (ZMod p)) : Defined → Leaves (ZMod p) → Leaves (ZMod p)
  | [], σ => σ
  | (id, ps, ts) :: l, σ => lay ρ l (update σ id (bodyVal σ ρ ps [] ts))
/-- **The index's rows.** -/
def rowsOf (D : Defined) (σ : Leaves (ZMod p)) : List ℕ → ZMod p := lay 0 D σ indexRows

/-! ## Proofs -/

variable {G : Ground p} {α : Type} {out : Leaves (ZMod p) → Coins (ZMod p) → α} {n rows : ℕ} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)}
theorem spelled_val {ans} {a s : Var} (h : a ≠ s) : bodyVal σ ρ [a, s] [] (spelled ans a s) = clip [a.top, s.top] fun l => (ans (l.headD 0) (l.getD 1 0) : ZMod p) := by
  refine clip_congr fun l m => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := In.two m
  have u : envAt [a, s] [x, y] a = x := by simp [envAt]
  have v : envAt [a, s] [x, y] s = y := by simp [envAt, h]
  simp only [cube, sumT, spelled, List.map_flatMap, List.map_map, comp_def, Term.val, sumOver, prodF, List.map_cons, List.map_nil, Head.val, var, num, Aff.val, List.sum_cons, List.sum_nil, u, v]
  rw [List.flatMap, List.sum_flatten, List.map_map]
  simp only [comp_def, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [sum_eq_single x (fun b _ e => by simp [e.symm]) (by simp; omega), sum_eq_single y (fun b _ e => by simp [e.symm]) (by simp; omega)]; simp
def Hot (n : ℕ) (hot : List (ℕ × ℕ)) (σ : Leaves (ZMod p)) : Prop := ∀ q ∈ hot, oneHotF (σ q.1) q.2 n
theorem Hot.set {hot} (h : Hot n hot σ) (id x) : Hot n (hot.filter (·.1 ≠ id)) (update σ id x) := fun q m => by
  rw [update_of_ne (of_decide_eq_true (List.mem_filter.1 m).2)]; exact h q (List.mem_of_mem_filter m)
theorem Hot.draw {hot} (pos : 0 < n) (h : Hot n hot σ) (raw made) : Hot n (spots n made ++ hot.filter (·.1 ∉ made.map (·.1))) (make G raw made σ) := fun q m => by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨⟨i, l, x⟩, -, e⟩ := List.mem_filterMap.1 m
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
    obtain ⟨⟨rfl, k⟩, rfl⟩ := e
    rename_i t _; cases t
    simp only [make, k, Option.elim]
    refine fun s hs => ⟨raw l s % _, Nat.mod_lt _ pos, fun j => ?_⟩
    simp only [Made.val, Made.shape, clip, List.forall₂_cons, List.forall₂_nil_left_iff, and_true, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons]
    have := Nat.mod_lt (raw l s) pos
    split_ifs <;> first | rfl | omega
  · rw [make_old (of_decide_eq_true (List.mem_filter.1 m).2)]; exact h q (List.mem_of_mem_filter m)
theorem picked_val {M s i r} (apart : [s, i, r].Nodup) (h : oneHotF (σ M) (s.top + 1) (i.top + 1)) :
    bodyVal σ ρ [s, r] [] [⟨1, [i], [leaf M [s, i], leaf indexWord [i, r]]⟩] = clip [s.top, r.top] fun l => σ indexWord (placeOf (σ M) (i.top + 1) (l.headD 0) :: l.tail) := by
  refine clip_congr fun l m => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := In.two m
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
  obtain ⟨⟨a, b, -⟩, ⟨c, -⟩, -⟩ := apart
  have u : envAt [s, r] [x, y] s = x := by simp [envAt]
  have v : envAt [s, r] [x, y] r = y := by simp [envAt, b]
  obtain ⟨lt, k⟩ := placeOf_hot h (Nat.lt_succ_of_le hx)
  simp [cube, sumT, Term.val, sumOver, prodF, Head.val, leaf, var, Aff.val, u, v, update_of_ne a, update_of_ne (Ne.symm c), k, Nat.le_of_lt_succ lt]
theorem later_sane : ∀ {o hot clear o'}, later n rows o hot clear = some o' → o.sane → o'.sane := by
  intro o; induction o <;> intro hot clear o' e s <;> simp only [later, Option.ite_none_left_eq_some, Option.map_eq_some_iff, Option.some.injEq] at e
  case reject => exact e ▸ s
  case check => exact e ▸ s
  case define ih =>
    obtain ⟨-, e⟩ := e; replace s := Bool.and_eq_true_iff.1 s
    split at e; swap
    · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact Bool.and_eq_true_iff.2 ⟨s.1, ih e s.2⟩
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact (ih e s.2 :)
  case ghost ih => obtain ⟨-, _, e, rfl⟩ := e; replace s := Bool.and_eq_true_iff.1 s; exact Bool.and_eq_true_iff.2 ⟨s.1, ih e s.2⟩
  all_goals rename_i ih; obtain ⟨-, _, e, rfl⟩ := e; exact (ih e s :)
theorem keyed_sane {ans} : ∀ {o o'}, keyed n rows ans o = some o' → o.sane → o'.sane := by
  intro o; induction o <;> intro o' e s <;> simp only [keyed, reduceCtorEq] at e
  rename_i ih; replace s := Bool.and_eq_true_iff.1 s
  split at e
  · split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact Bool.and_eq_true_iff.2 ⟨s.1, later_sane e s.2⟩
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact Bool.and_eq_true_iff.2 ⟨s.1, ih e s.2⟩
theorem lay_append (D D' : Defined) : lay ρ (D ++ D') σ = lay ρ D' (lay ρ D σ) := by induction D generalizing σ; rfl; rename_i ih; exact ih
theorem lay_old {D : Defined} {i} (h : i ∉ D.map (·.1)) : lay ρ D σ i = σ i := by
  induction D generalizing σ; rfl
  rename_i ih; rw [List.map_cons, List.mem_cons, not_or] at h; exact (ih h.2).trans (update_of_ne h.1 ..)
theorem lay_coins {D : Defined} (h : ∀ q ∈ D, names q.2.2 = []) : lay ρ D σ = lay 0 D σ := by
  induction D generalizing σ; rfl
  rename_i q _ ih; rw [List.forall_mem_cons] at h
  rw [lay, lay, ih h.2, show bodyVal σ ρ q.2.1 [] q.2.2 = bodyVal σ 0 q.2.1 [] q.2.2 from congrArg _ (funext fun _ => sumT_congr _ (fun _ _ => rfl) (by simp [h.1]) fun _ _ _ _ => rfl)]
theorem encoding_val {x col i r} (apart : [col, i, r].Nodup) {a b} : (encoding x col i r).val σ ρ (envAt [i, r] [a, b]) = evalF (fun c => σ indexRows [c, b]) (col.top + 1) (σ x [a]) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
  obtain ⟨⟨f, g, -⟩, ⟨h, -⟩, -⟩ := apart
  have u : envAt [i, r] [a, b] i = a := by simp [envAt]
  have v : envAt [i, r] [a, b] r = b := by simp [envAt, h]
  simp [encoding, evalF, Term.val, sumOver, prodF, Head.val, leaf, var, Aff.val, u, v, update_of_ne (Ne.symm f), update_of_ne (Ne.symm g)]
theorem front_moves {cfg} : ∀ {ms z y}, run cfg ms z = some y → front (opsOf cfg ms z) = opening ms z.shown
  | [], z, _, _ => by rw [opsOf]; split <;> rfl
  | m :: ms, z, _, h => by
    rw [run, List.foldlM_cons] at h; obtain ⟨z', e, h⟩ := Option.bind_eq_some_iff.1 h
    have ih := front_moves (cfg := cfg) h
    have side {d f} (k : z.onSide d f = some z') : z'.shown = z.shown := by
      simp only [State.onSide, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at k; obtain ⟨_, -, -, rfl⟩ := k; rfl
    rw [opsOf, e]
    cases m <;> simp only [Move.ops, opening, Option.getD, id, front, decide_eq_true_eq] <;> simp only [step, State.fix, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some, Option.some.injEq] at e
    case define => obtain ⟨-, _, ⟨-, rfl⟩, rfl⟩ := e; split_ifs with c <;> simp_all [front]
    case ghost f =>
      obtain ⟨_, -, -, _, ⟨-, rfl⟩, rfl⟩ := e
      cases c : f.told _ <;> simp only [c, Option.map, Option.isSome, front, if_true, if_false, Bool.false_eq_true] at ih ⊢; exact ih
    case assert | claim | merge | trust => rw [ih, side e]
    case pay => obtain ⟨_, -, e⟩ := e; rw [ih, side e]
    case learn => obtain ⟨_, -, -, rfl⟩ := e; exact ih
    case forget => subst e; exact ih
    case live =>
      obtain ⟨_, -, e⟩ := e; split at e; · cases e; exact ih
      simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; obtain ⟨_, -, -, rfl⟩ := e; exact ih
    case choose => split_ifs at e <;> cases e <;> exact ih
    all_goals obtain ⟨-, rfl⟩ := e; exact ih
theorem keyed_some {ans ans'} : ∀ {o : Ops}, (keyed n rows ans o).isSome = (keyed n rows ans' o).isSome := by
  intro o; induction o <;> simp only [keyed]
  rename_i ih; split; swap; · simp only [Option.isSome_map, ih]
  split; swap; rfl
  split <;> simp only [Option.isSome_map]
/-- **What the last three definitions give.** -/
theorem sizes_ok {D len} (h : sizes D = some (n, len, rows)) : let R := rowsOf D σ
    (0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < len ∧ 0 < rows) ∧ lay ρ D σ = lay 0 D σ ∧ clip [len - 1, rows - 1] R = R ∧ (D.getLast?.map (tops ·.2.1)).getD [] = [1, rows - 1] ∧
    lay 0 D σ indexWord = clip [n - 1, rows - 1] (encoded n len rows (σ dom) R + σ indexErrors) ∧ lay 0 D σ indexAns = encoded 2 len rows (σ indexZ) R := by
  unfold sizes at h; split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, List.cons.injEq, and_true] at h
  rename_i y a s A w i r _ c _ _ x c' r' X pre e
  obtain ⟨⟨⟨rfl, rfl⟩, W, ⟨d, -, rfl, dc, da⟩, ⟨t1, t2, t3, t4⟩, ci, small, apart, last, plain⟩, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨⟩, rfl⟩ := W
  replace e := List.reverse_eq_iff.1 e; simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at e; subst e
  obtain rfl : y = indexAns := by simpa using last
  have old {j} (m : j ∈ [dom, indexZ, indexErrors]) : lay 0 pre.reverse σ j = σ j := lay_old fun k => (List.nodup_append.1 apart).2.2 j (by rw [List.map_append]; exact List.mem_append_left _ k) j m rfl
  intro R
  have r0 : R = bodyVal (lay 0 pre.reverse σ) 0 [c', r'] [] X := by simp (disch := decide) only [R, rowsOf, lay_append, lay, update_of_ne, update_self]
  refine ⟨⟨by omega, small, by omega, by omega⟩, lay_coins plain, by rw [r0, Nat.add_sub_cancel, Nat.add_sub_cancel, ← t3, ← t4]; exact clip_clip _ _, by simp [tops, t1, t2], ?_, ?_⟩ <;>
    simp (disch := decide) only [lay_append, lay, update_of_ne, update_self, ← r0, Nat.add_sub_cancel, encoded]
  · refine clip_congr fun l m => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := In.two m
    have ne : i ≠ r := by simp at ci; exact ci.2
    erw [cube, sumT_cons, encoding_val ci]; rw [Pi.add_apply, clip_in _ (In.pair hu hv), ← old (j := dom) (by decide), ← old (j := indexErrors) (by decide)]
    simp (disch := decide) [sumT, one, Term.val, sumOver, prodF, Head.val, leaf, var, Aff.val, show envAt [i, r] [u, v] i = u by simp [envAt], show envAt [i, r] [u, v] r = v by simp [envAt, ne], update_of_ne]
  · rw [bodyVal, show tops [a, s] = [1, r.top] by simp [tops, t1, t2]]
    refine clip_congr fun l m => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := In.two m
    rw [cube, sumT_cons, encoding_val da, dc, ← old (j := indexZ) (by decide)]
    simp (disch := decide) [sumT, update_of_ne]
/-- The rows follow from what they read. -/
theorem rows_congr : ∀ {D : Defined} {σ σ' : Leaves (ZMod p)}, (D.map (·.1)).Nodup → indexRows ∈ D.map (·.1) → (∀ i ∈ reads D, σ i = σ' i) → rowsOf D σ = rowsOf D σ'
  | (id, ps, ts) :: l, σ, σ', once, m, h => by
    have e : bodyVal σ 0 ps [] ts = bodyVal σ' 0 ps [] ts := congrArg _ (funext fun _ => sumT_congr _ (fun i k => h i (List.mem_append_left _ k)) (fun _ _ => rfl) fun _ _ _ _ => rfl)
    rw [List.map_cons, List.nodup_cons] at once
    by_cases c : id = indexRows
    · subst c; simp only [rowsOf, lay, lay_old once.1, update_self, e]
    refine rows_congr (σ := update σ id _) (σ' := update σ' id _) once.2 ((List.mem_cons.1 m).resolve_left (Ne.symm c)) fun i k => ?_
    by_cases u : i = id; · simp only [u, update_self, e]
    rw [update_of_ne u, update_of_ne u]
    exact h i (List.mem_append_right _ (by rw [if_neg c]; exact List.mem_filter.2 ⟨k, decide_eq_true u⟩))
end Public
end KL
