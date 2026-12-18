-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Site
/- The kernel's look-ups and normal forms give what KL/Lots asks. -/
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
namespace Tree
variable {α : Type} {p : α → Bool}
theorem onto_eq : ∀ (T : Tree α) t, T.onto t = T.toList ++ t
  | nil, _ => rfl
  | node l x r, t => by rw [toList, onto, onto, onto_eq l, onto_eq l (_ :: _), onto_eq r, onto_eq r []]; simp
theorem mem_node {l r : Tree α} {x y} : y ∈ (node l x r).toList ↔ y ∈ l.toList ∨ y = x ∨ y ∈ r.toList := by rw [toList, onto, onto_eq, onto_eq]; simp
theorem last_or {key k x} : ∀ {T : Tree α} {y}, T.last key k y = some x → x ∈ T.toList ∨ y = some x
  | nil, _, h => .inr h
  | node l z r, y, h => by
    rw [last] at h; rw [mem_node]; cases c : Nat.ble (key z) k <;> rw [c] at h
    · exact (last_or h).imp_left .inl
    · exact .inl (.inr ((last_or h).symm.imp_left fun e => (Option.some.inj e).symm))
theorem last_mem {key k x} {T : Tree α} (h : T.last key k none = some x) : x ∈ T.toList := (last_or h).resolve_right nofun
theorem all_mem : ∀ {T : Tree α}, T.all p → ∀ x ∈ T.toList, p x
  | nil, _, _, m => nomatch m
  | node .., h, x, m => by
    simp only [all, Bool.and_eq_true] at h; obtain m | rfl | m := mem_node.1 m; exacts [all_mem h.1 x m, h.2.1, all_mem h.2.2 x m]
theorem all_node {l r : Tree α} {x} (a : l.all p = true) (b : p x = true) (c : r.all p = true) : (node l x r).all p = true := by rw [all, a, b, c]; rfl
end Tree
theorem picked {α : Type} {ls : List (List α)} {k x} (h : pick ls k = some x) : x ∈ ls.flatten :=
  let ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h; List.mem_flatten.2 ⟨_, List.mem_of_getElem? a, List.mem_of_getElem? b⟩
theorem counts_ok : ∀ {l i n}, counts i l n → i + l.length = n ∧ ∀ q ∈ l.zipIdx i, q.1 = q.2
  | [], _, _, h => ⟨Nat.eq_of_beq_eq_true h, nofun⟩
  | k :: l, i, n, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h; cases Nat.eq_of_beq_eq_true a; have := counts_ok b
    exact ⟨by rw [List.length_cons]; omega, List.forall_mem_cons.2 ⟨rfl, this.2⟩⟩
theorem rising_ok {α : Type} {lo hi : α → ℕ} : ∀ {l i}, rising lo hi i l → (∀ x ∈ l, i ≤ lo x ∧ lo x ≤ hi x) ∧ l.Pairwise (hi · < lo ·)
  | [], _, _ => ⟨nofun, .nil⟩
  | x :: l, i, h => by
    simp only [rising, Bool.and_eq_true, Nat.ble_eq] at h; have := rising_ok h.2.2
    exact ⟨List.forall_mem_cons.2 ⟨⟨h.1, h.2.1⟩, fun y m => have := this.1 y m; by omega⟩, .cons (fun y m => (this.1 y m).1) this.2⟩
/-- Halving finds the run in which x lies. -/
theorem sought {α : Type} {lo hi : α → ℕ} {l : List α} (up : (∀ x ∈ l, lo x ≤ hi x) ∧ l.Pairwise (hi · < lo ·)) {x} {f : ℕ → ℕ → ℕ} (zero : ∀ i, f 0 i = i)
    (step : ∀ n i, f (n + 1) i = f n (if l.toArray[i + 2 ^ n]?.any (lo · ≤ x) then i + 2 ^ n else i)) {g} (m : g ∈ l) (at' : lo g ≤ x ∧ x ≤ hi g) {n} (few : l.length ≤ 2 ^ n) : l.toArray[f n 0]? = some g := by
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
  suffices ∀ n i, i ≤ j → j < i + 2 ^ n → f n i = j by rw [this n 0 (by omega) (by omega)]; simp
  intro n; induction n with
  | zero => intro i a b; rw [zero]; omega
  | succ n ih =>
    intro i a b; rw [step, List.getElem?_toArray]; rw [pow_succ] at b
    by_cases c : i + 2 ^ n ≤ j
    · rw [List.getElem?_eq_getElem (by omega), if_pos, ih _ c (by omega)]
      obtain rfl | c := c.eq_or_lt; · simpa using at'.1
      have := List.pairwise_iff_getElem.1 up.2 _ _ (by omega) lt c; have := up.1 _ (List.getElem_mem (show i + 2 ^ n < _ by omega)); simp; omega
    · rw [if_neg, ih _ a (by omega)]
      simp only [Option.any_eq_true, List.getElem?_eq_some_iff, decide_eq_true_eq]; rintro ⟨_, ⟨u, rfl⟩, v⟩
      have := List.pairwise_iff_getElem.1 up.2 _ _ lt u (by omega); omega
namespace Site
variable {C : Site} {p : ℕ} [Big p] {w : List ℕ → ℤ} {e : Env}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
structure Sorted (C : Site) : Prop where
  find {a g} : C.find a = some g → C.M.find a = some g
  same {a b g g'} : C.find a = some g → C.find b = some g' → g.c = g'.c → g = g'
  owner {a b k} : C.owner a b = some k → C.P.owner a b = some k
  apart : C.P.apart
  one : ∀ x ∈ C.lots.toList, ∀ y ∈ C.lots.toList, x.code = y.code → x = y
theorem sorted {ones} (c : C.ordered ones) : C.Sorted := by
  simp only [ordered, Bool.and_eq_true, List.isEmpty_iff, List.drop_eq_nil_iff] at c; obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, -⟩, n, n'⟩, -⟩ := c
  replace a := rising_ok a; replace b := rising_ok b; replace c := rising_ok c
  have find {a g} (h : C.find a = some g) : C.M.find a = some g := by
    obtain ⟨h, k⟩ := Option.filter_eq_some_iff.1 h; obtain ⟨y, h', rfl⟩ := Option.map_eq_some_iff.1 h; have u := of_decide_eq_true k; have := a.c_le (·.top)
    exact Option.filter_eq_some_iff.2 ⟨sought (lo := (·.c)) (hi := fun g => g.c + g.top) ⟨fun _ _ => Nat.le_add_right .., List.pairwise_map.2 b.2⟩ (fun _ => rfl) (fun _ _ => rfl)
      (List.mem_map_of_mem (Tree.last_mem h')) ⟨u.1, this.trans u.2⟩ (by rw [List.length_map]; omega), k⟩
  have one {α} {l : List α} {lo hi : α → ℕ} (k : (∀ x ∈ l, 0 ≤ lo x ∧ lo x ≤ hi x) ∧ l.Pairwise (hi · < lo ·)) : ∀ x ∈ l, ∀ y ∈ l, lo x = lo y → x = y :=
    have : Std.Symm fun x y => lo x = lo y → x = y := ⟨fun _ _ h e => (h e.symm).symm⟩
    fun _ a _ b => List.Pairwise.forall_of_forall (R := fun x y => lo x = lo y → x = y) (fun _ _ _ => rfl) (k.2.imp_of_mem fun m _ h e => have := k.1 _ m; by omega) a b
  refine ⟨find, fun u v e => ?_, fun h => ?_, decide_eq_true (List.Pairwise.isChain (a.2.imp_of_mem fun _ m h => ⟨h, (a.1 _ m).2⟩)), one c⟩
  · obtain ⟨x, u', rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 u).1; obtain ⟨y, v', rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 v).1
    rw [one b x (Tree.last_mem u') y (Tree.last_mem v') e]
  obtain ⟨y, h', rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨h, k⟩ := Option.filter_eq_some_iff.1 h'; replace k := of_decide_eq_true k
  exact Option.map_eq_some_iff.2 ⟨y, Option.filter_eq_some_iff.2 ⟨sought (lo := (·.1)) (hi := (·.2.1)) ⟨fun x m => (a.1 x m).2, a.2⟩ (fun _ => rfl) (fun _ _ => rfl) (Tree.last_mem h) ⟨k.2.1, by omega⟩ (by omega),
    decide_eq_true ⟨k.1, k.2.1, k.2.2.2⟩⟩, rfl⟩
theorem down_val (a : Aff) : (down a).val e = a.val e := by simp only [down, Aff.val, ((List.perm_insertionSort _ a.ms).map _).sum_eq]
variable (s : C.Sorted)
include s
theorem mark_ok {f a g} (h : C.mark f = some (a, g)) : C.M.mark f = some (a, g) ∧ C.find a = some g := by
  unfold mark at h; split at h; swap; · cases h
  obtain ⟨r, k⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨_, j, ⟨⟩⟩ := Option.map_eq_some_iff.1 k; exact ⟨(if_pos r).trans (by rw [s.find j]; rfl), j⟩
theorem leads_ok {z} : ∀ {n c}, C.leads z n c → C.M.leads z n c
  | 0, _, h => h
  | n + 1, c, h => by
    simp only [leads, Marks.leads, decide_eq_true_eq, Option.any_eq_true, List.any_eq_true] at h ⊢
    exact h.imp_right fun ⟨g, a, b, x, m, k⟩ => ⟨g, s.find a, b, x, m, leads_ok k⟩
theorem implied_ok {fs f} (h : C.implied fs f) : C.M.implied fs f := by
  simp only [implied, Marks.implied, decide_eq_true_eq, Option.any_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨⟨b, F⟩, k, c⟩ := h
  exact ⟨_, (mark_ok s k).1, c.imp (.imp_right fun ⟨x, m, l⟩ => ⟨x, m, leads_ok s l⟩) fun ⟨g, m, ⟨a, G⟩, u, c⟩ => ⟨g, m, _, (mark_ok s u).1, c.imp (.imp_left (s.same (mark_ok s u).2 (mark_ok s k).2)) (.imp_right (leads_ok s))⟩⟩
theorem fits_ok {bits x} (c : C.fits bits x) : x.fits C.M bits ∧ x.counts C.M = C.counted x := by
  simp only [fits, decide_eq_true_eq, List.all_eq_true, Option.all_eq_true, Option.isSome_iff_exists] at c
  refine ⟨decide_eq_true ⟨c.1, List.all_eq_true.2 fun f m => ?_⟩, List.map_congr_left fun q m => ?_⟩
  · obtain ⟨q, m', k⟩ := List.mem_filterMap.1 m; obtain ⟨k', o, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨g, u⟩ := c.2 q m' k' o; simp [Marks.mark, Marks.word, s.find u]
  · cases o : q.1.mask; · rfl
    obtain ⟨g, u⟩ := c.2 q m _ o; simp only [Option.bind_some, u, s.find u]
theorem placed_ok {k} {x : Plot × List Aff} (a : x.1.a.ms.Pairwise (·.1 ≥ ·.1)) (b : x.1.b.ms.Pairwise (·.1 ≥ ·.1)) (c : C.placed k x) : C.P.placed [C.columns, C.last] k x := by
  simp only [placed, Estates.placed, Estates.owned, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true, Consts.ofList_get] at c ⊢
  obtain ⟨⟨u, v, z, h⟩, l, f, n, o⟩ := c
  refine ⟨⟨by rwa [Aff.tells, List.mergeSort_of_pairwise (by simpa using a)], by rwa [Aff.tells, List.mergeSort_of_pairwise (by simpa using b)], .cons z.1 (.cons z.2 .nil), h⟩, ⟨l, f, fun q m => ⟨_, s.owner (o q m), rfl⟩⟩, l, f, fun q m => ?_⟩
  obtain ⟨y, k⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, List.mem_reverse.2 (List.mem_map_of_mem (f := fun q : List ℕ × ℤ => (q.1.take 2, q.1)) m), beq_self_eq_true _⟩)
  obtain ⟨q', m', r⟩ := List.mem_map.1 (List.mem_reverse.1 (Consts.looked k)); obtain ⟨r', rfl⟩ := Prod.mk.inj r
  rw [k, List.inj_on_of_nodup_map n m' m r']
variable (h : C.M.Hold w)
include h
theorem absorb_val (he : Ok e) : ∀ l done, prodF (σ w) 0 (C.absorb done l) e = prodF (σ w) 0 (done ++ l) e
  | [], _ => by simp [absorb]
  | f :: l, done => by rw [absorb, absorb_val he l, prodF_perm (List.perm_middle (a := f))]; split_ifs with c; exacts [(Marks.implied_val h he (implied_ok s c)).symm, rfl]
omit h s in
theorem absorb_sub {f} : ∀ {l done}, f ∈ C.absorb done l → f ∈ done ++ l
  | [], _, m => by simpa [absorb] using m
  | g :: l, done, m => by have := absorb_sub (l := l) m; split_ifs at this <;> simp only [List.mem_append, List.mem_cons] at this ⊢ <;> tauto
variable {τ : Leaves (ZMod p)} (low : ∀ i < far, τ i = fun l => (w l : ZMod p)) {D} (hD : Ev.Defs.Hold τ 0 D)
include low hD
attribute [local irreducible] Ev.Eqn.opened in
theorem rounds_at {Q : ZMod p → Prop} {G} : ∀ n ts, (∀ e, Ok e → Q (sumT τ e (C.rounds p G D n ts) 0)) → ∀ e, Ok e → Q (sumT τ e ts 0)
  | 0, _, c => c | _ + 1, [], c => c
  | n + 1, t :: ts, c => fun e he => by
    refine (Ev.Eqn.opened_iff (G := G) (P := fun _ => Q) (q := ⟨none, [], t :: ts⟩) hD).1 (fun e he => ?_) e ⟨he, nofun⟩
    refine (congrArg Q (sumT_map _ _ fun t _ => ?_)).mp (rounds_at n _ c e he.1)
    split_ifs with k; swap; · rfl
    have same (t : Term) (k : ∀ i ∈ ids [t], i < far) : t.val τ 0 e = t.val (σ w) 0 e := by simpa using sumT_congr (e := e) (e' := e) (ρ := 0) [t] (fun i m => show τ i = (σ w) i from low i (k i m)) (fun _ _ => rfl) fun _ _ _ _ => rfl
    rw [same t k, same _ fun i m => k i (by simp only [ids, List.flatMap_singleton, List.mem_flatMap] at m ⊢; exact m.imp fun _ => .imp_left (absorb_sub (done := [])))]
    exact congrArg (_ * ·) (sumOver_congr _ he.1 fun x hx _ => absorb_val s h hx ..)
attribute [local irreducible] rounds in
theorem nil_at {ts} (c : C.nil p D ts) (he : Ok e) : sumT τ e ts 0 = 0 := by
  refine rounds_at (Q := (· = 0)) (G := Ev.guide) s h low hD 4 _ (fun e he => ?_) e he
  simp only [nil, decide_eq_true_eq, List.any_eq_true, Option.any_eq_true, List.all_eq_true, List.mem_range] at c
  obtain c | ⟨v, -, c⟩ := c; · rw [c, sumT_nil]
  obtain ⟨q, k, c⟩ := c _ (Nat.lt_succ_of_le (he v)); have := (Ev.Eqn.sub_at («σ» := τ) (i := 0) k e).2.2
  rw [val_update_var, val_num, update_eq_self] at this; exact this ▸ rounds_at (Q := (· = 0)) s h low hD 4 _ (fun _ _ => by rw [c, sumT_nil]) e he
omit low hD in
attribute [local irreducible] nil in
theorem nilEx_ok (pr : (p : ℤ) = prime) {E a} (c : C.nilEx p E a) (he : Ok e) : prime ∣ a.val (Bridge.least (Bridge.read E (σ w))) e := by
  obtain ⟨ts, k, c⟩ := (Option.any_eq_true ..).1 c
  have := nil_at s h (fun _ => plus_low) (Ev.Defs.hold (List.forall_mem_map.2 fun q m => let ⟨_, _, m⟩ := List.mem_filterMap.1 m
    entryDef_holds (U := Bridge.read E (σ w)) («σ» := σ w) (i := 0) m rfl fun j k => plus_low (of_decide_eq_true k ▸ by decide))) c he
  rwa [Ev.lower_val _ e k, sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pr] at this
end Site
end KL.Lots
