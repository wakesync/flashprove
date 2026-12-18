-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Estates.lean: beside fixed words, a committed word holds any values at places that don't meet. -/
import KL.FewRows
namespace KL
open Function
def Aff.part (p : ℕ × Var → Bool) (c : ℕ) (a : Aff) : Aff := ⟨c, a.ms.filter p⟩
theorem Aff.val_part (e p) (a : Aff) : a.val e = (a.part p ((a.part (!p ·) a.c).val e)).val e := by
  obtain ⟨c, ms⟩ := a; simp only [Aff.val, part]; induction ms with | nil => rfl | cons m ms ih => cases h : p m <;> simp [h] <;> omega
def steep : List (ℕ × Var) → Bool | [] => true | m :: l => Aff.most ⟨0, l⟩ < m.1 && steep l
theorem steep_inj {e e'} (he : Ok e) (he' : Ok e') : ∀ {l}, steep l → Aff.val e ⟨0, l⟩ = Aff.val e' ⟨0, l⟩ → ∀ m ∈ l, e m.2 = e' m.2
  | [], _, _ => nofun
  | m :: l, c, h => by
    simp only [steep, Bool.and_eq_true, decide_eq_true_eq] at c
    have a := Aff.val_le he ⟨0, l⟩; have b := Aff.val_le he' ⟨0, l⟩
    replace h : m.1 * e m.2 + Aff.val e ⟨0, l⟩ = m.1 * e' m.2 + Aff.val e' ⟨0, l⟩ := by simpa [Aff.val] using h
    have : e m.2 = e' m.2 := by rcases lt_trichotomy (e m.2) (e' m.2) with u | u | u <;> first | exact u | (have := Nat.mul_le_mul_left m.1 u; rw [Nat.mul_succ] at this; omega)
    exact List.forall_mem_cons.2 ⟨this, steep_inj he he' c.2 (by rw [this] at h; omega)⟩
def Aff.tells (a : Aff) : Bool := steep (a.ms.mergeSort (·.1 ≥ ·.1))
theorem Aff.told {e e'} (he : Ok e) (he' : Ok e') {a : Aff} (c : a.tells) (h : a.val e = a.val e') : ∀ v ∈ a.vars, e v = e' v := List.forall_mem_map.2 fun m k =>
  steep_inj he he' c (by simp only [Aff.val, ((a.ms.mergeSort_perm _).map _).sum_eq] at h ⊢; omega) m (List.mem_mergeSort.2 k)

/-- The fixed words, and runs of places (modulo a card's width) with their owners: 0 is fixed, 1 is nobody. -/
structure Estates where
  (r : FewRows) (W : ℕ) (all : Array (ℕ × ℕ × ℕ))
/-- Fixed factors, and the place of one more. -/
structure Plot where
  (fs : List Factor) (a b : Aff)
deriving DecidableEq
namespace Estates
variable (P : Estates)
/-- Words are numbered through the cards. -/
def pos (c r : ℕ) : ℕ := P.W * r + c % P.W + if r = P.r.first then P.r.each * (c / P.W) else 0
def Owns (k : ℕ) (l : List ℕ) : Prop := ∃ x ∈ P.all.toList, x.2.2 = k ∧ x.1 ≤ P.pos (l.getD 0 0) (l.getD 1 0) ∧ P.pos (l.getD 0 0) (l.getD 1 0) ≤ x.2.1
def apart : Bool := P.all.toList.IsChain fun x y => x.2.1 < y.1 ∧ y.1 ≤ y.2.1
def seek (x : ℕ) : ℕ → ℕ → ℕ | 0, i => i | n + 1, i => seek x n (if P.all[i + 2 ^ n]?.any (·.1 ≤ x) then i + 2 ^ n else i)
def hull (a b : Aff) : ℕ × ℕ × Bool := let low := a.part (·.1 % P.W ≠ 0) (a.c % P.W); let off := if b.c = P.r.first then P.r.each * (a.c / P.W) else 0
  (P.W * b.c + low.c + off, P.W * b.most + low.most + off, low.most < P.W ∧ (b.most < P.r.first ∨ P.r.first < b.c ∨ b.most = b.c ∧ a.most / P.W = a.c / P.W))
def owner (a b : Aff) : Option ℕ := let h := P.hull a b; (P.all[P.seek h.1 24 0]?.filter fun x => h.2.2 ∧ x.1 ≤ h.1 ∧ h.2.1 ≤ x.2.1).map (·.2.2)
/-- The number of a word on any card, from a tie. -/
def number (fs : List Factor) (a : Aff) : Option Aff := (a.ms.find? (·.1 = P.W)).bind fun (_, c) => let low := a.part (·.2 ≠ c) a.c
  if a.same (low.add ⟨0, [(P.W, c)]⟩) ∧ low.most < P.W then fs.findSome? fun
    | (.tie 0, [x, y]) => [(x, y, P.r.each / y.weight c), (y, x, P.r.each / x.weight c)].findSome? fun q => let z := (low.add ⟨0, [(P.r.each, c)]⟩).add (q.1.scale q.2.2); let u := q.2.1.scale q.2.2
      let X : Aff := ⟨z.c - u.c, z.vars.dedup.map fun v => (z.weight v - u.weight v, v)⟩; if u.weight c = P.r.each ∧ (X.add u).same z ∧ X.most < P.W then some X else none
    | _ => none else none
def fixed (fs : List Factor) : Factor → Bool | (.tie 0, [_, _]) => true | (.leaf _, [a, b]) => P.owner a b = some 0 ∨ b = num P.r.first ∧ (P.number fs a).any (P.owner · b = some 0) | _ => false
def kept (fs : List Factor) : List Factor := fs.filter (P.fixed fs)
def plot (t : Term) : Option Plot := match t.fs.filter (!P.fixed t.fs ·) with | [(.leaf _, [a, b])] => some ⟨P.kept t.fs, a, b⟩ | _ => none
/-- Where the fixed factors aren't 0: the first column and row, then the values of their indices. -/
def pieces (s : Plot) : Option FewRows.Found := let vs := (varsOf s.fs).dedup; P.r.go 99 vs 1 s.fs (s.a.part (fun m => !decide (m.2 ∉ vs)) s.a.c :: s.b.part (fun m => !decide (m.2 ∉ vs)) s.b.c :: vs.map var) []
def piece (s : Plot) (k : List ℕ) : Aff × Aff := let vs := (varsOf s.fs).dedup; (s.a.part (·.2 ∉ vs) (k.getD 0 0), s.b.part (·.2 ∉ vs) (k.getD 1 0))
def owned (s : Plot) (ok : ℕ → Bool) : Bool := (P.pieces s).any (·.all fun q => let x := piece s q.1; (P.owner x.1 x.2).any ok)
/-- A place tells the head's value. -/
def placed (shape : List ℕ) (k : ℕ) (c : Plot × List Aff) : Bool := let s := c.1
  (s.a.tells ∧ s.b.tells ∧ List.Forall₂ (· ≤ ·) [s.a.most, s.b.most] shape ∧ ∀ h ∈ c.2, h.vars ⊆ s.a.vars ++ s.b.vars ++ varsOf s.fs) ∧ P.owned s (· = k + 2) ∧
  (P.pieces s).any fun l => let h := Std.HashMap.ofList (l.map fun q => (q.1.take 2, q.1)); l.all fun q => h[q.1.take 2]? = some q.1
def still (m : ℕ) (ts : List Term) (lo hi : ℤ) : Bool := ts.all (fun t => P.kept t.fs = t.fs) ∧ P.r.keeps m ts lo hi
/-- At most one place, whose owner keeps the range. -/
def ranged (m : ℕ) (span : ℕ → ℤ × ℤ → Bool) (ts : List Term) (lo hi : ℤ) : Bool := (lo ≤ 0 ∧ 0 ≤ hi) ∧ (ts.map (volume <| tops ·.bound)).sum < m ∧ (ts.all fun t => t.coef = 1 ∧ (P.plot t).any fun s =>
  P.r.keeps m [⟨1, [], s.fs⟩] 0 1 ∧ P.owned s fun k => k = 1 ∨ 2 ≤ k ∧ span (k - 2) (lo, hi)) ∧ P.r.keeps m (ts.map fun t => { t with fs := P.kept t.fs }) 0 1

variable {P} {p : ℕ} [Fact p.Prime] {e : Env} {w : List ℕ → ℤ}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
theorem Owns.one (c : P.apart) {j k l} : P.Owns j l → P.Owns k l → j = k := fun ⟨x, m, a, b⟩ ⟨y, n, a', b'⟩ => by
  have : Trans (fun x y : ℕ × ℕ × ℕ => x.2.1 < y.1 ∧ y.1 ≤ y.2.1) (fun x y : ℕ × ℕ × ℕ => x.2.1 < y.1 ∧ y.1 ≤ y.2.1) fun x y : ℕ × ℕ × ℕ => x.2.1 < y.1 ∧ y.1 ≤ y.2.1 := ⟨fun a b => by omega⟩
  have : Std.Symm fun x y : ℕ × ℕ × ℕ => x = y ∨ x.2.1 < y.1 ∨ y.2.1 < x.1 := ⟨fun _ _ => by tauto⟩
  have := List.Pairwise.forall_of_forall (R := fun x y : ℕ × ℕ × ℕ => x = y ∨ x.2.1 < y.1 ∨ y.2.1 < x.1) (fun _ _ => .inl rfl) ((List.isChain_iff_pairwise.1 (of_decide_eq_true c)).imp fun h => .inr (.inl h.1)) m n
  rcases this with rfl | _ <;> omega
theorem owns (he : Ok e) {a b k} (h : P.owner a b = some k) : P.Owns k [a.val e, b.val e] := by
  simp only [owner, hull, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at h
  obtain ⟨x, ⟨m, ⟨u, u'⟩, v⟩, rfl⟩ := h
  generalize hl : a.part _ _ = low at u v
  have := low.val_le he; have := low.c_le e; have := Nat.mul_le_mul_left P.W (b.val_le he); have := Nat.mul_le_mul_left P.W (b.c_le e)
  have : a.val e % P.W = low.val e := by
    rw [← Nat.mod_eq_of_lt (a := low.val e) (b := P.W) (by omega), ← hl]; clear * -
    obtain ⟨c, ms⟩ := a; simp only [Aff.val, Aff.part, Nat.mod_add_mod]
    induction ms generalizing c with
    | nil => rfl
    | cons m ms ih =>
      by_cases h : m.1 % P.W = 0 <;> simp only [List.filter_cons, h, List.map_cons, List.sum_cons, ← add_assoc, ih] <;> simp [h, ← add_assoc]
      rw [add_right_comm, Nat.add_mod, Nat.mul_mod, h]; simp
  exact ⟨x, Array.mem_toList_iff.2 (Array.mem_of_getElem? m), rfl, by
    have := b.val_le he; have := b.c_le e; have := Nat.div_le_div_right (c := P.W) (a.val_le he); have := Nat.div_le_div_right (c := P.W) (a.c_le e)
    simp only [List.getD_cons_succ, List.getD_cons_zero, pos]; split_ifs at v ⊢ <;> first | omega | (rw [show a.val e / P.W = a.c / P.W by omega]; omega)⟩
section
variable (fix : ∀ l, P.Owns 0 l → w l = P.r.entry l)
include fix
theorem fixed_val (he : Ok e) (fs : List Factor) : prodF (σ w) 0 (P.kept fs) e = prodF (σ P.r.entry) 0 (P.kept fs) e := by
  by_cases z : ∃ x y, (.tie 0, [x, y]) ∈ fs ∧ x.val e ≠ y.val e
  · obtain ⟨x, y, m, z⟩ := z
    have (w : List ℕ → ℤ) : prodF (σ w) 0 (P.kept fs) e = 0 := List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m, rfl⟩, by simp [Head.val, z]⟩)
    rw [this, this]
  refine congrArg List.prod (List.map_congr_left fun f m => ?_)
  have := (List.mem_filter.1 m).2; unfold fixed at this; split at this; exact rfl; swap; · cases this
  refine congrArg _ (fix _ ((of_decide_eq_true this).elim (owns he) fun ⟨r, h⟩ => ?_))
  obtain ⟨X, n, o⟩ := (Option.any_eq_true ..).1 h; replace o := owns he (of_decide_eq_true o)
  obtain ⟨⟨_, c⟩, -, n⟩ := Option.bind_eq_some_iff.1 n
  obtain ⟨⟨s, t⟩, n⟩ := Option.ite_none_right_eq_some.1 n; obtain ⟨f, i, n⟩ := List.exists_of_findSome?_eq_some n
  split at n; swap; · cases n
  obtain ⟨q, j, n⟩ := List.exists_of_findSome?_eq_some n; obtain ⟨⟨-, s', t'⟩, n⟩ := Option.ite_none_right_eq_some.1 n
  rw [Option.some.inj n] at s' t'
  have u : q.1.val e = q.2.1.val e := by have := not_not.1 (z ⟨_, _, i, ·⟩); rcases by simpa using j with rfl | rfl <;> simp [this]
  have l := (Aff.val_le he _).trans_lt t; have l' := (X.val_le he).trans_lt t'
  replace s := Aff.same_val s e; replace s' := Aff.same_val s' e
  simp only [Aff.val_add, Aff.val_scale, u, add_left_inj, show ∀ k, Aff.val e ⟨0, [(k, c)]⟩ = k * e c by simp [Aff.val]] at s s'
  generalize Aff.val e (Aff.part ..) = low at s s' l
  have : P.pos (low + P.W * e c) P.r.first = P.pos (X.val e) P.r.first := by
    simp only [pos, if_true, Nat.mod_eq_of_lt l', Nat.div_eq_of_lt l', Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt l), Nat.mod_eq_of_lt l, Nat.div_eq_of_lt l, zero_add]; omega
  simpa [Owns, r, s, this] using o
theorem plot_val (he : Ok e) {t s} (h : P.plot t = some s) : prodF (σ w) 0 t.fs e = prodF (σ P.r.entry) 0 s.fs e * w [s.a.val e, s.b.val e] := by
  unfold plot at h; split at h <;> cases h
  rename_i u; rw [← prodF_perm (List.filter_append_perm (P.fixed t.fs) _), prodF_append, u, ← kept, fixed_val fix he]; simp [Head.val]
theorem still_ok (he : Ok e) {ts lo hi} (c : P.still p ts lo hi) : ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ sumT (σ w) e ts 0 = n := by
  simp only [still, decide_eq_true_eq, List.all_eq_true] at c
  exact (FewRows.keeps_ok c.2 he).imp fun _ => .imp_right (.imp_right (Eq.trans (congrArg List.sum (List.map_congr_left fun t m => congrArg (_ * ·) (sumOver_congr _ he fun x hx _ => c.1 t m ▸ fixed_val fix hx _)))))
end
theorem found (he : Ok e) {s l} (h : P.pieces s = some l) (z : prodF (σ P.r.entry) 0 s.fs e ≠ 0) : let vs := (varsOf s.fs).dedup
    ∃ q ∈ l, q.1 = (s.a.part (fun m => !decide (m.2 ∉ vs)) s.a.c).val e :: (s.b.part (fun m => !decide (m.2 ∉ vs)) s.b.c).val e :: vs.map e := by
  intro vs; by_contra! n
  generalize hk : _ :: _ :: vs.map e = k at n
  have := FewRows.go_val (F := ZMod p) k _ he (List.nodup_dedup _) h; subst hk
  rw [FewRows.Found.at, List.sum_eq_zero (List.forall_mem_map.2 fun q m => if_neg (n q m)), sumOver_single (List.nodup_dedup _) he fun x _ _ ⟨v, u, ne⟩ => if_neg fun q => ne (by
    simpa using List.map_inj_left.1 (List.map_map.symm.trans (List.cons.inj (List.cons.inj q).2).2) v u), if_pos (by simp [vs])] at this
  exact z (by simpa [FewRows.Found.at] using this.symm)
theorem owned_ok (he : Ok e) {s ok} (h : P.owned s ok) (z : prodF (σ P.r.entry) 0 s.fs e ≠ 0) : ∃ k, ok k ∧ P.Owns k [s.a.val e, s.b.val e] := by
  simp only [owned, Option.any_eq_true, List.all_eq_true] at h
  obtain ⟨l, a, b⟩ := h; obtain ⟨q, m, c⟩ := found he a z; obtain ⟨k, x, y⟩ := b q m
  exact ⟨k, y, by have := owns he x; rwa [c, piece, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, ← Aff.val_part, ← Aff.val_part] at this⟩
/-- **Any values f lie at their places**, the fixed words at theirs, and 0 elsewhere. -/
theorem settled (c : P.apart) {shape} {cs : List (Plot × List Aff)} (h : ∀ q ∈ cs.zipIdx, P.placed shape q.2 q.1) (f : ℕ → List ℕ → ℤ) : ∃ w : List ℕ → ℤ, (∀ l, P.Owns 0 l → w l = P.r.entry l) ∧
    (∀ q ∈ cs.zipIdx, ∀ e, Ok e → prodF (σ P.r.entry) 0 q.1.1.fs e ≠ 0 → w [q.1.1.a.val e, q.1.1.b.val e] = f q.2 (q.1.2.map (Aff.val e))) ∧
    ∀ l, ¬ P.Owns 0 l → w l = 0 ∨ List.Forall₂ (· ≤ ·) l shape ∧ ∃ k x, P.Owns (k + 2) l ∧ w l = f k x := by
  classical
  simp only [placed, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true] at h
  let Q (l) (x : ((Plot × List Aff) × ℕ) × Env) := x.1 ∈ cs.zipIdx ∧ Ok x.2 ∧ prodF (σ P.r.entry) 0 x.1.1.1.fs x.2 ≠ 0 ∧ [x.1.1.1.a.val x.2, x.1.1.1.b.val x.2] = l
  have own {l x} (q : Q l x) : P.Owns (x.1.2 + 2) l := let ⟨_, a, b⟩ := owned_ok q.2.1 (h _ q.1).2.1 q.2.2.1; q.2.2.2 ▸ of_decide_eq_true a ▸ b
  refine ⟨fun l => if P.Owns 0 l then P.r.entry l else if q : ∃ x, Q l x then f q.choose.1.2 (q.choose.1.1.2.map (Aff.val q.choose.2)) else 0, fun l o => if_pos o, fun q m e he z => ?_, fun l n => ?_⟩
  · have a : Q _ (q, e) := ⟨m, he, z, rfl⟩
    have b := (Exists.intro _ a).choose_spec
    refine (if_neg fun u => Nat.succ_ne_zero _ (Owns.one c (own a) u)).trans ((dif_pos (Exists.intro _ a)).trans ?_)
    generalize Exists.choose _ = y at b ⊢
    obtain ⟨⟨s, j⟩, e'⟩ := y; obtain ⟨s', k⟩ := q
    obtain rfl : j = k := Nat.add_right_cancel (Owns.one c (own b) (own a))
    obtain rfl : s = s' := Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 b.1).symm.trans (List.mem_zipIdx_iff_getElem?.1 m))
    obtain ⟨-, he', z', u⟩ := b; obtain ⟨⟨ta, tb, -, sub⟩, -, l, g, one⟩ := h _ m
    simp only [List.cons.injEq, and_true] at u
    have A := Aff.told he' he ta u.1; have B := Aff.told he' he tb u.2
    obtain ⟨x, i, d⟩ := found he g z; obtain ⟨x', i', d'⟩ := found he' g z'
    have part {a : Aff} {p c} (A : ∀ v ∈ a.vars, e' v = e v) : (a.part p c).val e' = (a.part p c).val e := Aff.congr _ fun v m => A v (List.map_subset _ (List.filter_subset' _) m)
    have : x'.1 = x.1 := Option.some.inj ((one _ i').symm.trans (by rw [← one _ i, d, d', part A, part B]; rfl))
    rw [d, d'] at this
    exact congrArg _ (List.map_congr_left fun y n => Aff.congr y fun v t => by
      rcases by simpa using sub y n t with t | t | t; exacts [A v t, B v t, List.map_inj_left.1 (List.cons.inj (List.cons.inj this).2).2 v (List.mem_dedup.2 t)])
  simp only [if_neg n]; split_ifs with q; swap; · exact .inl rfl
  have b := q.choose_spec
  refine .inr ⟨?_, _, _, own b, rfl⟩
  obtain ⟨⟨-, -, _ | ⟨u, _ | ⟨v, ⟨⟩⟩⟩, -⟩, -⟩ := h _ b.1
  exact b.2.2.2 ▸ .cons ((Aff.val_le b.2.1 _).trans u) (.cons ((Aff.val_le b.2.1 _).trans v) .nil)
def Few (lo hi : ℤ) (B : ℕ) (a s : ZMod p) : Prop := ∃ n ≤ B, a = n ∧ (n = 0 → s = 0) ∧ (n = 1 → ∃ k : ℤ, lo ≤ k ∧ k ≤ hi ∧ s = k)
theorem Few.add {lo hi A B} {a s b t : ZMod p} : Few lo hi A a s → Few lo hi B b t → Few lo hi (A + B) (a + b) (s + t) := fun ⟨n, x, y, z, u⟩ ⟨n', x', y', z', u'⟩ =>
  ⟨n + n', by omega, by simp [y, y'], fun h => by simp [z (by omega), z' (by omega)], fun h => if c : n = 0 then by simpa [z c] using u' (by omega) else by simpa [z' (by omega)] using u (by omega)⟩
theorem Few.sum {lo hi} {f g : Env → ZMod p} (h : ∀ e, Ok e → Few lo hi 1 (f e) (g e)) : ∀ (vs) {e}, Ok e → Few lo hi (volume (tops vs)) (sumOver vs f e) (sumOver vs g e)
  | [], _, he => h _ he
  | v :: vs, e, he => by
    suffices ∀ k ≤ v.top + 1, Few lo hi (k * volume (tops vs)) (∑ i ∈ .range k, sumOver vs f (update e v i)) (∑ i ∈ .range k, sumOver vs g (update e v i)) by simpa [sumOver_cons, volume, tops] using this _ le_rfl
    intro k u; induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_mul]; exact (ih (by omega)).add (Few.sum h vs (he.update (by omega)))
theorem ranged_ok (c : P.apart) (fix : ∀ l, P.Owns 0 l → w l = P.r.entry l) {span} (rest : ∀ l, ¬ P.Owns 0 l → w l = 0 ∨ ∃ k, P.Owns (k + 2) l ∧ ∀ q, span k q → q.1 ≤ w l ∧ w l ≤ q.2) (he : Ok e) {ts lo hi}
    (h : P.ranged p span ts lo hi) : ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ sumT (σ w) e ts 0 = n := by
  simp only [ranged, Option.any_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨z, B, h, g⟩ := h
  replace g := FewRows.keeps_ok g he; obtain ⟨n, a, b, g⟩ := g
  obtain ⟨k, x, y, u, v⟩ : Few lo hi (ts.map (volume <| tops ·.bound)).sum (sumT (σ P.r.entry) e (ts.map fun t => { t with fs := P.kept t.fs }) 0) (sumT (σ w) e ts 0) := by
    clear g B; induction ts with
    | nil => exact ⟨0, by simp⟩
    | cons t ts ih =>
      obtain ⟨⟨one, s, hs, bit, o⟩, h⟩ := List.forall_mem_cons.1 h
      simp only [List.map_cons, List.sum_cons, sumT_cons, Term.val, one, Int.cast_one, one_mul, show P.kept t.fs = s.fs by unfold plot at hs; split at hs <;> cases hs; rfl]
      refine (Few.sum (fun x hx => ?_) _ he).add (ih h)
      obtain ⟨n, a, b, g⟩ := FewRows.keeps_ok bit hx; replace g : prodF (σ P.r.entry) 0 s.fs x = n := by simpa [Term.val] using g
      rw [plot_val fix hx hs]
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact ⟨0, by simp [g]⟩
      obtain ⟨k, i, j⟩ := owned_ok (p := p) hx o (by simp [g]); replace i := of_decide_eq_true i
      refine ⟨1, le_rfl, by simp [g], nofun, fun _ => ⟨_, and_assoc.1 ⟨?_, by simp [g]; rfl⟩⟩⟩
      obtain o | ⟨k', o, d⟩ := rest _ fun o => by have := Owns.one c o j; omega
      · omega
      obtain rfl := Owns.one c o j
      exact d _ (i.resolve_left (by omega)).2
  have : (k : ℤ) = n := Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by simpa using g.symm.trans y)) (by have := (Fact.out : p.Prime).two_le; rw [abs_lt]; omega))
  exact if o : k = 0 then ⟨0, z.1, z.2, by simpa using u o⟩ else v (by omega)
end Estates
end KL
