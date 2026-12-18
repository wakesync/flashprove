-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeLawOk.lean: the run of the defines gives the last one's entries. -/
import KL.TapeLaw
import KL.TapeTermOk
namespace KL.Tape
open Classical Finset Function
variable {Z : Type} [CommRing Z] {φ : Ex → Z} {S : Alg} {τ : Leaves Z} {ρ : Coins Z} {data : ℕ → Option Leaf}

def Defines (τ : Leaves Z) (ρ : Coins Z) (id : ℕ) (ps : List Var) (ts : List Term) : Prop := ps.Nodup ∧ ∀ e, Ok e → τ id (ps.map e) = sumT τ e ts ρ
/-- The claim at these coins. -/
def Met (τ : Leaves Z) (ρ : Coins Z) (c : Claim) : Prop := ∀ e, Ok e → cube c.pending (sumT τ e c.terms) ρ = 0
theorem unequal_ok {c id ps ts} (e : unequal c = some (id, ps, ts)) (h : Met τ ρ c) : Defines τ ρ id ps ts := by
  unfold unequal at e; split at e; swap; cases e
  obtain ⟨⟨a, b⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  refine ⟨b, fun e he => ?_⟩
  have := h e he
  rw [a] at this; simpa [cube, Term.val, Head.val, add_eq_zero_iff_eq_neg, comp_def] using this
theorem pieces_ok {j : Var} : ∀ {ts lo l}, pieces j ts lo = some l → lo ≤ j.top + 1 ∧ (∀ e, Ok e → e j < lo → sumT τ e ts ρ = 0) ∧ ∀ q ∈ l, lo ≤ q.1 ∧ q.2.bound.Nodup ∧ ∀ e, Ok e →
    q.1 + (radix q.2.bound).val e ≤ j.top ∧ sumT τ (update e j (q.1 + (radix q.2.bound).val e)) ts ρ = q.2.coef * prodF τ ρ q.2.fs e := fun {ts lo l} c => by
  fun_induction pieces j ts lo generalizing l <;> try cases c
  · exact ⟨‹_›, fun _ _ _ => rfl, nofun⟩
  rename_i k vs a b fs ts lo u ih
  obtain ⟨rfl, same, le, n, sub⟩ := u
  obtain ⟨l, c', rfl⟩ := Option.map_eq_some_iff.1 c
  obtain ⟨i1, i2, i3⟩ := ih c'
  rw [List.nodup_cons] at n
  have pos := volume_pos (tops vs)
  have lt {e} (he : Ok e) : (radix vs).val e < volume (tops vs) := val_radix e vs ▸ flat_lt (In.env he vs)
  have val e : Term.val τ ρ e ⟨k, vs, (.tie 0, [var j, b]) :: fs⟩ = k * sumOver vs (fun e' => (if e j = b.c + (radix vs).val e' then 1 else 0) * prodF τ ρ fs e') e :=
    congrArg _ (sumOver_ext _ _ fun e' w => by simp [Head.val, Aff.same_val same, w j n.1])
  have off {e} (he : Ok e) (h : e j < b.c ∨ b.c + volume (tops vs) ≤ e j) : Term.val τ ρ e ⟨k, vs, (.tie 0, [var j, b]) :: fs⟩ = 0 := by
    rw [val, sumOver_eq_zero _ he fun e' he' _ => by have := lt he'; rw [if_neg (by omega), zero_mul], mul_zero]
  refine ⟨by omega, fun e he h => by rw [sumT_cons, off he (by omega), i2 e he (by omega), add_zero], List.forall_mem_cons.2 ⟨⟨le, n.2, fun e he => ?_⟩, fun q m => ?_⟩⟩
  · have := lt he
    have fit : b.c + (radix vs).val e ≤ j.top := by omega
    have keep : ∀ v ∈ vs, update e j (b.c + (radix vs).val e) v = e v := fun v m => update_of_ne (ne_of_mem_of_not_mem m n.1) ..
    refine ⟨fit, ?_⟩
    rw [sumT_cons, i2 _ (he.update fit) (by simpa), add_zero, val, update_self, sumOver_single n.2 (he.update fit) fun e' he' _ ⟨v, m, u⟩ => ?_]
    · rw [if_pos (congrArg _ (Aff.congr _ fun v m => (keep v (by simpa using m)).symm)), one_mul, prodF_env fs fun v m => keep v (sub m)]
    · rw [if_neg fun y => u ?_, zero_mul]
      have := congrArg (Run.unflat (tops vs)) (Nat.add_left_cancel y)
      rw [val_radix, val_radix, Run.unflat_flat (In.env he vs), Run.unflat_flat (In.env he' vs)] at this
      rw [keep v m, List.map_inj_left.1 this v m]
  · obtain ⟨a, b, c⟩ := i3 q m
    exact ⟨by omega, b, fun e he => ⟨(c e he).1, by rw [sumT_cons, off (he.update (c e he).1) (.inr (by simp; omega)), zero_add, (c e he).2]⟩⟩

def Leaf.Is (φ : Ex → Z) (τ : Leaves Z) (id : ℕ) (q : Leaf) : Prop := ∀ l, (∀ shape ∈ q.1, In l shape) → q.2.val φ l = τ id l
structure Book.Good (S : Alg) (φ : Ex → Z) (τ : Leaves Z) (ρ : Coins Z) (b : Book) : Prop where
  leaves : ∀ id, ∀ t ∈ b.leaves[id]?, ∀ q ∈ t.get, Leaf.Is φ τ id q
  coins : ∀ k, ∀ q ∈ b.coins[k]?, ∀ j < q.2, φ (S.input (q.1 + j)) = ρ k j
  highs : ∀ k, ∀ o ∈ b.highs[k]?, φ (S.input o) = ρ k 0 ^ high
  prods : ∀ id, ∀ ks ∈ b.prods[id]?, τ id [] = (ks.map (ρ · 0)).prod
theorem inserted {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] {m : Std.HashMap α β} {P : α → β → Prop} {k v} (h : ∀ i, ∀ x ∈ m[i]?, P i x) (g : P k v) : ∀ i, ∀ x ∈ (m.insert k v)[i]?, P i x := fun i x u => by
  rw [Std.HashMap.getElem?_insert] at u; split at u; exacts [by cases u; exact eq_of_beq ‹_› ▸ g, h i x u]
theorem Book.Good.feed {b : Book} (g : b.Good S φ τ ρ) {q : ℕ × Term} (n : q.2.bound.Nodup) (h : ∀ e, Ok e → φ (S.input (q.1 + (radix q.2.bound).val e)) = q.2.coef * prodF τ ρ q.2.fs e) : (b.feed S q).Good S φ τ ρ := by
  unfold Book.feed; rw [S.copy_eq]; split <;> (try dsimp only) <;> (repeat' split) <;> first | exact g | subst_vars
  · refine { g with leaves := inserted g.leaves fun _ u l k => ?_ }
    cases u; obtain ⟨e, he, rfl, -⟩ := (k _ rfl).exists_env n ok_zero
    simpa [val_radix, Head.val, comp_def, Held.val] using h e he
  · exact { g with coins := inserted g.coins fun j k => by simpa [Head.val, volume, tops] using h _ (ok_zero.update (Nat.le_of_lt_succ k)) }
  · exact { g with highs := inserted g.highs (by simpa [Head.val] using h _ ok_zero) }
  · exact { g with coins := inserted g.coins fun j k => by obtain rfl : j = 0 := Nat.lt_one_iff.1 k; simpa [Head.val] using h _ ok_zero }
theorem after_get {α β : Type} (f : Unit → β) : ∀ ts : List (Task α), (after f ts).get = f () | [] => rfl | _ :: ts => after_get f ts
theorem soon_get {α β : Type} (f : Unit → β) : ∀ ts : List (Task α), (soon f ts).get = f () | [] => rfl | _ :: ts => soon_get f ts
theorem lookup_some {β : Type} {f : ℕ → Option β} {i x} {l : List ℕ} (h : (l.filterMap fun i => (f i).map (i, ·)).lookup i = some x) : f i = some x := by
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 h
  obtain ⟨_, -, u⟩ := List.mem_filterMap.1 (e ▸ List.mem_append_right _ (.head _))
  obtain ⟨_, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 u; exact u
theorem lines_ok : ∀ (cs : List Claim) need out, (∀ c ∈ cs, Met τ ρ c) → (∀ d ∈ out, Defines τ ρ d.id d.params d.body) → ∀ d ∈ lines cs need out, Defines τ ρ d.id d.params d.body
  | [], _, _, _, h => h
  | c :: cs, _, _, g, h => by
    have ih need out := lines_ok cs need out fun c m => g c (.tail _ m)
    rw [lines]; (repeat' split) <;> first | exact ih _ _ h | exact ih _ _ (List.forall_mem_cons.2 ⟨unequal_ok ‹_› (g c (.head _)), h⟩)
variable (h : Hom S φ) (hd : ∀ id, ∀ q ∈ data id, Leaf.Is φ τ id q)
include h
theorem spread_ok {C O ps l} (e : spread S (C + 1) (O + 1) ps = some l) {a b} (ha : a ≤ C) (hb : b ≤ O) : ∃ y ∈ l[a * (O + 1) + b]?, φ y = worth φ (spot [a, b]) ps := by
  simp only [spread, Option.bind_eq_some_iff] at e
  obtain ⟨es, c, d⟩ := e
  have lt : a * (O + 1) + b < (C + 1) * (O + 1) := by nlinarith
  replace d := mapM_forall₂ d
  have d := (List.forall₂_iff_get.1 d).2 _ (by simpa using lt) (by simpa [← d.length_eq] using lt)
  simp only [List.get_eq_getElem, List.getElem_range, Option.ite_none_right_eq_some, Option.some.injEq, List.all_eq_true, decide_eq_true_eq, mul_comm a, Run.div_add (Nat.lt_succ_of_le hb)] at d
  rw [mul_comm a] at lt ⊢
  refine ⟨_, List.getElem?_eq_some_iff.2 ⟨_, d.2.symm⟩, ?_⟩
  rw [h.total, ← (flatten S (place [C + 1 - 1, O + 1 - 1] 0) ps).2 φ h _ fun x => by rw [place_get]; rcases x with _ | _ | x <;> simp [shifted_zero, spot, *]]
  have : worth φ (spot [a, b]) (flatten S (place [C + 1 - 1, O + 1 - 1] 0) ps).1 = weigh φ es.flatten (inside .nil <| -spot [a, b] + ·) := by
    replace c := mapM_forall₂ c
    generalize Subtype.val _ = qs at c; clear * - c h
    induction c with
    | nil => rfl
    | @cons p _ _ _ u _ ih =>
      obtain ⟨w, u⟩ := Option.ite_none_right_eq_some.1 u
      have := gather_ok (l := spot [a, b]) h (k := 0) (ps := [p]) (by simp [gather, u]; rfl)
      rw [Mono.val, Mono.den_times h, Mono.times_win, Body.all, weigh_collect h, w] at this
      rw [List.flatten_cons, weigh_append, ← ih]
      exact congrArg (· + _) (((add_zero _).symm.trans this.symm).trans (weigh_congr fun x _ => (unit_den h ..).trans (congrArg _ (zero_add _))))
  refine .trans ?_ (((weigh_bin (key := fun x => (x.get 0 * (O + 1 : ℕ) + x.get 1).toNat) _ lt).trans (weigh_filter _ fun x _ u => ?_)).trans this.symm)
  · rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun x m => by simp [d.1 x m, place_get, shifted_zero, inside_nil])
  · rw [inside_nil, if_neg fun y => u (by rw [← neg_add_eq_zero.1 y]; simp [spot, mul_comm]; norm_cast), mul_zero]
include hd
theorem Book.Good.line {b : Book} (g : b.Good S φ τ ρ) {d : Line} (k : Defines τ ρ d.id d.params d.body) : (b.line S data d).2.Good S φ τ ρ := by
  refine ⟨inserted (fun i t u => g.leaves i t ?_) fun q u l m => ?_, g.coins, g.highs, ?_⟩
  · generalize d.spent = l, b.leaves = m at u
    induction l generalizing m with
    | nil => exact u
    | cons j l ih => have := ih _ u; rw [Std.HashMap.getElem?_erase] at this; split at this; exacts [(nomatch this), this]
  · rw [Task.bind, soon_get, after_get, S.copy_eq, Scene.finish_eq] at u
    obtain ⟨ps, u', rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨e, he, rfl, -⟩ := (m _ rfl).exists_env k.1 ok_zero
    refine (Scene.define_ok h ?_ he u').trans (k.2 e he).symm
    refine ⟨fun i q v => ?_, g.coins, g.highs, fun i ks v => g.prods i ks (lookup_some v)⟩
    dsimp only at v; cases w : List.lookup i _ <;> rw [w] at v; exacts [hd i q v, g.leaves i _ (lookup_some w) q v]
  · simp only [Book.line]; (repeat' split) <;> try exact g.prods
    rename_i a c u
    refine inserted g.prods ?_
    have := k.2 _ ok_zero
    rw [a, ← prodF_ones (σ := τ) (e := fun _ => 0), ← u] at *; simpa [c, Term.val] using this
theorem Book.Good.run {σ : Type} {see : σ → _} : ∀ (ds : List Line) {b : Book} ring n s, b.Good S φ τ ρ → (∀ d ∈ ds, Defines τ ρ d.id d.params d.body) → (Book.run S data see ds b ring n s).1.Good S φ τ ρ
  | [], _, _, _, _, g, _ => g
  | _ :: ds, _, _, _, _, g, k => run ds _ _ _ (g.line h hd (k _ (.head _))) fun d m => k d (.tail _ m)
omit h hd in
/-- **x begins with the constants, and the outputs are the entries of the last define.** -/
theorem outputs_ok {σ : Type} {see : σ → _} {s g needs out O l} (e : (outputs S data see s g needs out (O + 1)).1 = some l) (met : ∀ c ∈ needs, Met τ ρ c) : let n := (g.k.top + 1) * (g.rx.top + 1)
    (∀ r < 288, r < n ∧ g.given τ r = fixed r) ∧ (Hom S φ → (∀ id, ∀ q ∈ data id, Leaf.Is φ τ id q) → (∀ r < n, φ (S.input r) = g.given τ r) → ∀ a ≤ g.k.top, ∀ b ≤ O, ∃ y ∈ l[a * (O + 1) + b]?, φ y = τ out [a, b]) := by
  unfold outputs at e; (repeat' split at e) <;> try cases e
  rename_i j _ _ a _ ps b c
  generalize _ :: _ = xs at a b c
  obtain ⟨⟨same, one⟩, lt, c⟩ := c
  replace a e (he : Ok e) : g.given τ (e j) = sumT τ e (xs.flatMap (·.2.2)) ρ := by
    replace a := mapM_forall₂ a; replace met c (m : c ∈ needs.take g.xs.length) := met c (List.mem_of_mem_take m)
    rw [Grid.given, ← same]; generalize needs.take _ = cs at a met; clear * - a met one he
    induction a with
    | nil => rfl
    | cons u _ ih => simpa [← ih (fun q m => one q (.tail _ m)) fun c m => met c (.tail _ m), one _ (.head _)] using (unequal_ok u (met _ (.head _))).2 e he
  have z : g.given τ 0 = fixed 0 := by simpa [fixed, (pieces_ok (τ := τ) (ρ := ρ) b).2.1 _ ok_zero] using a _ ok_zero
  have b q m := ((pieces_ok (τ := τ) (ρ := ρ) b).2.2 q m).2.imp_right fun u e he => And.intro ((u e he).1.trans_lt lt) (by simpa [(u e he).2] using a _ (he.update (u e he).1) : g.given τ (q.1 + (radix q.2.bound).val e) = q.2.coef * prodF τ ρ q.2.fs e)
  refine ⟨fun r u => if k : r = 0 then ⟨by omega, k ▸ z⟩ else ((b (r, ⟨fixed r, [], []⟩) (List.mem_of_mem_take (c ▸ List.mem_map_of_mem (List.mem_range'_1.2 (by omega))))).2 _ ok_zero).imp_right (·.trans (mul_one _)), fun h hd inp x hx y hy => ?_⟩
  have fed : (ps.foldl (.feed S) {} : Book).Good S φ τ ρ := List.foldlRecOn ps _ (by constructor <;> simp) fun _ g q m => g.feed (b q m).1 fun e he => (inp _ ((b q m).2 e he).1).trans ((b q m).2 e he).2
  dsimp only at e; (repeat' split at e) <;> try cases e
  rename_i u v
  obtain ⟨t, u, w⟩ := Option.bind_eq_some_iff.1 u
  rw [← (fed.run h hd _ _ _ _ (lines_ok _ _ _ (by simpa using met) (by simp))).leaves _ t u _ w _ (by simp [v, hx, hy])]
  exact spread_ok h e hx hy
end KL.Tape
