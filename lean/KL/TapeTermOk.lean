-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeTermOk.lean: a define's products have its entries. -/
import KL.TapeRead
namespace KL.Tape
open Classical Finset
variable {Z : Type} [CommRing Z] {φ : Ex → Z} {S : Alg} {σ : Leaves Z} {ρ : Coins Z} {s : Scene} {find : ∀ room ps, Same S room ps} {vs : List Var}

noncomputable def Held.val (φ : Ex → Z) : Held → List ℕ → Z
  | .table f, l => φ (f l) | .picks places, l => if l.getD 1 0 = places.getD (l.headD 0) 0 then 1 else 0 | .sum ps, l => worth φ (spot l) ps
structure Scene.Good (S : Alg) (φ : Ex → Z) (σ : Leaves Z) (ρ : Coins Z) (s : Scene) : Prop where
  leaf : ∀ id, ∀ q ∈ s.leaf id, ∀ l, (∀ shape ∈ q.1, In l shape) → q.2.val φ l = σ id l
  coin : ∀ k, ∀ q ∈ s.coin k, ∀ j < q.2, φ (S.input (q.1 + j)) = ρ k j
  highCoin : ∀ k, ∀ o ∈ s.highCoin k, φ (S.input o) = ρ k 0 ^ s.high
  highLeaf : ∀ id, ∀ ks ∈ s.highLeaf id, σ id [] = (ks.map (ρ · 0)).prod
theorem spot_past {l b} (h : l.length ≤ b) : spot l b = 0 := by simp [spot, h]
theorem spot_inj {l m : List ℕ} (h : l.length = m.length) (e : spot l = spot m) : l = m := List.ext_getElem h fun i a b => by simpa [spot, a, b] using congrFun e i
theorem worth_flatten (l) (pss : List (List Mono)) : worth φ l pss.flatten = (pss.map (worth φ l)).sum := by induction pss <;> simp [*, Same.worth_append]; rfl
theorem sum_forall₂ {α β Z : Type} {R : α → β → Prop} {f : α → Z} {g : β → Z} {l m} (h : List.Forall₂ R l m) (k : ∀ a ∈ l, ∀ b, R a b → g b = f a) : m.map g = l.map f := by
  induction h with | nil => rfl | cons a _ ih => rw [List.map_cons, List.map_cons, k _ (.head _) _ a, ih fun a m => k a (.tail _ m)]
theorem squares_get (h : Hom S φ) : ∀ n x i, i < n → ∃ y, (squares S n x)[i]? = some y ∧ φ y = φ x ^ 2 ^ i
  | _ + 1, x, 0, _ => ⟨x, rfl, by simp⟩
  | n + 1, x, i + 1, k => by obtain ⟨y, a, b⟩ := squares_get h n (x.prod S x) i (by omega); exact ⟨y, a, by rw [b, h.prod, ← sq, ← pow_mul, pow_succ']⟩
theorem prod_bits (b : Z) (x n) : ∏ i ∈ range n, (if x / 2 ^ i % 2 = 1 then b ^ 2 ^ i else 1) = b ^ (x % 2 ^ n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [prod_range_succ, ih, Nat.mod_pow_succ, pow_add]; rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]
variable (h : Hom S φ) (g : s.Good S φ σ ρ)
include h
theorem number_ok {ps x} (e : number S ps = some x) : φ x = worth φ 0 ps := by
  obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [h.total, worth, sum_forall₂ (mapM_forall₂ a) fun p _ y c => ?_]
  obtain ⟨d, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 c
  simp [Mono.val, Mono.den, d.2, List.isEmpty_iff.1 d.1, lists, den, inside_nil, h.prod]
include g
theorem Scene.read_ok {id as r} (e : s.read S id as = some r) (k : ∀ a ∈ as, Aff.vars a ⊆ vs) : r.Ok vs ∧ ∀ e, Ok e → r.val φ e 0 = σ id (as.map (Aff.val e)) := by
  simp only [read, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨q, a, b, ps, c, rfl⟩ := e
  refine ⟨(Read.of_ok (φ := φ) ps k).1, fun e he => ((Read.of_ok ps k).2 e).trans (.trans ?_ (g.leaf id q a _ fun shape m => Run.in_most he (Run.inB_iff.1 ((Option.all_eq_true ..).1 b _ m))))⟩
  split at c <;> cases c <;> rw [‹q.2 = _›]
  · exact (worth_grid h he _ _ fun _ _ => rfl).trans ((congrArg _ (if_pos fun b k => (spot_past (by simpa)).symm)).trans (mul_one _))
  · refine (worth_grid h he _ _ (by simp [spot])).trans ((congrArg (· * _) h.one).trans ((one_mul _).trans (if_congr ⟨fun f => by simpa [spot, eq_comm] using f 1 le_rfl, fun f b k => ?_⟩ rfl rfl)))
    rw [Ix.get_one]; split; exacts [by simpa [spot, *] using f.symm, (spot_past (by simp at k ⊢; omega)).symm]
  · rfl
omit h in
theorem Scene.first_ok {k x} (e : s.first S k = some x) : φ x = ρ k 0 := by
  simp only [first, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨q, a, b, rfl⟩ := e; exact g.coin k q a 0 b
theorem Scene.factor_ok {f r} (e : s.factor S find f = some r) (k : ∀ a ∈ f.2, Aff.vars a ⊆ vs) : r.Ok vs ∧ ∀ e, Ok e → r.val φ e 0 = f.1.val σ ρ (f.2.map (Aff.val e)) := by
  have scalar {x} {v : Env → Z} (u : ∀ e, φ x = v e) : (Read.scalar x).Ok vs ∧ ∀ e, Ok e → (Read.scalar x).val φ e 0 = v e := (Read.scalar_ok h x vs).imp_right fun a e _ => (a e).trans (u e)
  unfold factor at e; split at e
  · obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e
    have b := read_ok h g a k
    split; swap; exact b
    cases u : number S _; exact b
    obtain ⟨rfl, -⟩ := ‹_ ∧ _›
    exact scalar fun _ => by rw [number_ok h u, Read.close_val h (read_ok h g a nofun).1 .nil fun _ => 0, sumOver_nil, b.2 _ ok_zero]; rfl
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨q, a, b, rfl⟩ := e
    refine (Read.of_ok (φ := φ) _ k).imp_right fun c e he => (c e).trans ((worth_grid h he _ _ fun _ _ => rfl).trans ?_)
    exact ((congrArg _ (if_pos fun b k => (spot_past (by simpa)).symm)).trans (mul_one _)).trans (g.coin _ q a _ ((Aff.val_le he _).trans_lt b))
  · split at e <;> obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e <;> refine scalar fun _ => ?_
    · subst_vars; exact g.highCoin _ _ a
    · rw [h.raised, first_ok g a]; rfl
  · cases e
    refine ⟨⟨by simp [Mono.Below, unit], by simp at k ⊢; simp [k]; omega⟩, fun e _ => (add_zero _).trans ((unit_den h ..).trans ((inside_nil _).trans (if_congr ?_ rfl rfl)))⟩
    simp only [funext_iff]; refine ⟨fun f => by have := f 0; simp [aims] at this ⊢; omega, fun f a => by simp at f; simp [aims, f]; split <;> simp⟩
  · rename_i id a as
    split at e
    · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
      simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
      obtain ⟨l, ⟨ks, a, b⟩, rfl⟩ := e
      refine scalar fun e => ?_
      simp only [Head.val, List.map, List.tail, List.headD, val_num, g.highLeaf id ks a]
      replace b := mapM_forall₂ b; clear a
      induction b with | nil => simp [h.one] | cons c _ ih => rw [List.foldr_cons, h.prod, ih, g.highCoin _ _ c, List.map_cons, List.prod_cons, mul_pow]
    obtain ⟨ps, b, rfl⟩ := Option.map_eq_some_iff.1 e
    refine (Read.of_ok (φ := φ) _ k).imp_right fun c e he => (c e).trans ?_
    have lt : a.val e < 2 ^ (a.most.log2 + 1) := (a.val_le he).trans_lt Nat.lt_log2_self
    have m := mem_box.2 (Run.in_most he (as := as) (List.forall₂_refl _))
    rw [worth, sum_forall₂ (f := fun l => if l = as.map (Aff.val e) then σ id l ^ a.val e else 0) (mapM_forall₂ b) fun l m' p c => ?_, ← List.sum_toFinset _ (box_nodup _),
      sum_ite_eq_of_mem' _ _ _ (List.mem_toFinset.2 m)]; rfl
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at c
    obtain ⟨x, ⟨r, c, d⟩, rfl⟩ := c
    have c := read_ok (vs := []) h g c (by simp [num, Aff.vars])
    have : φ x = σ id l := by
      rw [number_ok h d, (find .nil _).2 φ h 0 (by simp [Fits]), Read.close_val h c.1 .nil e, sumOver_nil, c.2 e he]; simp [Function.comp_def]
    refine (worth_digits h _ _ _ lt _).trans ?_
    rw [prod_congr rfl fun i u => ?_, prod_bits (φ x), Nat.mod_eq_of_lt lt, this, ite_mul, one_mul, zero_mul]
    · exact if_congr ⟨spot_inj (by simpa using (mem_box.1 m').length_eq), congrArg _⟩ rfl rfl
    · obtain ⟨y, u, v⟩ := squares_get h _ x i (mem_range.1 u); simp [bitWeight, u, v, h.one]
  · cases e
theorem Scene.factors_ok {l : At} : ∀ {fuel fs r r'}, s.factors S find fuel fs r = some r' → varsOf fs ⊆ vs → r.Ok vs → (∀ x ≥ r.width, l x = 0) →
    r'.Ok vs ∧ (∀ x ≥ r'.width, l x = 0) ∧ ∀ e, Ok e → r'.val φ e l = prodF σ ρ fs e * r.val φ e l
  | _, [], _, _, e, _, b, c => by rw [factors] at e; cases e; exact ⟨b, c, fun _ _ => (one_mul _).symm⟩
  | fuel + 1, f :: fs, r, r', e, a, b, c => by
    have next {x : Read} {gs} (e : s.factors S find fuel gs (x.mul S r) = some r') (sub : gs ⊆ fs) (u : x.Ok vs) (v : ∀ e, Ok e → prodF σ ρ gs e * x.val φ e 0 = prodF σ ρ (f :: fs) e) :=
      (factors_ok e (fun v m => by obtain ⟨f, m, k⟩ := mem_varsOf.1 m; exact a (mem_varsOf.2 ⟨f, .tail _ (sub m), k⟩)) (Read.mul_ok b u) fun y (k : r.width + x.width ≤ y) => c y (by omega)).imp_right
        (And.imp_right fun w e he => show r'.val φ e l = prodF σ ρ (f :: fs) e * r.val φ e l by rw [w e he, Read.mul_val h x b c, ← mul_assoc, v e he])
    have k : ∀ a ∈ f.2, Aff.vars a ⊆ vs := fun x m v u => a (mem_varsOf.2 ⟨f, .head _, x, m, u⟩)
    rw [factors.eq_def] at e; dsimp only at e; split at e <;> obtain ⟨x, d, e⟩ := Option.bind_eq_some_iff.1 e
    swap; · have := factor_ok h g d k; exact next e (fun _ => id) this.1 fun e he => by rw [this.2 e he, prodF_cons, mul_comm]
    rename_i y _
    refine next e (List.filter_subset_self _) (Read.of_ok (φ := φ) _ k).1 fun e he => ?_
    have top := fold_max (fun q : ℕ × Ex => q.1 + 1) x (y.most.log2 + 1)
    generalize List.foldl _ _ x = T at top ⊢
    rw [(Read.of_ok _ k).2, worth, List.map_singleton, List.sum_singleton]
    refine (congrArg _ (worth_digits h _ _ [] (((y.val_le he).trans_lt Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right two_pos top.1)) [])).trans ?_
    have parts (fs : List Factor) : prodF σ ρ fs e = prodF σ ρ (fs.filter (bitOf y · = none)) e * ((fs.filterMap (bitOf y)).map fun q => (Head.bit q.1 q.2).val σ ρ [y.val e]).prod := by
      induction fs with
      | nil => simp
      | cons f fs ih =>
        rw [prodF_cons, ih, List.filter_cons, List.filterMap_cons]
        cases u : bitOf y f; · simp [mul_assoc]
        unfold bitOf at u; split at u <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at u
        obtain ⟨rfl, rfl⟩ := u; simp [mul_left_comm]
    rw [prodF_cons, parts fs, if_pos rfl, one_mul, mul_left_comm]
    refine congrArg _ (.trans ?_ (congrArg List.prod (sum_forall₂ (g := fun q => if y.val e / 2 ^ q.1 % 2 = 1 then φ q.2 else 1 - φ q.2) (f := fun q => (Head.bit q.1 q.2).val σ ρ [y.val e]) (mapM_forall₂ d) fun q _ z u => by
      obtain ⟨_, v, rfl⟩ := Option.map_eq_some_iff.1 u; simp [Head.val, first_ok g v])))
    replace top := top.2; clear * - top h
    induction x with
    | nil => simp [bitWeight]
    | cons q x ih =>
      rw [List.map_cons, List.prod_cons, ← ih fun z m => top z (.tail _ m)]
      refine ((prod_congr rfl fun i _ => ?_).trans prod_mul_distrib).trans (congrArg (· * _) (prod_ite_eq_of_mem _ q.1 (fun _ => _) (mem_range.2 (top q (.head _)))))
      rw [List.foldr_cons]; generalize List.foldr _ _ x = o
      split; swap; exact (one_mul _).symm
      subst i; cases o <;> simp only [bitWeight, Option.elim, Option.getD, h.prod, h.less, h.one] <;> split <;> rfl
theorem Scene.term_ok {params t ps e} (he : Ok e) (c : s.term S find params t = some ps) : worth φ (spot (params.map e)) ps = t.val σ ρ e := by
  simp only [term, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at c
  obtain ⟨⟨n, sub⟩, r, a, rfl⟩ := c
  obtain ⟨b, c, d⟩ := factors_ok (l := spot (params.map e)) h g a (fun v m => sub (by simpa [Term.vars, mem_varsOf] using m)) ⟨by simp [Mono.Below, unit], axes_ok (by simp +contextual) le_rfl⟩ fun x k => spot_past (by simpa)
  have z := Read.scalar_ok h (S.int t.coef) (params ++ t.bound)
  obtain ⟨n1, -, n3⟩ := List.nodup_append.1 n
  rw [Read.close_val h (Read.mul_ok b z.1) n e, sumOver_congr (g := fun e' => t.coef * (prodF σ ρ t.fs e' * if params.map e' = params.map e then 1 else 0)) _ he fun e' he' _ => ?_, sumOver_mul, sumOver_append,
    sumOver_single n1 he fun e' he' _ ⟨v, m, u⟩ => sumOver_eq_zero _ he' fun e'' _ w => by
      rw [if_neg fun y => u ((w v fun k => n3 v m v k rfl).symm.trans (List.map_inj_left.1 y v m)), mul_zero]]
  · exact congrArg _ (sumOver_ext _ _ fun e' w => by rw [if_pos (List.map_congr_left fun v m => w v fun k => n3 v m v k rfl), mul_one])
  · rw [Read.mul_val h _ b c, z.2, h.int, d e' he', prodF_perm (List.reverse_perm _)]
    congr 2
    refine (add_zero _).trans ((unit_den h ..).trans ((inside_nil _).trans (if_congr ?_ rfl rfl)))
    erw [aims_axes (-1) var params 0, shifted_zero]
    simp only [val_var, Ix.get_nil, zero_add, neg_eq_zero, neg_smul, one_smul, add_neg_eq_zero]
    exact ⟨fun f => spot_inj (by simp) f.symm, fun f => congrArg _ f.symm⟩
/-- **A define's products have its entries.** -/
theorem Scene.define_ok {params ts ps e} (he : Ok e) (c : s.define S find params ts = some ps) : worth φ (spot (params.map e)) ps = sumT σ e ts ρ := by
  obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 c
  rw [Same.worth_append, (find ..).2 φ h _ fun a => ?_, worth_flatten, worth_flatten, sum_forall₂ (mapM_forall₂ a) fun t _ ps => term_ok h g he]
  · clear a c
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [sumT_cons, ← ih, List.filter_cons, List.filterMap_cons]
      cases u : s.passed params t; · simp [add_assoc]
      unfold passed at u; (repeat' split at u) <;> cases u
      have := g.leaf _ _ ‹_› [] (by simp)
      simp [Term.val, Head.val, ← this, Held.val, add_left_comm]
  rw [place_get, shifted_zero]
  cases u : params[a]? <;> simp [spot, tops, u, he _]
end KL.Tape
