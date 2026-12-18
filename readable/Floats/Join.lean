-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Advice that has all its weights becomes a claim on its table. -/
import Floats.Vault
import Floats.PageMath
import Floats.Hurry
import Direct.Batching
import Direct.DescentTerms
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
open Sumcheck
variable {x : Page.V} {T : Values} {q : Section.V × ℕ}
/-- The table under weights on (card, chunk, plane), places and lanes. -/
def planes (x : Page.V) (u : ℕ → ℕ → ℕ → F) (v w : ℕ → F) (T : Values) : F := ∑ card ∈ range c, ∑ j ∈ range x.table.J1, ∑ k ∈ range 256,
  u card j k * ∑ p ∈ range 1024, ∑ lane ∈ range 32, v p * w lane * T [card, j, p, k, lane]
theorem planes_eq {κ : F} {form : ℕ → F} {u v w} : planes x (fun card j k => κ * u card j * form k) v w T =
    κ * x.weigh u v w fun card j p lane => ∑ k ∈ range 256, form k * T [card, j, p, k, lane] := by
  simp only [planes, Page.V.weigh, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans <| sum_congr rfl fun _ _ => sum_comm.trans <|
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def Digits (D : ℕ) (w : ℕ → F) (form : LeafV) : Prop :=
  ∀ t : ℕ → F, ∑ k ∈ range 256, form [k] * t k = ∑ k ∈ range 126, w (k / (128 / D)) * 2 ^ (k % (128 / D)) * t k
def bothForms : List ℤ := let l := (List.range 126).map (2 ^ ·); l ++ [0, 0] ++ l.dropLast.map (-·) ++ [2 ^ 125, 0, 0]
theorem both_form {both form : LeafV} {q : F} (is : ∀ i (m : i < bothForms.length), both [i] = bothForms[i])
    (at' : ∀ k < 256, form [k] = both [k] - (if k = 253 then 1 else 0) * q) (t : ℕ → F) : ∑ k ∈ range 256, form [k] * t k =
    ∑ k ∈ range 126, 2 ^ k * t k - ∑ k ∈ range 125, 2 ^ k * t (128 + k) - (q - 2 ^ 125) * t 253 := by
  have val k (m : k < 256) : both [k] = if k < 126 then 2 ^ k else if 128 ≤ k ∧ k < 253 then -2 ^ (k - 128) else if k = 253 then 2 ^ 125 else 0 := by
    have : ∀ k < 256, bothForms[k]! =
      if k < 126 then 2 ^ k else if 128 ≤ k ∧ k < 253 then -2 ^ (k - 128) else if k = 253 then 2 ^ 125 else 0 := by decide +kernel
    rw [is k (by simpa [bothForms] using m), ← getElem!_pos, this k m]; norm_num
  rw [sum_congr rfl fun k m => by rw [at' k (mem_range.1 m), val k (mem_range.1 m)],
    show 256 = 126 + 2 + 125 + 3 from rfl, sum_range_add, sum_range_add, sum_range_add,
    sum_congr (s₁ := range 126) rfl fun k m => by rw [if_pos (mem_range.1 m), if_neg (by simp at m; omega), zero_mul, sub_zero],
    sum_congr (s₁ := range 125) rfl fun k m => by
      rw [if_neg (by omega), if_pos (by simp at m; omega), if_neg (by simp at m; omega), zero_mul, sub_zero, Nat.add_sub_cancel_left, neg_mul]]
  simp [sum_range_succ _ 2, sum_range_succ _ 1]; ring
/-- The true table spells the true residues. -/
theorem spelledIn_right (made : x.Made) (right : x.Right T) (m : q ∈ Page.firsts.V x) {card j i} (hc : card < c) (hj : j < Section.chunks.V q.1)
    (hi : i < chunk) : spelledIn q.1 q.2 T [card, j, i] = q.1.spelled [card, chunk * j + i] := by
  obtain ⟨laid, advised, -⟩ := made.sections _ (Page.V.mem_sections m)
  have lt : q.2 + j < x.table.J1 := by have := made.room m; omega
  have p : i / 32 < 1024 := by unfold chunk at hi; omega
  have l := Nat.mod_lt i (show 0 < 32 by decide)
  have at' := made.bits_at _ hc _ lt _ p _ l; obtain ⟨u, v⟩ := made.res_lt (card := card) (p := i / 32) (lane := i % 32) lt
  have top := made.q.2.2
  beta_reduce at at'; rw [Page.V.res_at m hj, add_assoc, Nat.div_add_mod] at at' u v
  rw [show q.1.spelled.entry = q.1.spelt from congrArg (·.entry) advised, Section.V.spelt, if_pos (.cons hc (.cons (digits_lt hj hi) .nil)), spelledIn]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.cast_ofNat]
  rw [sum_congr rfl fun k m => by rw [right _ hc _ lt _ p _ l k (mem_range.1 m), at' k (by simp at m; omega), if_pos (show k < 128 by simp at m; omega)],
    sum_bits_digits (D := q.1.digits) (by obtain ⟨e, -⟩ | e := laid.kind <;> rw [e]) (by unfold Page.V.modulus at u; omega), Section.V.spell]
  simp only [digitAt, Section.V.offset, Int.cast_sub, mul_sub, sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun d _ => congrArg _ ?_
    rw [← Int.cast_natCast]; cases q.1.signed <;> simp [byteOffset_eq]
  · cases e : q.1.signed; · simp
    rw [laid.kind.resolve_left (by simp [e]), sum_range_succ _ 15]
    simp +contextual [mul_comm, sum_congr rfl fun d (m : d ∈ range 15) => if_pos (mem_range.1 m)]
def DenseOn (q : Section.V × ℕ) (y : Summand.V) : Prop := ∃ w : ArrV, w.shape = [c, Section.chunks.V q.1, chunk] ∧ y = Summand.dense.V w 1
/-- The summands' values, and what a sum-check leaves of them. -/
def valueOn {α} (l : List α) (ss : List Summand.V) (Y : α → Values) : F := ((l.zip ss).map fun z => z.2.value fun _ => Y z.1).sum
def leftOn (q : Section.V × ℕ) (y : Reduced.V) (T : Values) : F := ∑ card ∈ range c, ∑ j ∈ range (Section.chunks.V q.1), ∑ i ∈ range chunk,
  Reduced.coef.V y 0 * Reduced.eq.V y 0 card * Reduced.eq.V y 1 j * Reduced.eq.V y 2 i * spelledIn q.1 q.2 T [card, j, i]
def leftOnAll (z : Page.V × List Reduced.V) (θ : Tabs F) : F := (((Page.firsts.V z.1).zip z.2).map fun u => leftOn u.1 u.2 (θ z.1.table.id)).sum
theorem zip_snoc {α β} {l : List α} {m : List β} {R} (h : List.Forall₂ R l m) (a b) : (l ++ [a]).zip (m ++ [b]) = l.zip m ++ [(a, b)] :=
  List.zip_append h.length_eq
/-- One sum-check for all pages. -/
theorem pages_moved {pages all} (h : List.Forall₂ (fun x => List.Forall₂ DenseOn (Page.firsts.V x)) pages all) (θ) :
    valueAll all.flatten (pageOperands pages · · θ) =
      ((pages.zip all).map fun z => valueOn (Page.firsts.V z.1) z.2 fun q => spelledIn q.1 q.2 (θ z.1.table.id)).sum ∧
    ∀ left : List Reduced.V, left.length = all.flatten.length → owedAll all.flatten (pageOperands pages · · θ) left =
      ((pages.zip ((all.map List.length).splitLengths left)).map (leftOnAll · θ)).sum := by
  induction h with
  | nil => simp [valueAll, owedAll]
  | @cons x ss pages all h _ ih =>
    simp only [List.map_cons, List.splitLengths_cons, List.zip_cons_cons, List.sum_cons, List.flatten_cons, pageOperands, List.flatMap_cons, leftOnAll,
      valueOn] at ih ⊢
    generalize Page.firsts.V x = l at h
    induction h with
    | nil => simpa using ih
    | @cons q y l ss d _ ih =>
      obtain ⟨w, shape, rfl⟩ := d
      refine ⟨by simpa [valueAll, sum_range_succ', add_comm, add_assoc (G := F)] using ih.1, ?_⟩
      rintro (_ | ⟨r, left⟩) len; · cases len
      have e : r.owed (Summand.dense.V w 1) (fun _ => spelledIn q.1 q.2 (θ x.table.id)) = leftOn q r (θ x.table.id) := by
        simp only [owed_dense shape, leftOn, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      simpa [owedAll, sum_range_succ', e, add_comm, add_assoc (G := F)] using ih.2 left (Nat.succ.inj len)
variable [Judge] {s : State}
theorem wp_digitForm {D w Q} (e : D * (128 / D) = 128) (h : ∀ form, Digits D w form → Q form s) : wp (digitForm.V D w) s Q := by
  refine wp_bind (wp_constants fun two _ pow => wp_define fun form _ at' => h _ fun t => ?_)
  rw [sum_congr rfl fun k m => by rw [at' [k] (.cons (mem_range.1 m) .nil)]]
  simp only [onFirst_cons, onNone_nil, mul_assoc, ← mul_sum, pick_digits, e]
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun k m => ?_
  have : 0 < 128 / D := Nat.pos_of_ne_zero fun z => by simp [z] at e
  rw [sum_tied (by simp at m; omega), if_pos (by simp at m; omega), pow _ (by simpa using Nat.mod_lt k this)]; simp [mul_assoc]
theorem wp_joinPoint (fine : s.Fine) (e) : wp (Page.point.V x fun n => V.point n true) s fun w s' => (w.1.shape = [c, x.table.J1] ∧
    (Strictly → x.weigh (w.1 [·, ·]) (w.2.1 [·]) (w.2.2 [·]) e = 0 → x.Entries (e · · · · = 0))) ∧ Gains s s' 0 := by
  let n := 2 ^ log2 c
  let a (i : ℕ) := if i % n < c then e (i % n) (i / n / 32 / 1024) (i / n / 32 % 1024) (i / n % 32) else 0
  have le (k) : k ≤ 2 ^ log2 k := Nat.le_pow_clog one_lt_two k
  have at' {card j p lane} (u : card < n) (v : p < 1024) (w : lane < 32) :
      a (n * (32 * (1024 * j + p) + lane) + card) = if card < c then e card j p lane else 0 := by simp only [a, two_digits u, two_digits v, two_digits w]
  have draw : wp (V.point (log2 c + 15 + log2 x.table.J1) true) s fun r s' => Gains s s' 0 ∧ r.length = log2 c + 15 + log2 x.table.J1 ∧
      (Strictly → ∑ i ∈ range (x.table.J1 * 1024 * 32 * n), eqAtV r i * a i = 0 → ∀ i < x.table.J1 * 1024 * 32 * n, a i = 0) := by
    by_cases k : Strictly
    · cases k
      exact wp_point_eq (by have := Nat.mul_le_mul_right n (le x.table.J1); rw [pow_add, pow_add]; simp only [n] at *; nlinarith) (fun _ : Unit => a)
        fun r u o len _ luck => ⟨(Gains.refl fine).to_at .., len, fun _ z => luck (fun _ => z) ()⟩
    · exact wp_point_all fun r u o len _ => ⟨(Gains.refl fine).to_at .., len, (absurd · k)⟩
  refine wp_bind (wp_pure (wp_then draw fun r s' ⟨g, len, luck⟩ => ?_))
  simp only [List.splitAt_eq]
  refine wp_bind (wp_eqArray (fun z => by simp [z, log2]) fun u _ onCard => wp_bind (wp_eqArray (fun z => by simp [len, z, log2]) fun v _ onChunk =>
    wp_bind (wp_define fun p _ onPlace => wp_bind (wp_define fun l _ onLane => wp_pure ⟨⟨rfl, fun k z card hc j hj p hp lane hl => ?_⟩, g⟩))))
  have hn := hc.trans_le (le c)
  refine (if_pos hc).symm.trans ((at' hn hp hl).symm.trans (luck k (.trans ?_ z) _ (digits_lt (digits_lt (digits_lt hj hp) hl) hn)))
  simp only [sum_digits, Page.V.weigh]
  rw [sum_comm (s := range c)]
  refine sum_congr rfl fun j hj => .trans (sum_congr rfl fun p hp => .trans (sum_congr rfl fun lane hl => ?_) sum_comm) sum_comm
  rw [mem_range] at hj hp hl
  refine (sum_subset (range_mono (le c)) fun i u v => by rw [at' (mem_range.1 u) hp hl, if_neg (mt mem_range.2 v), mul_zero]).symm.trans
    (sum_congr rfl fun i u => ?_)
  have u := mem_range.1 u
  rw [at' (u.trans_le (le c)) hp hl, if_pos u, point_sum (by omega) (u.trans_le (le c)) hp hl, onPlace [p] (.cons hp .nil), onLane [lane] (.cons hl .nil),
    ← onCard i u, ← onChunk j hj]; rfl
variable [Walk] {Φ : Vault} {d : Descent.V} {P : Prop} {w : W} {r : Load}
theorem go_then {α β} {m : SV α} {f : α → SV β} {Q R} (h : go m w Q) (g : ∀ a w', Q a w' → go (f a) w' R) : go (m >>= f) w R := Walk.bind (Walk.mono h g)
theorem Vault.makes {β} {m : V β} {Q : β → Prop} (step : ∀ s R, (∀ b, Q b → R b s) → wp m s R) (h : Φ.I P w r) :
    go (fromP m) w fun b w' => Q b ∧ Φ.I P w' r := Vault.idle (fun _ f => step _ _ fun _ k => ⟨k, .refl f⟩) h
theorem go_mapM {α β} {l : List α} {f : α → SV β} (I : List α → W → Prop) (R : α → β → Prop) (start : I l w)
    (step : ∀ a ∈ l, ∀ rest w, I (a :: rest) w → go (f a) w fun b w' => R a b ∧ I rest w') :
    go (l.mapM f) w fun bs w' => List.Forall₂ R l bs ∧ I [] w' := by
  induction l generalizing w with
  | nil => exact Walk.pure ⟨.nil, start⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    exact go_then (step a (.head _) _ _ start) fun _ _ q => go_then (ih q.2 fun b m => step b (.tail _ m)) fun _ _ u => Walk.pure ⟨.cons q.1 u.1, u.2⟩
variable (made : x.Made) (opens : Φ.Opens x.table.id)
include made opens
theorem go_pageClaim {u} {v l : ArrV} (h : Φ.I P w fun θ μ => r θ μ + planes x u (v [·]) (l [·]) (θ x.table.id)) :
    go (Page.claim.V x u v l) w fun _ w' => Φ.I P w' r := by
  refine go_then (Φ.rows (.inr ⟨_, _, rfl, rfl⟩) opens ?_ (Vault.congr h fun θ μ => ?_)) fun _ _ k => Walk.bind (Walk.pure k)
  · linear_sum
  refine congrArg _ (sum_congr rfl fun card a => sum_congr rfl fun j b => .symm ((sum_digits 2 128 _).trans
    (sum_congr rfl fun i e => sum_congr rfl fun k f => ?_)))
  rw [mem_range] at a b e f
  rw [made.slab, Slab.read, clip, if_pos (.cons (by omega) (.cons (by dsimp only; omega) (.cons (by dsimp only; omega) (.cons (by dsimp only; omega) .nil))))]
  rfl
theorem go_batched {β k u R} {v l : ArrV} {f : Unit → SV β} {y : Load} (h : Φ.I P w fun θ μ => r θ μ + y θ μ)
    (e : ∀ θ μ, planes x u (v [·]) (l [·]) (θ x.table.id) + k = y θ μ) (next : ∀ w, Φ.I P w r → go (f ()) w R) :
    go (fromP (V.addKnown k) >>= fun _ => Page.claim.V x u v l >>= f) w R :=
  go_then (Vault.known (Vault.congr h fun θ μ => by rw [add_assoc, e])) fun _ _ h => go_then (go_pageClaim made opens h) fun _ => next
theorem go_join (tested : Strictly → x.Tested (Φ.θ x.table.id)) (given : Φ.Given fun θ _ => θ x.table.id = x.bits ∧ x.gap x.bits = 0)
    (h : Φ.I P w r) : go (Page.join.V x) w fun ss w' => List.Forall₂ DenseOn (Page.firsts.V x) ss ∧
      Φ.I P w' fun θ μ => r θ μ + valueOn (Page.firsts.V x) ss fun q => spelledIn q.1 q.2 (θ x.table.id) := by
  unfold Page.join.V
  rcases hw : x.weights with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩ <;> try exact Walk.fail
  let Y (q : Section.V × ℕ) : Values := fun l => q.1.spelled [l[0]!, chunk * l[1]! + l[2]!]
  rw [← Page.V.firsts_map, List.mapM_map]
  refine go_then (Φ.gains (Q := List.Forall₂ DenseOn (Page.firsts.V x)) (fun ss _ => -valueOn (Page.firsts.V x) ss Y) (fun s fine => ?_)
    (fun _ _ _ _ => rfl) h) fun ss w ⟨dense, h⟩ => ?_
  · refine wp_mapM (fun l ss s' => List.Forall₂ DenseOn l ss ∧ Gains s s' fun _ => -valueOn l ss Y) ⟨.nil, (Gains.refl fine).congr (by simp [valueOn])⟩
      fun done q _ ss s' m ⟨all, g⟩ => ?_
    have advised := (made.sections _ (Page.V.mem_sections (q := q) (by simp [m]))).2.1
    have shape : q.1.spelled.shape = [c, Section.chunks.V q.1 * chunk] := congrArg (·.shape) advised
    refine wp_then (wp_adviceWeights g.fine fun l ne => ?_) fun u _ ⟨k, g'⟩ => wp_pure ⟨List.rel_append all (.cons ⟨_, by rw [k, shape]; rfl, rfl⟩ .nil),
      (g.trans g').congr fun _ => ?_⟩
    · rw [show q.1.spelled.entry = _ from congrArg (·.entry) advised] at ne; exact shape ▸ not_not.1 fun z => ne (if_neg z)
    simp only [valueOn, zip_snoc all, List.map_append, List.sum_append, k, shape, List.map_singleton, List.sum_singleton]
    rw [value_dense rfl, neg_add]; simp only [overAll_cons, overAll_nil, sum_digits]; rfl
  replace h := Φ.swap (r' := fun θ μ => r θ μ + valueOn (Page.firsts.V x) ss fun q => spelledIn q.1 q.2 (θ x.table.id))
    (Φ.hence (E' := fun θ _ => x.Right (θ x.table.id)) given fun _ _ k _ _ _ _ _ _ _ _ _ _ => by rw [k.1]) (fun θ μ right => by
      rw [sub_neg_eq_add]; refine congrArg _ (congrArg List.sum (List.map_congr_left fun z m => ?_))
      obtain ⟨u, shape, k⟩ := (List.forall₂_iff_zip.1 dense).2 m
      rw [k, value_dense shape, value_dense shape]
      exact sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => congrArg _
        (spelledIn_right made right (List.of_mem_zip m).1 (mem_range.1 a) (mem_range.1 b) (mem_range.1 d))) h
  refine go_then (Φ.joins (R := fun θ _ => x.gap (θ x.table.id)) (Φ.hence given fun _ _ k => k.1 ▸ k.2) h) fun κ w h =>
    go_then (Vault.makes (fun _ _ => wp_digitForm rfl) h) fun form w ⟨digits, h⟩ => go_batched made opens h (fun θ μ => ?_) fun w h =>
    go_then (Vault.idle (fun _ f => wp_joinPoint f (x.both (Φ.θ x.table.id))) h) fun u w ⟨⟨shape, luck⟩, h⟩ =>
    go_then (Φ.joins (R := fun θ _ => x.weigh (u.1 [·, ·]) (u.2.1 [·]) (u.2.2 [·]) (x.both (θ x.table.id))) (Φ.hence given fun _ _ k => ?_) h) fun κ w h =>
    Walk.bind (Walk.pure (Walk.bind (Walk.pure (go_then (Vault.makes (fun _ _ k => wp_constants fun y _ => k y) h) fun both w ⟨is, h⟩ =>
    go_then (Vault.makes (fun _ _ k => wp_define fun y _ => k y) h) fun form w ⟨at', h⟩ => go_batched made opens h (fun θ μ => ?_) fun w h =>
    Walk.pure ⟨dense, Φ.mono h fun k z => z.1.1 (tested k z.1.2 (luck k z.2))⟩))))
  · rw [planes_eq]; simp only [digits _, Page.V.gap, hw, mul_sum, mul_assoc, sub_eq_add_neg, mul_add, mul_neg]; rfl
  · exact sum_eq_zero fun _ a => sum_eq_zero fun _ b => sum_eq_zero fun _ d => sum_eq_zero fun _ e => by
      rw [k.1, made.both_bits _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d) _ (mem_range.1 e), mul_zero]
  have form := both_form (q := x.q [0]) is fun k m => at' [k] (.cons m .nil)
  rw [planes_eq]; simp only [form, Page.V.both, Page.V.weigh, Page.over.V, shape, mul_sub _ _ (Page.offset.V x _), sum_sub_distrib]
  rw [mul_sub, ← sub_eq_add_neg]; rfl
theorem go_claimSpelled {pt own} (axis : ∀ y ∈ own, OnAxis pt y 2 0 chunk) (h : Φ.I P w fun θ μ => r θ μ + leftOnAll (x, own) θ) :
    go (Page.claimSpelled.V x own) w fun _ w' => Φ.I P w' r := by
  let weighed (z : (Section.V × ℕ) × Reduced.V) (e : ℕ → ℕ → ℕ → F) := ∑ card ∈ range c, ∑ j ∈ range (Section.chunks.V z.1.1), ∑ i ∈ range chunk,
    Reduced.coef.V z.2 0 * Reduced.eq.V z.2 0 card * Reduced.eq.V z.2 1 j * Reduced.eq.V z.2 2 i * e card j i
  let less z := weighed z fun _ _ _ => if z.1.1.signed then ∑ d ∈ range 15, 128 * Section.w.V z.1.1 d else 0
  let all := (Page.firsts.V x).zip own; let main z T := leftOn z.1 z.2 T + less z
  refine Walk.bind (Walk.pure (go_then (go_mapM (fun l w => Φ.I P w fun θ μ => r θ μ + (all.map (main · (θ x.table.id))).sum - (l.map less).sum)
    (fun z part => ∀ v l T, (∀ p < 1024, ∀ lane < 32, Reduced.eq.V z.2 2 (32 * p + lane) = v p * l lane) → main z T = planes x part v l T)
    (Vault.congr h fun _ _ => by simp [main, leftOnAll, all, ← add_assoc]) fun z m rest w h => ?_) fun parts w ⟨each, h⟩ =>
    go_then (Vault.makes (fun _ _ k => wp_define fun y _ => k y) h) fun u w ⟨at', h⟩ =>
    go_then (Vault.makes (fun _ _ k => wp_eqArray (by simp) fun y _ => k y) h) fun v w ⟨onPlace, h⟩ =>
    go_then (Vault.makes (fun _ _ k => wp_eqArray (by simp) fun y _ => k y) h) fun l w ⟨onLane, h⟩ => go_pageClaim made opens (Vault.congr h fun θ μ => ?_)))
  · have mem := (List.of_mem_zip m).1; have room := made.room mem
    have last {w r} (h : Φ.I P w r) := go_then (Vault.makes (fun _ _ => wp_digitForm (D := z.1.1.digits) (w := Section.w.V z.1.1) (by
        obtain ⟨e, -⟩ | e := (made.sections _ (Page.V.mem_sections mem)).1.kind <;> rw [e])) h) fun form w q => Walk.pure
      (Q := fun part w => (∀ v l T, (∀ p < 1024, ∀ lane < 32, Reduced.eq.V z.2 2 (32 * p + lane) = v p * l lane) → main z T = planes x part v l T) ∧ Φ.I P w r)
      (b := fun card j1 k => ∑ j ∈ range (Section.chunks.V z.1.1),
        (if j1 = z.1.2 + j then 1 else 0) * Reduced.coef.V z.2 0 * Reduced.eq.V z.2 0 card * Reduced.eq.V z.2 1 j * form [k]) ⟨fun v l T e => by
        simp only [← sum_mul]
        refine .trans ?_ ((planes_eq (κ := 1)).symm.trans (by simp only [one_mul]; rfl))
        simp only [q.1 _, Page.V.weigh, main, less, weighed, leftOn, spelledIn, ← sum_add_distrib, ← mul_add, sub_add_cancel, one_mul]
        refine sum_congr rfl fun card _ => ?_
        simp only [mul_assoc, ← mul_sum]; simp only [sum_mul, mul_assoc]
        rw [sum_comm (s := range x.table.J1), mul_sum, mul_sum]
        refine sum_congr rfl fun j b => ?_
        rw [sum_tied (by simp at b; omega), chunk, mul_comm 32, sum_digits]
        refine congrArg _ (congrArg _ (congrArg _ (sum_congr rfl fun p a => (sum_congr rfl fun lane d => ?_).trans (mul_sum ..).symm)))
        simp [e p (mem_range.1 a) lane (mem_range.1 d), two_digits (mem_range.1 d), mul_assoc], q.2⟩
    dsimp only; split
    · refine go_then (Vault.known (Vault.congr h fun _ _ => ?_)) fun _ _ => last
      rw [List.map_cons, List.sum_cons, add_comm (less z), ← sub_sub, eq_sub_iff_add_eq, add_assoc, add_eq_left]
      simp only [less, weighed, ← sum_add_distrib, ← mul_add]
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (by simp [sum_range_succ _ 15, *])
    · exact last (Vault.congr h fun _ _ => by simp [less, weighed, *])
  have split z (m : z ∈ all) p (a : p < 1024) lane (b : lane < 32) : Reduced.eq.V z.2 2 (32 * p + lane) = v [p] * l [lane] := by
    have y := axis _ (List.of_mem_zip m).2; have k := axis _ (List.head!_mem_self (List.ne_nil_of_mem (List.of_mem_zip m).2))
    have := eqAtV_append (r := (coinsAt pt 0 chunk).take 5) (r' := (coinsAt pt 0 chunk).drop 5) p (low := lane)
    rw [List.take_append_drop, List.length_take_of_le (y.length ▸ by decide +kernel)] at this
    rw [y.eq _ (by unfold chunk; omega), onPlace p a, onLane lane b, k.points, List.splitAt_eq, mul_comm (eqAtV ..)]; exact this b
  rw [List.map_nil, List.sum_nil, sub_zero, planes, sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => by
    rw [at' _ (.cons (mem_range.1 a) (.cons (mem_range.1 b) (.cons (mem_range.1 d) .nil)))]]
  refine congrArg _ ?_
  change List.Forall₂ _ all _ at each; clear_value all main; clear * - each split
  induction each with
  | nil => simp
  | cons a _ ih => simp [← ih fun z m => split z (.tail _ m), a _ _ _ (split _ (.head _)), planes, add_mul, sum_add_distrib]
omit made opens
theorem adds_joinPages {pages : List Page.V} {riders : List (FV Unit × Load)} (each : ∀ q ∈ riders, Φ.Adds q.1 d q.2)
    (made : ∀ x ∈ pages, x.Made ∧ Φ.Opens x.table.id ∧ (Strictly → x.Tested (Φ.θ x.table.id)) ∧ Φ.Given fun θ _ => θ x.table.id = x.bits ∧ x.gap x.bits = 0) :
    Φ.Adds (joinPages.V pages (riders.map (·.1))) d fun θ μ => (riders.map (·.2 θ μ)).sum := fun P w r h => by
  have after {l : List (Page.V × List Reduced.V)} {w} (good : ∀ z ∈ l, z.1 ∈ pages ∧ ∃ pt, ∀ y ∈ z.2, OnAxis pt y 2 0 chunk)
      (h : Φ.I P w fun θ μ => r θ μ + (l.map (leftOnAll · θ)).sum + (riders.map (·.2 θ μ)).sum) : Goes (do
        forIn (riders.map (·.1)) PUnit.unit fun step _ => do step; pure (ForInStep.yield PUnit.unit)
        forIn l PUnit.unit fun z _ => do StateT.lift (Page.claimSpelled.V z.1 z.2); pure (ForInStep.yield PUnit.unit)
        pure ()) d w fun _ d' w' => d' = d ∧ True ∧ Φ.I P w' fun θ μ => r θ μ + 0 := by
    clear * - good h each made
    induction riders generalizing w with
    | cons q rest ih =>
      simp only [List.map_cons, List.forIn_cons, bind_assoc, pure_bind]
      refine (each q (.head _) P w _ (Vault.congr h fun _ _ => ?_)).then fun _ _ _ k =>
        k.1 ▸ ih (fun q m => each q (.tail _ m)) (Vault.congr k.2.2 fun _ _ => (add_zero _).symm)
      simp only [List.map_cons, List.sum_cons]; ring
    | nil =>
    refine .bind (.pure ?_)
    induction l generalizing w with
    | nil => exact .pure ⟨rfl, trivial, Vault.congr h (by simp)⟩
    | cons z l ih =>
      simp only [List.forIn_cons, bind_assoc, pure_bind]
      obtain ⟨m, pt, axis⟩ := good z (.head _)
      exact .bind (.lift (Walk.mono (go_claimSpelled (made _ m).1 (made _ m).2.1 axis (Vault.congr h fun _ _ => by
        simp only [List.map_cons, List.sum_cons]; ring)) fun _ _ k => ih (fun z m => good z (.tail _ m)) k))
  unfold joinPages.V
  refine .ite (fun e => ?_) fun e => .bind (.liftPure ((Goes.mapM (fun done all d' w => d' = d ∧
    List.Forall₂ (fun x => List.Forall₂ DenseOn (Page.firsts.V x)) done all ∧ Φ.I P w fun θ μ => r θ μ + (riders.map (·.2 θ μ)).sum +
      ((done.zip all).map fun z => valueOn (Page.firsts.V z.1) z.2 fun q => spelledIn q.1 q.2 (θ z.1.table.id)).sum)
    ⟨rfl, .nil, Vault.congr h (by simp)⟩ ?_).then ?_))
  · obtain rfl := List.isEmpty_iff.1 e; exact .bind (.pure (.bind (.pure (after (l := []) (by simp) (Vault.congr h (by simp))))))
  · rintro done x rest all _ w m ⟨rfl, dense, h⟩
    obtain ⟨a, b, u, v⟩ := made x (by simp [m])
    exact .lift (Walk.mono (go_join a b u v h) fun _ _ k => ⟨rfl, List.rel_append dense (.cons k.1 .nil),
      Vault.congr k.2 (by simp [zip_snoc dense, add_assoc])⟩)
  rintro all _ w ⟨rfl, dense, h⟩
  have flat y (m : y ∈ all.flatten) : ∃ q, DenseOn q y :=
    let ⟨_, a, b⟩ := List.mem_flatten.1 m; let ⟨_, _, k⟩ := forall₂_right_mem dense a; let ⟨q, _, k⟩ := forall₂_right_mem k b; ⟨q, k⟩
  refine .ite (absurd · e) fun _ => .bind (.lift (Walk.mono (Φ.move (fun y m => by obtain ⟨_, _, -, rfl⟩ := flat y m; rfl)
    (Vault.congr h fun θ _ => congrArg (_ + ·) (pages_moved dense θ).1)) fun _ _ k => .bind (.map (.lift (Walk.mono k fun out w ⟨moved, h⟩ =>
      after (fun z m => ⟨(List.of_mem_zip m).1, out.point, fun y u => ?_⟩) (Vault.congr h fun θ _ => by
        rw [(pages_moved dense θ).2 _ moved.left.length_eq.symm, add_right_comm]))))))
  have : y ∈ out.left := by
    rw [← List.flatten_splitLengths out.left (all.map List.length) (by rw [← List.length_flatten, moved.left.length_eq])]
    exact List.mem_flatten.2 ⟨_, (List.of_mem_zip m).2, u⟩
  obtain ⟨s, a, b⟩ := forall₂_right_mem moved.left this; obtain ⟨_, _, shape, rfl⟩ := flat s a
  exact (axes_of (dense_dims shape) rfl rfl b.1 b.2.1).2.2.1
end Readable.Direct
