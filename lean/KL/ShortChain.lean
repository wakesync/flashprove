-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortChain.lean: chained subset sums, with windows, catch a large entry. -/
import KL.ShortTap
set_option linter.unusedSectionVars false
namespace KL.Strand
open Finset Function
variable {made : List (ℕ × ℕ × Made)} {e e' : Env} {counts : List ℕ} {F : Type} [Field F] {X X' : BitPool} {s : Strand} {y : List ℕ → F} {gs : List Var} {t : ℕ}
theorem mem_bound {v} : ∀ {t}, v ∈ s.bound t ↔ ∃ u < t, v ∈ (s.tier u).vs
  | 0 => by simp [bound]
  | t + 1 => by rw [bound, List.mem_append, mem_bound, Nat.exists_lt_succ_right, or_comm]
/-- The sums after t levels. -/
def level (made : List (ℕ × ℕ × Made)) (s : Strand) (y : List ℕ → F) (X : BitPool) (t : ℕ) : Env → F := sumOver (s.bound t) (s.prod made y X t)
theorem level_succ (h : ∀ u < t, ∀ v ∈ (s.tier u).vs, v ∉ (s.tier t).tap.aff.vars) :
    s.level made y X (t + 1) e = sumOver (s.tier t).vs (fun e => bitF X ((s.tier t).tap.at made e) * s.level made y X t e) e := by
  rw [level, bound, sumOver_append]
  refine sumOver_ext _ _ fun e _ => sumOver_mul_left _ (fun e => bitF X ((s.tier t).tap.at made e)) _ e fun e' q => congrArg _ (Tap.at_congr _ fun v hv => q v fun m => ?_)
  obtain ⟨u, hu, m⟩ := mem_bound.1 m
  exact h u hu v m hv
theorem level_pool (he : Ok e) (h : ∀ u < t, ∀ e, Ok e → X ((s.tier u).tap.at made e) = X' ((s.tier u).tap.at made e)) : s.level made y X t e = s.level made y X' t e :=
  sumOver_congr _ he fun e he _ => s.prod_congr y t fun u hu => h u hu e he
theorem level_put {ks l} (h : ∀ v ∈ ks, v ∉ s.axes.flatten ∧ ∀ u < t, v ∉ (s.tier u).tap.aff.vars) : s.level made y X t (putAt e ks l) = s.level made y X t e := by
  refine sumOver_env (s.axes.flatten ++ (List.range t).flatMap fun u => (s.tier u).tap.aff.vars) (fun e e' q => ?_) _ _ _ fun v hv _ => putAt_off fun m => ?_
  · simp only [List.forall_mem_append, List.forall_mem_flatMap, List.mem_range] at q
    clear h
    induction t with
    | zero => exact s.entry_congr y q.1
    | succ t ih => rw [prod, prod, Tap.at_congr _ (q.2 t t.lt_succ_self), ih ⟨q.1, fun u hu => q.2 u (by omega)⟩]
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hv
    exact hv.elim (h v m).1 fun ⟨u, hu, x⟩ => (h v m).2 u hu x
/-- How many of a window's digits agree with those of the entry. -/
def rank (T : Tap) (e₀ e : Env) : Finset Slide := {x ∈ T.slides.toFinset | ∃ j ∈ x.2.2, e x.2.1 = e₀ j}
theorem window {T : Tap} {ks js : List Var} {e₀ : Env} (fit : T.fits made) (w : T.windows ks js) (c : Tap.covers [T] ks) (off : ∀ v ∈ ks, v ∉ js) (he : Ok e) (he' : Ok e')
    (near : ∀ j ∈ js, e j = e₀ j) (q : T.at made e' = T.at made e) (le : #(rank T e₀ e') ≤ #(rank T e₀ e)) : ∀ v ∈ ks, e' v = e v := fun v hv => by
  have q := Tap.at_eq fit he' he q
  have w := of_decide_eq_true w
  have key x (hx : x ∈ T.slides) j (hj : x.2.2 = some j) : e' x.2.1 + e' j = e x.2.1 + e₀ j ∧ e' x.2.1 ≤ 1 ∧ e' j ≤ 1 ∧ e x.2.1 ≤ 1 ∧ e₀ j ≤ 1 := by
    obtain ⟨-, a, b, c⟩ := w x hx j hj
    have := q x hx
    rw [hj, ← near j a] at *
    exact ⟨this, (he' _).trans b, (he' _).trans c, (he _).trans b, (he _).trans c⟩
  have same : rank T e₀ e = rank T e₀ e' := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨a, j, b, c⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨a, j, b, by have := key x (List.mem_toFinset.1 a) j b; omega⟩) le
  obtain z | ⟨_, m, r⟩ := of_decide_eq_true c v hv
  · exact Tap.top_eq he' he z
  obtain ⟨x, hx, rfl | r⟩ := Tap.mem_vars.1 (List.mem_singleton.1 m ▸ r)
  · cases hj : x.2.2 with
    | none => simpa [hj] using q x hx
    | some j =>
      have := key x hx j hj
      have : e x.2.1 = e₀ j ↔ e' x.2.1 = e₀ j := by simpa [rank, hx, hj] using Finset.ext_iff.1 same x
      omega
  · exact absurd (w x hx v r).2.1 (off v hv)
theorem own_bit {T : Tap} {ks js vs : List Var} (fit : T.fits made) (w : T.windows ks js) (c : Tap.covers [T] vs) (off : ∀ v ∈ ks, v ∉ vs) (he : Ok e) (he' : Ok e')
    (near : ∀ v ∉ vs, e' v = e v) (q : T.at made e' = T.at made e) : ∀ v ∈ vs, e' v = e v := fun v hv => by
  have q := Tap.at_eq fit he' he q
  have w := of_decide_eq_true w
  obtain z | ⟨_, m, r⟩ := of_decide_eq_true c v hv
  · exact Tap.top_eq he' he z
  obtain ⟨x, hx, rfl | r⟩ := Tap.mem_vars.1 (List.mem_singleton.1 m ▸ r)
  · cases hj : x.2.2 with
    | none => simpa [hj] using q x hx
    | some j => exact absurd hv (off _ (w x hx j hj).1)
  · simpa [r, near _ (off _ (w x hx v r).1)] using q x hx
open Classical in
/-- A live lane of each level, as far as there is one. -/
noncomputable def trail (s : Strand) (P : ℕ → Env → Prop) (e : Env) : ℕ → Env
  | 0 => e
  | t + 1 => if h : ∃ k ∈ (box (tops (s.tier t).ks)).toFinset, ¬ P (t + 1) (putAt (trail s P e t) (s.tier t).ks k) then putAt (trail s P e t) (s.tier t).ks h.choose else trail s P e t
theorem trail_ok {P} (he : Ok e) : ∀ t, (∀ u < t, (s.tier u).ks.Nodup) → Ok (s.trail P e t) ∧ ∀ v, (∀ u < t, v ∉ (s.tier u).ks) → s.trail P e t v = e v
  | 0, _ => ⟨he, fun _ _ => rfl⟩
  | t + 1, h => by
    obtain ⟨a, b⟩ := trail_ok (P := P) he t fun u hu => h u (by omega)
    rw [trail]
    split
    · next g => exact ⟨(putAt_ok (h t t.lt_succ_self) a g.choose_spec.1).1, fun v hv => (putAt_off (hv t t.lt_succ_self)).trans (b v fun u hu => hv u (by omega))⟩
    · exact ⟨a, fun v hv => b v fun u hu => hv u (by omega)⟩
theorem trail_congr {P P' : ℕ → Env → Prop} : ∀ t, (∀ u ≤ t, P u = P' u) → s.trail P e t = s.trail P' e t
  | 0, _ => rfl
  | t + 1, h => by rw [trail, trail, trail_congr t fun u hu => h u (by omega), h (t + 1) le_rfl]
open Classical in
theorem trail_dies {P : ℕ → Env → Prop} (h : ¬ P 0 e) : ∀ n, P n (s.trail P e n) → ∃ t < n, ∀ k ∈ (box (tops (s.tier t).ks)).toFinset, ¬ P t (s.trail P e t) ∧ P (t + 1) (putAt (s.trail P e t) (s.tier t).ks k)
  | 0, g => absurd g h
  | n + 1, g => if a : P n (s.trail P e n) then (trail_dies h n a).imp fun _ b => ⟨by omega, b.2⟩ else ⟨n, by omega, fun k hk => ⟨a, by_contra fun b => by
      rw [trail, dif_pos ⟨k, hk, b⟩] at g
      exact (Exists.choose_spec (p := fun k => _ ∧ ¬ P (n + 1) (putAt _ _ k)) _).2 g⟩⟩
theorem chain_catch (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) (ok : s.chains gs)
    (laid : ∀ t < s.tiers.length, (s.tier t).tap.fits made ∧ ∀ u < t, (s.tier u).tap.apart made (s.tier t).tap) (rest : BitPool → Env → F)
    (free : ∀ X e e', Ok e → Ok e' → rest (flipAt X ((s.tier (s.tiers.length - 1)).tap.at made e')) e = rest X e) {lo hi : ℤ} {e₀ : Env} (he₀ : Ok e₀)
    (big : ¬ betweenF (-(2 ^ (s.tiers.length - 1) * (hi - lo))) (2 ^ (s.tiers.length - 1) * (hi - lo)) (s.prod made y 0 0 e₀)) :
    Pr counts (fun raw => ∀ e, Ok e → betweenF lo hi (s.level made y (tossBits raw) s.tiers.length e + rest (tossBits raw) e)) ≤ up (s.errChain gs) := by
  classical
  obtain ⟨n0, ok⟩ := of_decide_eq_true ok
  replace n0 := List.length_pos_iff.2 n0
  rw [errChain]
  generalize s.tiers.length = n at *
  simp only [Tap.covers, decide_eq_true_eq, List.forall_mem_append (l₂ := Tier.vs _), List.nodup_append] at ok
  let P (X : BitPool) (t : ℕ) (e : Env) : Prop := Ok e → if t = n then betweenF lo hi (s.level made y X t e + rest X e)
    else betweenF (-(2 ^ (n - 1 - t) * (hi - lo))) (2 ^ (n - 1 - t) * (hi - lo)) (s.level made y X t e)
  let ε (g : (box (tops gs)).toFinset) (X : BitPool) := s.trail (P X) (putAt e₀ gs g)
  let η g X t k := putAt (ε g X t) (s.tier t).ks k
  have start (g : (box (tops gs)).toFinset) := putAt_ok (ok 0 n0).1.1.1 he₀ g.2
  have tr g X t (ht : t ≤ n) : Ok (ε g X t) ∧ _ := trail_ok (start g).1 t fun u hu => (ok u (by omega)).1.1.2.1
  have put g X t (ht : t < n) k hk : Ok (η g X t k) ∧ _ := putAt_ok (l := k) (ok t ht).1.1.2.1 (tr g X t ht.le).1 hk
  have kept g X t (ht : t < n) k v (hv : ∀ u < n, v ∉ (s.tier u).ks) : η g X t k v = putAt e₀ gs g v := (putAt_off (hv t ht)).trans ((tr g X t ht.le).2 v fun u hu => hv u (by omega))
  have low X t (ht : t < n) a (ha : Ok a) u (hu : u ≤ t) e (he : Ok e) : s.level made y (flipAt X ((s.tier t).tap.at made a)) u e = s.level made y X u e :=
    level_pool he fun w hw e he => update_of_ne (Tap.at_ne ((laid t ht).2 w (by omega)) he ha) _ _
  have lowP X t (ht : t < n) a (ha : Ok a) u (hu : u ≤ t) : P (flipAt X ((s.tier t).tap.at made a)) u = P X u :=
    funext fun e => propext (imp_congr_right fun he => by rw [if_neg (by omega), if_neg (by omega), low X t ht a ha u hu e he])
  have lowε g X t (ht : t < n) a (ha : Ok a) u (hu : u ≤ t) : ε g (flipAt X ((s.tier t).tap.at made a)) u = ε g X u := trail_congr u fun w hw => lowP X t ht a ha w (by omega)
  have step X t (ht : t < n) a (ha : Ok a) e (he : Ok e) : s.level made y (flipAt X ((s.tier t).tap.at made a)) (t + 1) e - s.level made y X (t + 1) e =
      sumOver (s.tier t).vs (fun e => (bitF (flipAt X ((s.tier t).tap.at made a)) ((s.tier t).tap.at made e) - bitF X ((s.tier t).tap.at made e)) * s.level made y X t e) e := by
    rw [level_succ fun u hu => ((ok t ht).2.2.2.1 u hu).2, level_succ fun u hu => ((ok t ht).2.2.2.1 u hu).2, ← sumOver_sub]
    exact sumOver_congr _ he fun e he _ => by rw [low X t ht a ha t le_rfl e he, sub_mul]
  have idle X {a b} (h : b ≠ a) (z : F) : (bitF (flipAt X a) b - bitF X b) * z = 0 := by rw [bitF, bitF, flipAt, update_of_ne h, sub_self, zero_mul]
  refine (Pr_mono fun raw h g => trail_dies (fun a => big ?_) n fun a => (if_pos rfl).mpr (h _ a)).trans
    ((Pr_levels (n := n) (fun t => (box (tops (s.tier t).ks)).toFinset) (fun g t k => #(rank (s.tier t).tap e₀ (η g 0 t k))) (fun g t k X => ¬ P X t (ε g X t) ∧ P X (t + 1) (η g X t k))
      (fun g t k X => (s.tier t).tap.at made (η g X t k)) (fun g t ht k hk X => ?_) fun g t ht k hk g' t' le k' hk' ne r X d => ?_).trans_eq (by simp only [card_box, Fintype.card_coe, lanes]))
  · have := a (start g).1
    rw [if_neg n0.ne] at this
    exact s.entry_congr (X := 0) y (fun v hv => putAt_off fun m => (ok 0 n0).2.2.1 v (List.mem_append_left _ m) hv) ▸ this
  · have a := (put g X t ht k hk).1
    refine ⟨Tap.at_in (laid t ht).1 fit a, by simp only [η, lowε g X t ht _ a t le_rfl], fun d d' => d.1 fun _ => ?_⟩
    have q := step X t ht _ a _ a
    rw [sumOver_single (ok t ht).1.2.1 a fun e he near ⟨v, hv, ne⟩ => idle X (fun q => ne (own_bit (laid t ht).1 (ok t ht).2.2.2.2 (decide_eq_true (ok t ht).2.1.2)
      (fun v a b => (ok t ht).1.2.2 v a v b rfl) a he near q v hv)) _, level_put fun v hv => ⟨(ok t ht).2.2.1 v (List.mem_append_right _ hv), fun u hu => ((ok t ht).2.2.2.1 u hu).1 v hv⟩] at q
    have b := d.2 a
    have b' := d'.2
    simp only [η, lowε g X t ht _ a t le_rfl] at b'
    replace b' := b' a
    rw [if_neg ht.ne]
    generalize hv : _ * s.level made y X t (ε g X t) = v at q
    have two : ∃ (l h : ℤ) (u u' : F), h - l = 2 ^ (n - 1 - t) * (hi - lo) ∧ betweenF l h u ∧ betweenF l h u' ∧ u' - u = v := by
      split_ifs at b b' with z
      · refine ⟨_, _, _, _, by rw [show n - 1 - t = 0 by omega, pow_zero, one_mul], b, b', Eq.trans ?_ q⟩
        have := free X _ _ a a
        rw [show n - 1 = t by omega] at this
        rw [this, add_sub_add_right_eq_sub]
      · exact ⟨_, _, _, _, by rw [show n - 1 - t = n - 1 - (t + 1) + 1 by omega, pow_succ]; ring, b, b', q⟩
    obtain ⟨l, h, u, u', w, b, b', q⟩ := two
    rw [← w, neg_sub]
    rw [← hv, bitF, bitF, flipAt, update_self] at q
    cases z : X ((s.tier t).tap.at made (η g X t k)) <;> simp only [z, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false, sub_zero, one_mul, zero_sub, neg_mul] at q
    · exact q ▸ b'.sub b
    · exact (neg_eq_iff_eq_neg.2 q) ▸ neg_sub u' u ▸ b.sub b'
  · have a := (put g X t ht k hk).1
    simp only [η, lowε g' X t ht _ a t' le, lowP X t ht _ a t' le]
    refine ⟨d.1, ?_⟩
    obtain lt | rfl := le.lt_or_eq
    · rw [lowP X t ht _ a _ lt]; exact d.2
    intro a'
    have lanes g X k v (hv : v ∈ gs ++ (s.tier t').ks) : η g X t' k v = η g 0 t' k v := (List.mem_append.1 hv).elim
      (fun m => by rw [kept g X t' ht k v fun u hu x => (ok u hu).1.1.2.2 v m v x rfl, kept g 0 t' ht k v fun u hu x => (ok u hu).1.1.2.2 v m v x rfl]) fun m => (if_pos m).trans (if_pos m).symm
    have rk g k e (h : ∀ v ∈ gs ++ (s.tier t').ks, e v = η g X t' k v) : rank (s.tier t').tap e₀ e = rank (s.tier t').tap e₀ (η g 0 t' k) := filter_congr fun x hx => exists_congr fun j =>
      and_congr_right fun hj => by have m := (of_decide_eq_true (ok t' ht).2.2.2.2 x (List.mem_toFinset.1 hx) j hj).1; rw [h _ m, lanes g X k _ m]
    have q := (step X t' ht _ a _ a').trans (sumOver_eq_zero _ a' fun e he near => idle X (fun q => ne (by
      have near' v (hv : v ∈ gs ++ (s.tier t').ks) : e v = η g' X t' k' v := near v fun b => (ok t' ht).1.2.2 v hv v b rfl
      have all := window (e₀ := e₀) (laid t' ht).1 (ok t' ht).2.2.2.2 (decide_eq_true (ok t' ht).2.1.1) (ok t' ht).2.2.1 a he
        (fun j hj => (kept g X t' ht k j fun u hu x => (ok u hu).2.2.1 j (List.mem_append_right _ x) hj).trans (putAt_off fun m => (ok 0 n0).2.2.1 j (List.mem_append_left _ m) hj)) q
        (by rw [rk g' k' e near', rk g k _ fun _ _ => rfl]; exact r rfl)
      have both v hv := (near' v hv).symm.trans (all v hv)
      refine Prod.ext (Subtype.ext ((start g').2.symm.trans (.trans (List.map_congr_left fun v m => ?_) (start g).2)))
        ((put g' X t' ht k' hk').2.symm.trans (.trans (List.map_congr_left fun v m => both v (List.mem_append_right _ m)) (put g X t' ht k hk).2))
      have off u (hu : u < n) x := (ok u hu).1.1.2.2 v m v x rfl
      exact (kept g' X t' ht k' v off).symm.trans ((both v (List.mem_append_left _ m)).trans (kept g X t' ht k v off)))) _)
    have b := d.2 a'
    rw [sub_eq_zero.1 q]
    split_ifs at b ⊢ with z
    · have := free X _ _ a' a
      rw [show n - 1 = t' by omega] at this
      rwa [this]
    · exact b
end KL.Strand
