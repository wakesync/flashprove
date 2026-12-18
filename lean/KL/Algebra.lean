-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Algebra.lean. -/
import KL.Math
import KL.Sums
import KL.AlgebraRw
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
set_option linter.unnecessarySimpa false
variable {F : Type} [CommRing F] {σ σ' : Leaves F} {ρ ρ' : Coins F} {e e' : Env} {now : ℕ}
theorem mem_box {l shape : List ℕ} : l ∈ box shape ↔ In l shape := by
  induction shape generalizing l with
  | nil => simp [box]
  | cons n ns ih =>
    cases l with
    | nil => simp [box]
    | cons i l => simp [box, ih]
theorem box_nodup (shape : List ℕ) : (box shape).Nodup := by
  induction shape with
  | nil => simp [box]
  | cons n ns ih =>
    refine List.nodup_flatMap.2 ⟨fun i _ => ih.map fun _ _ h => List.tail_eq_of_cons_eq h, List.nodup_range.imp fun {i j} hij => ?_⟩
    simp only [onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact hij (List.head_eq_of_cons_eq h).symm
theorem rows_length {α : Type} (L : List α) (f : ℕ → α → List ℕ) (n : ℕ) : ((List.range n).flatMap fun i => L.map (f i)).length = n * L.length := by
  simp [List.length_flatMap]
theorem box_length (shape : List ℕ) : (box shape).length = volume shape := by
  induction shape with
  | nil => rfl
  | cons n ns ih => rw [box, rows_length, ih, volume_cons]
theorem flat_lt {l shape : List ℕ} (h : In l shape) : flat shape l < volume shape := by
  induction h with
  | nil => simp [flat]
  | @cons i n l ns hi _ ih => have := Nat.mul_le_mul_right (volume ns) hi; simp only [flat, volume_cons]; nlinarith
theorem box_flat {l shape : List ℕ} (h : In l shape) : (box shape)[flat shape l]? = some l := by
  induction h with
  | nil => rfl
  | @cons i n l ns hi h ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := flat_lt h
    rw [box, flat, add_assoc, List.range_add, List.flatMap_append, List.getElem?_append_right (by simp only [rows_length, box_length]; omega),
      rows_length, box_length, Nat.add_sub_cancel_left, List.range_succ_eq_map, List.map_cons, List.flatMap_cons,
      List.getElem?_append_left (by simpa [box_length] using this)]
    simp [ih]
theorem val_radix (e : Env) (vs : List Var) : (radix vs).val e = flat (tops vs) (vs.map e) := by
  induction vs <;> simp_all [flat, mul_comm]
theorem In.env (he : Ok e) (vs : List Var) : In (vs.map e) (tops vs) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons (he v) ih
/-- Every index of the shape is the value of distinct variables, the others as in e. -/
theorem In.exists_env {vs : List Var} (h : vs.Nodup) {l} (hl : In l (tops vs)) (he : Ok e) : ∃ e', Ok e' ∧ vs.map e' = l ∧ ∀ v ∉ vs, e' v = e v := by
  induction vs generalizing l with
  | nil => exact ⟨e, he, by simpa [eq_comm] using hl, fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain _ | ⟨hi, hl⟩ := hl
    obtain ⟨e', h1, rfl, h3⟩ := ih h.of_cons hl
    refine ⟨_, h1.update hi, ?_, fun u hu => ?_⟩
    · rw [List.map_cons, update_self, List.map_congr_left fun u hu => update_of_ne (ne_of_mem_of_not_mem hu (List.nodup_cons.1 h).1) _ _]
    · rw [update_of_ne fun x => hu (by simp [x]), h3 u fun x => hu (by simp [x])]
/-- A sum over variables is the sum over the box of their sizes. -/
theorem sumOver_box {R : Type} [AddCommMonoid R] {vs : List Var} (h : vs.Nodup) (f : List ℕ → R) (e : Env) :
    sumOver vs (fun e => f (vs.map e)) e = ((box (tops vs)).map f).sum := by
  induction vs generalizing f e with
  | nil => simp [box]
  | cons v vs ih =>
    have (i : ℕ) : sumOver vs (fun e => f ((v :: vs).map e)) (update e v i) = ((box (tops vs)).map fun l => f (i :: l)).sum := by
      rw [← ih h.of_cons _ (update e v i)]
      exact sumOver_ext _ _ fun e' he' => by simp [he' v (List.nodup_cons.1 h).1]
    simp only [sumOver, this, tops_cons, box]
    induction v.top + 1 with
    | zero => simp
    | succ n ih => simp [sum_range_succ, List.range_succ, ih, comp_def]
theorem Claim.holds_congr (c : Claim) (h : ∀ i ∈ ids c.terms, σ i = σ' i) : c.Holds σ ρ now ↔ c.Holds σ' ρ now := by
  have (e : Env) : (sumT σ e c.terms : Coins F → F) = sumT σ' e c.terms :=
    funext fun _ => sumT_congr _ h (fun _ _ => rfl) fun _ _ _ _ => rfl
  simp only [Holds, this]
theorem Claim.holds_reid (c : Claim) (r : ℕ → ℕ) : (c.reid r).Holds σ ρ now ↔ c.Holds (σ ∘ r) ρ now := by
  have (e : Env) : (sumT σ e (c.terms.map (Term.reid r)) : Coins F → F) = sumT (σ ∘ r) e c.terms := funext fun _ => sumT_reid _ _
  simp only [Holds, reid, this]
theorem Ext.draw {x} (h : Ext (now + 1) (drawAt ρ now x) ρ') : Ext now ρ ρ' := fun k hk => by
  rw [h k (by omega)]; simp [drawAt, hk.ne]
theorem Claim.holds_draw {c : Claim} (h : c.Holds σ ρ now) (x) : c.Holds σ (drawAt ρ now x) (now + 1) := fun e he r hr => h e he r hr.draw
/-- A claim on past coins holds if it holds at the coins as they are. -/
theorem Claim.holds_closed {c : Claim} (h : ∀ k ∈ names c.terms, k.1 < now ∨ k ∈ c.pending) :
    c.Holds σ ρ now ↔ ∀ e, Ok e → cube c.pending (sumT σ e c.terms) ρ = 0 :=
  ⟨fun H e he => H e he ρ (.refl _ _), fun H e he _ hr => (cube_sumT_congr _ _ (fun _ _ => rfl)
    (fun k hk hk' => hr k ((h k hk).resolve_right hk')) fun _ _ _ _ => rfl).trans (H e he)⟩
theorem bodyVal_congr {params pend body} (hc : closedIn now params pend body) (h1 : ∀ i ∈ ids body, σ i = σ' i) (h2 : Ext now ρ ρ') :
    bodyVal σ ρ params pend body = bodyVal σ' ρ' params pend body :=
  congrArg _ (funext fun _ => cube_sumT_congr _ _ h1 (fun k hk hk' => (h2 k ((hc.1 k hk).resolve_right hk')).symm) fun _ _ _ _ => rfl)
theorem bodyVal_env {params pend body} (hc : ∀ t ∈ body, t.free ⊆ params) (he : Ok e) :
    bodyVal σ ρ params pend body (params.map e) = cube pend (sumT σ e body) ρ := by
  rw [bodyVal, clip, if_pos (In.env he params)]
  exact cube_sumT_congr _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) fun t ht v hv => envAt_map e (hc t ht hv)
/-- A leaf that a body defines meets its definition. -/
theorem bodyVal_holds {id params pend body} (hc : closedIn now params pend body) (hp : pend.Nodup) (hi : id ∉ ids body) :
    Claim.Holds (update σ id (bodyVal σ ρ params pend body)) ρ now ⟨pend, ⟨1, [], leaf id params :: ones pend⟩ :: body.map Term.neg⟩ := by
  intro e he r hr
  rw [cube_cons, cube_leaf hp, cube_sumT_neg, update_self, bodyVal_env hc.2 he, Int.cast_one, one_mul, add_neg_eq_zero]
  exact cube_sumT_congr _ _ (fun i h => (update_of_ne (ne_of_mem_of_not_mem h hi) _ _).symm)
    (fun k hk hk' => (hr k ((hc.1 k hk).resolve_right hk')).symm) fun _ _ _ _ => rfl

/-! ## Steps -/

theorem raise_val {k b a} (hρ : ρ k 0 = if a.val e / 2 ^ b % 2 = 1 then 1 else 0) (fs : List Factor) :
    prodF σ ρ (fs.flatMap (raise k b a)) e = prodF σ ρ fs e := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, prodF_append, ih, prodF_cons]; congr 1
    unfold raise
    generalize f.2.getD 1 a = x
    split_ifs with h
    · simp only [h, List.map, prodF_cons, prodF_nil, Head.val_tie, Head.val_bit, hρ, pow_succ, ← Nat.div_div_eq_div_mul]
      split_ifs <;> first | omega | simp
    · simp
theorem start_val (t : Term) {k : Name} (hk : k ∉ t.fs.flatMap (·.1.names)) (how : Option (ℕ × Aff)) :
    (t.start k how).val σ (update ρ k fun _ => 0) e + (t.start k how).val σ (update ρ k fun _ => 1) e = t.val σ ρ e := by
  cases how with
  | none => simp [Term.start, t.val_update hk]
  | some p =>
    have same (x : F) (e : Env) : prodF σ (update ρ k fun _ => x) t.fs e = prodF σ ρ t.fs e :=
      prodF_coins _ fun _ hj => update_of_ne (ne_of_mem_of_not_mem hj hk) _ _
    simp only [Term.start, Term.val, ← mul_add, ← sumOver_add, prodF_cons]
    congr 2
    funext e
    by_cases hb : p.2.val e / 2 ^ p.1 % 2 = 1
    · rw [raise_val (ρ := update ρ k fun _ => 1) (by simp [hb])]; simp [hb, same]
    · rw [raise_val (ρ := update ρ k fun _ => 0) (by simp [hb])]; simp [hb, same]

/-- These steps keep the claim's value. -/
theorem Step.even_val {beside live : List Claim} {c c' : Claim} {x : Step} (h : x.apply now beside live c = some c') (hx : x.even)
    (hb : ∀ b ∈ beside, b.Holds σ ρ now) (he : Ok e) (hρ : Ext now ρ ρ') :
    cube c'.pending (sumT σ e c'.terms) ρ' = cube c.pending (sumT σ e c.terms) ρ' := by
  induction x generalizing c c' <;> simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h <;>
    simp only [even, Bool.false_eq_true] at hx
  case both a b iha ihb =>
    obtain ⟨⟨ha, hb'⟩, c₁, h₁, h₂⟩ := h
    exact (ihb h₂ hb').trans (iha h₁ ha)
  case start k how =>
    obtain ⟨⟨-, h1, h2⟩, rfl⟩ := h
    rw [cube_append]
    congr 1
    funext r
    simp only [cube]
    generalize c.terms = ts at h1 h2
    induction ts generalizing how with
    | nil => simp
    | cons t ts ih =>
      obtain _ | ⟨o, how⟩ := how
      · simp at h2
      · simp only [List.zipWith_cons_cons, sumT_cons]
        rw [← ih how (fun h' => h1 (List.mem_append_right _ h')) (by simpa using h2), ← start_val t (not_named h1 (by simp)) o]
        ring
  case pad k t =>
    obtain ⟨h1, rfl⟩ := h
    refine cube_congr _ _ fun r _ h2 => ?_
    obtain h | h := h2 k h1 <;> simp [h]
  case use hs ps n around =>
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, rfl⟩ := h
    have apart : ∀ t ∈ hs.terms.map (Term.inst ps n), ∀ v ∈ around.vars, v ∉ t.bound := fun t ht v hv hv' => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv'
      simpa [moved] using h4 _ hv
    rw [cube_app, show (hs.terms.map fun t => around.inside (t.inst ps n)) = (hs.terms.map (Term.inst ps n)).map around.inside by simp, add_eq_right]
    obtain ⟨h6, h7⟩ | ⟨h6, h7⟩ := h2
    · refine (cube_congr _ _ fun r hr _ => ?_).trans (cube_zero _ _)
      rw [sumT_inside _ _ apart, sumOver_eq_zero _ he fun e he _ => ?_, mul_zero]
      have := hb _ h1 _ (subBy_ok h3 he) r fun k hk => by rw [hr k fun h' => by have := h7 k h'; omega, hρ k hk]
      rw [h6] at this
      rw [sumT_inst _ h5]; exact mul_eq_zero_of_right _ this
    · rw [cube_inside _ _ _ apart fun k hk hk' => h7 k hk' hk, sumOver_eq_zero _ he fun e he _ => ?_, mul_zero]
      rw [show sumT σ e (hs.terms.map (Term.inst ps n)) = _ from funext fun _ => sumT_inst _ h5, ← h6]
      exact mul_eq_zero_of_right _ (hb _ h1 _ (subBy_ok h3 he) _ hρ)
  case rw j r =>
    obtain ⟨p, hp, t, ht, rfl⟩ := h
    congr 1
    funext r
    rw [sumT_perm (pull_perm hp), sumT_cons, sumT_append, Rw.sound ht he]
  case collect j j' =>
    obtain ⟨p, hp, q, hq, ⟨h1, h2⟩, rfl⟩ := h
    congr 1
    funext r
    rw [sumT_perm (pull_perm hp), sumT_cons, sumT_perm (pull_perm hq), sumT_cons, ← add_assoc, Term.val, Term.val, h1,
      show prodF σ r q.1.fs = prodF σ r p.1.fs from funext fun _ => prodF_perm (by simp [h2]), ← add_mul, ← Int.cast_add]
    split_ifs with h0
    · simp [h0]
    · simp [Term.val]

/-- The value of a claim whose terms went inside a term with none of its coins. -/
theorem inside_at {pend : List Name} {u : Term} {ts : List Term} (h : ∀ t ∈ ts, ∀ v ∈ u.vars, v ∉ t.bound) (hk : ∀ k ∈ names [u], k ∉ pend)
    (hc : Claim.Holds σ ρ now ⟨pend, ts.map u.inside⟩) (he : Ok e) {r : Coins F} (hr : Ext now ρ r) (same : ∀ k ∈ names ts, r k = ρ' k) :
    u.coef * sumOver u.bound (fun e => prodF σ r u.fs e * cube pend (sumT σ e ts) ρ') e = 0 := by
  have (e : Env) : cube pend (sumT σ e ts) ρ' = cube pend (sumT σ e ts) r :=
    cube_sumT_congr _ _ (fun _ _ => rfl) (fun k hk _ => (same k hk).symm) fun _ _ _ _ => rfl
  simp only [this, ← cube_inside _ _ _ h hk]
  exact hc e he r hr
theorem inside_holds {pend : List Name} {u : Term} {ts : List Term} (h : ∀ t ∈ ts, ∀ v ∈ u.vars, v ∉ t.bound) (hk : ∀ k ∈ names [u], k ∉ pend)
    (hc : Claim.Holds σ ρ now ⟨pend, ts⟩) : Claim.Holds σ ρ now ⟨pend, ts.map u.inside⟩ := fun e he r hr => by
  rw [cube_inside _ _ _ h hk, sumOver_eq_zero _ he fun e he _ => mul_eq_zero_of_right _ (hc e he r hr), mul_zero]

theorem bits_eq {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : ∀ b < n, x / 2 ^ b % 2 = y / 2 ^ b % 2) : x = y :=
  Nat.eq_of_testBit_eq fun b => by
    by_cases hb : b < n
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h b hb]
    · have := Nat.pow_le_pow_right (show 2 > 0 by omega) (not_lt.1 hb)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
theorem mem_point {ks : List Name} {v : Var} {f : Factor} : f ∈ (ks.mapIdx fun b k => ((.bit k b, [var v]) : Factor)) ↔
    ∃ b, ∃ h : b < ks.length, (.bit ks[b] b, [var v]) = f := List.mem_mapIdx
theorem point_vars {ks : List Name} {v u : Var} (h : u ∈ varsOf (ks.mapIdx fun b k => ((.bit k b, [var v]) : Factor))) : u = v := by
  obtain ⟨f, hf, a, ha, hu⟩ := mem_varsOf.1 h
  obtain ⟨b, hb, rfl⟩ := mem_point.1 hf
  obtain rfl : a = var v := by simpa using ha
  simpa using hu
theorem point_names {ks : List Name} {v : Var} {k c bs} (h : k ∈ names [⟨c, bs, ks.mapIdx fun b k => ((.bit k b, [var v]) : Factor)⟩]) : k ∈ ks := by
  obtain ⟨t, ht, f, hf, hk⟩ := mem_names.1 h
  obtain rfl := List.mem_singleton.1 ht
  obtain ⟨b, hb, rfl⟩ := mem_point.1 hf
  obtain rfl : k = ks[b] := by simpa [Head.names] using hk
  simp

/-- The sent coefficients with the weights of the sum at 0 and 1. -/
def ends (sent : List (ℕ × Term)) : List Term := sent.map fun p => ⟨(if p.1 = 0 then 2 else 1) * p.2.coef, p.2.bound, p.2.fs⟩
theorem names_ends (sent : List (ℕ × Term)) : names (ends sent) = names (sent.map Prod.snd) := by simp [names, ends, List.flatMap_map]
theorem sumT_round (k : Name) (sent : List (ℕ × Term)) : sumT σ e (roundTerms k sent) ρ =
    sumT σ e (sent.map fun q => q.2.times (coin k q.1) (-1)) ρ + ρ k 0 * sumT σ e (ends sent) ρ := by
  induction sent with
  | nil => simp [roundTerms, ends]
  | cons p sent ih =>
    simp only [roundTerms, ends, List.flatMap_cons, List.map_cons, sumT_append, sumT_cons, sumT_nil, Term.val_times] at ih ⊢
    rw [ih]; simp only [Term.val]; push_cast; ring
theorem sent_ends {k : Name} {sent : List (ℕ × Term)} (h : k ∉ names (sent.map Prod.snd)) :
    sumT σ e (sent.map fun q => q.2.times (coin k q.1) (-1)) (update ρ k fun _ => 0) +
      sumT σ e (sent.map fun q => q.2.times (coin k q.1) (-1)) (update ρ k fun _ => 1) = -sumT σ e (ends sent) ρ := by
  induction sent with
  | nil => simp [ends]
  | cons p sent ih =>
    have hp := not_named h (t := p.2) (by simp)
    have := ih fun h' => h (List.mem_append_right _ h')
    simp only [ends, List.map_cons, sumT_cons, Term.val_times, p.2.val_update hp, update_self] at this ⊢
    by_cases h0 : p.1 = 0
    · simp only [h0, if_true, Term.val]; push_cast; linear_combination this
    · simp only [h0, if_false, zero_pow h0, Term.val]; push_cast; linear_combination this

theorem times_inside (f : Factor) : Term.times f 1 = Term.inside ⟨1, [], [f]⟩ := rfl

theorem Step.sound_ring {beside live : List Claim} {c c' : Claim} {x : Step} (h : x.apply now beside live c = some c')
    (hb : ∀ b ∈ beside, b.Holds σ ρ now) (hl : ∀ u ∈ live, ∃ e, Ok e ∧ ∃ r, Ext now ρ r ∧ IsUnit (cube u.pending (sumT σ e u.terms) r)) (h' : c'.Holds σ ρ now) : c.Holds σ ρ now := by
  intro e he ρ' hρ
  by_cases hx : x.even
  · exact (Step.even_val h hx hb he hρ).symm.trans (h' e he ρ' hρ)
  cases x <;> simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq, even, not_true] at h hx
  case weigh vs k =>
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩ := h
    have := inside_at (ρ' := ρ') (by simpa [Term.vars] using h5) (by simpa [names, Head.names] using h2) h' he
      (hρ.update h1 fun j => if j = (radix vs).val e then 1 else 0) fun j hj => update_of_ne (ne_of_mem_of_not_mem hj h3) _ _
    rw [sumOver_single h4 he fun e' he' _ ⟨v, hv, hne⟩ => by
      simp [show (radix vs).val e' ≠ (radix vs).val e from fun x => hne (radix_inj he' he x v hv)]] at this
    simpa using this
  case point v ks =>
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
    let r : Coins F := fun k => if k ∈ ks then fun _ => if e v / 2 ^ ks.idxOf k % 2 = 1 then 1 else 0 else ρ' k
    have hr (b) (hb : b < ks.length) : r ks[b] 0 = if e v / 2 ^ b % 2 = 1 then 1 else 0 := by simp [r, h2.idxOf_getElem]
    have := inside_at (ρ' := ρ') (r := r) (u := ⟨1, [v], ks.mapIdx fun b k => (.bit k b, [var v])⟩) (fun t ht u hu => point_vars hu ▸ h4 t ht) (fun k hk => (h1 k (point_names hk)).2.1) h' he
      (fun k hk => by simp only [r]; rw [if_neg fun x => by have := (h1 k x).1; omega, hρ k hk]) fun k hk => if_neg fun x => (h1 k x).2.2 hk
    rw [sumOver_single (by simp) he fun e' he' _ hex => ?_, prodF, List.prod_eq_one fun y hy => ?_] at this
    · simpa using this
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
      obtain ⟨b, hb, rfl⟩ := mem_point.1 hf
      by_cases h : e v / 2 ^ b % 2 = 1 <;> simp [hr b hb, h]
    · obtain ⟨u, hu, hne⟩ := hex
      obtain rfl := List.mem_singleton.1 hu
      have := mt (bits_eq ((he' u).trans_lt h3) ((he u).trans_lt h3)) hne
      simp only [not_forall] at this
      obtain ⟨b, hb, hne⟩ := this
      refine mul_eq_zero_of_left (List.prod_eq_zero (List.mem_map.2 ⟨_, mem_point.2 ⟨b, hb, rfl⟩, ?_⟩)) _
      simp only [List.map, val_var, Head.val_bit, hr b hb]
      split_ifs <;> first | omega | simp
  case times k a =>
    obtain ⟨⟨⟨h1, h2, h3⟩, h5⟩, rfl⟩ := h
    have := inside_at (ρ' := ρ') (by cases a <;> simpa [Term.vars, coin] using h5) (by cases a <;> simpa [names, Head.names, coin] using h2)
      (times_inside _ ▸ h') he (hρ.update h1 fun _ => 1) fun j hj => update_of_ne (ne_of_mem_of_not_mem hj h3) _ _
    cases a <;> simpa using this
  case scale u =>
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
    obtain ⟨e0, he0, r0, hr0, hne⟩ := hl _ h1
    let e1 : Env := fun v => if v ∈ u.vars then e0 v else e v
    have := inside_at (e := e1) (fun t ht v hv x => h3 t ht v (by simp [hv]) (by simp [x])) (fun k hk => (h2 k hk).2) h'
      (fun v => by simp only [e1]; split_ifs; exacts [he0 v, he v]) hρ fun _ _ => rfl
    rw [sumOver_ext (g := fun x => cube c.pending (sumT σ e c.terms) ρ' * prodF σ ρ' u.fs x), sumOver_mul, mul_left_comm] at this
    · refine hne.mul_left_eq_zero.1 (Eq.trans (congrArg _ ?_) this)
      simp only [cube_nil, sumT_cons, sumT_nil, add_zero]
      exact (u.congr (fun _ _ => rfl) (fun k hk => by
        have := (h2 k (by simpa [names] using hk)).1; rw [hr0 k this, hρ k this]) fun v hv => (if_pos (Term.mem_free.1 hv).1).symm).trans (rfl : u.val σ ρ' e1 = _)
    · intro x hx
      rw [mul_comm]
      congr 1
      refine cube_sumT_congr _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) fun t ht v hv => ?_
      have hv := (Term.mem_free.1 hv).1
      rw [hx v fun y => h3 t ht v (by simp [y]) (by simp [hv])]
      exact if_neg fun y => h3 t ht v (by simp [y]) (by simp [hv])
  case round sent =>
    obtain ⟨_ | ⟨k, rest⟩, ts⟩ := c
    · simp at h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
    have both := congrArg₂ (· + ·) (holds_at h' h1 h2 he hρ fun _ => 0) (holds_at h' h1 h2 he hρ fun _ => 1)
    simp only [cube, cube_update _ _ _ _ h2, ← cube_add, add_zero] at both ⊢
    refine Eq.trans ?_ both
    congr 1
    funext r
    have := sent_ends (σ := σ) (e := e) (ρ := r) h3
    simp only [sumT_append, sumT_round, sumT_update (names_ends sent ▸ h3), update_self]
    linear_combination -this
theorem Step.sound {F : Type} [Field F] {σ : Leaves F} {ρ : Coins F} {beside live : List Claim} {c c' : Claim} {x : Step} (h : x.apply now beside live c = some c')
    (hb : ∀ b ∈ beside, b.Holds σ ρ now) (hl : ∀ u ∈ live, ¬ u.Holds σ ρ now) (h' : c'.Holds σ ρ now) : c.Holds σ ρ now :=
  Step.sound_ring h hb (fun u m => by simpa [Claim.Holds] using hl u m) h'

theorem merge_sound {k} {a b c : Claim} (h : merge now k a b = some c) : c.Holds σ ρ now ↔ a.Holds σ ρ now ∧ b.Holds σ ρ now := by
  simp only [merge, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨h0, ⟨h1, h2, h3⟩, h4⟩, rfl⟩ := h
  refine ⟨fun hc => ?_, fun ⟨ha, hb⟩ e he r hr => by rw [cube_app, ha e he r hr, ← h0, hb e he r hr, add_zero]⟩
  have ha : a.Holds σ ρ now := fun e he r hr => by
    rw [← holds_at hc h1 h2 he hr fun _ => 0]
    congr 1
    funext r
    rw [sumT_append, sumT_update h3, left_eq_add]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨f, hf, hk⟩ := h4 t ht
    refine mul_eq_zero_of_right _ (sumOver_eq_zero _ he fun e _ _ => List.prod_eq_zero (List.mem_map.2 ⟨f, hf, ?_⟩))
    rcases hk with hk | hk <;> simp [hk, Head.val]
  refine ⟨ha, fun e he r hr => ?_⟩
  have := hc e he r hr
  rwa [cube_app, ha e he r hr, zero_add, ← h0] at this
/-- All steps but a round keep the truth. -/
theorem Step.forward {beside live : List Claim} {c c' : Claim} {x : Step} (h : x.apply now beside live c = some c') (hx : ∀ sent, x ≠ .round sent)
    (hb : ∀ b ∈ beside, b.Holds σ ρ now) (hc : c.Holds σ ρ now) : c'.Holds σ ρ now := by
  have hround : ¬ ∃ sent, x = .round sent := fun ⟨s, h⟩ => hx s h
  clear hx
  by_cases hx : x.even
  · exact fun e he ρ' hρ => (Step.even_val h hx hb he hρ).trans (hc e he ρ' hρ)
  cases x <;> simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq, even, not_true] at h hx
  case weigh vs k =>
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩ := h
    exact inside_holds (by simpa [Term.vars] using h5) (by simpa [names, Head.names] using h2) hc
  case point v ks =>
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
    exact inside_holds (fun t ht u hu => point_vars hu ▸ h4 t ht) (fun k hk => (h1 k (point_names hk)).2.1) hc
  case times k a =>
    obtain ⟨⟨⟨h1, h2, h3⟩, h5⟩, rfl⟩ := h
    exact times_inside _ ▸ inside_holds (by cases a <;> simpa [Term.vars, coin] using h5) (by cases a <;> simpa [names, Head.names, coin] using h2) hc
  case scale u =>
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
    exact inside_holds (fun t ht v hv x => h3 t ht v (by simp [hv]) (by simp [x])) (fun k hk => (h2 k hk).2) hc
  case round sent => exact absurd ⟨_, rfl⟩ hround
/-- A round keeps it if the terms are the sent powers of the coin, plus a multiple of the coin. -/
theorem round_forward {k rest ts sent} {g : List Term} (hk : fresh now k ⟨rest, sent.map Prod.snd ++ g⟩) (hc : Claim.Holds σ ρ now ⟨k :: rest, ts⟩)
    (hg : Claim.Holds σ ρ now ⟨rest, ts ++ (sent.map fun q : ℕ × Term => q.2.times (coin k q.1) (-1)) ++ g.map (Term.times (coin k) (-1))⟩) :
    Claim.Holds σ ρ now ⟨rest, ts ++ roundTerms k sent⟩ := by
  intro e he r hr
  obtain ⟨h1, h2, h3⟩ := hk
  simp only [names_append, List.mem_append, not_or] at h2 h3
  have both := congrArg₂ (· + ·) (holds_at hg h1 h2 he hr fun _ => 0) (holds_at hg h1 h2 he hr fun _ => 1)
  have h4 := hc e he r hr
  simp only [cube, cube_update _ _ _ _ h2, ← cube_add, add_zero] at both h4
  have h5 : cube rest (fun a => sumT σ e (ends sent) a + sumT σ e g a) r = 0 := by
    rw [← sub_eq_zero.2 (h4.trans both.symm), sub_eq_add_neg, ← cube_neg, ← cube_add]
    congr 1
    funext a
    have := sent_ends (σ := σ) (e := e) (ρ := a) h3.1
    simp only [sumT_append, sumT_times, sumT_update h3.2, update_self]
    push_cast; linear_combination this
  have h6 := congrArg₂ (· + r k 0 * ·) (hg e he r hr) h5
  simp only [← cube_mul, ← cube_add, mul_zero, add_zero] at h6
  refine (cube_congr rest _ fun a ha _ => ?_).trans h6
  simp only [sumT_append, sumT_round, sumT_times, ha k h2]
  push_cast; ring
end KL
