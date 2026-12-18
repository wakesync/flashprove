-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdSwitch.lean: a claim of E on parities holds in G bit by bit. -/
import KL.ThirdKit
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function Chain
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact} {log : Bool}
open Bin
/-- Bit i of word h, as an element of G. -/
noncomputable def bitG (h i : ℕ) (a : E) : Gf := if (a.co h).toNat.testBit i then 1 else 0
theorem ext_bits (a : E) : a = ∑ h ∈ range (extTop + 1), ∑ i ∈ range 64, y ^ h * x ^ i * if (a.co h).toNat.testBit i then 1 else 0 := by
  conv_lhs => rw [← words a]
  exact sum_congr rfl fun h _ => by rw [word_bits, mul_sum]; exact sum_congr rfl fun i _ => by ring
theorem bits_read {b : ℕ → ℕ → Bool} {a : E} (e : a = ∑ h ∈ range (extTop + 1), ∑ i ∈ range 64, y ^ h * x ^ i * if b h i then 1 else 0) {h i} (hh : h < extTop + 1) (hi : i < 64) : bitG h i a = if b h i then 1 else 0 := by
  have := Bin.apart (b := fun h i => (if (a.co h).toNat.testBit i then 1 else 0) - if b h i then 1 else 0) (fun h _ i _ => by split_ifs <;> simp [CharTwo.neg_eq])
    (by simp only [mul_sub, sum_sub_distrib]; rw [← ext_bits, ← e, sub_self]) h hh i hi
  unfold bitG; revert this; split_ifs <;> simp
variable {h i : ℕ} (hh : h < extTop + 1) (hi : i < 64)
include hh hi
theorem bitG_add (a b : E) : bitG h i (a + b) = bitG h i a + bitG h i b := by
  rw [bits_read (b := fun h i => xor ((a.co h).toNat.testBit i) ((b.co h).toNat.testBit i)) (by
    conv_lhs => rw [ext_bits a, ext_bits b]
    simp only [← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by congr 1; cases (a.co h).toNat.testBit i <;> cases (b.co h).toNat.testBit i <;> simp [CharTwo.add_self_eq_zero]) hh hi]
  unfold bitG; cases (a.co h).toNat.testBit i <;> cases (b.co h).toNat.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem bitG_zero : bitG h i 0 = 0 := by simpa using bits_read (b := fun _ _ => false) (a := 0) (by simp) hh hi
noncomputable def bitHom : E →+ Gf := ⟨⟨bitG h i, bitG_zero hh hi⟩, bitG_add hh hi⟩
theorem bitG_int (n : ℤ) (a : E) : bitG h i (n * a) = n * bitG h i a := by have := map_zsmul (bitHom hh hi) n a; simp only [zsmul_eq_mul] at this; exact this
theorem bitG_over (f : Env → E) : ∀ vs e, bitG h i (sumOver vs f e) = sumOver vs (fun e => bitG h i (f e)) e
  | [], _ => rfl
  | _ :: vs, _ => (map_sum (bitHom hh hi) _ _).trans (sum_congr rfl fun _ _ => bitG_over f vs _)
theorem bitG_word {a : ℕ} (ha : a < extTop + 1) (n : ℕ) : bitG h i (y ^ a * word n) = (if h = a then 1 else 0) * if n.testBit i then 1 else 0 := by
  rw [bits_read (b := fun h i => h = a && n.testBit i) (by
    rw [sum_eq_single_of_mem a (mem_range.2 ha) fun u _ g => by simp [g], word_bits, mul_sum]; exact sum_congr rfl fun i _ => by simp) hh hi]
  by_cases g : h = a <;> simp [g]
omit hh hi in
theorem parities_val {r r' e} : ∀ {fs}, parities fs → ∃ n : ℤ, prodF (view σ) r fs e = n ∧ prodF (viewG σ) r' fs e = n
  | [], _ => ⟨1, by simp⟩
  | (hd, as) :: fs, h => by
    simp only [parities, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨n, a, b⟩ := parities_val (r := r) (r' := r') (e := e) h.2
    rw [prodF_cons, prodF_cons, a, b]
    cases hd <;> simp only [decide_eq_true_eq, Bool.false_eq_true, false_and] at h
    · rename_i j
      exact ⟨(σ (j / 8) (as.map (Aff.val e))).valMinAbs * n, by simp only [Head.val_leaf, view, h.1, Int.cast_mul], by simp only [Head.val_leaf, viewG, h.1, Int.cast_mul]⟩
    · simp only [Head.val]; split_ifs; exacts [⟨n, by simp⟩, ⟨0, by simp⟩]
omit hh hi in
theorem switched_val {u v : Var} (hu : u.top ≤ extTop) (hv : v.top ≤ 63) {t t' : Term} (ht : t.switched u v = some t') (free : ∀ w ∈ [u, v], w ∉ t.bound) {e} (he : Ok e) (r r') :
    t'.val (viewG σ) r' e = bitG (e u) (e v) (t.val (view σ) r e) := by
  have hh : e u < extTop + 1 := by have := he u; omega
  have hi : e v < 64 := by have := he v; omega
  suffices t'.coef = t.coef ∧ t'.bound = t.bound ∧ ∀ e', Ok e' → e' u = e u → e' v = e v → prodF (viewG σ) r' t'.fs e' = bitG (e u) (e v) (prodF (view σ) r t.fs e') by
    rw [Term.val, Term.val, bitG_int hh hi, bitG_over hh hi, this.1, this.2.1]
    exact congrArg _ (sumOver_congr _ he fun e' he' off => this.2.2 e' he' (off _ (free _ (by simp))) (off _ (free _ (by simp))))
  unfold Term.switched at ht
  split at ht; rotate_right; · cases ht
  all_goals obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 ht; rename_i e1; refine ⟨rfl, rfl, fun e' he' a b => ?_⟩; rw [e1]
  · rename_i j as fs
    obtain ⟨n, x, z⟩ := parities_val (σ := σ) (r := r) (r' := r') (e := e') c.2
    obtain ⟨k, rfl⟩ : ∃ k, j = 8 * k + 2 := ⟨j / 8, by omega⟩
    simp only [prodF_cons, x, z, Head.val_leaf, List.map_cons, val_var, add_assoc, viewG_bit, view_ext, mul_comm _ (n : E), bitG_int hh hi, List.map_append, List.map_nil, a, b, Nat.reduceAdd]
    rw [mul_comm, Bin.ext, show bitG (e u) (e v) _ = _ from (map_sum (bitHom hh hi) _ _).trans (sum_congr rfl fun w m => bitG_word hh hi (mem_range.1 m) _)]
    simp [hh, -mul_ite]
  · rename_i w j as fs
    obtain ⟨n, x, z⟩ := parities_val (σ := σ) (r := r) (r' := r') (e := e') c.2.2
    obtain ⟨k, rfl⟩ : ∃ k, j = 8 * k + 1 := ⟨j / 8, by omega⟩
    have := w.val_le he'
    simp only [prodF_cons, x, z, Head.val_leaf, List.map_cons, val_var, add_assoc, viewG_bit, view_word, List.map_nil, a, b, Nat.reduceAdd, Head.val_power, view_y, Head.val_tie, pow_zero, Nat.div_one, ← mul_assoc]
    rw [mul_comm _ (n : E), bitG_int hh hi, bitG_word hh hi (by omega), mul_comm]
  · rename_i w w' fs
    obtain ⟨n, x, z⟩ := parities_val (σ := σ) (r := r) (r' := r') (e := e') c.2.2
    have := w.val_le he'; have := w'.val_le he'
    simp only [prodF_cons, x, z, List.map_cons, val_var, List.map_nil, a, b, Head.val_power, view_y, view_x, Head.val_tie, pow_zero, Nat.div_one, ← mul_assoc]
    rw [mul_comm _ (n : E), bitG_int hh hi, mul_comm, bits_read (b := fun h i => h = w.val e' && i = w'.val e') (by
      rw [sum_eq_single_of_mem (w.val e') (mem_range.2 (by omega)) fun u _ g => by simp [g], sum_eq_single_of_mem (w'.val e') (mem_range.2 (by omega)) fun u _ g => by simp [g]]; simp) hh hi]
    congr 1; split_ifs <;> simp_all
omit hh hi in
theorem switched_sound {back o u v} : Sound G σ ρ now ((Third.switch back o u v).apply facts log) := by
  intro _ _ h
  obtain ⟨ts, hs, h⟩ := Option.bind_eq_some_iff.1 h
  refine sound_when (fun ⟨pend, hu, hv, full, ne, free⟩ hn => ?_) _ _ h
  obtain ⟨given, n, _, us⟩ := o
  cases pend
  have key e (he : Ok e) r r' : sumT (viewG σ) e ts r' = bitG (e u) (e v) (sumT (view σ) e us r) := by
    have hh : e u < extTop + 1 := by have := he u; omega
    have hi : e v < 64 := by have := he v; omega
    have := mapM_some hs
    dsimp only at this free
    clear * - this free hu hv he hh hi
    induction this with
    | nil => exact (bitG_zero hh hi).symm
    | cons h _ ih => rw [sumT_cons, sumT_cons, bitG_add hh hi, ih fun t m => free t (.tail _ m), switched_val hu hv h (fun w m => (free _ (.head _) w m).1) he r]
  cases back
  · exact ⟨nofun, List.forall_mem_singleton.2 fun g e he r _ => by
      rw [cube_nil, key e he, show sumT _ _ _ _ = _ from hn.2 _ (.head _) g e he _ (.refl _ _), bitG_zero (by have := he u; omega) (by have := he v; omega)]⟩
  · refine ⟨nofun, List.forall_mem_singleton.2 fun g e he r _ => (ext_bits _).trans (sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_)⟩
    have ok : Ok (update (update e u a) v b) := (he.update (by have := mem_range.1 ha; have := full rfl; omega)).update (by have := mem_range.1 hb; have := full rfl; omega)
    have := (key _ ok r _).symm.trans (hn.2 _ (.head _) g _ ok _ (.refl _ _))
    rw [update_self, update_of_ne ne, update_self, sumT_congr (e' := e) _ (fun _ _ => rfl) (fun _ _ => rfl) fun t m w x => by
      have x := (Term.mem_free.1 x).1
      rw [update_of_ne (ne_of_mem_of_not_mem x (free t m v (by simp)).2), update_of_ne (ne_of_mem_of_not_mem x (free t m u (by simp)).2)]] at this
    unfold bitG at this
    rw [cube_nil, if_neg fun z => by simp [z] at this, mul_zero]
omit hh hi
theorem gApart_sound {ts u v} : Sound G σ ρ now ((Third.apart ts u v).apply facts log) := by
  refine sound_when fun ⟨top, top', free⟩ hn => ⟨nofun, List.forall_mem_singleton.2 (inG_holds.2 (on_zero.2 fun e he r => ?_))⟩
  have ne : u ≠ v := fun g => by rw [g] at top; omega
  have zero := on_zero.1 (inG_holds.1 (hn.2 _ (.head _))) e he r
  have last : sumT (viewG σ) e (ts.map fun t => Term.inside ⟨-1, [], [(.power 5, [num 127])]⟩ ⟨t.coef, t.bound, subAll (update (update var v (num 63)) u (num 1)) t.fs⟩) r = -Gf.T ^ 127 * sumT (viewG σ) (update (update e u 1) v 63) ts r := by
    rw [sumT, sumT, ← List.sum_map_mul_left, List.map_map]
    refine congrArg _ (List.map_congr_left fun t m => ?_)
    rw [comp_apply, Term.val_inside _ _ (by simp [Term.vars])]
    have : Term.val (viewG σ) r e ⟨t.coef, t.bound, subAll (update (update var v (num 63)) u (num 1)) t.fs⟩ = t.val (viewG σ) r (update (update e u 1) v 63) := by
      refine congrArg ((t.coef : Gf) * ·) ?_
      have out := (free t m).1
      generalize t.bound = bs at out
      clear * - out ne
      induction bs generalizing e with
      | nil =>
        simp only [sumOver_nil, prodF_sub]
        congr 1; funext w
        by_cases a : w = u
        · subst a; simp [ne]
        · by_cases b : w = v
          · subst b; simp [a]
          · simp [a, b]
      | cons b bs ih =>
        simp only [List.mem_cons, not_or] at out
        exact sum_congr rfl fun i _ => by rw [update_comm out.2.1, update_comm out.1.1]; exact ih _ ⟨out.1.2, out.2.2⟩
    simp [this, viewG_T]
  rw [sumT_append, last, sumT_inside _ _ (by simpa [Term.vars] using fun t m => (free t m).1)] at zero
  let B (a : Gf) := a = 0 ∨ a = 1
  have add {a b} : B a → B b → B (a + b) := by rintro (rfl | rfl) (rfl | rfl) <;> simp [B, CharTwo.add_self_eq_zero]
  have mul {a b} : B a → B b → B (a * b) := by rintro (rfl | rfl) (rfl | rfl) <;> simp [B]
  have int (n : ℤ) : B n := by
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp [B, CharTwo.two_eq_zero]
  have bits e : B (sumT (viewG σ) e ts r) := by
    clear * - free add mul int
    induction ts with
    | nil => exact .inl rfl
    | cons t ts ih =>
      rw [sumT_cons]
      refine add (mul (int _) ?_) (ih fun u m => free u (.tail _ m))
      have all := (free t (.head _)).2
      have one e : B (prodF (viewG σ) r t.fs e) := by
        generalize t.fs = fs at all
        induction fs with
        | nil => exact .inr rfl
        | cons f fs ih =>
          rw [List.all_cons, Bool.and_eq_true] at all
          rw [prodF_cons]; refine mul ?_ (ih all.2)
          obtain ⟨hd, as⟩ := f
          cases hd <;> simp only [decide_eq_true_eq, Bool.false_eq_true, false_and] at all
          · rcases all.1 with x | x <;> simp only [Head.val_leaf, viewG, x]
            exacts [int _, by split_ifs <;> simp [B]]
          · simp only [Head.val]; split_ifs <;> simp [B]
      generalize t.bound = bs
      clear ih
      induction bs generalizing e with
      | nil => exact one e
      | cons v bs ih => exact sum_induction _ B (fun _ _ => add) (.inl rfl) fun i _ => ih _
  have := Gf.apart (b := fun n => sumT (viewG σ) (update (update e u (n / 64)) v (n % 64)) ts r) (fun i _ => bits _) (by
    have all : ∑ n ∈ range (127 + 1), Gf.T ^ n * sumT (viewG σ) (update (update e u (n / 64)) v (n % 64)) ts r = sumOver [u, v] (fun e => prodF (viewG σ) r [(.power 5, [radix [u, v]])] e * sumT (viewG σ) e ts r) e := by
      rw [show 127 + 1 = 2 * 64 from rfl, sum_range_mul, sumOver_cons, top]
      refine sum_congr rfl fun a _ => ?_
      rw [sumOver_cons, top']
      refine sum_congr rfl fun b hb => ?_
      have := mem_range.1 hb
      rw [show (64 * a + b) / 64 = a by omega, show (64 * a + b) % 64 = b by omega]; simp [viewG_T, top', ne]
    rw [sum_range_succ] at all
    rw [← all] at zero
    simpa using zero)
  have times : sumT (viewG σ) e (ts.map (Term.times (.tie 0, [radix [u, v], num 127]) (-1))) r = -(if 64 * e u + e v = 127 then 1 else 0) * sumT (viewG σ) e ts r := by
    rw [sumT, sumT, ← List.sum_map_mul_left, List.map_map]
    exact congrArg _ (List.map_congr_left fun t m => by rw [comp_apply, Term.val_times' _ _ _ (by simpa using (free t m).1)]; simp [top', -mul_ite, -ite_mul])
  rw [sumT_append, times]
  split_ifs with g; · simp
  have a := he u; have b := he v
  simpa [show (64 * e u + e v) / 64 = e u by omega, show (64 * e u + e v) % 64 = e v by omega] using this (64 * e u + e v) (by omega)
theorem powersAlike_sound {ext a b as bs n} : Sound G σ ρ now ((Third.powersAlike ext a b as bs n).apply facts log) := by
  have key {F : Type} [CommRing F] {τ : Leaves F} (h : Claim.On τ 0 (equal (.leaf a, as) [one (.leaf b, bs)])) : Claim.On τ 0 (equal (.power a, n :: as) [one (.power b, n :: bs)]) :=
    on_equal.2 fun e he r => by have := on_equal.1 h e he r; simp at this ⊢; rw [this]
  refine sound_some fun hn => ⟨nofun, List.forall_mem_singleton.2 ?_⟩
  have := hn.2 _ (.head _)
  cases ext
  · cases log <;> exact fun _ => key (this nofun)
  · exact fun _ => key (this nofun)
theorem topBit_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {id g as} : Sound G σ ρ now ((Third.topBit id g as).apply facts log) := by
  refine sound_when fun ⟨h, kind, _⟩ _ => ⟨nofun, List.forall_mem_singleton.2 (inG_holds.2 (holds_zero.2 fun e he => ?_))⟩
  have key (shape) (a : List ℕ → Gf) (l) : (storeG (p := p) shape a (l ++ [1])).val.testBit 63 = false := by
    have := Big.low (p := p); have := (a l).toNat_lt
    rw [storeG, clip]; split; swap; · simp
    rw [List.dropLast_concat, List.getLastD_concat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact Nat.testBit_lt_two_pow (by omega)
  simp only [List.map_cons, val_num, List.map_append, List.map_nil, viewG_bit, show σ id = _ from hf _ h]
  cases g <;> try cases kind
  all_goals simp [Ghost.val, key]
theorem alikeWords_sound {a b as bs h} : Sound G σ ρ now ((Third.alikeWords a b as bs h).apply facts log) := by
  refine sound_when fun ⟨top, free⟩ hn => ⟨nofun, List.forall_mem_singleton.2 fun _ => ?_⟩
  have key e (he : Ok e) : pairOf (σ a) (as.map (Aff.val e)) = pairOf (σ b) (bs.map (Aff.val e)) := by
    have at' j (hj : j ≤ 1) : (σ a (as.map (Aff.val e) ++ [j])).val % 2 ^ 64 = (σ b (bs.map (Aff.val e) ++ [j])).val % 2 ^ 64 := by
      have := on_equal.1 (sure_holds.1 (hn.2 _ (.head _))) _ (he.update (v := h) (i := j) (top ▸ hj)) 0
      simp [view_word, List.map_congr_left (f := Aff.val _) fun x m => Aff.val_update x (free x (List.mem_append_left _ m)) j, List.map_congr_left (f := Aff.val _) fun x m => Aff.val_update x (free x (List.mem_append_right _ m)) j] at this
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < 64; swap; · simp [hi]
      have x := congrArg (fun w => bitG 0 i (y ^ 0 * w)) this
      simp only [bitG_word (by decide : 0 < extTop + 1) hi (by decide : 0 < extTop + 1)] at x
      revert x; split_ifs <;> simp_all
    have a0 := at' 0 (by omega); have a1 := at' 1 le_rfl
    unfold pairOf Gf.ofWords; congr 1; omega
  cases log <;> exact holds_equal.2 fun e he r _ => by simp [viewG_pair, viewL_log, key e he]
end KL.RulesKit
