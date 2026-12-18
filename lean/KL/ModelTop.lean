-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelTop.lean: a body's debts give those of its branch. -/
import KL.ModelVerdict
import KL.RaceScore
namespace KL.Ends.Model
open Finset Function Spec
variable {S : Model} {W : World}
theorem hold_append {a b : Rules} (h : (a ++ b).Hold W) : a.Hold W ∧ b.Hold W :=
  ⟨fun e k => ⟨fun q m => (h e k).1 q (List.mem_append_left _ m), fun q m => (h e k).2 q (List.mem_append_left _ m), fun q m => (h e k).3 q (List.mem_append_left _ m)⟩,
    fun e k => ⟨fun q m => (h e k).1 q (List.mem_append_right _ m), fun q m => (h e k).2 q (List.mem_append_right _ m), fun q m => (h e k).3 q (List.mem_append_right _ m)⟩⟩
theorem run_dvd (ok : S.ok) : 0 < S.run ∧ S.run * (S.lines / S.run) = S.lines := by
  have := ok.2.2.1.2.1
  refine ⟨?_, Nat.mul_div_cancel' ?_⟩ <;> unfold run <;> split_ifs
  exacts [by omega, by omega, ⟨S.owners * S.blocks, by unfold lines; ring⟩, dvd_mul_left ..]
theorem short (ok : S.ok) (D : Based S.onceData W) (H : S.once.Hold W) {v} (hv : v < S.lines) : (S.framed → 0 ≤ W.weights 0 "head/unused" [v] ∧ W.weights 0 "head/unused" [v] ≤ 1) ∧ S.Short W.weights v := by
  obtain ⟨n, n'⟩ := run_dvd ok
  obtain ⟨⟨c0, -⟩, -, ⟨b0, e0, -, -, -, d1⟩, -, ⟨-, -, -, m2, m3, -, -, p0, ⟨p1, p2⟩, full, cut, -⟩, -⟩ := ok
  have k := ok_zero.update (v := S.word) (i := v) (by simp; omega); have d0 : 0 < S.inputs := Nat.succ_pos _
  have b (f : S.framed) := (H _ k).within (⟨.weight, 0, "head/unused"⟩, [.on [S.word]], 0, 1) (by simp [once, f])
  have z (f : S.framed) := (H _ k).zero (unused (.num 0)) (by simp [once, f])
  have hd (c) (hc : c < S.inputs) : |W ⟨.weight, 0, "head/lines"⟩ [v, c]| ≤ 2 ^ 16 := by
    have := (H _ (k.update (v := S.input) (Nat.le_sub_one_of_lt hc))).within (⟨.weight, 0, "head/lines"⟩, [.on [S.word], .on [S.input]], S.head) (by simp [once]); simp at this; rw [abs_le]; omega
  have top := abs_le.1 (abs_sum_le fun c hc => abs_mul_le (hd c hc) (hd c hc)); have low := sum_nonneg (s := range S.inputs) fun c _ => mul_self_nonneg (W ⟨.weight, 0, "head/lines"⟩ [v, c])
  have gone (y : S.zeroed) (g : S.used ≤ v) : ∑ c ∈ range S.inputs, W ⟨.weight, 0, "head/lines"⟩ [v, c] * W ⟨.weight, 0, "head/lines"⟩ [v, c] = 0 := sum_eq_zero fun c hc => mul_eq_zero_of_left (by
    have q : v / S.run < S.lines / S.run := Nat.div_lt_of_lt_mul (hv.trans_eq n'.symm)
    have o := ((ok_zero.update (v := S.group) (Nat.le_sub_one_of_lt q)).update (v := S.member) (Nat.le_sub_one_of_lt (Nat.mod_lt v n))).update (v := S.input) (Nat.le_sub_one_of_lt (mem_range.1 hc))
    have d1 := D.data _ (.tail _ (.head _)) [v % S.run] (by simpa using Nat.le_sub_one_of_lt (Nat.mod_lt v n))
    have d2 := D.data _ (.tail _ (.tail _ (.head _))) [v / S.run] (by simpa using Nat.le_sub_one_of_lt q)
    have a := Nat.div_add_mod v S.run; have a' := Nat.div_add_mod S.used S.run
    refine eq_of_small (y := 0) ?_ (D.1 ..) (by simp)
    have d3 := D.data _ (.tail _ (.tail _ (.tail _ (.head _)))) [v % S.run] (by simpa using Nat.le_sub_one_of_lt (Nat.mod_lt v n))
    simp only at d1 d2 d3
    rcases (Nat.div_le_div_right (c := S.run) g).eq_or_lt with x | x
    · simpa [d1, x, Ix.val_on, size_eq n, a, show S.used % S.run ≤ v % S.run by rw [x] at a'; omega] using (H _ o).zero _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_ite_nil_right.2 ⟨⟨y, x ▸ q⟩, .head _⟩))))
    · simpa [d2, d3, x, Ix.val_on, size_eq n, a] using (H _ o).zero _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_ite_nil_right.2 ⟨⟨y, by omega⟩, .head _⟩))))) _
  by_cases G : S.gauged
  · refine ⟨fun f => by simpa [World.weights] using b f, fun f k => ?_, fun g => by simp only [World.weights, sq, gone (cut G) (g G)]; positivity⟩
    obtain rfl := k.resolve_right (by have := full (cut G) f; omega)
    exact eq_of_small (y := 0) (by simpa [World.weights] using z f) (D.1 ..) (by simp)
  obtain ⟨N, l, q⟩ : ∃ N : ℤ, (0 ≤ N ∧ N ≤ 2 ^ 70) ∧ (limbs "head/lines/limbs0" S.capLimbs [.on [S.word]]).val W (Function.update (fun _ => 0) S.word v) = N := by
    have l (i) (hi : i < S.capLimbs) := (H _ (k.update (v := limb S.capLimbs) (i := i) (Nat.le_sub_one_of_lt hi))).within (cell "head/lines/limbs0", [.on [limb S.capLimbs], .on [S.word]], 0, 127) (by simp [once, G])
    refine ⟨_, ?_, rfl⟩
    generalize S.capLimbs = n at l p2
    have l' (i) := l i; simp at l'
    have := l' 0; have := l' 1; have := l' 2; have := l' 3; have := l' 4; have := l' 5; have := l' 6; have := l' 7; have := l' 8
    interval_cases n <;> simp [limbs, List.range_succ] <;> omega
  have r := (H _ k).zero (S.lineRoom - limbs "head/lines/limbs0" S.capLimbs [.on [S.word]]) (by simp [once, G]); have u := D.data _ (.head _) [v] (by simp; omega)
  simp only at u
  rw [Ex.val_sub, q] at r
  simp [lineRoom, apply_ite (Ex.val W · _), u, size_eq d0] at r b z
  simp only [Short, World.weights, sq, G, Bool.false_eq_true, false_imp_iff, true_imp_iff]
  by_cases f : S.framed
  · have z := eq_of_small (y := 0) (by simpa using z f) (D.1 ..) (by simp)
    rcases (show W ⟨.weight, 0, "head/unused"⟩ [v] = 0 ∨ W ⟨.weight, 0, "head/unused"⟩ [v] = 1 by have := b f; omega) with x | x <;> by_cases y : S.zeroed <;> by_cases g : v < S.used <;>
      simp [f, x, y, g, u] at r full ⊢ <;> have := near_eq r <;> first | omega | exact ⟨by rintro (rfl | _) <;> omega, by omega⟩
  · by_cases y : S.zeroed <;> by_cases g : v < S.used <;> simp [f, y, g, u] at r gone ⊢ <;> have := near_eq r <;> omega
theorem format (ok : S.ok) (h : Based S.body.onceData W → S.body.once.Hold W → S.body.Format W.weights) (D : Based S.branch.onceData W) (H : (S.body.once ++ S.once).Hold W) : S.Format W.weights := by
  obtain ⟨H0, H⟩ := hold_append H
  have k0 {v} (hv : v < S.lines) := ok_zero.update (v := S.word) (i := v) (by simp; omega)
  refine ⟨h (based_append D).1 H0, fun v hv => ⟨short ok (based_append D).2 H hv, fun c hc => ?_, fun c hc => ?_⟩⟩
  all_goals obtain ⟨-, -, -, -, ⟨m0, m1, m2, -, -, m3, m4, -⟩, -⟩ := ok
  swap
  · refine and_assoc.1 ⟨?_, by unfold gain; split_ifs with g; exacts [(H _ ok_zero).within (⟨.weight, 0, "model/gain"⟩, [.on [limb 1]], 0, 127) (by simp [once, g]), by omega],
      by unfold cap; split_ifs with g; exacts [(H _ ok_zero).within (⟨.weight, 0, "model/capped"⟩, [.on [limb 1]], 0, 1) (by simp [once, g]), by omega]⟩
    simpa [World.weights] using (H _ ((k0 hv).update (v := S.input) (i := c) (by simp; omega))).within (⟨.weight, 0, "head/lines"⟩, [.on [S.word], .on [S.input]], S.head) (by simp [once])
  have k := (k0 hv).update (v := S.channel) (i := c) (by simp; omega)
  have a := D.1 ⟨.weight, 0, "embedding/lines"⟩ [v, c]; have := le_abs_self (W ⟨.weight, 0, "embedding/lines"⟩ [v, c]); have := neg_abs_le (W ⟨.weight, 0, "embedding/lines"⟩ [v, c])
  rw [prime_val] at a
  by_cases b : S.bytes
  · simp only [once, if_pos b, List.cons_append] at H
    have l0 (i) (hi : i ≤ 3) := (H _ (k.update (v := limb 4) hi)).within _ (.head _)
    have z0 := (H _ k).zero _ (.head _); have := m4 b
    simp [limbs, List.range_succ] at l0 z0
    have := l0 0; have := l0 1; have := l0 2; have := l0 3
    have := near_eq z0
    simp only [World.weights]; omega
  by_cases n : S.narrow
  · simp only [once, if_neg b, if_pos n, List.cons_append] at H
    simpa [World.weights] using (H _ k).within _ (.head _)
  · simp only [once, if_neg b, if_neg n, List.cons_append] at H
    have l0 (i) (hi : i ≤ 3) := (H _ (k.update (v := limb 4) hi)).within _ (.head _)
    have l1 (i) (hi : i ≤ 3) := (H _ (k.update (v := limb 4) hi)).within _ (.tail _ (.head _))
    have z0 := (H _ k).zero _ (.head _); have z1 := (H _ k).zero _ (.tail _ (.head _))
    simp [limbs, List.range_succ] at l0 l1 z0 z1
    have := l0 0; have := l0 1; have := l0 2; have := l0 3; have := l1 0; have := l1 1; have := l1 2; have := l1 3
    have := near_eq z0; have := near_eq z1
    simp only [World.weights]; omega
theorem names_add (a b : Ex) : (a + b).names = a.names ++ b.names := rfl
theorem names_mul (a b : Ex) : (a * b).names = a.names ++ b.names := rfl
theorem names_sub (a b : Ex) : (a - b).names = a.names ++ b.names := rfl
theorem names_num (n) : (no_index (OfNat.ofNat n) : Ex).names = [] := rfl
theorem names_form {T : Cell} {n f cs} (h : n ∈ (T.form f cs).names) : n = T.table := by
  induction cs generalizing f with
  | nil => cases h
  | cons c cs ih => simp [Cell.form, names_add, names_mul, Ex.names, Cell.plane] at h; exact h.elim id ih
theorem names_flat (a k i) : cell k i ∈ (S.flat a).names ↔ cell k i ∈ a.names := by unfold flat; split; exacts [List.mem_cons.trans (or_iff_right nofun), .rfl]
theorem names_bowed {a i} : cell "margins" i ∈ (S.bowed (S.turnBend i) a).names ↔ cell "margins" i ∈ a.names := by
  unfold bowed; split; swap; rfl
  simp [Bend.value, names_add, names_mul, Ex.names]; exact fun m => absurd (names_form m) (by simp)
theorem margins_one (ok : S.width ≤ 62 ∧ S.body.outName.key ≠ "margins") (j D F) : (S.margins j).One D F := fun W W' e _ _ _ _ same h h' k hk => by
  have h := lay_at.1 h; have h' := lay_at.1 h'
  rw [Ex.val_congr (W := W) _ _ fun n m => same n ?_] at h'
  · have := h.2.spell 0 S.width; have := h'.2.spell 0 S.width; have := two_pow_le ok.1
    have := near_eq (sub_sub_sub_cancel_right _ _ ((S.margin j).val W e) ▸ h'.1.sub h.1)
    exact h.2.inj h'.2 this k.zero_le (by rwa [zero_add])
  · have := ok.2
    have l : ∀ v, cell "margins" j ∉ (S.lost v).names := fun v => by unfold lost; split_ifs <;> simp [Ex.names, names_mul, names_num]
    simp only [margins, List.mem_singleton]; rintro rfl
    simp [margin, names_bowed, names_flat, picked, logit, Cell.number, names_add, names_mul, names_sub, names_num, Ex.names, l] at m
    rcases m with m | m | m | m | m | m <;> first | exact absurd (names_form m) (by simp) | exact this (m ▸ rfl)
theorem head_one (ok : S.width ≤ 62 ∧ S.headed) (j D F) : (S.headTab j).One D F := by
  have k := ok.2.1.1; simp only [List.mem_cons, not_or] at k
  unfold headTab; split_ifs with hot; · exact margins_one ⟨ok.1, k.1⟩ j D F
  refine fun W W' e _ _ _ _ same h h' => (depths_at.1 h).one (Ex.val_congr (W := W) _ _ (fun n m => same n ?_) ▸ depths_at.1 h') ⟨(ok.2.2 hot).2.2.2, ok.1⟩
  have l : ∀ v, cell "race/depths" j ∉ (S.lost v).names := fun v => by unfold lost; split_ifs <;> simp [Ex.names, names_mul, names_num]
  simp only [depths, List.mem_singleton]; rintro rfl
  simp [below, picked, logit, names_flat, Cell.number, names_add, names_mul, names_sub, Ex.names, l] at m
  exact m.elim (fun m => absurd (names_form m) (by simp)) fun m => k.2.1 (m ▸ rfl)
theorem heads_one (ok : S.width ≤ 62 ∧ S.headed) {t} (m : t ∈ S.headTabs) (D F) : t.One D F := by
  rcases List.mem_append.1 m with m | m; · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact head_one ok _ _ _
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 m).2
  intro W W' e _ _ _ _ same h h' k hk
  obtain ⟨x, a, b, u, -⟩ := (Bend.own_at.1 h).forced; obtain ⟨y, c, d, v, -⟩ := (Bend.own_at.1 h').forced
  rw [Ex.val_congr (W := W) _ _ fun n m => same n (by
    simp only [capTab, List.mem_singleton]; rintro rfl; simp [picked, names_mul, Ex.names] at m; exact ok.2.1.1 (by simp [← m]))] at c
  rw [abs_le] at b d
  exact (v k hk).trans (near_eq (sub_sub_sub_cancel_right x y _ ▸ a.sub c) ▸ (u k hk).symm)
open Classical in
theorem verdict_eq (ok : S.ok) (q : S.question ≠ 0) {verdict n : ℕ} (hv : verdict < 2 ^ S.flags) {f : ℕ → ℤ} {x} {P : ℕ → Prop} (z : prime ∣ ∑ b ∈ range S.flags, 2 ^ b * f b - x + (x - unveilOwn n verdict "verdict" []))
    (h : ∀ b < S.flags, f b = if P b then 1 else 0) : verdict = ∑ b ∈ range S.flags, if P b then 2 ^ b else 0 := by
  rw [sum_congr rfl fun b hb => congrArg (2 ^ b * ·) (h b (mem_range.1 hb))] at z
  have f : S.flags ≤ 96 := (ok.2.2.2.2.2.2 q).2.2.2.1.2.1.2.1
  have b : Bits (fun b => if P b then 1 else 0) S.flags := fun b _ => by by_cases k : P b <;> simp [k]
  have := b.spell 0 S.flags; have := two_pow_le f
  have hv : (verdict : ℤ) < 2 ^ S.flags := by exact_mod_cast hv
  have := near_eq (x := spell (fun b => if P b then 1 else 0) 0 S.flags) (y := verdict) (by simpa [spell, unveilOwn] using z) (by omega) (by omega)
  zify; simpa [spell] using this.symm
open Classical in
theorem Seat.unveil {n verdict W'} {P : ℕ → Prop} (A : Seat S W (n % S.cards) (n / S.cards)) (q : S.question ≠ 0) (hv : verdict < 2 ^ S.flags) (O' : Owns S.toTerms W' (unveilOwn n verdict)) (same : ∀ n, n.kind ≠ .own → W' n = W n)
    (D' : ∀ n l, 2 * |W' n l| < prime) (H' : S.unveilRule.Hold W') (h : ∀ b < S.flags, planes W (cell "safeguard/verdict") [n % S.cards, n / S.cards, 0, b] S.verdictBits = if P b then 1 else 0) :
    verdict = ∑ b ∈ range S.flags, if P b then 2 ^ b else 0 := by
  have ok := A.ok
  have z := (H' _ ok_zero).zero _ (.head _)
  simp only [ok.2.2.2.2.2.1.2.1, Bool.false_eq_true, if_false] at z
  have N (i) : W' ⟨.own, 0, "reveal"⟩ [i] = if i = S.cards * (n / S.cards) + n % S.cards then 1 else 0 :=
    eq_of_small (by simpa [unveilOwn, Nat.div_add_mod] using O' "reveal" (by simp [Terms.keys, q]) [i]) (D' ..) (by split_ifs <;> simp)
  have v := O' "verdict" (by simp [Terms.keys, q]) []
  have hc := A.card; have hs := A.slot
  let F (i k : ℕ) := ∑ b ∈ range S.flags, 2 ^ b * planes W (cell "safeguard/verdict") [i, k, 0, b] S.verdictBits - W' ⟨.own, 0, "verdict"⟩ []
  rw [Ex.val_sum, sum_one (v := S.card) (d := n % S.cards) (g := fun i => F i (n / S.cards)) (by simp; omega) fun i hi => ?_] at z
  · exact verdict_eq ok q hv (z.add v) h
  · refine sum_one (v := S.slot) (g := fun k => (if i = n % S.cards then 1 else 0) * F i k) (by simp; omega) fun k hk => ?_
    simp only at hi
    simp [Ix.val_on, N, size_eq hc, slot_iff hc (show i < S.cards by omega), F, List.map_map, comp_def, sum_map_range, planes, same (cell "safeguard/verdict") nofun, ite_and]; split_ifs <;> rfl
theorem forced (S : Model) (ok : S.ok) (h : S.body.ForcedOn S.toBatch S.Lined) (all : S.spans ≤ 32 ∨ 48 < S.spans) (lim : S.Limited := by exact fun z => absurd (ite_self _) z) : S.branch.Forced S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  have slot {W n} (hn : n < S.cards * S.slots) (D F) (H : S.rules.Hold W) : Slot S W (n % S.cards) (n / S.cards) :=
    .of (.of ok h lim D F (H.of_all (.head _)) (H.of_all (.tail _ (.head _))) (Nat.mod_lt _ ok.1.1) (Nat.div_lt_of_lt_mul hn)) H
  refine ⟨fun W => format ok (h.format W), fun t m => ?_, fun W n prompt reply hn V O D F H => ?_, fun W W' n prompt reply verdict hn hv V O O' same D D' F H H' => (right_cool V.2.2.1).2 fun q => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact fun W W' e k D D' F => h.one t m W W' e k (based_append D).1 (based_append D').1 F.1
    · exact heads_one ⟨ok.2.2.2.1.2.1, ok.2.2.2.2.2.1.1⟩ m _ _
  · have A := slot hn D F H
    obtain ⟨x, y, R⟩ := A.tokens
    exact ⟨V.more (le_min le_rfl (by have := ok.2.1; rw [Batch.longest_flat ok.2.2.2.2.2.1.2.1]; split_ifs <;> omega)), (A.client R V (by rwa [Nat.div_add_mod])).1⟩
  have A := slot hn D F H
  obtain ⟨x, y, R⟩ := A.tokens
  have E := (A.client R V (by rwa [Nat.div_add_mod])).2 q
  exact A.seat.unveil q hv O' same D'.1 (H'.of_all (by simp [q])) fun b => A.verdict R q V E
end KL.Ends.Model
