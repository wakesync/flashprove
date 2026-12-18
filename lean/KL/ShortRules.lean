-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortRules.lean: the draw by bytes as luck, and the rules on short coins. -/
import KL.ShortSieve
import KL.ShortDraw
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
theorem bytes_val {n m b : ℕ} {packed} (h0 : 0 < m) (hb : b < n) (x) (v) : (Made.bytes n m packed).val gen x [b, v] = if v = digitAt packed (byteOf x) b % m then 1 else 0 := hot_val hb (Nat.mod_lt _ h0) _ v rfl
theorem bytes_oneHot {n m count : ℕ} {packed} (h : (Made.bytes n m packed).fits count) (x) : oneHotF ((Made.bytes n m packed).val gen x) n m :=
  fun _ hs => ⟨_, Nat.mod_lt _ (of_decide_eq_true h).1, bytes_val gen (of_decide_eq_true h).1 hs x⟩
theorem lot_val {d : Lot} (ok : d.ok) {r} (hr : r < d.rows) (x) (i) : (Made.lot d).val gen x [r, i] = if i = d.place (digitAt d.packed (byteOf x)) r then 1 else 0 := hot_val hr (Lot.place_lt _ ok hr) _ i rfl
theorem lot_oneHot {d : Lot} {count} (h : (Made.lot d).fits count) (x) : oneHotF ((Made.lot d).val gen x) d.rows d.places := fun _ hs => ⟨_, Lot.place_lt _ h hs, lot_val gen h hs x⟩
theorem Lot.byte_lt {d : Lot} (ok : d.ok) {s c k i} (hs : s < d.S) (hc : c < d.J1 * d.J2) (hk : k < d.j) (hi : d.g * i < d.A) : d.byte s c k i < d.j * d.Q * d.S :=
  pair_lt (pair_lt hk (number_lt ok hc hi)) hs
theorem Lot.drawn_mod {d : Lot} {m} (h : d.g ∣ m) (i v) : d.drawn i (v % m) = d.drawn i v := by rw [drawn, drawn, Nat.mod_mod_of_dvd _ h]
theorem Lots.bound {made : List (ℕ × ℕ × Made)} {c : Lots} {σ₀ : Leaves (ZMod p)} {σ : Raw → Leaves (ZMod p)} (hσ : ∀ raw i q, made.lookup i = some q → σ raw i = q.2.val gen (raw q.1))
    (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) (old : ∀ raw, ∀ i ∈ [c.a, c.b], σ raw i = σ₀ i) (h : c.fits made) :
    Pr counts (fun raw => ¬ c.Says (σ raw)) ≤ up c.err := by
  classical
  obtain ⟨a, ok, cover⟩ := of_decide_eq_true h
  obtain ⟨⟨lab, m⟩, a, b⟩ := (Option.any_eq_true _ _).1 a
  obtain rfl : m = _ := of_decide_eq_true b
  obtain ⟨g, gm, m0, room, ok⟩ := of_decide_eq_true ok
  simp only [Says, old _ c.a (.head _), old _ c.b (.tail _ (.head _)), hσ _ _ _ a, Classical.not_imp]
  refine Pr_unless fun far => (Pr_mono fun raw h d hd s hs u hu => ⟨fun k hk i hi x => ?_, fun t a b x => ?_⟩).trans
    (Lot.catches g (of_decide_eq_true (fit _ _ a)).2 (fun d hd => ⟨(ok d hd).1, (ok d hd).2.1⟩) cover room _ (filter_subset _ _) (far_places far))
  · obtain ⟨v, one, same⟩ := (h d hd s hs u hu).1 k hk i hi
    obtain ⟨o, e, ej, -⟩ := ok d hd
    simp only [List.cons.injEq, and_true] at e
    rw [bytes_val gen m0 ((Lot.byte_lt o (e.1 ▸ hs) hu (ej ▸ hk) (e.2.1 ▸ hi)).trans_le (by rwa [ej, e.1, e.2.2]))] at one
    obtain rfl : v = _ := by_contra fun z => zero_ne_one ((if_neg z).symm.trans one)
    obtain ⟨l, hl, ne⟩ := (mem_filter.1 x).2
    exact ne (Lot.drawn_mod (e.2.1 ▸ gm) i _ ▸ same l hl)
  · obtain ⟨l, hl, ne⟩ := (mem_filter.1 x).2
    exact ne ((h d hd s hs u hu).2 t a b l hl)
namespace RulesKit
variable {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}
theorem bySieve_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {c Z zs} : Sound G σ ρ now ((Rule.bySieve c Z zs).apply book facts) :=
  sound_when fun h => by
    simp only [Props.Holds, List.forall_mem_map]
    props
    refine fun hz hw => hf _ h fun e he => ?_
    have := hw _ (In.env he zs)
    rwa [holds_leaf hz he, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [Sieve.names_terms]) fun _ _ _ _ => rfl] at this
theorem byPowers_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {D x h vs} : Sound G σ ρ now ((Rule.byPowers D x h vs).apply book facts) :=
  sound_when fun ⟨h1, hn⟩ => by
    props
    refine fun hc => holds_zero.2 fun e he => ?_
    simpa using hf _ h1 (all_env hn.of_cons fun e he => by simpa [val_bound, map_update (List.nodup_cons.1 hn).1] using hc e he ρ (.refl _ _)) _ (he.lt h) _ (In.env he vs)
theorem byLots_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {c all rows} : Sound G σ ρ now ((Rule.byLots c all rows).apply book facts) :=
  sound_when fun ⟨h1, ok, parts, shape, each⟩ => by
    simp only [Props.Holds, List.forall_mem_flatMap]
    props
    refine fun hc => hf _ h1 (parts ▸ List.forall_mem_map.2 fun x hx s hs u hu => ?_)
    obtain ⟨-, gm, m0, room, ok⟩ := of_decide_eq_true ok
    obtain ⟨o, e, ej, ep⟩ := ok _ (parts ▸ List.mem_map_of_mem hx)
    obtain ⟨fit, toss⟩ := each x hx
    obtain ⟨hn, top, wide⟩ := of_decide_eq_true fit
    replace hc := List.forall_mem_append.1 (hc x hx)
    obtain ⟨d, M, r, s', j1, a, j2, h⟩ := x
    simp only [List.cons.injEq, and_true] at e top toss wide hu hc o ej hn ⊢
    rw [← e.1] at hs room; rw [← e.2.1] at gm ⊢; rw [← ej, ← e.2.2] at room; rw [← ej, ← shape]
    have u1 := Nat.div_lt_of_lt_mul (hu.trans_eq (mul_comm ..))
    have u2 := Nat.mod_lt u (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu))
    rw [← Nat.div_add_mod' u d.J2] at hu ⊢
    generalize u / d.J2 = y, u % d.J2 = z at *
    have env {R H A l} (hR : R ≤ r.top) (hH : H ≤ h.top) (hA : A ≤ a.top) (hl : In l (tops rows)) := In.exists_env (l := [R, H, s, y, A, z] ++ l) hn
      (.cons hR (.cons hH (.cons (by omega) (.cons (by omega) (.cons hA (.cons (by omega) hl)))))) ok_zero
    simp only [List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at env
    refine ⟨fun k hk i hi => ?_, fun t lt le l hl => ?_⟩
    · obtain ⟨x, hM, hD⟩ := hf _ (toss.resolve_left (by omega))
      refine ⟨digitAt d.packed (byteOf x) (d.byte s (y * d.J2 + z) k i) % c.m, by rw [hD, ← ep, bytes_val _ m0 ((Lot.byte_lt o hs hu hk hi).trans_le room), if_pos rfl], fun l hl => ?_⟩
      rw [Lot.drawn_mod gm]
      have ig := (Lot.lt_groups o).2 hi
      have row : _ < d.rows := Lot.pair_lt (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt hs u1) u2) hk) ig
      have at' := Lot.place_at (digitAt d.packed (byteOf x)) (s := s) u1 u2 hk ig
      have lt := Lot.drawn_lt o hi (digitAt d.packed (byteOf x) (d.byte s (y * d.J2 + z) k i))
      generalize d.drawn i _ = A, _ * d.groups + i = R at *
      obtain ⟨e, he, ⟨rfl, -, rfl, rfl, rfl, rfl, rfl⟩, -⟩ := env (R := R) (A := A) (by omega) zero_le (by omega) hl
      have place : d.place (digitAt d.packed (byteOf x)) (e r) = (radix [s', j1, a, j2]).val e := by
        simp only [at', val_radix_cons, val_radix_nil, tops_cons, tops_nil, volume_cons, volume_nil, top.2.1, top.2.2.1, show a.top + 1 = d.A by omega]; ring
      have one (f : Factor) : sumOver [s', j1, a, j2] (prodF σ ρ [(.leaf M, [var r, radix [s', j1, a, j2]]), f]) e = prodF σ ρ [f] e := by
        have v u : prodF σ ρ [(.leaf M, [var r, radix [s', j1, a, j2]]), f] u = σ M [u r, (radix [s', j1, a, j2]).val u] * prodF σ ρ [f] u := by rw [prodF_cons]; simp only [List.map, val_var, Head.val_leaf]
        rw [sumOver_single (hn.sublist (by simp)) he fun u hu near ⟨v', m, ne⟩ => by
          rw [v, near r (by simp only [List.cons_append, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at hn ⊢; tauto), hM, lot_val _ o row, place, if_neg fun q => ne (radix_inj hu he q v' m), zero_mul],
          v, hM, lot_val _ o row, place, if_pos rfl, one_mul]
      have := hc.1 _ (by rw [if_neg (by omega)]; exact .head _) e he ρ (.refl _ _)
      simp only [cube_nil, sumT_cons, sumT_nil, Term.val, one] at this
      rw [show d.column _ _ _ = d.q0 * d.g + (d.Q * d.g * e s' + (d.J2 * d.w * d.g * e j1 + (d.w * d.g * e j2 + e a))) by rw [Lot.column]; ring]
      simpa [Aff.val, add_neg_eq_zero] using this
    · obtain ⟨t, rfl⟩ := exists_add_of_le le
      obtain ⟨e, he, ⟨-, rfl, rfl, rfl, -, rfl, rfl⟩, -⟩ := env (H := t) zero_le (by omega) zero_le hl
      rw [show d.column _ _ _ = d.q0 * d.g + d.A + (d.Q * d.g * e s' + (d.J2 * d.w * d.g * e j1 + (d.w * d.g * e j2 + e h))) by rw [Lot.column]; ring]
      have := hc.2 _ (by rw [if_neg (by omega)]; exact .head _)
      simpa [Aff.val] using holds_equal.1 this e he ρ (.refl _ _)
theorem sum_digits {H g v : ℕ} (hv : v < H * g) (f : ℕ → ZMod p) : ∑ h ∈ range H, ∑ w ∈ range g, f w * (if g * h + w = v then 1 else 0) = f (v % g) := by
  rw [← sum_hot hv (fun _ => rfl) fun x => f (x % g), sum_range_mul]
  exact sum_congr rfl fun h _ => sum_congr rfl fun w hw => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hw), mul_comm]
theorem lotIs_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {d M D n m s j1 j2 k s' j1' a j2' h w t o i} : Sound G σ ρ now ((Rule.lotIs d M D n m s j1 j2 k s' j1' a j2' h w t o i).apply book facts) :=
  sound_when fun ⟨h1, sized⟩ => by
    props
    obtain ⟨x, hM, hD⟩ := hf _ h1
    obtain ⟨ok, room, top, rfl, wide, hn, free, low, high⟩ := of_decide_eq_true sized
    refine holds_equal.2 fun e he ρ _ => ?_
    simp only [List.map, List.cons.injEq, and_true, List.forall_mem_append, List.mem_cons, List.nodup_cons, not_or, forall_eq_or_imp] at top free hn
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := top
    have size : min d.g (d.A - d.g * i.val e) = o.top + 1 := by
      have := Nat.mul_le_mul_left d.g (i.c_le e); have := Nat.mul_le_mul_left d.g (i.val_le he); omega
    have hi : d.g * i.val e < d.A := by omega
    have ig := (Lot.lt_groups ok).2 hi
    have b1 := t1 ▸ he.lt s; have b2 := t2 ▸ he.lt j1; have b3 := t3 ▸ he.lt j2; have b4 := t4 ▸ he.lt k
    have g0 : 0 < d.g := by omega
    have val := bytes_val (packed := d.packed) G.gen (Nat.mul_pos (Nat.succ_pos h.top) g0) ((Lot.byte_lt ok b1 (Lot.pair_lt b2 b3) b4 hi).trans_le room) x
    let C (y : ℕ) : ZMod p := if e s = e s' ∧ e j1 = e j1' ∧ e j2 = e j2' ∧ e a = d.g * i.val e + y then 1 else 0
    refine Eq.trans (b := C (digitAt d.packed (byteOf x) (d.byte (e s) (e j1 * d.J2 + e j2) (e k) (i.val e)) % ((h.top + 1) * d.g) % d.g % (o.top + 1))) ?_ ?_
    · simp only [List.map, Head.val_leaf, hM]
      rw [show Aff.val e (Aff.add _ i) = (((e s * d.J1 + e j1) * d.J2 + e j2) * d.j + e k) * d.groups + i.val e by simp [t2, t3, t4]; ring,
        lot_val _ ok (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt b1 b2) b3) b4) ig), Lot.place_at _ b2 b3 b4 ig, ← size, ← Lot.drawn_mod (Nat.dvd_mul_left _ (h.top + 1)),
        show (radix _).val e = d.J2 * (d.A * (d.J1 * e s' + e j1') + e a) + e j2' by simp [t5, t6, t7]; ring, mul_comm _ d.J2, mul_comm _ d.A, mul_comm (e s)]
      refine if_congr ?_ rfl rfl
      rw [digit_eq (t7 ▸ he.lt j2') b3, digit_eq (t6 ▸ he.lt a) (Lot.drawn_lt ok hi _), digit_eq (t5 ▸ he.lt j1') b2, Lot.drawn]
      exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a.symm, b.symm, d.symm, c⟩, fun ⟨a, b, d, c⟩ => ⟨⟨⟨a.symm, b.symm⟩, c⟩, d.symm⟩⟩
    · rw [← sum_digits (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos h.top) g0)) fun w => C (w % (o.top + 1))]
      simp only [sumT_cons, sumT_nil, Term.val, sumOver, add_zero, Int.cast_one, one_mul, t8]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z hz => ?_
      rw [← sum_digits ((mem_range.1 hz).trans_le wide) C, ← val, ← hD]
      simp only [sum_mul]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      have iv : i.val (update (update (update (update e h y) w z) t u) o v) = i.val e := i.congr fun q m => by simp [free.2 q m]
      rw [show d.byte _ _ _ _ = d.q0 * d.S + (d.Q * d.S * e k + (d.J2 * d.w * d.S * e j1 + (d.w * d.S * e j2 + e s))) + d.S * i.val e by rw [Lot.byte]; ring]
      simp only [prodF_cons, List.map, Aff.val_add, Aff.val_scale, iv]
      simp [Aff.val, var, radix, num, free, hn, t8, C, ite_and, eq_comm (a := z)]
      split_ifs <;> rfl
theorem closeAlong_sound {c a b ps x rows ts} : Sound G σ ρ now ((Rule.closeAlong c a b ps x rows ts).apply book facts) :=
  sound_when fun ⟨h1, h2, down, sub, all, h3⟩ => by
    classical
    props
    intro ha hb ⟨B, hB, same⟩
    refine ⟨B.image fun y => if h : ∃ e, Ok e ∧ x.val e = y then (radix ps).val h.choose else 0, card_image_le.trans hB, fun i hi out l hl => ?_⟩
    obtain ⟨k, hk, rfl⟩ := flat_onto hi
    obtain ⟨e, he, q, -⟩ := In.exists_env (l := k ++ l) h1 (by rw [tops, List.map_append]; exact List.rel_append hk hl) ok_zero
    rw [List.map_append] at q
    obtain ⟨rfl, rfl⟩ := List.append_inj q (by simpa [tops] using hk.length_eq.symm)
    rw [← val_radix] at out ⊢
    have ha := holds_equal.1 ha e he ρ (.refl _ _)
    have hb := holds_equal.1 hb e he ρ (.refl _ _)
    simp only [List.map_cons, map_val_var, Head.val_leaf] at ha hb
    rw [ha, hb]
    simp only [sumT, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (sumOver_congr _ he fun e' he' h => ?_))
    simp only [Term.times, prodF_cons, List.map_cons, Head.val_leaf, x.congr fun v m => h v ((h3 t ht).1 v (sub m))]
    rw [same _ ((x.val_le he).trans_lt h2) (fun m => out (mem_image.2 ⟨_, m, ?_⟩)) _ (inShape_val (h3 t ht).2 he')]
    have ex : ∃ u, Ok u ∧ x.val u = x.val e := ⟨e, he, rfl⟩
    have := descends_eq (c := x.c) ex.choose_spec.1 he down (by simpa [strided, List.flatMap_map] using ex.choose_spec.2)
    rw [dif_pos ex]
    refine Aff.congr _ fun v m => (all v (vars_radix ps ▸ m)).elim (Tap.top_eq ex.choose_spec.1 he) fun m => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exact this _ (List.mem_map_of_mem hy)
theorem sumOver_nat (t : Env → ℕ) {c : ℕ} : ∀ (vs : List Var) (e : Env), Ok e → ((sumOver vs t e : ℕ) : ZMod p) = sumOver vs (fun e => (t e : ZMod p)) e ∧ t e ≤ sumOver vs t e ∧
    ((∀ u, Ok u → (∀ v ∉ vs, u v = e v) → t u ≤ c) → sumOver vs t e ≤ volume (tops vs) * c)
  | [], e, he => ⟨rfl, le_rfl, fun h => by simpa using h e he fun _ _ => rfl⟩
  | v :: vs, e, he => by
    have ih i (hi : i ∈ range (v.top + 1)) := sumOver_nat t (c := c) vs _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))
    refine ⟨by rw [sumOver, Nat.cast_sum]; exact sum_congr rfl fun i hi => (ih i hi).1, ?_, fun h => ?_⟩
    · refine le_trans ?_ (single_le_sum (f := fun i => sumOver vs t (update e v i)) (fun _ _ => zero_le) (mem_range.2 (he.lt v)))
      simpa using (ih _ (mem_range.2 (he.lt v))).2.1
    · refine (sum_le_card_nsmul _ _ _ fun i hi => (ih i hi).2.2 fun u hu q => h u hu fun w m => ?_).trans_eq (by simp [mul_assoc])
      rw [List.mem_cons, not_or] at m
      rw [q w m.2, update_of_ne m.1]
theorem bitsBySum_sound {X r q rows summed e R} : Sound G σ ρ now ((Rule.bitsBySum X r q rows summed e R).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    intro hr ha ⟨B, hB, same⟩ hX
    have key u (he : Ok u) : ∃ t : ℕ, sumT σ u (bitTerms X (q :: rows)) ρ = t ∧ t ≤ if u q ∈ B then R * R + R else 0 := by
      rw [show sumT _ _ _ _ = σ X ((q :: rows).map u) * σ X ((q :: rows).map u) - σ X ((q :: rows).map u) by simp [bitTerms, sub_eq_add_neg]]
      split_ifs with h
      · obtain ⟨n, h3, h4, h5⟩ := hX _ (In.env he _)
        obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n * n - n by nlinarith [Int.le_self_sq n])
        exact ⟨t, by rw [h5]; exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) ht, by zify; nlinarith⟩
      · rw [show σ X ((q :: rows).map u) = σ r ((q :: rows).map u) from same _ (he.lt q) h _ (In.env he rows)]
        rcases holds_bits.1 hr u he with h | h <;> exact ⟨0, by rw [h]; simp, le_rfl⟩
    choose! t ht using key
    refine holds_bits.2 fun u he => ?_
    have zero := ha u he ρ (.refl _ _)
    rw [cube_nil, sumT_inside _ _ (by simp [Term.vars]), Int.cast_one, one_mul, sumOver_congr _ he fun w hw _ => by rw [prodF_nil, one_mul, (ht w hw).1], ← (sumOver_nat t (c := 0) _ u he).1, ZMod.natCast_eq_zero_iff] at zero
    have small : sumOver (q :: summed) t u ≤ e * (volume (tops summed) * (R * R + R)) := by
      refine (sum_le_sum fun i hi => (sumOver_nat (p := p) t (c := if i ∈ B then R * R + R else 0) _ _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))).2.2 fun w hw a => ?_).trans ?_
      · simpa only [a q h1, update_self] using (ht w hw).2
      · simp only [mul_ite, mul_zero, sum_ite_mem, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans hB)
    have := Big.low (p := p)
    have z := (ht u he).1
    rw [Nat.le_zero.1 ((sumOver_nat (p := p) t (c := 0) _ u he).2.1.trans (Nat.eq_zero_of_dvd_of_lt zero (small.trans_lt (by omega))).le)] at z
    simpa [bitTerms, add_neg_eq_zero, mul_left_eq_self₀, or_comm] using z
end RulesKit
end KL
