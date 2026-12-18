-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixExpertsTotal.lean: the experts' tables can always be filled, and their plainest weights. -/
import KL.MixExpertsForced
set_option exponentiation.threshold 1200
namespace KL.Bf16.Mix.Experts
open Finset Function Spec Ends Nemotron Dy
open Ints (Here)
variable {E : Experts} {W : World} {B : Batch} {Z : Frame} {i : ℕ} {S : Starts} {w : Layer}

theorem square_le (y) : |square y| ≤ 2 ^ 30 := (abs_of_nonneg (square_is y).2.1).trans_le (square_is y).2.2
theorem nearest_lt (y) : |nearest y| ≤ 255 * 2 ^ 120 := (nearest_is y).1.abs
theorem whole_of {p n : ℕ} {y : ℚ} (g : Grid p y) (h : 0 ≤ y ∧ y ≤ 2 ^ n) : ∃ z : ℤ, y = z / 2 ^ p ∧ 0 ≤ z ∧ z ≤ 2 ^ (n + p) := g.imp fun z e => by
  rw [e, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), zero_mul, ← pow_add] at h; exact ⟨e, by exact_mod_cast h⟩
/-- The picks c, the last on the edge, and the words edge, total, score and share. -/
theorem exists_picks (ok : E.ok) (hw : Plain Z w) (fit : E.Fit w) (X : ℕ → ℚ) : ∃ (c : ℕ → ℕ) (m : ℕ) (y T : ℤ) (u v : ℕ → ℤ), let k := E.count w; let g := E.ranked Z w X (y / 2 ^ 175 - 2 ^ 131)
    ((∀ p, c p < E.pool) ∧ (∀ p, p + 1 < k → c p < c (p + 1)) ∧ ∀ p, k ≤ p → c p = E.pool - 1) ∧ (m < E.pool ∧ g m = 0 ∧ (range k).image c = upTo (E.seat.top + 1) g 0 m ∧ ∀ j, |g j| < 2 ^ 131) ∧ (0 ≤ y ∧ y ≤ 2 ^ 307) ∧
    (T = ∑ p ∈ range E.chosen, w "live" [p] * u p + 2 ^ 109 ∧ 2 ^ 109 ≤ T ∧ T ≤ 2 ^ 181) ∧ ∀ p < E.chosen, let a := w "scale" [p] * (2 ^ 199 / T : ℤ) * u p / 2 ^ 199
      (E.scored Z w X (c p) = u p / 2 ^ 175 ∧ 0 ≤ u p ∧ u p ≤ 2 ^ 175) ∧ (nearest a = v p / 2 ^ 133 ∧ 0 ≤ v p ∧ v p ≤ 2 ^ 208) ∧ |a| ≤ 2 ^ 74 := by
  obtain ⟨k, lv⟩ := fit.count ok; have n := ok.1
  obtain ⟨m, hm, cm⟩ := exists_edge ⟨k.1, k.2.trans n.2.1⟩ (key Z w X)
  obtain ⟨c, c0, c1, c2, c3⟩ := exists_order (s := upTo E.pool (key Z w X) (key Z w X m) m) (filter_subset ..) (by omega)
  have kl (j) (l : j < E.pool) : 4 - 2 ^ 130 ≤ key Z w X j ∧ key Z w X j ≤ 2 ^ 130 - 3 := by
    have := abs_le.1 (sum_le (fit.2.2.1 j l) le_rfl (by norm_num)); have := (logistic_is (line Z.width (second Z w X) (w "sorter") [j])).2; unfold key score; push_cast at *; constructor <;> linarith
  obtain ⟨y, hy, y0⟩ := whole_of (n := 132) (y := key Z w X m + (2 ^ 131 : ℤ)) (((logistic_is _).1.add (.sum fun j _ => (hw.short "bonus" [m, j]).1.mono)).add (.mono (.int (2 ^ 131)))) (by have := kl m hm; push_cast; constructor <;> linarith)
  choose u u0 u1 using fun p => whole_of (n := 0) (y := E.scored Z w X (c p)) (logistic_is _).1 (logistic_is _).2
  let T := ∑ p ∈ range E.chosen, (if p < E.count w then u p else 0) + 2 ^ 109
  have T0 : 2 ^ 109 ≤ T ∧ T ≤ 2 ^ 181 := by
    have := sum_nonneg (s := range E.chosen) (f := fun p => if p < E.count w then u p else 0) fun p _ => by have := u1 p; omega
    have := sum_le_card_nsmul (range E.chosen) (fun p => if p < E.count w then u p else 0) (2 ^ 175) fun p _ => by have := u1 p; omega
    rw [card_range, nsmul_eq_mul] at this; omega
  have F : (0 : ℚ) ≤ (2 ^ 199 / T : ℤ) ∧ ((2 ^ 199 / T : ℤ) : ℚ) ≤ 2 ^ 90 := ⟨Int.cast_nonneg (Int.ediv_nonneg (by omega) (by omega)), (Int.cast_le.2 (Int.ediv_le_of_le_mul (b := 2 ^ 90) (by omega) (by omega))).trans (by norm_num)⟩
  have al p (l : p < E.chosen) : let a := w "scale" [p] * (2 ^ 199 / T : ℤ) * u p / 2 ^ 199; 0 ≤ a ∧ a ≤ 2 ^ 74 := by
    rw [(lv p l).2]; split; swap; · simp
    have s := fit.2.1; have t : u p ≤ T := by
      have := single_le_sum (f := fun p => if p < E.count w then u p else 0) (fun p _ => by have := u1 p; omega) (mem_range.2 l); rw [if_pos ‹_›] at this; omega
    have f : ((2 ^ 199 / T : ℤ) * u p : ℚ) ≤ 2 ^ 199 := by exact_mod_cast (mul_le_mul_of_nonneg_left t (by exact_mod_cast F.1)).trans (Int.ediv_mul_le _ (by omega))
    have r : (0 : ℚ) ≤ u p ∧ (u p : ℚ) ≤ 2 ^ 175 := by exact_mod_cast u1 p
    have := mul_le_mul s.2 f (mul_nonneg F.1 r.1) (by simp)
    exact ⟨div_nonneg (mul_nonneg (mul_nonneg s.1 F.1) r.1) (by simp), by linarith⟩
  choose! v hv using fun p l => whole_of (n := 75) (nearest_short _).1 ((nearest_le (al p l).1).imp_right (·.trans (by linarith [(al p l).2])))
  have e : (y / 2 ^ 175 - 2 ^ 131 : ℚ) = key Z w X m := by push_cast at hy; linarith
  refine ⟨c, m, y, T, u, v, ?_⟩; dsimp only; rw [e, ranked_upTo]; rw [cm] at c1 c2 c3
  refine ⟨⟨c0, c1, c2⟩, ⟨hm, ((ranked_is _ m).1 hm).2.trans (sub_self _), c3, fun j => abs_lt.2 ?_⟩, y0, ⟨?_, T0⟩, fun p l => ⟨⟨u0 p, u1 p⟩, hv p l, (abs_of_nonneg (al p l).1).trans_le (al p l).2⟩⟩
  · rcases lt_or_ge j E.pool with l | l; · rw [((ranked_is _ j).1 l).2]; have := kl j l; have := kl m hm; constructor <;> linarith
    have := (ranked_is (Z := Z) (w := w) (X := X) (key Z w X m) j).2 l; constructor <;> linarith
  simp only [T]; push_cast; rw [sum_congr rfl fun p l => by rw [← one_mul (u p : ℚ), ← zero_mul (u p : ℚ), ← ite_mul, ← (lv p (mem_range.1 l)).1]]; norm_num
theorem fill [Reach] (ok : E.ok) (hw : Plain Z w) (fit : E.Fit w) {X : ℕ → ℕ → ℕ → ℕ → ℚ} (hX : ∀ a s t d, Short (X a s t d)) : FillAt i tags fun L => ∀ W x, x.point = 133 → (E.part Z).Ground Z B "norm2" "numbers2" S W L i w x →
    (∀ a s t e, Here B a s t e → x.val L e = X a s t (e Z.d)) → ∀ R ∈ E.rules Z B i x ++ E.more B i, R.Hold L := by
  choose c m y T u v h using exists_picks ok hw fit
  let g x := E.ranked Z w x (y x / 2 ^ 175 - 2 ^ 131); let z x j : ℤ := if g x j = 0 then 1 else 0; let N (x g key j) := line Z.width (gained Z w x g) (w key) [j]; let k := E.count w
  let A x (j p : ℕ) := if j = 0 ∧ p < E.chosen then w "scale" [p] * (2 ^ 199 / T x : ℤ) * u x p / 2 ^ 199 else 0
  refine (((long_fill _ 0 (w "live")).and (long_fill _ 70 (w "lift"))).and (FillAt.and (i := i) ((rankWords B i).fill (fun | [a, s, t] => let x := X a s t; [(352, y x), (192, T x), (96, 2 ^ 199 / T x), (192, 2 ^ 199 % T x), (192, T x - 2 ^ 199 % T x - 1), (1024, 2 ^ m x),
      (1024, spell (z x) 0 (m x)), (1024, 2 ^ m x - spell (z x) 0 (m x) - 1), (1024, spell (z x) (m x + 1) (E.seat.top - m x))] | _ => []) (by simp [rankWords]) (by simp [rankWords]))
    (FillAt.and (i := i) ((E.pickWords B i).fill (fun | [a, s, t, p] => let x := X a s t; [(192, u x p), (224, v x p), (32, c x p - if p = 0 then 0 else c x (p - 1) + if p < k then 1 else 0), (32, if p < k then c x p else 0)] | _ => [])
      (by simp [pickWords]) (by simp [pickWords]))
    ((FillAt.table "picks" (b := fun l _ => if l.getD 4 0 = c (X (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) then 1 else 0) fun _ _ => by split_ifs <;> simp).and
    ((coded_fill (ixs := tok B [E.seat]) (by listed) fun | [a, s, t, j] => if j < E.pool then N (X a s t) "gain2" "sorter" j else 0 | _ => 0).and ((coded_fill' (ixs := tok B [E.seat]) (by listed) fun | [a, s, t, j] => g (X a s t) j | _ => 0).and
    ((coded_fill (ixs := tok B [lap, turn]) (by listed) fun | [a, s, t, j, p] => A (X a s t) j p | _ => 0).and ((coded_fill (ixs := tok B [E.entry]) (by listed) fun | [a, s, t, j] => N (X a s t) "latent_gain" "latent_in" j | _ => 0).and
    ((single_fill (ixs := tok B [] ++ E.fellows) (by listed) (fun | [a, s, t, j] => N (X a s t) "shared_gain" "shared_up" j | _ => 0) fun _ => false).and
    ((single_fill' (ixs := tok B [E.pick, E.neuron]) (by listed) (fun | [a, s, t, p, n] => E.rise Z w (X a s t) (c (X a s t) p) n | _ => 0) fun _ => false).and
    (coded_fill (ixs := tok B [E.entry]) (by listed) fun | [a, s, t, j] => ∑ p ∈ range E.chosen, v (X a s t) p / 2 ^ 133 * E.fall Z w (X a s t) (c (X a s t) p) j | _ => 0))))))))))).imp
    fun L ⟨⟨lv, lf⟩, ⟨bt, tf, tw⟩, ⟨_, of, ow⟩, hb, sc, rk, sh, ro, co, sq, tt⟩ W x xp G hx R r e he => ?_
  obtain ⟨a, s, t, H⟩ : ∃ a s t, Here B a s t e := ⟨_, _, _, here he⟩
  obtain ⟨q, -, one⟩ := fit.1; have n := ok.1; obtain ⟨k0, lk⟩ := fit.count ok; have := @seats E; have top : E.seat.top < 1024 := by simp; omega
  replace one {e} (he : Ok e) := (one _ (Nat.lt_succ_of_le (he turn))).1
  have C : Token E Z B S W L i w x a s t (X a s t) := ⟨G, ok, hx a s t, fun e he => by rw [lives, val_long, vals_each]; exact lv [_] (by rw [one he]; split; exacts [.int 1, .int 0])⟩
  obtain ⟨⟨c0, c1, c2⟩, ⟨m0, m1, m2, m3⟩, y0, ⟨T0, T1⟩, own⟩ := h (X a s t)
  have P : Hot E L i a s t (c (X a s t)) := fun p _ => ⟨c0 p, fun j _ => by simpa [Cell.bits] using congrFun (hb [.num a, .num s, .num t, .num p, .num j] e) 0⟩
  have zb : ∀ n, Bits (z (X a s t)) n := fun _ _ _ => by simp only [z]; split <;> simp
  replace bt := bt e; replace tf := tf [a, s, t]; rw [show vals e (rankWords B i).ixs = [a, s, t] from H.tok []] at bt; rw [← bt] at tf
  have sp := spells_pack _ 0 fun k => (congrFun bt _).trans (by rw [zero_add])
  simp only [Spells, Nat.reduceAdd] at sp
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := sp
  have p0 := two_pow_pos (m (X a s t)); have p1 := two_pow_le (show m (X a s t) ≤ 1023 by omega); have p2 := (zb _).spell 0 (m (X a s t)) le_rfl; have p3 := (zb _).spell (m (X a s t) + 1) (E.seat.top - m (X a s t)) le_rfl
  have := two_pow_le (show E.seat.top - m (X a s t) ≤ 1024 by omega); have := Int.emod_nonneg (2 ^ 199) (b := T (X a s t)) (by omega); have := Int.emod_lt_of_pos (2 ^ 199) (b := T (X a s t)) (by omega)
  replace s6 := s6 (by omega) (by omega)
  have ones : ∑ j ∈ range 1024, (rankWords B i).bit L e (1024 + j) = 1 := by
    rw [sum_congr rfl fun _ _ => (mul_one _).symm, sum_hot (show m (X a s t) < 1024 by omega) (f := fun _ => 1) fun k l => by
      rw [Bits.bit_spell (b := (rankWords B i).bit L e) (w := 2048) (n := 1024) (fun _ _ => bt ▸ pack_bit ..) l, s6, bit]
      rcases lt_trichotomy k (m (X a s t)) with d | rfl | d
      · obtain ⟨r, d⟩ := Nat.exists_eq_add_of_lt d; rw [if_neg (by omega), d, add_assoc, pow_add, Int.mul_ediv_cancel_left _ (two_pow_pos k).ne', pow_succ, Int.mul_emod_left]
      · simp
      · rw [if_neg d.ne', Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two d)]; rfl]
  generalize (rankWords B i).bit L e = b at tf s1 s2 s3 s4 s5 s6 s7 s8 s9
  simp only [rankWords, List.forall_mem_cons, Nat.reduceMul, s1 y0.1 (by omega), s2 (by omega) (by omega), s3 (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_lt_of_lt_mul (by omega) (by omega)), s4 (by omega) (by omega),
    s5 (by omega) (by omega), s6, s7 p2.1 (by omega), s8 (by omega) (by omega), s9 p3.1 (by omega)] at tf
  replace of p (l : p < E.chosen) : let O := field L i "pick" [a, s, t, p]; let c := c (X a s t); O "score" = u (X a s t) p ∧ O "share" = v (X a s t) p ∧ O "rise" = c p - (if p = 0 then 0 else c (p - 1) + if p < k then 1 else 0) ∧
      O "seat" = if p < k then c p else 0 := by
    have f := of [a, s, t, p]; generalize hb : pack _ = b at f
    have sp := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
    have := own p l; have := c0 p; have := c0 (p - 1); have := c2 p; have : p ≠ 0 → p < k → c (X a s t) (p - 1) < c (X a s t) p := fun d l => by have := c1 (p - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
    simp only [Spells, Nat.reduceAdd] at sp
    simp only [pickWords, List.forall_mem_cons, Nat.reduceMul, sp.1 (by omega) (by omega), sp.2.1 (by omega) (by omega), sp.2.2.1 (by split_ifs <;> omega) (by omega), sp.2.2.2.1 (by omega) (by omega)] at f
    exact ⟨f.1, f.2.1, f.2.2.1, by simpa [field] using f.2.2.2.1⟩
  have nl g key j := (line_le C.sizes.2.1 hw.norms.2 (hX a s t) (hw.short g) (hw.short key) [j]).2
  have l0 := fit.2.2.2.2 _ (Nat.lt_succ_of_le (he inch))
  replace lf : (lift i).val L e = w "lift" [e inch] := by rw [lift, val_long, vals_each]; exact lf [_] (l0 ▸ fit.2.2.2.1.1.mono)
  have ix : vals e (tok B [] ++ E.fellows) = [a, s, t, 32 * e E.band + e inch] := by simp [fellows, H.card, H.slot, H.row]
  have xp' {g} : (given Z B i x g).point + 133 ≤ 547 := show x.point + 0 + 133 + 148 + 133 ≤ 547 by omega
  have fits (E : Entry) {y : ℚ} {n : ℕ} (l : |y| ≤ 2 ^ n) (k : n ≤ 8 - E.first ∧ ¬(E.shape = .sign ∨ E.shape = .decay) := by decide) : E.Fits y := ⟨l.trans (zpow_natCast (2 : ℚ) n ▸ zpow_le_zpow_right₀ one_le_two k.1), (absurd · k.2)⟩
  replace sc e (H : Here B a s t e) := sc e _ ((zero_add _).trans_le xp') (by rw [H.tok]; exact C.score_is H) (by rw [H.tok]; exact fits _ (n := 270) (by dsimp only [List.map]; split; exacts [nl .., by simp]))
  have sv e (H : Here B a s t e) : (E.scores B i).value.val L e = E.scored Z w (X a s t) (e E.seat) := (Bf16.scored (sc e H).1 (by listed)).trans (congrArg _ (C.score_is H))
  have rv e (H : Here B a s t e) : (E.rankSum B i).val L e = g (X a s t) (e E.seat) := by rw [C.rank_is H, sv e H, field, tf.1]; rfl
  replace rk e (H : Here B a s t e) := rk e (E.rankSum B i) (by unfold rankSum; split <;> exact le_rfl) (by rw [H.tok]; exact rv e H) (by rw [H.tok]; exact .inr (.inl ⟨rfl, (abs_lt.1 (m3 _)).imp_left le_of_lt⟩))
  have av e (H : Here B a s t e) : (E.shareSum B i).val L e = A (X a s t) (e lap) (e turn) := (C.share_is H).trans (if_ctx_congr .rfl (fun l => by rw [(of _ l.2).1, field, tf.2.2.1]) fun _ => rfl)
  replace sh e (H : Here B a s t e) := sh e _ le_rfl (by rw [H.tok]; exact av e H) (by rw [H.tok]; exact fits _ (n := 74) (by simp only [List.map, A]; split; exacts [(own _ (And.right ‹_›)).2.2, by simp]))
  replace ro e (H : Here B a s t e) := ro e _ (@xp' "latent_gain") (by rw [H.tok, C.times_is H "latent_in" _ (gain := "latent_gain"), vals_each]; rfl) (by rw [H.tok]; exact fits _ (nl ..))
  replace co := co e _ (@xp' "shared_gain") (by rw [ix, C.times_is H "shared_up" _ (gain := "shared_gain")]; simp [fellows, N]) (by rw [ix]; exact fits _ (nl ..))
  have up e (H : Here B a s t e) := C.rise_is H P fun e H => (stored (ro e H).1 (by listed)).trans (by rw [C.times_is H "latent_in" _, vals_each]; rfl)
  replace sq e (H : Here B a s t e) := sq e _ le_rfl (by rw [H.tok]; exact up e H) (by rw [H.tok]; exact .inr (.inr (.inr ⟨rfl, (abs_lt.1 ((sum_le (fun _ _ => mul_le (nearest_lt _) (hw.short ..).2) ok.2.1.2).trans_lt (show _ < (2 : ℚ) ^ (267 : ℕ) by norm_num))).imp_left le_of_lt⟩)))
  have qv e (H : Here B a s t e) := (squared (sq e H).1 (by listed)).trans (congrArg _ (up e H))
  replace tt := tt e _ le_rfl (by rw [H.tok]; exact (C.total_is H P (q := fun p n => square (E.rise Z w (X a s t) (c (X a s t) p) n)) qv).trans (sum_congr rfl fun p l => by rw [(of p (mem_range.1 l)).2.1]; rfl)) (by
    rw [H.tok]; exact fits _ (n := 251) ((sum_le (fun p l => mul_le (A := 2 ^ 75) (by
      have : (0 : ℚ) ≤ v (X a s t) p ∧ (v (X a s t) p : ℚ) ≤ 2 ^ 208 := (by exact_mod_cast (own p l).2.1.2); rw [abs_le]; constructor <;> linarith) (sum_le (fun _ _ => mul_le (square_le _) (hw.short ..).2) ok.2.2.1.2)) n.2.2.1).trans (by norm_num)))
  revert R
  simp only [rules, more, hashed, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.flatMap_cons, List.flatMap_nil]
  refine ⟨tw _ W C.both Token.has.2.1 e he, ow _ W C.both Token.has.2.2 e he, ⟨⟨nofun, List.forall_mem_singleton.2 fun k _ => by rw [show (E.picks B i E.pick, 1).1.bits L e = _ from hb _ e]; dsimp only; omega, nofun⟩, nofun, nofun, nofun⟩,
    (sc e H).1, (rk e H).1, (sh e H).1, (ro e H).1, co.1, (sq e H).1, tt.1, exactly_of (List.forall_mem_map (P := (· = 0)) |>.1 ?_),
    exactly_of (by simp [lf, C.mine ("lift", each [inch]) (by listed) e he]), Site.hashed_of (sc e H).2, Site.hashed_of (rk e H).2, Site.hashed_of (sh e H).2, Site.hashed_of (ro e H).2,
    Site.hashed_of tt.2, co.2.1, co.tights, (sq e H).2.1, (sq e H).tights, ⟨⟨nofun, nofun, nofun⟩, nofun, ?_, nofun⟩, nofun⟩; swap
  · simp only [List.forall_mem_cons, C.bits e he, one he, sv e H, lf, l0, show (E.squares B i).value.val L e = _ from qv e H, show (E.commons B i).value.val L e = _ from squared co.1 (by listed)]
    exact ⟨by split <;> simp, by exact_mod_cast square_le _, by exact_mod_cast square_le _, (abs_of_nonneg (logistic_is _).2.1).trans_le (by simpa using (logistic_is _).2.2), by exact_mod_cast fit.2.2.2.1.2, nofun⟩
  have l := (C.lt H).1; have o := of _ l; dsimp only at o
  rw [C.ranking_is H P (g := g (X a s t)) (ρ := (nearest <| A (X a s t) · ·)) fun e H => ⟨sv e H, rv e H ▸ (signed (rk e H).1 (by listed)).symm, (stored (sh e H).1 (by listed)).trans (congrArg _ (av e H))⟩]
  beta_reduce; rw [across k0.2 c1 (2 ^ ·) fun p l => by rw [(lk p l).1]; split_ifs with d; exacts [by simp, by simp [c2 p (not_lt.1 d)]], m2, sum_congr (f := fun p => w "live" [p] * _) rfl fun p l => by rw [(of p (mem_range.1 l)).1]]
  have d1 := congrArg (Int.cast (R := ℚ)) (spell_ranks (n := E.seat.top + 1) (by omega) m1); have d2 := congrArg (Int.cast (R := ℚ)) (Int.mul_ediv_add_emod (2 ^ 199) (T (X a s t)))
  have d3 : spell (z (X a s t)) 0 (E.seat.top + 1) = _ := (congrArg _ (show _ = m (X a s t) + (1 + (E.seat.top - m (X a s t))) by omega)).trans (by rw [spell_add, spell_add, spell_one, zero_add, show z _ _ = 1 from if_pos m1])
  simp only [List.forall_mem_cons, o, ones, (lk _ l).1, (own _ l).1.1, A, l, and_self, if_true, (own _ l).2.1.1, sub_self, true_and]
  simp only [z, g] at d3
  simp only [field, tf, z, g, k, d3, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_pow, Int.cast_ofNat, Int.cast_sum, Int.cast_ite, Int.cast_natCast, Int.cast_zero, Nat.cast_ite, Nat.cast_zero] at d1 d2 ⊢
  refine ⟨sub_self _, ?_, sub_self _, by ring, by ring, by linarith, by linarith, by linarith, by ring, nofun⟩
  split_ifs with d; exacts [by simp, by rw [c2 _ (not_lt.1 d), Nat.cast_pred (by omega)]; simp]
theorem blank_live (h : Lies (E.blank Z i) W) (p k) (hp : p ≤ 31) (hk : k < 4) : W.weights i "live" [p, k] = if p < E.fewest Z i ∧ k = 1 then 2 ^ 69 else 0 := by
  have := h.at (.head _) (fun e => by simp [Model.is]; split_ifs <;> norm_num) ((ok_zero.update (v := turn) hp).update (v := Axis.limb 4) (Nat.le_of_lt_succ hk))
  simpa [Model.is, Axis.limb, ite_and, World.weights, and_comm (a := p < _)] using this
theorem blank_ok (ok : E.ok) (h : Lies (E.blank Z i) W) : (∀ q ∈ (E.part Z).sets i, q.Holds W.weights) ∧ ∀ V : World, V.weights = W.weights → (E.once i).Hold V := by
  have z (q : String × List Var) m := h.zero (n := ⟨.weight, i, q.1⟩) (vs := q.2 ++ [Axis.limb 4]) (.tail _ (List.mem_map.2 ⟨q, m, rfl⟩))
  simp only [List.forall_mem_cons] at z; simp [Frame.d, member, entry, neuron, fellow, piece, turn, inch, Axis.limb] at z
  have l := blank_live h; have n : 0 < E.fewest Z i ∧ E.fewest Z i ≤ E.chosen ∧ E.chosen ≤ 32 := by have := ok.1; unfold fewest; omega
  generalize E.fewest Z i = f at l n
  have o : ∀ k, limbOf 0 k = 0 := fun k => by simp [limbOf]
  refine ⟨fun q m e he => ?_, fun V v e he => ⟨?_, nofun, nofun⟩⟩
  · simp only [Part.sets, part, shapes, List.map, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; rotate_right 5
    · refine ⟨if e turn < f then 16256 else 0, by split <;> norm_num, by split <;> simp only [Among.has, decide_eq_true_eq] <;> decide +kernel, fun k hk => .trans (b := if e turn < f ∧ k = 1 then 2 ^ 69 else 0) (by simpa using l _ k (he turn) hk) ?_⟩
      by_cases c : e turn < f <;> simp only [c, if_true, if_false, true_and, false_and, o]; revert k; decide +kernel
    all_goals exact ⟨0, by norm_num, by simp only [Among.has, decide_eq_true_eq]; decide +kernel, by simp [World.weights, z, o]⟩
  have s : V ⟨.weight, i, "scale"⟩ = 0 := (congrFun₂ v ..).trans (by simp [World.weights, z])
  have s' : V ⟨.weight, i, "lift"⟩ = 0 := (congrFun₂ v ..).trans (by simp [World.weights, z])
  have u {e} (he : Ok e) : (Whole.counted i "live" (each [turn]) 0).val V e = if e turn < f then 2 ^ 64 * ((prime + 1) / 2) ^ 133 % prime * 2 ^ 69 else 0 := by
    rw [Whole.counted, Ex.val_upTo, sum_congr rfl fun k m => by rw [Ex.val_mul, Ex.val_leaf, show V ⟨.weight, i, "live"⟩ _ = _ from (congrFun₃ v ..).trans (by simpa [-Int.reducePow] using l _ k (he turn) (mem_range.1 m))]]
    split_ifs with c <;> simp [c, sum_range_succ, -Int.reducePow]
  simp only [once, List.forall_mem_cons, Ex.val_sub, Ex.val_mul, Ex.val_sum]
  rw [sum_congr rfl fun p m => by rw [u (ok_at he m), show Ex.val V (.upTo ..) _ = 2 * p + 1 by simp [Model.is, show p < 32 from mem_range.1 m], update_self], sum_congr (f := fun p => Ex.val V _ _) rfl fun p m => by rw [u (ok_at he m), update_self],
    sum_eq_single_of_mem (f := fun p => Ex.val V _ _ * _) 0 (by simp) fun p m c => by rw [u (ok_at he m), update_self]; simp [Model.is, show p < 32 from mem_range.1 m, c]; omega, u (he.update (Nat.zero_le _)), show Ex.val V (.upTo ..) _ = 1 by simp [Model.is, ok.1.1.ne'], update_self, if_pos n.1]
  exact ⟨by have : f ≤ 32 := by omega
            clear * - this; revert f; decide +kernel, by simp only [Ex.val_one]; decide +kernel, by simp [Whole.counted, s], by simp [Whole.counted, s'], nofun⟩
/-- **The experts pay their debt for completeness.** -/
theorem total (ok : E.ok) : (E.part Z).Total Z B "norm2" "numbers2" 266 where
  small := by simp [part, shapes, span]
  fill := fun _ _ _ _ hw fit hX => (fill ok hw fit hX).imp fun _ h W x p G hx => (List.forall_mem_append.1 (h W x p G hx)).imp .all .all
  size w X t d hw fit := (add_le (sum_le (fun _ _ => mul_le (nearest_short _).2 (hw.short ..).2) ok.2.1.2) (mul_le fit.2.2.2.1.2 (sum_le (fun _ _ => mul_le (square_le _) (hw.short ..).2) ok.2.2.2.2.1))).trans (by norm_num)
  point _ _ _ := le_rfl
  keys := by simp only [part, longs, Words.data, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]; simp [ones, powers, wordData]
  blank _ _ h := (blank_ok ok h).imp_right .none
end KL.Bf16.Mix.Experts
