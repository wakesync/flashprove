-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachIntsFill.lean: sizes and honest values of the integer family on dealt requests (after MenuIntsValid, MenuIntsFill and MenuIntsLive). -/
import KL.ReachIntsOk
import KL.ReachJoinFill
set_option linter.unusedSectionVars false
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Nemotron Sized Deal
open Llama (Dial pA cA headSquares Tables Stores made)
attribute [local instance] Reach.far
variable {c : Cells} {W : World} {e : Env} {i a s r t g h p d : ℕ} {X X' : ℕ → Ints.Row} {m w : Ints.Layer}
section
variable [Z : Shape] (S : @Sound _ _ (dial c) m w) (hot : Hot m w)
include S hot
theorem heads_le (G : Good m (X t)) (ht : t < 2 ^ 17) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : (∀ p < 2, ∀ d < 64, |query m w X t g h p d| ≤ 2 ^ 15 ∧ |key m w X t h p d| ≤ 2 ^ 15) ∧
    ∑ q ∈ range 2 ×ˢ range 64, query m w X t g h q.1 q.2 ^ 2 ≤ w "words/q_length" [g, h] ^ 2 ∧ ∑ q ∈ range 2 ×ˢ range 64, key m w X t h q.1 q.2 ^ 2 ≤ w "words/k_length" [h] ^ 2 := by
  let _ := dial c
  have t0 := S.turn.1; have lt : t % 8192 < 32 * Reach.spans := Nat.mod_lt _ (by decide)
  have one {x p d y} (hp : p < 2) (hd : d < 64) (hx : 0 ≤ x ∧ x * (word w "words/root" * 11172288 + 1) < 32638 * 2 ^ 24) (hy : ∀ p < 2, |y p| ≤ 7900000) : |round (x * rotated m w (t % 8192) y p d) 24| ≤ 2 ^ 15 := by
    have a := (single_le_sum (f := fun p => rotated m w (t % 8192) y p d ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hp)).trans ((S.turned lt hd y).trans
      (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (7900000 ^ 2) fun p m => sq_le_sq' (abs_le.1 (hy p (mem_range.1 m))).1 (abs_le.1 (hy p (mem_range.1 m))).2) (sq_nonneg _)))
    have := abs_le.1 (abs_mul_le (abs_of_nonneg hx.1).le (abs_le_of_sq_le_sq (a := rotated m w (t % 8192) y p d) (b := word w "words/root" * 11172288 + 1) (by simp only [card_range, nsmul_eq_mul, Nat.cast_ofNat] at a; nlinarith) (by omega)))
    rw [Ints.round, abs_le]; omega
  have all {x : ℕ → ℤ} {y : ℕ → ℕ → ℤ} {R L} (h0 : 0 ≤ R) (hL : R * word w "words/root" < (L - 10) * 2 ^ 24) (hy : headSquares x y ≤ R ^ 2) : ∑ q ∈ range 2 ×ˢ range 64, round (x q.2 * rotated m w (t % 8192) (y · q.2) q.1 q.2) 24 ^ 2 ≤ L ^ 2 := by
    refine rounded_short (u := fun q => x q.2 * rotated m w (t % 8192) (y · q.2) q.1 q.2) (K := 2 ^ 24) (R := 2 ^ 23) (h := 12) (two_pow_pos _) (two_pow_pos _).le (mul_nonneg h0 t0) (by norm_num) (by simp) ?_
      (fun q _ => by simp only [Ints.round, abs_eq_max_neg]; omega) (by omega)
    rw [sum_product_right, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
    rw [headSquares, sum_comm (s := range 2), sum_mul]
    exact sum_le_sum fun d m => by simp only [mul_pow, ← mul_sum]; linarith [mul_le_mul_of_nonneg_left (S.turned lt (mem_range.1 m) (y · d)) (sq_nonneg (x d))]
  have R := S.reach g hg h hh; have q := R.2 _ (.head _); have k := R.2 _ (.tail _ (.head _))
  suffices z : (∀ p < 2, ∀ d < 64, |query m w X t g h p d| ≤ 2 ^ 15) ∧ _ from ⟨fun p hp d hd => ⟨z.1 p hp d hd, one hp hd (k.1 d hd) fun p hp => (S.sums G hg hh hp hd).2.1⟩, z.2,
    all (x := (w "words/k" [h, ·])) (y := fun p d => opened w X "k" t [h, p, d]) k.2.1 k.2.2.1 (by unfold opened; split_ifs; exacts [R.1, k.2.2.2 _ G.1])⟩
  rcases S.facts.turns with u | u
  · have v := hot.warm ((t + 1) / 8192 % 32) (by omega); obtain ⟨a, b⟩ := hot.scale u g hg h hh
    simp only [query, warmed, u, mul_zero, zero_mul, zero_add, add_zero, sub_zero, one_mul]
    generalize m "words/warm" [(t + 1) / 8192 % 32] = x at v
    refine ⟨fun p hp d hd => ?_, rounded_short (u := fun q => w "words/q" [g, h, q.2] * (x * Sized.sums w X "q" t [g, h, q.1, q.2])) (K := 2 ^ 35) (R := 2 ^ 34) (h := 12) (A := w "words/q_reach" [g, h] * 2764) (two_pow_pos _) (two_pow_pos _).le
      (mul_nonneg q.2.1 (by decide)) (by norm_num) (by simp) ?_ (fun q _ => by simp only [Ints.round, abs_eq_max_neg]; omega) (by omega)⟩
    · have := abs_le.1 (abs_mul_le (abs_of_nonneg (show 0 ≤ w "words/q" [g, h, d] from (q.1 d hd).1)).le (abs_mul_le (A := 2764) (x := x) (abs_le.2 (by omega)) (S.sums G hg hh hp hd).1)); have := a d hd; have : 0 ≤ w "words/q" [g, h, d] := (q.1 d hd).1
      rw [Ints.round, abs_le]; omega
    · rw [sum_product, mul_pow]
      refine le_trans (le_of_eq ?_) (mul_le_mul (q.2.2.2 _ G.1) (pow_le_pow_left₀ v.1 v.2 2) (sq_nonneg _) (sq_nonneg _))
      simp only [headSquares, sum_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_left_comm, mul_pow, mul_comm]; rfl
  have is (p d) : query m w X t g h p d = round (w "words/q" [g, h, d] * rotated m w (t % 8192) (fun p => Sized.sums w X "q" t [g, h, p, d]) p d) 24 := by
    rw [← Every.round_up (by omega) 11, query]; congr 1; simp only [warmed, rotated, u]; ring
  simp only [is]
  exact ⟨fun p hp d hd => one hp hd (q.1 d hd) fun p hp => (S.sums G hg hh hp hd).1, all (x := (w "words/q" [g, h, ·])) (y := fun p d => Sized.sums w X "q" t [g, h, p, d]) q.2.1 q.2.2.1 (q.2.2.2 _ G.1)⟩
theorem score_small (G : Good m (X t)) (G' : Good m (X r)) (ht : t < 2 ^ 17) (hr : r < 2 ^ 17) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : |score m w X t g h r| ≤ (near c).bound := by
  let _ := dial c
  have a q k := have := ((S.reach g hg h hh).2 q k).2; ((mul_pos_iff_of_pos_right (two_pow_pos _)).1 ((mul_nonneg this.1 S.turn.1).trans_lt this.2.1)).le.trans (sub_le_self _ (by decide))
  refine (abs_mul_le (abs_of_nonneg S.scores.1).le (abs_le_of_sq_le_sq ?_ (mul_nonneg (a _ (.head _)) (a _ (.tail _ (.head _)))))).trans (S.scores.2 g hg h hh)
  rw [← sum_product', mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (heads_le S hot G ht hg hh).2.1 (heads_le S hot G' hr hg hh).2.2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
omit hot
theorem suits_of (f : fair c) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : (near c).suits (w "words/o" [g, h]) c.most (2 ^ 14) ∧ (near c).reach (w "words/o" [g, h]) c.most (2 ^ 14) ≤ word w "words/peak" :=
  let _ := dial c; have _ : Dial.Sound := ⟨fun _ e => Option.some.inj e ▸ (of_decide_eq_true f).1⟩; S.suits rfl 35 hg hh
theorem middle_le (f : fair c) (G : Good m (X t)) (ht : t < 2 ^ 17) : 0 ≤ word w "words/middle" ∧ ∑ d ∈ range (Z.c + 1), middle c m w X t d ^ 2 ≤ word w "words/middle" ^ 2 := let _ := dial c
  S.roots.added G.2.2.2 (add_nonneg (by decide) S.roots.2.1.1) G.2.1 (fun d hd => abs_mul_le (abs_of_nonneg S.mid.1).le ((abs_sum_le fun g hg => abs_sum_le fun h hh => abs_sum_le fun p hp => abs_sum_le fun k hk =>
    abs_mul_le ((attended_le f ht (S.scale hg hh).1 fun _ => value_le).trans (suits_of S f hg hh).2) (S.facts.o d hd g hg h hh p hp k hk)).trans_eq (by push_cast; ring))) S.mid.2
end
section
variable [Z : Shape] [Deal] (m w) (X : ℕ → ℕ → Ints.Row)
/-! X ρ is the stream of request ρ. -/
def given : Given := ⟨isFar w, fun ρ g h t => score m w (X ρ) t g h, fun ρ h r => key m w (X ρ) r h, fun ρ h r => value w (X ρ) r h, fun g h => w "words/o" [g, h]⟩
def projectTables : Tables := [("queries", fun | [a, s, r, g, h, p, d] => let t := time a s r; [(35, (w "words/q" [g, h, d] * warmed m w t (fun p => Sized.sums w (X (request a)) "q" t [g, h, p, d]) p d + 2 ^ (35 - 1)) % 2 ^ 35)] | _ => []),
  ("keys", fun | [a, s, r, h, p, d] => let t := time a s r; keyFields 24 (w "words/k" [h, d] * rotated m w (t % 8192) (fun p => opened w (X (request a)) "k" t [h, p, d]) p d) (opened w (X (request a)) "v" t [h, p, d]) | _ => [])]
def projectStores : Stores := [("q/sum", fun | [a, s, r, g, h, p, d] => Sized.sums w (X (request a)) "q" (time a s r) [g, h, p, d] | _ => 0), ("k/sum", fun | [a, s, r, h, p, d] => opened w (X (request a)) "k" (time a s r) [h, p, d] | _ => 0),
  ("q", fun | [a, s, r, g, h, p, d] => query m w (X (request a)) (time a s r) g h p d | _ => 0), ("k", fun | [a, s, r, h, p, d] => key m w (X (request a)) (time a s r) h p d | _ => 0), ("v", fun | [a, s, r, h, p, d] => value w (X (request a)) (time a s r) h p d | _ => 0)]
variable {m w X} (f : fair c) (ok : Deal.ok) (hW : Based (tiles room ++ Deal.data) W) (S : @Sound _ _ (dial c) (W.weights 0) (W.weights i)) (hot : Hot (W.weights 0) (W.weights i)) (G : ∀ ρ, ∀ t < 2 ^ 17, Good (W.weights 0) (X ρ t))
  (M : Llama.Made W i (projectTables (W.weights 0) (W.weights i) X) (projectStores (W.weights 0) (W.weights i) X))
include f ok S hot G
theorem given_good : (given (W.weights 0) (W.weights i) X).Good c := ⟨fun ρ _ hg _ hh _ ht _ hr => score_small S hot (G ρ _ ht) (G ρ _ hr) ht hr hg hh, fun _ _ _ _ _ => value_le, fun _ hg _ hh => (suits_of S f hg hh).1⟩
include M
theorem stored (hr : r < 8192) (hg : g < Z.g + 1) (hh : h < Z.h + 1) (hp : p < 2) (hd : d < 64) : let t := time a s r; let Y := X (request a); let m := W.weights 0; let w := W.weights i
    (W ⟨.cell, i, "q"⟩ [a, s, r, g, h, p, d] = query m w Y t g h p d ∧ |query m w Y t g h p d| ≤ 2 ^ 15) ∧ (W ⟨.cell, i, "k"⟩ [a, s, r, h, p, d] = key m w Y t h p d ∧ |key m w Y t h p d| ≤ 2 ^ 15) ∧ W ⟨.cell, i, "v"⟩ [a, s, r, h, p, d] = value w Y t h p d := by
  have N := M.2; simp only [projectStores, List.forall_mem_cons] at N
  have b := (heads_le S hot (G (request a) _ (time_lt (a := a) (s := s) ok hr).1) (time_lt ok hr).1 hg hh).1 p hp d hd
  exact ⟨⟨N.2.2.1 [_, _, _, _, _, _, _] (b.1.trans (by norm_num)), b.1⟩, ⟨N.2.2.2.1 [_, _, _, _, _, _] (b.2.trans (by norm_num)), b.2⟩, N.2.2.2.2.1 [_, _, _, _, _, _] (value_le.trans (by norm_num))⟩
theorem given_held : (given (W.weights 0) (W.weights i) X).Held i W := fun a _ s _ r hr g hg h hh p hp d hd => have st := @stored c W i
  ⟨fun b _ x _ k hk y _ => ⟨⟨congrArg _ (sum_congr rfl fun p m => sum_congr rfl fun d m' => by rw [(st f ok S hot G M hr hg hh (mem_range.1 m) (mem_range.1 m')).1.1, (st f ok S hot G M hk hg hh (mem_range.1 m) (mem_range.1 m')).2.1.1, y]),
      (score_small S hot (G _ _ (time_lt ok hr).1) (G _ _ (time_lt ok hk).1) (time_lt ok hr).1 (time_lt ok hk).1 hg hh).trans (show (2 : ℤ) ^ (35 - 1) - 256 ≤ _ by norm_num)⟩, (st f ok S hot G M hk hg hh hp hd).2.2.trans (by rw [y]; rfl), value_le.trans (by norm_num)⟩,
    (st f ok S hot G M hr hg hh hp hd).2.1.1, (st f ok S hot G M hr hg hh hp hd).2.1.2.trans (by norm_num)⟩
include hW
theorem heads_fill (up : ∀ e, (awake (i - 1)).val W e = 1) (J : Llama.Made W i ((given (W.weights 0) (W.weights i) X).rowTables c) ((given (W.weights 0) (W.weights i) X).rowStores c)) (H : Here room a s r e) (st : Streams W (i - 1) a s r (X (request a) (time a s r))) :
    ((queryTable i).own.At W e ∧ (keyTable i).own.At W e ∧ (project i).At W e) ∧ (W ⟨.cell, i, "middle"⟩ [a, s, r, e channel] = middle c (W.weights 0) (W.weights i) (X (request a)) (time a s r) (e channel) → prime ∣ (Sized.output room i).val W e) ∧
      |W ⟨.cell, i, "q"⟩ (vals e (tok room [gA, hA, pA, cA]))| ≤ 2 ^ 15 ∧ |W ⟨.cell, i, "k"⟩ (vals e (tok room [hA, pA, cA]))| ≤ 2 ^ 15 := by
  let _ := dial c
  have pl := (place H.ok).2.2; rw [H.row] at pl
  have tl := (time_lt (a := a) (s := s) ok pl).1; obtain ⟨hg, hh, hp, hd⟩ := heads_lt H.ok; have hD := hW.mono (List.subset_append_right ..)
  have N := M; simp only [Llama.Made, projectTables, projectStores, List.forall_mem_cons] at N
  obtain ⟨⟨T1, T2, -⟩, U1, U2, -⟩ := N
  have sm (key) {us} (ho) : (sumsOf room i key us).val W e = Sized.sums (W.weights i) (X (request a)) key (time a s r) (us.map e) := val_line H (by decide) ho fun j hj d hd => (st.2 d hd).2 j hj
  have op (key) := val_opened (X := X (request a)) ok hD H key (sm key (us := [hA, pA, cA]) (by simp))
  have su (p) (hp : p < 2) := have b := S.sums (G (request a) _ tl) hg hh hp hd; And.intro (U1 [a, s, r, _, _, _, _] (b.1.trans (by norm_num))) (U2 [a, s, r, _, _, _] (b.2.1.trans (by norm_num)))
  obtain ⟨tq, tk⟩ := val_turned ok hD H (fun p m => (su p m).1) fun p m => (su p m).2
  obtain ⟨q, k, v⟩ := stored f ok S hot G M (a := a) (s := s) pl hg hh hp hd
  have T1 := T1 [a, s, r, e gA, e hA, e pA, e cA]
  have k' := keys_fill (y := turnedK i) (K := [hA, pA, cA]) (H.tok _) (T2 [a, s, r, e hA, e pA, e cA]) tk (op "v") k.1 (k.2.trans (by norm_num)) ((S.sums (G _ _ tl) hg hh hp hd).2.2.trans (by norm_num))
  have ql : W ⟨.cell, i, "q"⟩ (vals e (laced [pA, cA])) = _ := (congrArg _ (H.tok _)).trans q.1
  refine ⟨⟨tab_of (by values [H.tok]; exact T1.1) (zero_cons.2 ⟨rounded_fill (by values [H.tok]; exact T1.2) tq ql, zero_nil⟩) (List.forall_mem_singleton.2 (abs_le.1 (ql ▸ q.2.trans (by norm_num)))), k'.1, show Zero _ W e from ?_, nofun, nofun⟩, fun m => ?_,
    by rw [H.tok]; exact q.1 ▸ q.2, by rw [H.tok]; exact k.1 ▸ k.2⟩
  · have k2 := k'.2
    values [project, H.tok, op, sm "q" (us := [gA, hA, pA, cA]) (by simp), keyTable, Ints.keys, tab, Nat.reduceAdd, su _ hp, v] at k2 ⊢
    exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq (k2 ▸ rfl)⟩
  · have sm : (((held i "o/value" (tok room [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W e = ∑ g ∈ range (Z.g + 1), ∑ h ∈ range (Z.h + 1), ∑ p ∈ range 2, ∑ k ∈ range 64,
        attended c (isFar (W.weights i)) (W.weights i "words/o" [g, h]) (score (W.weights 0) (W.weights i) (X (request a)) (time a s r) g h) (value (W.weights i) (X (request a)) · h p k) (time a s r) * W.weights i "o" [e channel, g, h, p, k] :=
      H.sum gA rfl fun g hg H => H.sum hA rfl fun k hk H => H.sum pA rfl fun p _ H => H.sum cA rfl fun d _ H => by
        values [List.foldr_nil, H.tok]
        simp [(out_kept f ok (given_good f ok S hot G) J (a := a) (s := s) (p := p) (d := d) pl hg hk).2]; exact .inl rfl
    values [Sized.output, up, one_mul, sm, H.tok, st.1, (st.2 _ (Nat.lt_succ_of_le (H.ok channel))).1, m]
    exact dvd_eq rfl
end
open Menu (Family layers wide Mask)
variable [Menu.Depth]
attribute [local irreducible] Mask.live
variable (c) in
/-- The input of the norm that ends layer i. -/
def entering (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => let _ := shape (i + 1) w; ending (w 0) (w (i + 1)) (middle c (w 0) (w (i + 1)) (rows c w u i) t)
theorem rows_eq (w u i t) : rows c w u i t = (@outer (shape i w) i).row (w i) (entering c w u i t) := by cases i <;> rfl
variable [Deal] {w : Tensors} (f : fair c) (k : fits c) (T : (family c).Tidy w) (fm : (family c).Format w) {n} (deep : (family c).Deep w n)
include f k T fm deep
theorem good (hi : i ≤ n) : let _ := shape i w; ∃ L, Closes (w i) i L ∧ ∀ u, (∀ t d, |u t d| ≤ (Menu.most : ℤ)) → ∀ t < 2 ^ 17, ∑ d ∈ range (Shape.c + 1), entering c w u i t d ^ 2 ≤ L ^ 2 ∧ Good (w 0) (rows c w u i t) := by
  intro Z; let _ := dial c; obtain ⟨k0, k1, -⟩ := of_decide_eq_true k; have T' := tidy_old T
  suffices z : ∃ L, _ ∧ ∀ u, (∀ t d, |u t d| ≤ (Menu.most : ℤ)) → ∀ t < 2 ^ 17, ∑ d ∈ range (Shape.c + 1), entering c w u i t d ^ 2 ≤ L ^ 2 from z.imp fun L z => ⟨z.1, fun u hu t ht => ⟨z.2 u hu t ht, rows_eq .. ▸ (Closes.fits z.1 (roots T' i) (z.2 u hu t ht)).2.2⟩⟩
  have up := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  induction i with
  | zero =>
    obtain ⟨W, hW, rfl, h⟩ := format_old fm; have o := (roots T' 0).2.1
    exact ⟨_, closes k0 k1 hW T' h (Nat.zero_le _) up (List.subset_cons_self ..) (fun _ => mul_comm ..) (mul_nonneg o.1 (by decide)), fun u hu t _ => entries_short (fun c _ => hu t c) o.2⟩
  | succ i ih =>
    have S := sound k0 k1 (hi.trans deep.1) T' (format_old fm) up i.succ_ne_zero
    obtain ⟨L, z⟩ := ih (by omega) ((deep.2 i (by have := deep.1; omega)).trans (if_pos (by omega)))
    exact ⟨_, S.outer, fun u hu t ht => S.ending (middle_le S f (rows_eq .. ▸ (@Closes.fits (shape i w) _ _ _ _ _ _ _ z.1 (roots T' i) (z.2 u hu t ht)).2.2) ht)⟩
theorem ranged {u : ℕ → ℕ → ℤ} (hu : ∀ t d, |u t d| ≤ (Menu.most : ℤ)) (hr : r < 2 ^ 17) : (∀ i ≤ n, ∀ d < Menu.width w, 0 ≤ (family c).code w u i r d ∧ (family c).code w u i r d < 2 ^ 14) ∧
    4096 * (family c).length w ((family c).code w u n r) ≤ (family c).squares.val (ofWeights w) fun _ => 0 := by
  let _ := dial c
  have a i d : 0 ≤ (rows c w u i r).code d ∧ (rows c w u i r).code d < 2 ^ 14 := rows_eq .. ▸ Norm.code_range (@roomy (shape i w) _ _ i).1 d
  have b := ((good f k T fm deep le_rfl).choose_spec.2 u hu r hr).2.2.2.1; have o := (roots (tidy_old T) 0).2.1.1
  have p {x : ℤ} (h : 0 ≤ x ∧ x < 2 ^ 14) : Menu.Form.of (-2049, 0 :: 1 :: (List.range 12).map (2 ^ ·)) x = (sixteenths x + 3) / 8 := by
    simp only [Menu.Form.of, weigh, weigh_range, zero_add, Nat.reduceAdd, ← bit_div x 2]
    have := spell_bit (x / 2 ^ 2) 12; simp only [spell, zero_add] at this
    rw [this, bit, bit, sixteenths]; omega
  refine ⟨fun i _ d _ => a i d, ?_⟩
  rw [show (shape n w).c + 1 = Menu.width w from Nat.sub_add_cancel T.width.2] at b
  simp only [Family.length, family, Sized.family, Option.isSome_none, Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.sum_singleton, p (a ..)]
  change _ ≤ 4096 * (across (w 0) + 27649) * (across (w 0) + 27649)
  linarith
theorem filled (ok : Deal.ok) {u : ℕ → ℕ → ℕ → ℤ} (hu : ∀ ρ t d, |u ρ t d| ≤ (Menu.most : ℤ)) : Fills (Keyed layerKeys) fun W => Based (tiles room ++ (numbers ++ Deal.data)) W → W.weights = w → Filled W Menu.channel.top u → (family c).Streamed room W →
    (∀ i ≤ n, ∀ e, Ok e → e Menu.channel < Menu.width w → spell ((Menu.stream room i).bits W e) 0 14 = (family c).code w (u (request (e room.card))) i (clock e) (e Menu.channel)) → ∀ i ≤ n, ∀ e, Ok e → let _ := shape i w
    (layer c i).At W e ∧ (i ≠ 0 → ((promisedWhole room i).At W e ∧ (inner.inner room i none).own.At W e) ∧ (w i "mask/ints/experts" [0] = 1 → (routing room i).At W e ∧ (promisedPart room i).At W e) ∧ (isFar (w i) → (farAll c i).At W e)) := by
  let _ := dial c; have _ : Dial.Sound := ⟨fun _ e => Option.some.inj e ▸ (of_decide_eq_true f).1⟩; have _ : Sized.Halved room := @Folds.mk _ (Sized.folded room) _ fun _ => ⟨rfl, le_rfl⟩
  let X (i ρ) := rows c w (u ρ) (i - 1)
  let V (i a s r) := middle (Z := shape i w) c (w 0) (w i) (X i (request a)) (time a s r)
  let E (i a s r) := entering c w (u (request a)) i (time a s r)
  let Y (i) := given (Z := shape i w) (w 0) (w i) (X i)
  refine (Fills.layers fun i => letI := shape i w; (made (keys := closingKeys) i (closingTables i (w i) (E i)) (closingStores i (w i) (E i)) rfl).appendAt
    ((made (keys := projectKeys) i (projectTables (w 0) (w i) (X i)) (projectStores (w 0) (w i) (X i)) rfl).appendAt ((made (keys := rowKeys) i ((Y i).rowTables c) ((Y i).rowStores c) rfl).appendAt
    ((made (keys := innerKeys) i (innerTables (w 0) (w i) (V i)) (innerStores (w 0) (w i) (V i)) rfl).appendAt
    ((made (keys := halfKeys "") i (halfTables (w i) (fun a s t d => inner.code (w i) (V i a s t) d / 8) "" fun _ _ _ => []) (halfStores (w i) (fun a s t d => inner.code (w i) (V i a s t) d / 8) "" fun _ _ _ => []) rfl).appendAt
    ((made (keys := halfKeys "routed_") i (halfTables (w i) (fun a s t => shared (w 0) (w i) (inner.code (w i) (V i a s t))) "routed_" fun a s t => [best (w 0) (w i) (V i a s t)])
      (halfStores (w i) (fun a s t => shared (w 0) (w i) (inner.code (w i) (V i a s t))) "routed_" fun a s t => [best (w 0) (w i) (V i a s t)]) rfl).appendAt
      (made (keys := farKeys) i ((Y (i % 1024)).farTables c (i / 1024 - 1)) ((Y (i % 1024)).farStores c (i / 1024 - 1)) rfl))))))).imp ?_
  rintro W M both rfl start S code i hi e he Z
  have T' := tidy_old T; obtain ⟨k0, k1, -⟩ := of_decide_eq_true k
  have based : Based (tiles room ++ Deal.data) W := both.mono (List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (List.mem_append_right _ m)⟩)
  have H : Here room _ _ _ e := ⟨he, rfl, rfl, rfl⟩; have pl := place he
  generalize e room.card = a, e room.slot = s, row room e = r at H pl
  have tl := (time_lt (a := a) (s := s) ok pl.2.2).1
  have up (i) (hi : i ≤ n) := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  have cl (i) (hi : i ≤ n) := (good f k T fm deep hi).elim fun _ g => closing_fill (Z := shape i W.weights) (B := room) (a := a) (s := s) (M i).1 rfl g.1 (roots T' i) (g.2 _ (hu _) _ tl).1
  have st (j) (hj : j ≤ n) {e} (H : Here room a s r e) : let b := planes W ⟨.cell, j, "stream"⟩ [a, s, r, e channel]; let x := (X (j + 1) (request a) (time a s r)).code (e channel)
      Bits b 14 ∧ spell b 0 14 = x ∧ W ⟨.cell, j, "stream/x"⟩ [a, s, r, e channel] = sixteenths x ∧ W ⟨.cell, j, "stream/features"⟩ [a, s, r, e three, e channel] = codeFinest.feature (x / 8) (e three) := by
    have p := streamed T' S (hj.trans deep.1) i H.ok
    have l : e channel ≤ Menu.width W.weights - 1 := H.ok channel
    have H' := H.update Menu.channel (i := e channel) (Nat.le_of_lt_succ (l.trans_lt (shape_ok i _).1))
    have q := code j hj _ H'.ok (by have := T.width.2; rw [update_self]; omega)
    values [clock, show Menu.stream room j = Ints.cell j "stream" _ from rfl, H'.tok, H'.card, H'.slot, H'.row] at q
    values [Norm.stream, Norm.x, show (outer j).channel = channel from rfl, H.tok, q] at p
    exact ⟨p.1, q, p.2⟩
  have cs v := have p := st i hi H; (cl i hi).2 H v p.1 (p.2.1.trans (congrArg (Ints.Row.code · _) (rows_eq ..))) (p.2.2.1.trans (congrArg (sixteenths <| Ints.Row.code · _) (rows_eq ..)))
  obtain _ | i := i
  · exact ⟨.all (List.forall_mem_singleton.2 (cs fun d hd => start _ pl.1 _ pl.2.1 _ pl.2.2 d (Nat.le_of_lt_succ (hd.trans_le (shape_ok 0 _).1)))), nofun⟩
  have A := sound k0 k1 (hi.trans deep.1) T' (format_old fm) (up _ hi) i.succ_ne_zero; have ht := hot k T fm (hi.trans deep.1) (up _ hi) i.succ_ne_zero
  have G (ρ t h) : Good _ (X (i + 1) ρ t) := ((good f k T fm deep (Nat.le_of_succ_le hi)).choose_spec.2 (u ρ) (hu ρ) t h).2
  obtain ⟨p1, p3, p4, p5⟩ := heads_fill f ok based A ht G (M _).2.1 (fun e => (val_awake e).trans (up i (by omega))) (M _).2.2.1 H
    ⟨(cl i (by omega)).1.trans (congrArg Ints.Row.carry (rows_eq ..).symm), fun d hd => ⟨by simpa using (st i (by omega) (H.update channel (Nat.le_of_lt_succ hd))).2.2.1,
      fun j hj => by simpa using (st i (by omega) ((H.update three (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hd))).2.2.2⟩⟩
  have ly := Menu.layers_le.2; have := deep.1
  obtain ⟨p2, p6⟩ := attends_fill f ok (given_good f ok A ht G) based (M _).2.2.1 (given_held f ok A ht G (M _).2.1) (fun _ l _ => by
    have := (M (farLayer (i + 1) l)).2.2.2.2.2.2
    rwa [show farLayer (i + 1) l % 1024 = i + 1 by unfold farLayer; omega, show farLayer (i + 1) l / 1024 - 1 = l by unfold farLayer; omega] at this) (fun _ => (far_is T (hi.trans deep.1) i.succ_ne_zero).1) fun _ _ => rfl
  obtain ⟨q1, q2, q3, q4, q5⟩ := block_fill H A rfl rfl (both.mono fun _ m => List.mem_append_right _ (List.mem_append_left _ m)) (M _).2.2.2.1 (M _).2.2.2.2.1 (M _).2.2.2.2.2.1 (middle_le A f (G _ _ tl) tl)
  refine ⟨.all ?_, fun _ => ⟨⟨⟨nofun, nofun, List.forall_mem_cons.2 ⟨abs_le.1 p4, List.forall_mem_cons.2 ⟨abs_le.1 p5, List.forall_mem_singleton.2 (abs_le.1 q3)⟩⟩⟩, q4⟩, q5, fun u => p6 u e he⟩⟩
  simp only [if_neg i.succ_ne_zero, List.forall_mem_cons]
  exact ⟨cs fun d hd => (q2 d hd).2, p1.1, p1.2.1, p1.2.2, p2 e he, q1.1, q1.2.1, q1.2.2 (p3 (q2 _ (Nat.lt_succ_of_le (he _))).1), nofun⟩
end KL.Reach.Int
