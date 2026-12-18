-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanFill.lean: the scan's tables can always be filled. -/
import KL.MixScanSizes
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Scan
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {K : Scan} {Z : Frame} {B : Batch} {i : ℕ} {w : Layer} {X : ℕ → ℕ → ℕ → ℕ → ℚ} (S : Starts) (ok : K.ok) (hZ : Z.width < 2 ^ 14) (hw : Plain Z w) (fit : K.Fit w) (hX : ∀ a s t d, Short (X a s t d))
attribute [-simp] Ends.Model.bits_eq
/-- Every row, in its own request. -/
def Everywhere [Reach] (K : Scan) (Z : Frame) (B : Batch) (S : Starts) (W L : World) (i : ℕ) (w : Layer) (x : Dy) (X : ℕ → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ a s t, let o := B.start S a s t; Rows K Z B S W L i w x a s o (t - o) fun r => X a s (o + r)
theorem own_row {a s t e} (H : Here B a s t e) : Here B a s (B.start S a s t + (t - B.start S a s t)) e := by rwa [Nat.add_sub_cancel' start_le]
set_option maxRecDepth 100000 in
theorem points (x) : (K.marginSum Z B i ⟨x, 133⟩).point = 570 ∧ (K.scanEx B i).point = 474 ∧ ∀ key l, (convEx Z B i ⟨x, 133⟩ key l).point = 680 := ⟨rfl, rfl, fun _ _ => rfl⟩
include ok hZ hw fit hX
theorem words_fill [Reach] : FillAt i (([(.cell, "scan_steps")] ++ [(.cell, "scan_curves")]) ++ ([(.cell, "scan_state")] ++ ([(.cell, "scan_marks")] ++ codedTags scanMargin "scan_margins" "scan_margin"))) fun L =>
    ∀ W x, x.point = 133 → Everywhere K Z B S W L i w x X → (∀ R ∈ K.worded Z B i x, R.Hold L) ∧ (K.margins B i).hashed.Hold L := by
  let o := B.start S; let Y a s t r := X a s (o a s t + r); let D a s t := decays Z w (Y a s t); let n := ageBits B
  obtain ⟨g0, m0, hm, -⟩ := of_decide_eq_true ok
  choose p q r ly using fun a s t g h => placed hZ hw (X := Y a s t) (fun _ => hX _ _ _) g h (t - o a s t)
  have hi a s t g h := height_is hZ hw (X := Y a s t) (fun _ => hX _ _ _) g h (t - o a s t)
  have dl (a s t g h j) : 0 ≤ D a s t g h j ∧ D a s t g h j ≤ 2 ^ 53 := fading_le _
  choose d d0 d1 using fun a s t g h => state_lay (n := n) (A := log Z w (Y a s t) g h (t - o a s t) + max (-2 ^ 27) (min (2 ^ 27) ⌊rate w g h⌋)) (g := fun k => prior (D a s t g h) (t - o a s t) k % 2 ^ n)
    (by have := hi a s t g h; rw [abs_le]; omega) (walk_lt (D a s t g h) (t - o a s t)) (jump_is (dl a s t g h) (t - o a s t)).1 fun _ => ⟨Int.emod_nonneg _ (two_pow_pos _).ne', Int.emod_lt_of_pos _ (two_pow_pos _)⟩
  choose b bd b1 using fun a s t g h => steps_lay (ly a s t g h).1 (hi a s t g h).2 (d0 a s t g h)
  have b0 a s t g h := (bd a s t g h).1
  let M a s t k g h := margin (argument Z w (Y a s t) g h (t - o a s t)) (p a s t g h) (q a s t g h) (r a s t g h) k
  let M' a s t n := if n < 2 * K.heads then M a s t (n / K.heads) (n % K.heads / K.members) (n % K.heads % K.members) else 0
  refine (((FillAt.table _ (b := fun l => b (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0)) (AllBits.small fun _ => b0 _ _ _ _ _)).and
    (FillAt.table _ (b := fun l k => b (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0) (245 + k)) (AllBits.small fun _ _ _ _ => b0 _ _ _ _ _ _ _ (Nat.lt_succ_self _)))).and
    ((FillAt.table _ (b := fun l k => d (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0) (141 + k)) (AllBits.small fun _ _ _ _ => d0 _ _ _ _ _ _ _ (Nat.lt_succ_self _))).and
    ((FillAt.table _ (b := fun | [a, s, t, g, h, k, m], j => let E := edgeAt (D a s t g h) (o a s t) (t - o a s t) k; if m = if j = 0 then E / 32 else E % 32 then 1 else 0 | _, _ => 0) fun _ _ => by
      split; swap; · simp
      dsimp only; rw [apply_ite abs]; exact (ite_le_sup ..).trans (by simp)).and
    (coded_fill (ixs := tok B [K.seat]) (by listed) fun | [a, s, t, n] => M' a s t n | _ => 0)))).imp ?_
  rintro L ⟨⟨hb, hc⟩, hd, hk, mg⟩ W x xp C
  have raw (u e) : AllBits (Cell.bits ⟨⟨.cell, i, "scan_steps"⟩, u⟩ L e) ∧ AllBits (Cell.bits ⟨⟨.cell, i, "scan_curves"⟩, u⟩ L e) ∧ AllBits (Cell.bits ⟨⟨.cell, i, "scan_state"⟩, u⟩ L e) :=
    ⟨hb u e ▸ b0 _ _ _ _ _, hc u e ▸ fun _ _ _ => b0 _ _ _ _ _ _ _ (Nat.lt_succ_self _), hd u e ▸ fun _ _ _ => d0 _ _ _ _ _ _ _ (Nat.lt_succ_self _)⟩
  have P := (C 0 0 0).pub; obtain ⟨-, n1, n2⟩ := age_bits P.ok.broad
  replace hb {a s t e} (H : Here B a s t e) : (K.steps B i).bits L e = b a s t (e K.group) (e K.member) := funext fun k => by
    unfold Spliced.bits; split <;> rename_i c; exacts [(congrFun (hb _ e) _).trans (by rw [steps, H.tok, zero_add]; rfl), (congrFun (hc _ e) _).trans (by rw [show 245 + (k - (K.steps B i).cut) = k from Nat.add_sub_cancel' (not_lt.1 c), steps, H.tok]; rfl)]
  replace hd {a s t e} (H : Here B a s t e) : (K.state B i).bits L e = d a s t (e K.group) (e K.member) := funext fun k => by
    unfold Spliced.bits; split <;> rename_i c; exacts [(congrFun (hc _ e) _).trans (by rw [state, H.tok, ← add_assoc]; exact (bd ..).2 k c), (congrFun (hd _ e) _).trans (by rw [show 141 + (k - (K.state B i).cut) = k from Nat.add_sub_cancel' (not_lt.1 c), state, H.tok]; rfl)]
  have mk {a s t e} (H : Here B a s t e) : Marked B (marksAt L i a s t (e K.group) (e K.member)) (edgeAt (D a s t (e K.group) (e K.member)) (o a s t) (t - o a s t)) := fun k _ =>
    ⟨by have := H.span P.ok; have : o a s t ≤ t := start_le; unfold edgeAt; split <;> omega, fun m _ => have := congrFun (hk (List.map .num [a, s, t, e K.group, e K.member, k, m]) e); ⟨this 0, this 1⟩⟩
  have ag {a s t e} (H : Here B a s t e) : let A := age (D a s t (e K.group) (e K.member)) (t - o a s t); (K.ages B i).val L e = A 0 + (4 ^ n * A 1 + 4 ^ (n * 2) * A 2) := by
    intro A
    have u (k) (l : k < 3) : (A k : ℤ) = t * (old k).val (d a s t (e K.group) (e K.member)) - edgeAt (D a s t (e K.group) (e K.member)) (o a s t) (t - o a s t) k := by
      have : A k ≤ _ := age_le ..; have : A k = _ := age_eq _ _ l; have : o a s t ≤ t := start_le
      simp only [old, State.among (d1 ..).2.2.2.1, edgeAt, decide_eq_true_eq, A] at *; split_ifs at * <;> omega
    rw [ages_val P H (mk H), hd H, digits_val, u 0 (by omega), u 1 (by omega), u 2 (by omega)]; ring
  have mv {a s t e} (H : Here B a s t e) : (K.marginSum Z B i x).val L e = M' a s t (e K.seat) := seat_val ok H fun e G => by
    rw [(C a s t).margin_at le_rfl (own_row S G) (hb G ▸ (b1 ..).2.1) (ly ..).1.2.2.1, hb G, (b1 ..).2.2.1]
  replace mg {a s t e} (H : Here B a s t e) := mg e (K.marginSum Z B i x) (by obtain ⟨_, _⟩ := x; cases xp; exact (points _).1.le) (by rw [H.tok]; exact mv H) (by
    have : 0 ≤ M' a s t (e K.seat) ∧ M' a s t (e K.seat) ≤ 2 ^ 274 := by simp only [M']; split; exacts [((ly ..).margin _).1, by simp]
    rw [H.tok]; exact ⟨(abs_of_nonneg this.1).trans_le this.2, fun _ => .inr this.1⟩)
  refine ⟨fun R m e he => ?_, fun e he => Site.hashed_of (mg (here he)).2⟩
  obtain ⟨a, s, t, H⟩ : ∃ a s t, Here B a s t e := ⟨_, _, _, here he⟩
  have sp := H.span P.ok; have le : o a s t ≤ t := start_le
  obtain ⟨z, hz, zl⟩ := fit.2 _ (Nat.lt_of_le_sub_one g0 (he K.group)) _ (Nat.lt_of_le_sub_one m0 (he K.member))
  obtain ⟨u1, u2, u3, u4⟩ := b1 a s t (e K.group) (e K.member); obtain ⟨v1, v2, v3, v4, v5⟩ := d1 a s t (e K.group) (e K.member)
  obtain ⟨_, _, y, -, lg, -⟩ := steps_read (b0 _ _ _ _ _ _) u1
  rw [state_eq y.1 u2.1, state_eq y.2 u2.2, u3, ← (ly ..).softly.1, ← log] at lg
  rw [show max _ _ = ⌊rate w (e K.group) (e K.member)⌋ by rw [hz, Int.floor_intCast, abs_le] at *; omega] at v2
  obtain ⟨dc, ⟨-, -, dp⟩, -⟩ := state_read (d0 _ _ _ _ _ _) v1
  replace v5 k l := (v5 k l).trans (Int.emod_eq_of_lt (by positivity) (by have := age_le (D a s t (e K.group) (e K.member)) (t - o a s t - 1) k; simp only [prior, n]; split <;> omega))
  have pv : let c := D a s t (e K.group) (e K.member); let τ := t - o a s t; (previous B (fine.on (K.state B i))).val L e = (if τ = 0 then 0 else (walk c (τ - 1)).1) ∧
      (previous B (K.ages B i)).val L e = prior c τ 0 + (4 ^ n * prior c τ 1 + 4 ^ (n * 2) * prior c τ 2) := by
    simp only [previous_val P H, prior, ex_val, show t = B.start S a s t ↔ t - o a s t = 0 by simp only [o] at *; omega]; split_ifs with c; · simp
    have G := (here_far H (j := t - 1) (by omega)).1; have k : o a s (t - 1) = o a s t := start_between (by simp only [o] at *; omega) (by omega)
    rw [hd G, (d1 ..).2.2.1, ag G]; simp [D, Y, k, Nat.sub_right_comm]
  revert R; simp only [worded, List.forall_mem_cons]
  refine ⟨laid_of (raw ..).1 (raw ..).2.1 (hb H ▸ u1), laid_of (raw ..).2.1 (raw ..).2.2 (hd H ▸ v1), ⟨⟨nofun, List.forall_mem_singleton.2 fun j _ => by rw [show (K.marks B i).bits L e = _ from hk _ e, H.tok]; exact (ite_eq_or_eq ..).symm, nofun⟩, nofun, nofun, nofun⟩,
    ⟨⟨dvd_of (List.forall_mem_append.2 ⟨?_, ?_⟩), nofun, nofun⟩, nofun, nofun, nofun⟩, (mg H).1, exactly_of (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩), nofun⟩
  · have y := mk H _ (Nat.lt_succ_of_le (he edge)); have j := (jump_is (dl a s t (e K.group) (e K.member)) (t - o a s t)).2
    have ae (k) (l : k < 3) := congrArg (Nat.cast (R := ℤ)) (age_eq (D a s t (e K.group) (e K.member)) (t - o a s t) l)
    simp only [List.forall_mem_cons, Ex.val_sub, (mark_sums P H).1]
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, ex_val, never_val, pv, ag H, hb H, hd H, digits_val, moved_val v4, (opening_val P H).1, dc, lg, u4, ← dp, v2, v3, Lin.val_add, Lin.val_mul, State.state v4, j,
      ae 0 (by omega), ae 1 (by omega), ae 2 (by omega), fun k (l : k < 3) j => v5 (k - j) (by omega), v5, Nat.reduceLT, n]
    refine ⟨?_, by push_cast; ring, by ring, by simp only [o] at *; split_ifs <;> first | omega | simp [D], sub_self _, nofun⟩
    rw [sum_congr rfl fun m l => (y.2 m (mem_range.1 l)).1, sum_congr rfl fun m l => (y.2 m (mem_range.1 l)).2, sum_ite_eq', sum_ite_eq', if_pos (by simp only [mem_range]; omega), if_pos (by simp only [mem_range]; omega)]; ring
  · split; swap; · nofun
    rw [List.forall_mem_singleton, (mark_sums P H).2]
    exact sum_eq_zero fun k m => (sum_hot (by omega) (fun j l => ((mk H k (mem_range.1 m)).2 j l).2) _).trans (if_neg (by omega))
  · refine (val_sum ..).trans (sum_eq_zero fun j m => ?_)
    have G := H.update K.seat (Nat.le_of_lt_succ (mem_range.1 m)); have fine : (K.margins B i).entry.ok := show scanMargin.ok by decide +kernel
    rw [val_whole, Ex.val_mul, Site.val_form, show Lin.val _ scanMargin.zero = _ from ((Site.loose fine le_rfl (mg G).1).1.sign rfl fine).2, mv G]
    simp [known, (data_val P).2.2.2.2.2.2.2 j (Nat.le_of_lt_succ (mem_range.1 m))]
    exact fun y c => ((ly ..).margin _).2 c ((if_pos ((Nat.div_lt_iff_lt_mul (by rw [← hm]; positivity)).1 (c.trans_lt one_lt_two))).symm.trans y)
  rw [val_sub, val_add, (C a s t).rate_val le_rfl (own_row S H), val_whole, val_whole, ex_val, ex_val, hb H, hd H, lg, v2, hz]; simp
theorem fill [Reach] : FillAt i tags fun L => ∀ W x, x.point = 133 → Everywhere K Z B S W L i w x X → ∀ R ∈ K.ruled Z B i x ++ K.kept Z B i x, R.Hold L := by
  classical
  let o := B.start S; let Y a s t r := X a s (o a s t + r); let τ a s t := t - o a s t; let f a s t c g := floor Z w (Y a s t) c g (τ a s t); let v a s t c g k := full Z w (Y a s t) c g k (τ a s t) / unit (f a s t c g)
  let top a s t c g k : ℤ := if Within (v a s t c g k) 13 then 0 else 1
  have sh a s t : ∀ r d, Short (Y a s t r d) := fun _ => hX _ _ _
  have wd : K.frame.width < 2 ^ 14 := by obtain ⟨g, -, h, l⟩ := of_decide_eq_true ok; have := Nat.le_mul_of_pos_left K.members g; simp only [frame]; omega
  let win a s t g h j := let d := decays Z w (Y a s t) g h; if o a s t ≤ j ∧ j ≤ o a s t + τ a s t then window ((walk d (τ a s t)).2 - (walk d (j - o a s t)).2) else 0
  let fb (l : List ℕ) := pack <| match l with | [a, s, t, c, g] => [(252, hotWord (f a s t c g)), (8, ∑ k ∈ range 128, top a s t c g k - if f a s t c g = 0 then 0 else 1)] | _ => []
  refine ((words_fill (B := B) S ok hZ hw fit hX).and (((FillAt.table _ (b := fb) (AllBits.small fun _ _ _ _ => pack_bit ..)).and (FillAt.table _ (b := fun l k => fb l (252 + k)) (AllBits.small fun _ _ _ _ => pack_bit ..))).and
    ((single_fill (ixs := tok B [] ++ K.channels) (by listed) (fun | [a, s, t, g, c] => product Z w (Y a s t) "scan_z" [g, c] (τ a s t) | _ => 0) fun _ => false).and
    ((double_fill (ixs := tok B [] ++ K.channels) (by listed) (by listed) (fun | [a, s, t, g, c] => conv Z w (Y a s t) "scan_x" [g, c] (τ a s t) | _ => 0)
      (fun | [a, s, t, g, c] => silu (conv Z w (Y a s t) "scan_x" [g, c] (τ a s t)) * (rising.at (height Z w (Y a s t) g (c / 64) (τ a s t)) / 2 ^ 13) | _ => 0) (n := 154) (w := 227)).and
    ((double_fill' (ixs := tok B [] ++ K.sides) (by listed) (by listed) (fun | [a, s, t, c, g, k] => conv Z w (Y a s t) "scan_bc" [c, g, k] (τ a s t) | _ => 0) (fun | [a, s, t, c, g, k] => v a s t c g k | _ => 0) (n := 154) (w := 198)).and
    (((long_fill _ 474 fun | [a, s, t, g, c] => scanned Z w (Y a s t) g c (τ a s t) | _ => 0).and ((long_fill _ 0 fun | [a, s, t, g, h] => asked Z w (Y a s t) g h (τ a s t) | _ => 0).and
      ((long_fill _ 133 fun | [a, s, t, c, g] => unit (f a s t c g) | _ => 0).and ((long_fill _ 16 fun | [a, s, t, g, h, p, q] => win a s t g h (32 * p + q) | _ => 0).and
      (long_fill _ 0 fun | [a, s, t, g, h] => (2 ^ (height Z w (Y a s t) g h (τ a s t) / 2 ^ 20 + 40).toNat : ℤ) | _ => 0))))).and
    ((coded_fill (ixs := tok B [] ++ K.channels) (by listed) fun | [a, s, t, g, c] => silu (product Z w (Y a s t) "scan_z" [g, c] (τ a s t)) * scanned Z w (Y a s t) g c (τ a s t) | _ => 0).and
    (norm_fill (Z := Z) (B := B) wd ⟨hw.short _, fit.1⟩ (X := fun l => passed Z w (Y (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) (τ (l.getD 0 0) (l.getD 1 0) (l.getD 2 0))) fun _ _ => blunt_short _)))))))).imp ?_
  rintro L ⟨R, ⟨fl, cn⟩, z, y, bc, ⟨sc, f1, f2, f3, f4⟩, g, nm⟩ W ⟨x, _⟩ rfl C
  replace R := R W _ rfl C
  have ix {a s t e} (H : Here B a s t e) : vals e (tok B [] ++ K.channels) = [a, s, t, e K.group, 64 * e K.member + e lane64] ∧ vals e (tok B [] ++ K.sides) = [a, s, t, e which, e K.group, e states] := by
    simp [channels, sides, H.card, H.slot, H.row]
  have fi a s t c g := (floor_iff (floor_is c g (τ a s t)).1).1 (rfl : f a s t c g = _)
  have raw (u e) : AllBits (Cell.bits ⟨⟨.cell, i, "scan_floors"⟩, u⟩ L e) ∧ AllBits (Cell.bits ⟨⟨.cell, i, "scan_counts"⟩, u⟩ L e) := ⟨fl u e ▸ fun _ _ _ => pack_bit .., cn u e ▸ fun _ _ _ => pack_bit ..⟩
  replace fl {a s t e} (H : Here B a s t e) : let b := (K.floors B i).bits L e; let n := f a s t (e which) (e K.group)
      AllBits b ∧ Lin.State b 0 252 n ∧ spell b 252 8 = ∑ k ∈ range 128, top a s t (e which) (e K.group) k - if n = 0 then 0 else 1 := by
    intro b n
    have hb : b = fb [a, s, t, e which, e K.group] := funext fun k => by
      rw [← show vals e (K.floors B i).ixs = [a, s, t, e which, e K.group] by simp [floors, H.card, H.slot, H.row]]
      unfold b Spliced.bits; split <;> rename_i c; exacts [(congrFun (fl _ e) _).trans (congrArg _ (zero_add _)), (congrFun (cn _ e) _).trans (congrArg _ (Nat.add_sub_cancel' (not_lt.1 c)))]
    have al : AllBits b := fun _ _ _ => hb ▸ pack_bit ..
    obtain ⟨s1, s2, -⟩ := spells_pack _ 0 fun j => (congrFun hb _).trans (by rw [zero_add])
    have c : Bits (top a s t (e which) (e K.group)) 128 := fun _ _ => ite_eq_or_eq ..
    have := c.sum
    refine ⟨al, state_of al (floor_is ..).1 s1, s2 ?_ (by dsimp only; omega)⟩
    obtain u | ⟨k, m, u⟩ := (fi a s t (e which) (e K.group)).2; · exact (if_pos u).symm ▸ by omega
    have := (if_neg u).ge.trans (single_le_sum (fun j m => (c.le (mem_range.1 m)).1) (mem_range.2 m)); dsimp only; omega
  have gt {a s t e} (H : Here B a s t e) := z e (times Z i (first Z B i ⟨x, 133⟩) "scan_z" K.channels) (le_of_eq rfl) (by rw [(ix H).1]; exact ((C a s t).prod le_rfl (own_row S H) "scan_z" K.channels).trans (by simp [channels]; rfl))
    (by rw [(ix H).1]; exact ⟨(product_le hZ hw (sh _ _ _) ..).trans (show _ ≤ 2 ^ (270 : ℤ) by norm_num), by simp [gateEntry]⟩)
  replace y {a s t e} (H : Here B a s t e) := y e (convEx Z B i ⟨x, 133⟩ "scan_x" K.channels) ((points (K := K) x).2.2 ..).le (by rw [(ix H).1]; exact ((C a s t).conv_val le_rfl (own_row S H)).1) (by rw [(ix H).1]; exact conv_fits hZ hw (sh _ _ _) ..)
  have y' {a s t e} (H : Here B a s t e) := (y H).2 ((K.xGates B i).value * ⟨up.out.on (K.steps B i), 13⟩) (le_of_eq rfl) (by rw [(ix H).1]; exact (C a s t).x_sum le_rfl (own_row S H) ((C a s t).walks R.1 _ le_rfl _ (own_row S H)).2 (y H).1.1) (by
    have u (j) : (0 : ℚ) ≤ rising.at j ∧ (rising.at j : ℚ) ≤ 2 ^ 14 := by exact_mod_cast (at_le j).2.1
    rw [(ix H).1]; exact ⟨(mul_le (B := 2) (silu_le _) ((abs_of_nonneg (div_nonneg (u _).1 (by positivity))).trans_le ((div_le_iff₀ (by positivity)).2 ((u _).2.trans_eq (by norm_num))))).trans (show _ ≤ (2 : ℚ) ^ (148 : ℕ) by norm_num), by simp [scanX]⟩)
  replace bc {a s t e} (H : Here B a s t e) := bc e (convEx Z B i ⟨x, 133⟩ "scan_bc" K.sides) ((points (K := K) x).2.2 ..).le (by rw [(ix H).2]; exact ((C a s t).conv_val le_rfl (own_row S H)).2) (by rw [(ix H).2]; exact .inl (conv_fits hZ hw (sh _ _ _) ..))
  have bv {a s t e} (H : Here B a s t e) : _ = v a s t (e which) (e K.group) (e states) := (C a s t).bc_sum le_rfl (own_row S H) (fl H).2.1 (bc H).1.1
  have bc' {a s t e} (H : Here B a s t e) := (bc H).2 ((K.bcGates B i).value * ⟨(Lin.pick 0 252 fun j => 2 ^ (252 - j)).on (K.floors B i), 119⟩) (le_of_eq rfl) (by rw [(ix H).2]; exact bv H) (by rw [(ix H).2]; exact .inr (.inr (.inl ⟨rfl, (fi ..).1 _ (Nat.lt_succ_of_le (H.ok states))⟩)))
  have E : ∀ R ∈ K.entered Z B i ⟨x, 133⟩, R.Hold L := fun R m e he => by
    have H := here (B := B) he; revert R; simp only [entered, plated, List.map, List.cons_append, List.nil_append, List.forall_mem_cons]
    refine ⟨both_of (gt H).1 (exactly_of nofun), both_of (y H).1.1 (y' H).1, both_of (bc H).1.1 (bc' H).1, laid_of (raw ..).1 (raw ..).2 (List.forall_mem_singleton.2 (State.hot (fl H).2.1)), exactly_of (List.forall_mem_singleton.2 ?_), nofun⟩
    rw [val_add, total_here H states rfl (f := (top (e B.card) (e B.slot) (row B e) (e which) (e K.group) ·)) fun k _ G => by
      have := (rounded (c := K.lows B i) (bc' G).1 (by listed)).2.2; rw [bv G] at this; rcases this with c | c <;> simp at c <;> simp [top, c]]
    simp [State.among (fl H).2.1, (fl H).2.2]; split <;> ring
  have T a s t r hr e H := And.intro ((C a s t).walks R.1 r hr e H).2 ((C a s t).kept hr H ((C a s t).walks R.1 r hr e H).2 E)
  have sv {a s t e} (H : Here B a s t e) := (C a s t).scan_val le_rfl (own_row S H) (T a s t)
  replace sc {a s t e} (H : Here B a s t e) : (K.scans B i).val L e = scanned Z w (Y a s t) (e K.group) (64 * e K.member + e lane64) (τ a s t) := by rw [scans, val_long, (ix H).1]; exact sc [_, _, _, _, _] ((points (K := K) (Z := Z) (B := B) (i := i) x).2.1 ▸ ⟨_, (sv H).symm⟩)
  have fa e (he : Ok e) : ∀ y ∈ K.factors B i, y.val L e = 0 := by
    have H := here (B := B) he; have A := (T _ _ _ _ le_rfl e (own_row S H)).1; have k : e Axis.key ≤ 31 := he _; have sp := (C 0 0 0).ok.broad.2.2.2.1; have k' : e (Axis.keyspan B) ≤ B.spans - 1 := he _
    have wv := (C ..).win_val le_rfl (own_row S H) A (32 * e (Axis.keyspan B) + e Axis.key) (by omega)
    rw [show KL.Mamba.look B e _ = e by rw [KL.Mamba.look, Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, update_eq_self, update_eq_self]] at wv
    simp only [factors, List.forall_mem_cons, val_sub, sub_eq_zero, byHead, weighs, units, val_long, H.tok, val_whole, ex_val, Lin.val_number, A.asked, A.key.2.2.2]
    refine ⟨f1 [_, _, _, _, _] (.int _), ?_, (f3 [_, _, _, _, _, _, _] ⟨_, wv.symm⟩).trans wv.symm, f4 [_, _, _, _, _] (.int _), nofun⟩
    rw [Dy.val, ex_val, (fl H).2.1.pick, show vals e _ = [e B.card, e B.slot, row B e, e which, e K.group] by simp [floors]]
    exact (f2 _ ⟨2 ^ _, by simp [unit]; rfl⟩).trans (by simp [unit])
  have gv {a s t e} (H : Here B a s t e) := (val_mul ..).trans (congrArg₂ (· * ·) (T a s t _ le_rfl e (own_row S H)).2.z (sc H))
  replace g {a s t e} (H : Here B a s t e) := g e ((K.gates B i).value * K.scans B i) (le_of_eq rfl) (by rw [(ix H).1]; exact gv H) (by
    have sp := H.start (C 0 0 0).ok (C 0 0 0).laid.admits (o := o a s t) rfl; have := Reach.is
    rw [(ix H).1]; exact ⟨(mul_le (silu_le _) (scanned_le hZ hw (sh _ _ _) _ _ (by simp only [τ]; omega))).trans (show _ ≤ (2 : ℚ) ^ (564 : ℕ) by norm_num), by simp [scanGated]⟩)
  simp only [ruled, kept, plated, List.map, List.forall_mem_append, List.forall_mem_cons]
  refine ⟨⟨R.1, E, fun e he => exactly_of (List.forall_mem_cons.2 ⟨by rw [val_sub, sc (here he), (C ..).by_names (own_row S (here he)) fa, sv (here he)]; exact sub_self _, fa e he⟩), fun e he => (g (here he)).1, nm W (C 0 0 0).long fun e he =>
    (C ..).norm_sums (own_row S (here he)) fun e' G k => ?_, nofun⟩, ⟨⟨⟨fun e he => (gt (here he)).2.1, fun e he => both_of (y (here he)).1.2.1 (y' (here he)).2.1, fun e he => both_of (bc (here he)).1.2.1 (bc' (here he)).2.1, nofun⟩,
    R.2, fun e he => Site.hashed_of (g (here he)).2, nofun⟩, fun e he => (gt (here he)).tights, fun e he => (y (here he)).1.tights, fun e he => (y' (here he)).tights, fun e he => (bc (here he)).1.tights, fun e he => (bc' (here he)).tights, nofun⟩,
    fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_singleton.2 ((congrArg _ (Bf16.floored (g (here he)).1 (by listed))).trans_le (by exact_mod_cast (blunt_short _).2)), nofun⟩, nofun⟩
  rw [Nat.add_sub_cancel' start_le] at G
  rw [← k]; exact (Bf16.floored (g G).1 (by listed)).trans (congrArg _ (gv G))
end KL.Bf16.Mix.Scan
