-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A world that has a branch's public data, given weights, and a holder's own numbers. -/
import KL.ClassRules
import KL.Lineup
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL KL.Spec KL.Ends Finset

def Slight (q : Nm × List ℕ × (List ℕ → ℤ)) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → |q.2.2 l| ≤ 2 ^ 126
/-- Public tensors of one name have the same entries, which are small. -/
structure Coherent (D : Data) : Prop where
  (kind : ∀ q ∈ D, q.1.kind = .data) (small : ∀ q ∈ D, Slight q ∨ ∀ l, 2 * |q.2.2 l| < Spec.prime)
  same : ∀ q ∈ D, ∀ q' ∈ D, q.1 = q'.1 → q.2.2 = q'.2.2
/-- The least residue in size. -/
def centred (x : ℤ) : ℤ := x.bmod Spec.prime.toNat
theorem centred_small (x) : 2 * |centred x| < Spec.prime := by
  have a := Int.le_bmod (x := x) (m := Spec.prime.toNat) (by simp [prime_val]); have b := Int.bmod_le (x := x) (m := Spec.prime.toNat) (by simp [prime_val])
  simp only [centred, prime_val, Int.reduceToNat, Nat.cast_ofNat] at *; rcases abs_cases (x.bmod _) with h | h <;> rw [h.1] <;> omega
theorem centred_dvd (x) : Spec.prime ∣ centred x - x := by simpa [centred, prime_val] using Int.dvd_bmod_sub_self (x := x) (m := Spec.prime.toNat)
def baseWorld (D : Data) (w g : Tensors) (own : String → List ℕ → ℤ) : Spec.World := fun n l => match n.kind with
  | .data => centred (Bridge.datum D n l) | .weight => w n.layer n.key l | .guard => g n.layer n.key l | .own => centred (own n.key l) | _ => 0
variable {D E : Data} {w g : Tensors} {own own' : String → List ℕ → ℤ}
theorem baseWorld_weights : (baseWorld D w g own).weights = w := rfl
theorem baseWorld_guard : (baseWorld D w g own).guard = g := rfl
theorem baseWorld_owns (Z) : Owns Z (baseWorld D w g own) own := fun _ _ _ => centred_dvd _
theorem baseWorld_other {n : Nm} (h : n.kind ≠ .own) : baseWorld D w g own' n = baseWorld D w g own n := by
  funext l; unfold baseWorld; split <;> first | rfl | contradiction
theorem baseWorld_small (a : ∀ i k l, 2 * |w i k l| < Spec.prime) (b : ∀ i k l, 2 * |g i k l| < Spec.prime) (n l) :
    2 * |baseWorld D w g own n l| < Spec.prime := by
  unfold baseWorld; split; exacts [centred_small _, a .., b .., centred_small _, by simp [prime_val]]
theorem baseWorld_based (h : Coherent D) (a : ∀ i k l, 2 * |w i k l| < Spec.prime) (b : ∀ i k l, 2 * |g i k l| < Spec.prime) :
    Based D (baseWorld D w g own) := ⟨baseWorld_small a b, fun q m l i => by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨q, m, beq_self_eq_true q.1⟩)
  obtain ⟨u, v, s, -⟩ := List.lookup_eq_some_iff.1 e
  simp only [baseWorld, h.kind q m, Bridge.datum, e, Option.map, Option.getD]
  rw [show x.2 = q.2.2 from (h.same q m (q.1, x) (by rw [s]; simp) rfl).symm]
  refine (h.small q m).elim (eq_of_small (centred_dvd _) (centred_small _) <| · l i) fun k => sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (centred_dvd _) ?_)
  have := centred_small (q.2.2 l); have := abs_sub (centred (q.2.2 l)) (q.2.2 l); have := k l; omega⟩
/-- Worlds that agree on all but cells have the same data. -/
theorem Coherent.based (h : Coherent D) {W W'} (b : Based D W) (s : ∀ n l, 2 * |W' n l| < Spec.prime) (e : ∀ n : Nm, n.kind ≠ .cell → W' n = W n) :
    Based D W' := ⟨s, fun q m l i => by rw [e _ (by simp [h.kind q m]), b.data q m l i]⟩

/-- The entries by key and layer. -/
abbrev BaseEntries := List (String × (ℕ → List ℕ → ℤ))
def From (T : BaseEntries) (D : Data) : Prop := ∀ q ∈ D, q.1.kind = .data ∧ Slight q ∧ ∃ f, (q.1.key, f) ∈ T ∧ q.2.2 = f q.1.layer
variable {T U : BaseEntries}
theorem From.append (h : From T D) (h' : From U E) : From (T ++ U) (D ++ E) := List.forall_mem_append.2
  ⟨fun q m => let ⟨a, b, f, c, d⟩ := h q m; ⟨a, b, f, by simp [c], d⟩, fun q m => let ⟨a, b, f, c, d⟩ := h' q m; ⟨a, b, f, by simp [c], d⟩⟩
theorem From.mono (h : From T D) (s : T ⊆ U) : From U D := fun q m => let ⟨a, b, f, c, d⟩ := h q m; ⟨a, b, f, s c, d⟩
theorem From.both (h : From T D) (h' : From T E) : From T (D ++ E) := List.forall_mem_append.2 ⟨h, h'⟩
theorem From.coherent (h : From T D) (n : (T.map (·.1)).Nodup) : Coherent D := ⟨(h · · |>.1), (.inl <| h · · |>.2.1), fun q m q' m' e => by
  obtain ⟨-, -, f, a, b⟩ := h q m; obtain ⟨-, -, f', a', b'⟩ := h q' m'
  rw [b, b', e, show f = f' from congrArg Prod.snd (List.inj_on_of_nodup_map n a a' (by rw [e]))]⟩
theorem slight_bit {n s} {p : List ℕ → Prop} [DecidablePred p] : Slight (n, s, fun l => if p l then 1 else 0) := fun l _ => by
  dsimp only; split <;> simp
theorem slight_head {n k} (h : k ≤ 2 ^ 20) : Slight (n, [k], fun l => l.headD 0) := fun | [a], .cons _ .nil => by simp; omega
theorem slight_array {n s a k} {f : List ℕ → ℕ} (h : Ten.within a (2 ^ k)) (le : k ≤ 126 := by omega) : Slight (n, s, fun l => a.getD (f l) 0) :=
  fun _ _ => (Ten.within_le h _).trans (two_pow_le le)
/-- The functions of data whose keys all differ and whose entries don't go by the layer. -/
def fixedEntries (D : Data) : BaseEntries := D.map fun q => (q.1.key, fun _ => q.2.2)
theorem from_fixed (h : ∀ q ∈ D, q.1.kind = .data ∧ Slight q) : From (fixedEntries D) D :=
  fun q m => ⟨(h q m).1, (h q m).2, _, List.mem_map_of_mem m, rfl⟩
local macro "entry" : tactic => `(tactic| (repeat first | exact List.Mem.head _ | apply List.Mem.tail))

/-! ## The ends -/
section
variable (S : Model)
def endEntries : BaseEntries := let bit (p : ℕ → List ℕ → Prop) [∀ n, DecidablePred (p n)] n l : ℤ := if p n l then 1 else 0
  [("ends/range", fun _ l => l.headD 0), ("ends/exists", bit fun _ l => l.headD 0 < S.vocabulary), ("ends/lacking", fun _ l => S.lacking (l.headD 0)),
    ("race/range", fun _ l => l.headD 0), ("race/falls", fun _ l => fall (l.headD 0) (l.getD 1 0) + if l.getD 1 0 = 7 then 2 ^ 24 else 0),
    ("ends/back", bit fun n l => l.getD 1 0 = l.headD 0 - n), ("ends/inside", bit fun n l => n ≤ l.headD 0),
    ("ends/figures", bit fun n l => l.getD 1 0 = 5 * n + l.headD 0), ("ends/before", bit fun _ l => l.headD 0 = l.getD 1 0 + 1),
    ("ends/across", bit fun n l => 32 + l.headD 0 = l.getD 1 0 + n), ("ends/window", bit fun n l => l.getD 1 0 = l.headD 0 / n - l.headD 0 % n),
    ("ends/within", bit fun _ l => l.getD 1 0 ≤ l.headD 0)]
/-- What ok and shares say of the sizes. -/
def Sized : Prop := S.width ≤ 62 ∧ (0 < S.lines ∧ S.lines ≤ 2 ^ 20) ∧ S.cut.1 * S.cut.2.1 * S.cut.2.2 * 32 = S.lines
variable {S}
theorem Sized.of_ok (h : S.ok) : Sized S := ⟨h.2.2.2.1.2.1,
  ⟨by have := h.1.2.2.2.2.2.1; have := h.2.2.1.1; have := h.2.2.1.2.1; unfold Model.lines; positivity, h.2.2.1.2.2.2.1⟩, h.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2⟩
theorem Sized.of_shares (h : S.shares) : Sized S := Sized.of_ok (S := S.alone 1) h.1
theorem falls_small : ∀ i ≤ 160, ∀ k ≤ 7, |fall i k| ≤ 2 ^ 20 := by decide +kernel
theorem from_ends (h : Sized S) : From (endEntries S) S.data := by
  have d {a b c : ℕ} (e : a * b * c * 32 = S.lines) : ∀ v ∈ Model.digits (a, b, c), v.top ≤ 2 ^ 20 := by
    have l {x} (k : x ∣ a * b * c * 32) : x - 1 ≤ 2 ^ 20 := (Nat.sub_le ..).trans ((Nat.le_of_dvd h.2.1.1 (e ▸ k)).trans h.2.1.2)
    simp only [List.forall_mem_cons]
    exact ⟨l ⟨b * c * 32, by ring⟩, l ⟨a * c * 32, by ring⟩, l ⟨a * b * 32, by ring⟩, by decide, nofun⟩
  refine .both (.both (List.forall_mem_map.2 fun v m => ⟨rfl, slight_head ?_, _, .head _, rfl⟩) ?_) (.both ?_ (.both ?_ ?_))
  · rcases List.mem_append.1 m with m | m
    exacts [(List.mem_cons.1 m).elim (· ▸ by decide) (d rfl v), d h.2.2 v m]
  · simp only [From, List.forall_mem_cons]
    refine ⟨⟨trivial, slight_bit, _, by entry, rfl⟩, ⟨trivial, fun l _ => ?_, _, by entry, rfl⟩, ⟨trivial, slight_head (by decide), _, by entry, rfl⟩,
      ⟨trivial, fun | [a, b], .cons x (.cons y .nil) => ?_, _, by entry, rfl⟩, nofun⟩
    · have := h.1; have := two_pow_le (show S.width - 1 ≤ 126 by omega); simp only [Model.lacking]; split <;> simp_all
    · have := abs_le.1 (falls_small a x b y); simp only [List.headD, List.getD_cons_succ, List.getD_cons_zero, abs_le]; split <;> omega
  · exact List.forall_mem_flatMap.2 fun n _ => List.forall_mem_cons.2 ⟨⟨rfl, slight_bit, _, by entry, rfl⟩,
      List.forall_mem_singleton.2 ⟨rfl, slight_bit, _, by entry, rfl⟩⟩
  · exact List.forall_mem_map.2 fun n _ => ⟨rfl, slight_bit, _, by entry, rfl⟩
  · split
    · exact List.forall_mem_cons.2 ⟨⟨rfl, slight_bit, _, by entry, rfl⟩, List.forall_mem_map.2 fun n _ => ⟨rfl, slight_bit, _, by entry, rfl⟩⟩
    · exact List.forall_mem_flatMap.2 fun n _ => List.forall_mem_cons.2 ⟨⟨rfl, slight_bit, _, by entry, rfl⟩,
        List.forall_mem_singleton.2 ⟨rfl, slight_bit, _, by entry, rfl⟩⟩
def behindEntries (S : Model) (K : Behind.Setting) : BaseEntries := fixedEntries ((Behind.data S K).take 2 ++ Behind.nearby S K ++ (Behind.across S K).take 1) ++
  [("behind/span", fun k => ((Behind.spanned S K k).map (·.2.2)).getD 0 0), ("behind/there", fun k => ((Behind.spanned S K k).map (·.2.2)).getD 1 0)]
theorem from_behind (K) : From (endEntries S ++ behindEntries S K) (Behind.data S K) := by
  simp only [From, Behind.data, Behind.nearby, Behind.across, Behind.spanned, behindEntries, endEntries, fixedEntries, List.take, List.cons_append,
    List.nil_append, List.map, List.getD_cons_zero, List.getD_cons_succ]
  split_ifs <;> simp only [List.forall_mem_cons] <;> repeat' first | exact ⟨trivial, slight_bit, _, by entry, rfl⟩ | exact List.forall_mem_nil _ | constructor
end

/-! ## The layers -/
section
open Ten
variable (S : Settings) (B : Batch)
def halfEntries (name : String) (H : ℕ → Half) : BaseEntries :=
  [(name ++ "silu", fun i l => (H i).coef (S.bound (H i)) (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)),
    (name ++ "times", fun i l => (96 / ((H i).group (l.headD 0)).gate : ℕ) - 1), (name ++ "counts", fun i l => (H i).count (l.headD 0))]
def layerEntries (scale : ℕ → Array ℤ) : BaseEntries :=
  [("q", fun i => (listed i "q" [gA.top, hA.top, 63] (S.block i).q.scale).2.2), ("k", fun i => (listed i "k" [hA.top, 63] (S.block i).k.scale).2.2),
    ("o", fun i => (listed i "o" [gA.top, hA.top] (scale i)).2.2)] ++ halfEntries S "" (S.block · |>.plain) ++
    halfEntries S "routed_" fun i => (S.block i).router.elim default (·.half)
variable {S B}
theorem half_terms (H : Half) (n g) : |H.count g| ≤ 128 * (|H.count g| * (H.peak n g * n / 2 ^ H.shift + 2) * 2 ^ (H.bits - 1)) := by
  have s f : 0 ≤ H.span n g f := sum_nonneg fun _ _ => abs_nonneg _
  have a : 0 ≤ H.peak n g * n / 2 ^ H.shift := Int.ediv_nonneg (mul_nonneg (add_nonneg (mul_nonneg (s 0) (s 1)) (s 2)) (by omega)) (by positivity)
  have b := two_pow_pos (H.bits - 1); have c := abs_nonneg (H.count g)
  nlinarith [mul_nonneg c a, mul_nonneg (mul_nonneg c (add_nonneg a zero_le_two)) (sub_nonneg.2 (show 1 ≤ _ from b))]
theorem half_most (H : Half) (n) : 0 ≤ H.most n := sum_nonneg fun g _ => (abs_nonneg _).trans (half_terms H n g)
theorem from_half {name H i} (ok : (H i).ok (S.bound (H i))) (most : (H i).most (S.bound (H i)) ≤ 2 ^ 57) :
    From (halfEntries S name H) ((H i).data (S.bound (H i)) i name) := by
  have o := of_decide_eq_true ok
  simp only [From, Half.data, List.forall_mem_cons, Half.axis_top]
  refine ⟨⟨trivial, fun | [g, f, k], .cons a (.cons b (.cons c .nil)) => ?_, _, by entry, rfl⟩, ⟨trivial, fun l _ => ?_, _, by entry, rfl⟩,
    ⟨trivial, fun | [g], .cons a .nil => ?_, _, by entry, rfl⟩, nofun⟩
  · exact (single_le_sum (f := fun k => |(H i).coef _ g f k|) (fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le c))).trans
      (((o.2.2.2 g (by omega)).2.2 f (by omega)).trans (by norm_num))
  · have := Nat.div_le_self 96 ((H i).group (l.headD 0)).gate; rw [abs_le]; dsimp only; generalize 96 / _ = z at *; omega
  · exact (half_terms ..).trans ((single_le_sum (fun g _ => (abs_nonneg _).trans (half_terms (H i) _ g)) (mem_range.2 (by simp; omega))).trans
      (most.trans (by norm_num)))
theorem from_layer (ok : S.ok) {i} (hi : i < S.layers.size) {scale} (s : within (scale (i + 1)) (2 ^ 90)) : let L := S.block (i + 1)
    From (layerEntries S scale) ([listed (i + 1) "q" [gA.top, hA.top, 63] L.q.scale, listed (i + 1) "k" [hA.top, 63] L.k.scale,
      listed (i + 1) "o" [gA.top, hA.top] (scale (i + 1))] ++ L.plain.data (S.bound L.plain) (i + 1) "" ++
      L.router.elim [] fun R => R.half.data (S.bound R.half) (i + 1) "routed_") := by
  intro L
  have o := of_decide_eq_true (S.block_ok ok hi); have h := o.2.2.1; have m := o.2.2.2.2
  have k : 0 ≤ |L.keep| * L.middle := by unfold Block.middle; positivity
  have p := half_most L.plain (S.bound L.plain)
  refine .append (.append ?_ (from_half (H := (S.block · |>.plain)) (h _ (.head _)) ?_)) ?_
  · simp only [From, List.forall_mem_cons]
    exact ⟨⟨rfl, slight_array (of_decide_eq_true o.1.1).1, _, by entry, rfl⟩, ⟨rfl, slight_array (of_decide_eq_true o.1.2.1).1, _, by entry, rfl⟩,
      ⟨rfl, slight_array s, _, by entry, rfl⟩, nofun⟩
  · have : 0 ≤ L.router.elim 0 fun R => R.half.most (S.bound R.half) := by cases L.router; exacts [le_rfl, half_most ..]
    simp only [L] at *; omega
  · cases e : L.router with
    | none => nofun
    | some R =>
      have := from_half (S := S) (name := "routed_") (i := i + 1) (H := fun i => (S.block i).router.elim default (·.half))
      simp only [L] at *; simp only [e, Option.elim] at this m
      exact this (h (R.half, "routed_", [expert]) (by simp [Block.halves, e])) (by omega)
theorem slight_number : Slight (⟨.data, 0, "number"⟩, tops [expert], fun l => l.getD 0 0) :=
  fun | [a], .cons h .nil => by have := Dims.sizes; simp at h ⊢; omega
theorem from_layout (L) : From (fixedEntries (B.layout L)) (B.layout L) := from_fixed (by
  unfold Batch.layout; split_ifs <;> simp only [List.forall_mem_cons] <;> repeat' first | exact slight_bit | exact List.forall_mem_nil _ | constructor)
variable (S B) in
def tenEntries : BaseEntries := fixedEntries [(⟨.data, 0, "number"⟩, tops [expert], fun l => l.getD 0 0)] ++ (fixedEntries (@tileData B.reach _ B) ++
  (fixedEntries (Ten.data S B 0) ++ layerEntries S (S.block · |>.scale)))
theorem from_ten (ok : S.ok) : From (tenEntries S B) ((body S).data B) := by
  have o := of_decide_eq_true ok
  refine .append (D := [_]) (from_fixed (List.forall_mem_singleton.2 ⟨rfl, slight_number⟩)) (.append (from_fixed ?_) (List.forall_mem_flatMap.2 fun
    | 0, _ => (from_fixed ?_).mono (List.subset_append_left ..)
    | i + 1, m => (from_layer ok (i := i) (by simpa using m) (scale := (S.block · |>.scale)) ?_).mono (List.subset_append_right ..)))
  · simp only [tileData, spares_off]
    split_ifs <;> simp only [List.forall_mem_cons, List.cons_append, List.nil_append] <;> repeat' first | exact slight_bit | exact List.forall_mem_nil _ | constructor
  · exact List.forall_mem_cons.2 ⟨⟨rfl, slight_array o.2.2.1⟩, List.forall_mem_singleton.2 ⟨rfl, slight_array o.2.2.2.1⟩⟩
  · exact Array.all_eq_true.2 fun j h => decide_eq_true ((of_decide_eq_true (Array.all_eq_true.1
      (of_decide_eq_true (S.block_ok ok (by simpa using m))).1.2.2.2.2.2.1 j h)).trans (by norm_num))
theorem Coherent.mono (h : Coherent E) (s : D ⊆ E) : Coherent D :=
  ⟨fun q m => h.kind q (s m), fun q m => h.small q (s m), fun q m q' m' => h.same q (s m) q' (s m')⟩
local macro "keys_differ" : tactic => `(tactic| (simp only [layerEntries, halfEntries, endEntries, behindEntries, fixedEntries, Behind.data, Behind.nearby, Behind.across,
  List.take, List.map_append, List.map, Ten.listed, if_true, Ten.data]; decide +kernel))
/-- **Short requests**, also beside a classifier and under a layout. Telling.on and ninth keep the data. -/
theorem coherent_ten_behind (ok : S.ok) {q} (z : Sized ((Model.ofTen S).at B q)) (K L) : let M := (Model.ofTen S).at B q
    Coherent (M.branch.data ++ Behind.data M K ++ B.layout L) := by
  refine (From.append (.both ((From.append (from_ten ok) (from_ends z)).mono (List.subset_append_left _ (behindEntries _ K)))
    ((from_behind K).mono (by rw [List.append_assoc]; exact List.subset_append_right ..))) (from_layout L)).coherent ?_
  simp only [tenEntries, tileData, spares_off, Batch.layout]
  split_ifs <;> keys_differ
theorem coherent_ten (ok : S.ok) {q} (z : Sized ((Model.ofTen S).at B q)) (L) : Coherent (((Model.ofTen S).at B q).branch.data ++ B.layout L) :=
  (coherent_ten_behind ok z ⟨0, 0, 0, fun _ => []⟩ L).mono (by intro x; simp only [List.mem_append]; tauto)
theorem settings_ok (h : (Lineup.ten S).ok B) : S.ok := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1

/-! ## Long requests -/
open Every
def pieceOf (n : ℕ) : Piece := let x := (n / 2).unpair; ⟨x.1 % 2 = 1, x.2.unpair.1, x.2.unpair.2, x.1 / 2⟩
theorem pieceOf_code (q : Piece) : pieceOf (2 * q.code) = q := by
  obtain ⟨_ | _, a, b, c⟩ := q <;> simp [pieceOf, Piece.code, Nat.mul_add_div]
variable (S B) in
def siteEntries : BaseEntries := let Z := site S B; let G := longer S
  fixedEntries (Z.small [] ++ (Z.maps []).map (·.datum)) ++
  [("coarser", fun n l => if l.headD 0 / Z.spans < G.chunk / G.keys ∨ l.headD 0 / Z.spans % n.unpair.1 = 0 then 2 ^ n.unpair.2 else 1),
    ("far/row", fun n => (Z.toParts (pieceOf n) "" ((pieceOf n).chunks · |>.1)).datum.2.2),
    ("far/column", fun n => (Z.toParts (pieceOf n) "" ((pieceOf n).chunks · |>.2)).datum.2.2)]
theorem run_cutAt {o r e s} : ∀ q ∈ cutAt o r e s, q.run = r := fun q m => by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.1 m; simp [cutAt]
theorem from_site {P x} (m : x ∈ grounds S P B) : From (siteEntries S B) (x.1.small x.2) ∧ From (siteEntries S B) ((x.1.maps x.2).map (·.datum)) := by
  obtain ⟨i, -, m⟩ := List.mem_flatMap.1 (List.mem_dedup.1 m)
  have two {a b : Nm × List ℕ × (List ℕ → ℤ)} {l} {P : _ → Prop} (u : P a) (v : P b) (w : ∀ y ∈ l, P y) : ∀ y ∈ a :: b :: l, P y := by simpa [u, v] using w
  refine ⟨two ⟨rfl, slight_bit, _, .head _, rfl⟩ ⟨rfl, slight_bit, _, .tail _ (.head _), rfl⟩ ?_,
    two ⟨rfl, slight_bit, _, .tail _ (.tail _ (.head _)), rfl⟩ ⟨rfl, slight_bit, _, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩ ?_⟩ <;>
  rcases List.mem_cons.1 m with rfl | m
  · refine List.forall_mem_flatMap.2 fun r k => List.forall_mem_map.2 fun f h => ⟨rfl, fun l _ => ?_, _, List.mem_append_right _ (.head _), ?_⟩
    · have := two_pow_le (show f ≤ 126 by simp at h; omega); dsimp only; split <;> simp_all
    · obtain ⟨q, k', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 k)
      rw [(List.mem_append.1 k').elim (run_cutAt q) (run_cutAt q)]
      funext l; simp only [Nat.unpair_pair, siteAt, Every.run]; by_cases c : ((longer S).join (i + 1)).weights = [] <;> simp [c, Nat.mod_one]
  · unfold Device.leading at m; split at m <;> simp at m; subst m; nofun
  · refine List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun q _ => ?_)
    split; · nofun
    refine List.forall_mem_cons.2 ⟨⟨rfl, slight_bit, _, List.mem_append_right _ (.tail _ (.head _)), ?_⟩, List.forall_mem_singleton.2
      ⟨rfl, slight_bit, _, List.mem_append_right _ (.tail _ (.tail _ (.head _))), ?_⟩⟩ <;>
    (simp only [Map.datum, Site.toParts, siteAt, Every.site, Bool.toNat_false, Nat.add_zero, pieceOf_code]; rfl)
  · unfold Device.leading at m; split at m <;> simp at m; subst m; simp [Site.lead, Piece.lead]
theorem from_every {P} (ok : Every.ok S P B) : From (fixedEntries ((small S P B).take 4) ++
    layerEntries S (fun i => (S.block i).scale.map (· * 2 ^ (device S P i).more)) ++ siteEntries S B) (Every.data S P B) := by
  have o := of_decide_eq_true ok; have s := of_decide_eq_true o.1.1
  refine .both (.append (.append (from_fixed (D := [_, _, _, _]) ?_) (List.forall_mem_flatMap.2 fun i m => from_layer o.1.1 (List.mem_range.1 m)
    (scale := fun i => (S.block i).scale.map (· * 2 ^ (device S P i).more)) ?_))
    (List.forall_mem_flatMap.2 fun x m => (from_site m).1)) (From.mono ?_ (List.subset_append_right ..))
  · simp only [List.forall_mem_cons]
    exact ⟨⟨trivial, slight_number⟩, ⟨trivial, slight_array s.2.2.1⟩, ⟨trivial, slight_array s.2.2.2.1⟩, ⟨trivial, slight_array o.1.2.2.2.2.2.1⟩, nofun⟩
  · have hi := List.mem_range.1 m
    have : (device S P (i + 1)).more ≤ 30 := by
      have := (of_decide_eq_true (o.2 i hi).2.2.1).2; unfold Device.more
      cases e : (device S P (i + 1)).join; exacts [by simp, by have := (this _ e).1; simp; omega]
    refine Array.all_eq_true.2 fun j h => decide_eq_true ?_
    rw [Array.getElem_map]
    exact (abs_mul_le (of_decide_eq_true (Array.all_eq_true.1 (of_decide_eq_true (S.block_ok o.1.1 hi)).1.2.2.2.2.2.1 j (by simpa using h)))
      ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le this))).trans (by norm_num)
  · rw [maps, List.map_flatMap]; exact List.forall_mem_flatMap.2 fun x m => (from_site m).2
theorem coherent_every_behind {P n q} (ok : Every.ok S P B) (z : Sized ((Model.ofEvery S P n).at B q)) (K) : let M := (Model.ofEvery S P n).at B q
    Coherent (M.branch.data ++ Behind.data M K) := by
  refine (From.both ((From.append (from_every ok) (from_ends z)).mono (List.subset_append_left _ (behindEntries _ K)))
    ((from_behind K).mono (by rw [List.append_assoc _ (endEntries _)]; exact List.subset_append_right ..))).coherent ?_
  simp only [siteEntries, Every.small, Site.small, Site.maps, Map.datum, List.cons_append, List.nil_append, List.map, List.dedup_nil, List.flatMap_nil, ite_self]
  keys_differ
theorem coherent_every {P n q} (ok : Every.ok S P B) (z : Sized ((Model.ofEvery S P n).at B q)) : Coherent ((Model.ofEvery S P n).at B q).branch.data :=
  (coherent_every_behind ok z ⟨0, 0, 0, fun _ => []⟩).mono (List.subset_append_left ..)
end
end Readable.Direct
