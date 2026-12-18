-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenBlank.lean: weights of 0 pass the one-time proof, under settings that pass the checks. -/
import KL.TenTotal
import KL.ModelBlankOk
import KL.SpecFlat
import KL.TenStraight
namespace KL.Ten
open Finset Function Spec Ends
open Ints hiding Heads Norm word
open Nemotron (each)
open Llama (pA cA)
variable {S : Settings} {W : World} {Q : Heads} {i n : ℕ} {key : String} {hs : List Var} {K : Coding} {often : ℤ}
def blank (S : Settings) : Blank := (List.range S.layers.size).flatMap fun j => (ranges S (j + 1)).map fun r => (⟨.weight, j + 1, r.key⟩, r.axes, 0)
/-- The root is a multiple of the unit matrix. -/
theorem Heads.fill [Dims] (p : Q.plain n) (hh : hs = [gA, hA] ∧ n = Dims.queries * Dims.heads ∨ hs = [hA] ∧ n = Dims.heads) (apart : [key ++ "/root", key ++ "/under", key ++ "/over"].Nodup) :
    Fills (KeyedAt i [key ++ "/root", key ++ "/under", key ++ "/over"]) fun W => Based (boundData.tail ++ Q.data i key hs) W → W.weights i "first_k" = 0 →
    (∀ l, List.Forall₂ (· ≤ ·) l (tops (hs ++ [pA, cA])) → ∀ a < K.features, ∀ c < K.columns, W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = 0) → (Q.rules i key hs K often).Hold W := by
  obtain ⟨-, p1, p⟩ := of_decide_eq_true p
  let D (l : List ℕ) := Q.room (KL.flat (tops hs) l)
  replace p {e} (he : Ok e) := p (KL.flat (tops hs) (hs.map e)) (by
    have := Nat.mul_le_mul_right Dims.heads (gA_lt he); have := hA_lt he; rw [Nat.succ_mul] at *
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [KL.flat, volume, Nat.sub_add_cancel Dims.sizes.2.2.1.1] <;> omega)
  let F (e : Env) := if e pA = e pB ∧ e cA = e cB then D (hs.map e) - (D (hs.map e)).sqrt * (D (hs.map e)).sqrt else 0
  have f1 (e e' : Env) (u : ∀ v ∈ hs ++ [pA, cA, pB, cB], e v = e' v) : F e = F e' := by
    simp only [List.forall_mem_append, List.forall_mem_cons] at u; simp only [F, u.2, List.map_congr_left u.1]
  have f2 (e) (he : Ok e) : 0 ≤ F e ∧ F e < 2 ^ (Q.bits + 4) := by
    have := p he; have := Ints.Norm.sqrt_is this.1; simp only [F, D]; split_ifs <;> constructor <;> linarith
  simp only [List.nodup_cons] at apart
  refine ((Fills.tensor (key ++ "/root") fun l => let v := l.tail.drop hs.length
      ((if v.getD 0 0 = v.getD 2 0 ∧ v.getD 1 0 = v.getD 3 0 then (D (l.tail.take hs.length)).sqrt else 0) + 2 ^ Q.bits) / 128 ^ l.headD 0 % 128).appendAt
    ((fill_room (key ++ "/under") (hs ++ [pA, cA, pB, cB]) ((Q.bits + 5 + 6) / 7) (F · + 2 ^ (Q.bits + 4)) (fun e e' u => by rw [f1 e e' u]) fun e he => by have := f2 e he; omega).appendAt
      (fill_room (key ++ "/over") (hs ++ [pA, cA, pB, cB]) ((Q.bits + 5 + 6) / 7) (2 ^ (Q.bits + 4) - 1 - F ·) (fun e e' u => by rw [f1 e e' u]) fun e he => by have := f2 e he; omega)
      (List.forall_mem_singleton.2 apart.2.1)) (List.forall_mem_singleton.2 apart.1)).imp fun W ⟨a, b, c⟩ hW z y => ?_
  replace a (l) := a l (abs_le.2 (by dsimp only; omega))
  have root {e} (he : Ok e) (u v u' v') : (Q.root i key hs u v u' v').val W e = if e u = e u' ∧ e v = e v' then (D (hs.map e)).sqrt else 0 := by
    have := p he; have := Int.sqrt_nonneg (Q.room (KL.flat (tops hs) (hs.map e))); have := two_pow_pos Q.bits
    values [Heads.root, a, List.tail_cons, List.headD_cons, List.take_left' (List.length_map e), List.drop_left' (List.length_map e), List.getD_cons_zero, List.getD_cons_succ, sum_limbs]
    rw [Int.emod_eq_of_lt (by simp only [D]; omega) (by simp only [D]; omega), add_sub_cancel_right]
  have rest (e) (he : Ok e) : (Q.rest i key hs K often).val W e = F e := by
    have ax := K.axes
    have up (e : Env) (v : Var) (k) (q : v.name ≠ 11 ∧ v.name ≠ 12) : hs.map (update e v k) = hs.map e := map_update (by rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp <;> omega)
    have s1 (x : Ex) : ((held i (key ++ "/ints_gauge") (each (hs ++ [pA, cA, gaugeAxis K.features, K.column])) * x).sums [gaugeAxis K.features, K.column]).val W e = 0 :=
      sum_eq_zero fun j m => sum_eq_zero fun k m' => mul_eq_zero_of_left (by
        simpa [up] using y _ (Ok.tops he _) j (by have := K.sizes; simp at m; omega) k (ax.2.1 ▸ mem_range.1 m')) _
    have s2 : ((Q.root i key hs pA cA pI cI * Q.root i key hs pB cB pI cI).sums [pI, cI]).val W e = if e pA = e pB ∧ e cA = e cB then (D (hs.map e)).sqrt * (D (hs.map e)).sqrt else 0 := by
      refine (sum_congr rfl fun j m => sum_congr (g := fun k => if e cA = k then if e pA = j then if e pA = e pB ∧ e cA = e cB then (D (hs.map e)).sqrt * (D (hs.map e)).sqrt else 0 else 0 else 0) rfl fun k m' => ?_).trans
        (by have := he pA; have := he cA; simp only [sum_ite_eq, mem_range]; simp at *; omega)
      have E := (he.update (Nat.le_of_lt_succ (mem_range.1 m))).update (Nat.le_of_lt_succ (mem_range.1 m'))
      rw [List.foldr_nil, Ex.val_mul, root E, root E]; simp [up]; split_ifs <;> first | rfl | omega
    have eye := hW.datum (vs := [pA, cA, pB, cB]) he (.head _)
    have r : W ⟨.data, i, key ++ "/reach"⟩ (hs.map e) = D (hs.map e) := hW.data _ (.tail _ (.tail _ (.head _))) _ (Ok.tops he _)
    have s3 (x : Ex) : (if key = "k" then weight i ("first_" ++ key) (each (hs ++ [pA, cA])) * x else 0).val W e = 0 := by split_ifs with q <;> simp [q, z]
    values [Heads.rest, s1, s2, s3, eye, F, val_given, r, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> ring
  have am (k x y m) : atMost k (hs ++ [pA, cA, pB, cB]) x y m = ⟨k, hs ++ [pA, cA, pB, cB], (m + 6) / 7, y - x⟩ := by simp [atMost]
  rw [Heads.rules]; split_ifs; · exact fun _ _ => ⟨nofun, nofun, nofun⟩
  refine .all ?_
  simp only [Heads.rooms, am, List.map_cons, List.forall_mem_cons]
  exact ⟨fun e _ => ⟨nofun, nofun, List.forall_mem_singleton.2 (by dsimp only; rw [a]; dsimp only; omega)⟩, b _ fun e he => by simp [rest e he], c _ fun e he => by simp [rest e he], nofun⟩
theorem column_range {q} (m : q ∈ columns S i) : ∃ r ∈ ranges S i, r.key = q.key := by
  rcases List.mem_cons.1 (List.mem_filter.1 m).1 with rfl | m; · simp [ranges, ranged]
  obtain ⟨x, k, rfl⟩ := List.mem_map.1 m
  exact ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨x, k, .head _⟩), rfl⟩
theorem Spread.small [Dims] (q : Spread) (ok : q.ok) : ∀ x ∈ q.data i, ∀ l, |x.2.2 l| ≤ 2 ^ 126 := by
  obtain ⟨-, n, c⟩ := of_decide_eq_true ok
  refine List.forall_mem_cons.2 ⟨fun l => ?_, List.forall_mem_singleton.2 fun l => by dsimp only; split_ifs <;> simp⟩
  by_cases u : l.headD 0 < q.half.groups.size
  · exact (abs_of_nonneg (sq_nonneg _)).trans_le ((c _ (Nat.le_sub_one_of_lt u)).le.trans ((pow_le_pow_right₀ (by omega) n).trans (by norm_num)))
  · simp only [most, Half.group, Array.getD, dif_neg u, show (default : Group).spread = [] from rfl]; simp
theorem Spread.fill [Dims] {q : Spread} (ok : q.ok) : Fills (KeyedAt i [q.key ++ "/ints_gram", q.key ++ "/limbs1"]) fun W => Based (q.data i) W → (∀ l, List.Forall₂ (· ≤ ·) l (tops (q.under ++ [q.half.axis, Llama.member])) →
    ∀ a < q.code.features, ∀ c < q.code.columns, W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [a, c]) = 0) → (q.rules i).Hold W :=
  ((Fills.tensor _ 0).appendAt (fill_room _ (q.under ++ [q.half.axis]) q.limbs (fun e => q.most (e q.half.axis) ^ 2) (fun _ _ u => by rw [u _ (by simp)]) fun e he => ⟨sq_nonneg _, (of_decide_eq_true ok).2.2 _ (he _)⟩) (by simp)).imp fun W ⟨a, b⟩ hW y => by
    replace a (l) := a l (by simp)
    refine .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, List.forall_mem_singleton.2 (b _ fun e he => by rw [(vals ok hW he).2]; simp [a])⟩)
    have := y _ (Ok.tops he _); rw [List.map_append] at this
    exact (vals ok hW he).1 ▸ dvd_eq ((a _).trans (sum_eq_zero fun x m => sum_eq_zero fun c m' => mul_eq_zero_of_left (this x (mem_range.1 m) c (mem_range.1 m')) _).symm)
theorem blank_format (ok : S.ok) (full : S.full) (h : Lies (blank S) W) (top : W.weights 0 "head/lines" = 0) : (body S).Format W.weights := by
  obtain ⟨⟨one, only⟩, kinds, p⟩ := of_decide_eq_true (S.plain_of full); obtain ⟨only, rooms⟩ := of_decide_eq_true only
  obtain ⟨-, cap, q⟩ := of_decide_eq_true (S.passes_of full)
  have Z (j) (hj : j < S.layers.size) (r) (m : r ∈ ranges S (j + 1)) : W.weights (j + 1) r.key = 0 :=
    h.zero (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map_of_mem m⟩) (of_decide_eq_true (ranges_ok (S.block_ok ok hj) r m)).1
  have R (j) (hj) (r : Range) (m) : r.Holds (W.weights (j + 1)) := fun l _ => by rw [Z j hj r m]; exact ((p j hj).2.2.2 r m).1
  have C (j) (hj) (c) (m : c ∈ caps S (j + 1)) : W.weights (j + 1) c.key = 0 := have ⟨r, m, k, _⟩ := of_decide_eq_true ((q j hj).2.1 c m).2; k ▸ Z j hj r m
  have small {Q : Heads} {i key hs n} (o : Q.ok) (a : Q.passes i key hs S.code (S.often i)) (b : Q.plain n) : ∀ x ∈ Q.data i key hs, ∀ l, |x.2.2 l| ≤ 2 ^ 126 :=
    List.forall_mem_cons.2 ⟨fun l => (within_le (of_decide_eq_true o).1 _).trans (by norm_num), List.forall_mem_singleton.2 fun l => by
      have := within_le (of_decide_eq_true a).2.1 (KL.flat (tops hs) l); have := abs_le.1 (abs_mul_le this this); have := two_pow_pos (Q.bits + 4)
      have := two_pow_le (Nat.add_le_add_right (of_decide_eq_true b).1 4); simp only [sq, abs_le]; omega⟩
  obtain ⟨V, b, hV⟩ := based h.1 kinds one (List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 fun l => by dsimp only; split_ifs <;> simp, List.forall_mem_flatMap.2 fun j m =>
    have hj := List.mem_range.1 m; have o := (of_decide_eq_true (S.block_ok ok hj)).1; List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨small o.1 (q j hj).1.1 (p j hj).1, small o.2.1 (q j hj).1.2.1 (p j hj).2.1⟩,
      List.forall_mem_flatMap.2 fun x m => x.small ((q j hj).1.2.2.2 x m)⟩⟩)
  have first : Fills (KeyedAt 0 _) fun U => U.weights = W.weights → (head S).Hold U := ((Fills.tensor "head/lines/ints_gauge" 0).appendAt
    (fill_room "head/lines/limbs0" [word] 6 (fun _ => S.headCap) (fun _ _ _ => rfl) fun _ _ => ⟨Coding.cap_nonneg .., cap⟩)).imp fun U ⟨a, c⟩ u => by
      have z : U ⟨.weight, 0, "head/lines"⟩ = 0 := (congrFun₂ u ..).trans top
      replace a (l) := a l (by simp)
      exact .all (List.forall_mem_cons.2 ⟨fun e _ => ⟨by simp [a, u, top], nofun, by simp [z]⟩, List.forall_mem_singleton.2 (c _ (by simp [a]))⟩)
  have later (j) : Fills (KeyedAt (j + 1) (adviceKeys S (j + 1))) fun U => j < S.layers.size → Based (onceData S) U → U.weights = W.weights → (Rules.all [onceAt S (j + 1), narrower S (j + 1)]).Hold U := by
    by_cases hj : j < S.layers.size; swap; · exact .none fun _ x => absurd x hj
    obtain ⟨p1, p2, n1, p3⟩ := p j hj; have n0 := n1.of_append_right; have c := (q j hj).2.1; have nd := n0.of_append_right
    have sh (x) (m : x ∈ shorts S (j + 1)) : Fills (KeyedAt (j + 1) [x.key ++ "/limbs0"]) fun U => U.weights = W.weights → (x.rules (j + 1)).Hold U :=
      have o := (of_decide_eq_true ok).2.2.2.2.2.2 j hj |>.1 x m; have ⟨_, y, r, m, k, _⟩ := of_decide_eq_true o
      (fill_room _ x.lines x.limbs (fun _ => x.cap) (fun _ _ _ => rfl) fun _ _ => ⟨y.1, y.2.1⟩).imp fun U a u => a _ fun e _ => by rw [Ex.val_sub, Short.squares o, u, ← k, Z j hj r m]; simp
    have co (x) (m : x ∈ columns S (j + 1)) : Fills (KeyedAt (j + 1) [x.key ++ "/limbs0"]) fun U => U.weights = W.weights → ((x.room (j + 1)).rules (j + 1)).Hold U :=
      have o := (q j hj).1.2.2.1 x m; have ⟨r, m, k⟩ := column_range m
      (fill_room _ _ _ (fun _ => x.most ^ 2) (fun _ _ _ => rfl) fun _ _ => ⟨sq_nonneg _, (of_decide_eq_true o).2.2⟩).imp fun U a u => a _ fun e _ => by rw [Column.val o, u, ← k, Z j hj r m]; simp
    refine (((Fills.list co n1.of_append_left.of_append_left).appendAt (Fills.list (fun x m => Spread.fill ((q j hj).1.2.2.2 x m)) n1.of_append_left.of_append_right)
      fun _ x y => List.disjoint_of_nodup_append n1.of_append_left x y).appendAt ((Fills.list sh n0.of_append_left).appendAt ((Fills.list (fun r m => Range.fill (R j hj r m) (p3 r m).2) nd.of_append_left).appendAt ((Fills.list (fun x m => Cap.fill (c x m).1
      (capped_zero (C j hj x m) (by have := of_decide_eq_true (c x m).1; omega)) (Cap.bytes (c x m).2 (R j hj))) nd.of_append_right.of_append_left).appendAt
      ((Heads.fill (key := "q") (K := S.code) (often := S.often (j + 1)) p1 (.inl ⟨rfl, rfl⟩) (by decide)).appendAt (Heads.fill (key := "k") (K := S.code) (often := S.often (j + 1)) p2 (.inr ⟨rfl, rfl⟩) (by decide)))
      fun _ x y => List.disjoint_of_nodup_append nd.of_append_right x y) fun _ x y => List.disjoint_of_nodup_append nd x y) fun _ x y => List.disjoint_of_nodup_append n0 x y) fun _ x y => List.disjoint_of_nodup_append n1 x y).imp fun U ⟨⟨b0, b1⟩, a0, a1, a2, a3, a4⟩ _ d u => ?_
    have f : U.weights (j + 1) "first_k" = 0 := u ▸ Z j hj (ranged "first_k" [hA, pA, cA] 23) (by simp [ranges])
    have y (key us) {K : Coding} {cap} (m : (⟨key, us, K.gauge, K.column, cap⟩ : Cap) ∈ caps S (j + 1)) (l) (hl) (x) (hx : x < K.features) (k) (hk : k < K.columns) : U ⟨.cell, j + 1, key ++ "/ints_gauge"⟩ (l ++ [x, k]) = 0 :=
      (Cap.stored (c _ m).1 d (a2 _ m (by rw [u])) (Cap.bytes (c _ m).2 (u ▸ R j hj)) hl (K.sizes.1 ▸ hx) (Nat.le_sub_one_of_lt hk)).1.trans (by simp [gauged, u, show W.weights _ key = 0 from C j hj _ m])
    have sub {E : Data} (m : E ⊆ _) : Based (boundData.tail ++ E) U := d.mono (List.append_subset.2 ⟨List.subset_append_left .., fun x k => List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_left _ (m k)⟩)⟩)
    refine .all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (.all (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r m => b0 r m u, List.forall_mem_map.2 fun r m => b1 r m (spread_data d hj m) (y _ _ (spread_cap m))⟩))⟩)
    exact .all (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r m => a1 r m (by rw [u]), List.forall_mem_map.2 fun r m => a2 r m (by rw [u])⟩,
      List.forall_mem_cons.2 ⟨a3 (sub (List.subset_append_left ..)) f (y _ _ (.head _)), List.forall_mem_cons.2 ⟨a4 (sub (List.subset_append_right ..)) f (y _ _ (.tail _ (.head _))), List.forall_mem_map.2 fun r m => a0 r m u⟩⟩⟩)
  obtain ⟨f, hf⟩ := (first.and (Fills.all later fun _ _ _ a b => Nat.succ.inj (a.1.symm.trans b.1)) fun _ a ⟨_, b⟩ => nomatch a.1.symm.trans b.1).world (D := onceData S)
    (by rintro x m (a | ⟨_, a⟩) <;> exact nomatch (kinds x m).symm.trans a.2.1)
  obtain ⟨b, ⟨a, a'⟩, same, -⟩ := hf V b
  replace hV : (f V).weights = W.weights := hV ▸ funext₂ fun i key => same _ (by simp [KeyedAt, Keyed])
  have H : (Rules.all (bounding S)).Hold (f V) := .all (List.forall_mem_cons.2 ⟨a hV, List.forall_mem_map.2 fun j m => a' j (List.mem_range.1 m) b hV⟩)
  obtain ⟨U, u, same, more⟩ := more_rooms b (fun x m k => nomatch (kinds x m).symm.trans k) (qs := strays S) (n := S.layers.size + 1) (keys := strayKeys) rooms fun i hi q m e he => by
    obtain ⟨x, mx, k⟩ := List.mem_flatMap.1 m; obtain ⟨r, len, rfl⟩ := List.getElem_of_mem k; clear m; have m := mx
    obtain ⟨-, n, v⟩ := stray_val ok b H (Nat.le_of_lt_succ hi) m (by simpa [strayRooms] using len) len
    have z : lineAt S (f V).weights i x.1 (x.2.1.map e) = 0 := funext fun k => by
      unfold coded at m; unfold lineAt; rw [hV]; split_ifs at m ⊢
      · rw [List.mem_singleton.1 m, top]; rfl
      obtain _ | j := i; · omega
      obtain ⟨c, mc, rfl⟩ := List.mem_map.1 m; rw [C j (by omega) c mc]; rfl
    rw [(v e he).1, n, z]; simp only [across, gauged, sub_zero, ite_self, Pi.zero_apply, mul_zero, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    generalize 4096 * _ * _ = y
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast y.lt_size_self.trans_le (by rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))⟩
  exact ⟨U, u, hV ▸ funext₂ fun _ _ => same _ (nomatch ·.1), once_iff.2 ⟨Rules.Hold.alike (p := fun n => ¬(n.kind = .cell ∧ n.key ∈ strayKeys)) (fun n k => same n fun z => of_decide_eq_true k z) only H, more⟩⟩
end KL.Ten
