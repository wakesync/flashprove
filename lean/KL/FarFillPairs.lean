-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFillPairs.lean: gates, labels and weights can be filled. -/
import KL.FarWeights
import KL.Bf16FillNorm
namespace KL.Far
open Finset Function Spec Nemotron Bf16
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {i j : ℕ} {L : World} {e : Env} {b c : ℕ → ℤ} {s late : ℤ}

theorem exists_labels (P : Setting) (b c : ℕ → ℤ) (s late : ℤ) : ∃ o, ∀ j < 66, o j = some (labelOf P b c s late o j).toNat := by
  have (k : ℕ) : ∃ o, ∀ j < 66, 66 ≤ j + k → o j = some (labelOf P b c s late o j).toNat := by
    induction k with
    | zero => exact ⟨fun _ => none, fun _ _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨o, h⟩ := ih
      have same (x) (j) (m : 65 - k ≤ j) : labelOf P b c s late (update o (65 - k) x) j = labelOf P b c s late o j := congrArg (_ - List.sum ·) (List.map_congr_left fun n q => by
        rw [phiOf, phiOf, update_of_ne (by unfold Setting.serving at q; split_ifs at q <;> simp at q <;> omega)])
      refine ⟨update o (65 - k) (some (labelOf P b c s late o (65 - k)).toNat), fun j m m' => ?_⟩
      rw [same _ j (by omega)]
      by_cases q : j = 65 - k; exacts [by rw [q, update_self], by rw [update_of_ne q, h j m (by omega)]]
  exact (this 66).imp fun _ h j m => h j m (by omega)
theorem Tame.tabled (ok : P.ok Z B) (t : P.total = true) (T : Tame P b c s late) (o) : (-2210 ≤ labelOf P b c s late o 0 - 2304 * late ∧ labelOf P b c s late o 0 - 2304 * late ≤ 47250) ∧
    ∀ j < 66, 0 < j → 0 ≤ labelOf P b c s late o j ∧ labelOf P b c s late o j < (P.push j).labels := by
  obtain ⟨p, q⟩ := phiOf_le ok o; have f := abs_le.1 T.fine; obtain ⟨bits, st, top⟩ := T.total t
  rw [if_pos t] at p
  refine ⟨?_, fun j hj j0 => ?_⟩
  · have := abs_le.1 (st 0 (by omega)); have := q 1 one_pos
    simp [labelOf, distanceOf, Setting.serving, Setting.mid, Setting.apart, t, utmost] at *; omega
  rcases j with _ | _ | l; · omega
  · simp [labelOf, distanceOf, Setting.serving, Setting.push, Setting.mid, t]; omega
  have d := digitOf_le bits (l + 1) (by omega); rw [abs_le] at top
  by_cases m : l + 1 < 64
  · have := abs_le.1 (st _ m); have := q (l + 1 + 1) (by omega)
    simp only [labelOf, distanceOf, Setting.serving, Setting.push, centre, utmost, m, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_neg (show ¬l + 1 + 1 = 0 by omega), if_pos (show 2 ≤ l + 1 + 1 ∧ l + 1 + 1 < 65 by omega)] at *
    split_ifs at * <;> omega
  · obtain rfl : l = 63 := by omega
    simp [labelOf, distanceOf, Setting.serving, Setting.push, centre] at *; omega
/-- A pair's cell has a label. -/
def Listed (P : Setting) (late : Prop) (y : ℤ) : Prop := (¬late → 0 ≤ y) ∧ (P.total = false → P = { g := P.g, offset := P.offset } ∧ (¬late → y < 130560) ∧ (late → 0 ≤ y + P.offset ∧ y + P.offset < 130560))
theorem Tame.listed (ok : P.ok Z B) {late} [Decidable late] (T : Tame P b c s (truth late)) {o} (ho : ∀ j < 66, o j = some (labelOf P b c s (truth late) o j).toNat) (h : Listed P late (cellOf (referenceOf P b) s)) :
    ∀ j < P.pushes, let x := labelOf P b c s (truth late) o j; 0 ≤ x ∧ x < if j = 0 ∧ late then (P.push j).others else (P.push j).labels := by
  intro j m
  cases t : P.total
  · obtain ⟨is, h'⟩ := h.2 t; have f := abs_le.1 T.fine; have h := h.1
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ : P.mid = 8448 ∧ P.apart = P.offset ∧ (P.push 0).labels = 130560 ∧ (P.push 0).others = 130560 ∧ (P.push 1).labels = 16896 ∧ P.pushes = 2 := by
      have : P.first = 130560 ∧ P.second = 16896 := by rw [is]; exact ⟨rfl, rfl⟩
      simp only [Setting.mid, Setting.apart, Setting.push, Setting.pushes, t, Bool.false_eq_true, if_false, and_true, true_and]; omega
    have one : labelOf P b c s (truth late) o 1 = s - 128 * c 0 + P.mid := sub_zero _
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ labelOf P b c s (truth late) o 1 by omega)
    have ph : phiOf P o 1 = (x + 127) / 128 := by rw [phiOf, ho 1 (by omega), hx, Int.toNat_natCast, Option.elim, if_pos (by omega)]; rfl
    have zero : labelOf P b c s (truth late) o 0 = 2048 * referenceOf P b - c 0 + (P.mid / 128 : ℕ) + P.apart * truth late - (x + 127) / 128 := by simp [labelOf, distanceOf, Setting.serving, referenceOf, t, ph]
    unfold cellOf at h h'; rw [n2] at zero
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals by_cases q : late <;> simp only [q, truth, if_true, if_false, and_true, and_false, one_ne_zero, not_true, not_false_iff, true_imp_iff, false_imp_iff, mul_one, mul_zero] at h h' one hx zero ⊢ <;> omega
  have ps : P.pushes = 66 := if_pos t; have tb := T.tabled ok t o
  rcases j.eq_zero_or_pos with rfl | j0; swap; · rw [if_neg (by omega)]; exact tb.2 j (ps ▸ m) j0
  have tb1 := tb.1
  have lc := label_cell T fun j m j0 => ⟨_, ho j (ps ▸ m), by have := tb.2 j (ps ▸ m) j0; omega, by have := tb.2 j (ps ▸ m) j0; omega⟩
  by_cases q : late <;> simp only [q, truth, if_true, if_false, and_true, and_false, Setting.push, t] at tb1 lc ⊢; · omega
  have := h.1 q; omega
/-- A tensor with these values modulo the prime. -/
theorem residue_fill (key : String) (f : List ℕ → ℤ) : FillAt i [(.cell, key)] fun L => ∀ l, (L ⟨.cell, i, key⟩ l : Residue) = f l := fun _ =>
  ⟨fun _ l => (f l).bmod prime.toNat, fun _ l _ => by
    have := @Int.bmod_lt (f l) prime.toNat (by decide); have := @Int.le_bmod (f l) prime.toNat (by decide)
    dsimp only; generalize (f l).bmod _ = x at *
    rw [show ((prime.toNat : ℕ) : ℤ) = prime from rfl, prime_val] at *; rcases abs_cases x with h | h <;> rw [h.1] <;> omega,
    fun L a l => by rw [a ⟨.cell, i, key⟩ ⟨rfl, .head _⟩]; exact residue_eq.2 Int.dvd_bmod_sub_self⟩
theorem residue_zero {x y : Ex} (h : (x.val L e : Residue) = y.val L e) : prime ∣ (x - y).val L e := Ex.val_sub x y ▸ residue_eq.1 h
def pairTags : Tags := [(.cell, "pairs/gate" ++ "")] ++ ([(.cell, "pairs/gate" ++ "1")] ++ ([(.cell, "pairs/gate" ++ "0")] ++ ([(.cell, "pairs/s")] ++ ([(.cell, "pairs/c")] ++ [(.cell, "pairs/low")]))))
def pushTags : Tags := [(.cell, "pairs/d")] ++ ([(.cell, "pairs/gated")] ++ ([(.cell, "pairs/b")] ++ [(.cell, "pairs/H")]))
/-- Those of layer i, with its pushes. -/
def Own (i : ℕ) (k : Tags) (n : Nm) : Prop := n.layer = i ∧ Tagged k n ∨ n.layer / 128 = i ∧ Tagged pushTags n
def opens (P : Setting) (B : Seats) (Y : Plan) (live : ℕ → ℤ) (far : ℤ) (l : List ℕ) : Prop := let x (k : ℕ) := l.getD k 0
  (B.packed = true → x 2 / P.g * P.g < B.alive Y (B.number (x 0) (x 1))) ∧ live (x 3) = 1 ∧
    ((x 0 = x 4 ∧ x 1 = x 5) ∧ x 6 / P.g ≤ x 2 / P.g ∨ (B.request Y (x 4) (x 5) = B.request Y (x 0) (x 1) ∧ B.number (x 4) (x 5) < B.number (x 0) (x 1)) ∧ far = 1)
def lates (P : Setting) (l : List ℕ) : Prop := let x (k : ℕ) := l.getD k 0; (x 0 = x 4 ∧ x 1 = x 5) ∧ x 2 / P.g = x 6 / P.g ∧ x 2 < x 6
/-- Each one-hot has its 1. -/
def hotSums (P : Setting) (Z : Frame) (B : Seats) (i : ℕ) : Rules := { zero := (List.range P.pushes).map fun j => .sum (label P j) (ofPush Z B i j "pairs/H" [.on [label P j]]) - 1 }
open Classical in
set_option maxHeartbeats 1000000 in
theorem pairs_fill (ok : P.ok Z B) {Y} (a : B.admits Y) (Q R : List ℕ → States) (reads : ℕ → ℕ → ℤ) (far : ℤ) (top : List ℕ → ℕ → ℤ) : Fill (Own i pairTags) fun L => Known P B Y L → (bounding P Z B i).Hold L →
    Rules.Hold { zero := links P Z B i } L → Reads P L i (queries Z B i) Q → Reads P L i (keys Z B i) R → (∀ e, Ok e → (∀ g < Z.sources, onAt L i (e B.card) (e Z.head) g = reads (e Z.head) g) ∧ farAt L i (e B.card) = far ∧
      (rows Z B i).bits L e = top (vals e (tok B.toBatch [Z.head]))) → (∀ e, Ok e → Open P Z B Y L i e → ∀ g < Z.sources, (∀ k < Z.sources, onAt L i (e B.card) (e Z.head) k = if k = g then 1 else 0) →
      Listed P (Later P B e) (cellOf (referenceOf P ((rows Z B i).bits L e)) (fineOf P Q R (vals e (tok B.toBatch [Z.head])) (vals e (keyIx B) ++ [g])))) → ((defined P Z B i).Hold L ∧ (tabled P Z B i).Hold L) ∧ (hotSums P Z B i).Hold L := by
  let G := opens P B Y (fun h => ∑ g ∈ range Z.sources, reads h g) far
  let S (l : List ℕ) := ∑ g ∈ range Z.sources, reads (l.getD 3 0) g * fineOf P Q R (l.take 4) (l.drop 4 ++ [g])
  let C (l : List ℕ) (k : ℕ) := ∑ g ∈ range Z.sources, reads (l.getD 3 0) g * coarseOf P Q R (l.take 4) (l.drop 4 ++ [g]) k
  choose o ho using fun l : List ℕ => exists_labels P (top (l.take 4)) (C l) (S l) (truth (lates P l))
  let D (l j) := distanceOf P (top (l.take 4)) (C l) (S l) (truth (lates P l)) j
  let X (l j) := labelOf P (top (l.take 4)) (C l) (S l) (truth (lates P l)) (o l) j
  let V (j l) := truth (G l) * (X l j + ((P.push j).lift - 1 : ℕ))
  refine ((((residue_fill _ fun l => truth (G l)).and ((residue_fill _ fun l => truth (G l ∧ lates P l)).and ((residue_fill _ fun l => truth (G l ∧ ¬lates P l)).and ((residue_fill _ S).and ((residue_fill _ fun l => C (l.take 7) (l.getD 7 0)).and
    (residue_fill _ fun l => let x := (X (l.take 7) 0).toNat; if G (l.take 7) ∧ ¬lates P (l.take 7) then if l.getD 7 0 = x / 256 then (curve.getD (x % 256) 0 : ℤ) else 0 else 0)))))) (show pairTags.Nodup by decide +kernel)).and
    (Fill.all (N := fun (j : Fin 128) n => n.layer = 128 * i + j ∧ Tagged pushTags n) (fun j => ((residue_fill _ (D · j)).and ((residue_fill _ fun l => truth (G l) * D l j).and ((residue_fill _ (V j)).and
      (residue_fill _ fun l => truth (V j (l.take 7) = l.getD 7 0))))) (show pushTags.Nodup by decide +kernel)) fun _ _ _ p q => Fin.ext (by omega))
    fun n p ⟨_, _, q⟩ => (show ∀ x ∈ pairTags, x ∉ pushTags by decide +kernel) _ p.2 q).mono (fun n => Or.imp_right fun ⟨j, p, q⟩ => ⟨by omega, q⟩) ?_
  rintro L ⟨⟨g0, g1, g2, fs, fc, fl⟩, pu⟩ K N lk hQ hR hv nn
  have ps : 0 < P.pushes ∧ P.pushes ≤ 66 := by unfold Setting.pushes; split <;> omega
  replace ho l j (m : j < P.pushes) := And.intro (ho l j (by omega)) (ho l)
  have exact {n key l} {x : ℤ} (h : (L ⟨.cell, n, key⟩ l : Residue) = x) (small : |x| ≤ 2 ^ 126) : L ⟨.cell, n, key⟩ l = x := eq_of_small (residue_eq.1 h) (K.small ..) small
  have bit (p : Prop) {_ : Decidable p} : |truth p| ≤ 2 ^ 126 := by rcases truth_bit p with k | k <;> simp [k]
  have tk (e : Env) (x : List ℕ) : (vals e (pairIx Z B) ++ x).take 7 = vals e (pairIx Z B) ∧ (vals e (pairIx Z B) ++ x).getD 7 0 = x.getD 0 0 ∧ (vals e (pairIx Z B)).take 4 = vals e (tok B.toBatch [Z.head]) ∧
    (vals e (pairIx Z B)).drop 4 = vals e (keyIx B) ∧ (vals e (pairIx Z B)).getD 3 0 = e Z.head := by simp [pairIx, keyIx]
  have lt (e) : lates P (vals e (pairIx Z B)) ↔ Later P B e := by simp [lates, Later, Same, keyRow, pairIx, keyIx]
  have op (e) (he : Ok e) : G (vals e (pairIx Z B)) ↔ Open P Z B Y L i e := by
    have v := hv e he
    simp [G, opens, Open, Alive, Same, Earlier, keyRow, pairIx, keyIx, v.2.1, liveAt, sum_congr rfl fun g m => v.1 g (mem_range.1 m)]
  have tr {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : truth p = truth q := by unfold truth; simp only [h]
  have gv (e) (he : Ok e) : (gate Z B i).val L e = truth (Open P Z B Y L i e) ∧ (gate Z B i "1").val L e = truth (Open P Z B Y L i e ∧ Later P B e) ∧ (gate Z B i "0").val L e = truth (Open P Z B Y L i e ∧ ¬Later P B e) := by
    simp only [gate, onPair, cell, Ex.val_leaf, List.append_nil]
    exact ⟨(exact (g0 _) (bit _)).trans (tr (op e he)), (exact (g1 _) (bit _)).trans (tr ((op e he).and (lt e))), (exact (g2 _) (bit _)).trans (tr ((op e he).and (lt e).not))⟩
  have sc (e) (he : Ok e) : let l := vals e (pairIx Z B); ((products P Z B i (part i (queries Z B i) "fine" (linked P 0))).val L e : Residue) = S l ∧
      ((products P Z B i (part i (queries Z B i) "coarse" ((if P.total then [rung] else []) ++ linked P 0))).val L e : Residue) = C l (e rung) := by
    have s := scores_val ok he K lk hQ hR; simp only [S, C, tk e []]
    exact ⟨s.1.trans (congrArg _ (sum_congr rfl fun g m => by rw [(hv e he).1 g (mem_range.1 m)])), s.2.trans (congrArg _ (sum_congr rfl fun g m => by rw [(hv e he).1 g (mem_range.1 m)]))⟩
  have cv (e : Env) (l) : (L ⟨.cell, i, "pairs/c"⟩ (vals e (pairIx Z B) ++ if P.total then [l] else []) : Residue) = C (vals e (pairIx Z B)) l := by
    rw [fc, (tk e _).1, (tk e _).2.1]; cases t : P.total <;> simp [C, coarseOf, t]
  have dv (e) (he : Ok e) (j) (hj : j < P.pushes) : ((distance P Z B i j).val L e : Residue) = D (vals e (pairIx Z B)) j := by
    rw [distance_val ok he K (s := S (vals e (pairIx Z B))) (c := C (vals e (pairIx Z B))) (by simpa [onPair, cell] using fs _) (fun l _ _ => by rw [← cv]; cases t : P.total <;> simp [coarse, t, onPair, cell]) hj]
    simp only [D, (tk e []).2.2.1, (hv e he).2.2, tr (lt e)]
  have Hv (e : Env) (j) (hj : j < P.pushes) (x : ℕ) : L ⟨.cell, 128 * i + j, "pairs/H"⟩ (vals e (pairIx Z B) ++ [x]) = truth (V j (vals e (pairIx Z B)) = x) := by
    simpa only [tk e [x], List.getD_cons_zero] using exact ((pu ⟨j, by omega⟩).2.2.2 (vals e (pairIx Z B) ++ [x])) (bit _)
  have good (e) (he : Ok e) (h : Open P Z B Y L i e) : let l := vals e (pairIx Z B); (∀ j < P.pushes, 0 ≤ X l j ∧ X l j < if j = 0 ∧ Later P B e then (P.push j).others else (P.push j).labels) ∧ Picks P Z B L i e (o l) := by
    intro l
    obtain ⟨g, hg, one⟩ := (on_bits ok he N).1.one_hot h.2.1
    have T := tame ok he K N a hQ hR hg one h; have v := hv e he
    have one' (k) (m : k < Z.sources) := (v.1 k m).symm.trans (one k m)
    have xs : X l = labelOf P _ _ _ _ (o l) := funext fun j => by
      simp only [X, C, S, l, tk e [], sum_hot hg one', ← v.2.2, tr (lt e)]; rfl
    have all : ∀ j < P.pushes, 0 ≤ X l j ∧ X l j < if j = 0 ∧ Later P B e then (P.push j).others else (P.push j).labels := xs ▸ T.listed ok (xs ▸ (ho l 0 ps.1).2) (nn e he h g hg one)
    have ho (j) (m : j < P.pushes) : o l j = some (X l j).toNat := (ho l j m).1
    refine ⟨all, fun j hj => ?_⟩
    have z := all j hj; have sz := push_sizes ok hj
    have vv : V j l = ((P.push j).lift - 1 + (X l j).toNat : ℕ) := by simp only [V, truth, if_pos (show G l from (op e he).2 h)]; omega
    refine ⟨fun x m => ?_, fun e' y q f m => ?_⟩
    · rw [ho j hj] at m; cases m
      simpa only [ofPush, onPair, cell, Ex.val_leaf, List.append_nil, ← vv] using exact ((pu ⟨j, by omega⟩).2.2.1 l) (by rw [vv, abs_le]; split_ifs at z <;> omega)
    · rw [hotAt, val_readAt (f := fun x => truth (V j l = x)) (by simp [f]) fun k _ => by simpa [ofPush, onPair, cell, pairIx, keyIx, l, ← q] using Hv e' j hj k, if_pos (by simp; omega), ho j hj, vv]
      simp only [truth, num, Aff.val_add, val_num, Nat.cast_inj, Option.some.injEq]; simp [Aff.val]
  refine ⟨?_, fun e he => ⟨List.forall_mem_map.2 fun j m => ?_, nofun, nofun⟩⟩; swap
  · have hj := List.mem_range.1 m; have sz := push_sizes ok hj
    obtain ⟨x, hx, is⟩ : ∃ x < (P.push j).count, V j (vals e (pairIx Z B)) = x := by
      by_cases h : Open P Z B Y L i e; swap; · exact ⟨0, by omega, by simp [V, truth, op e he, h]⟩
      have := (good e he h).1 j hj
      exact ⟨(P.push j).lift - 1 + (X (vals e (pairIx Z B)) j).toNat, by split_ifs at this <;> omega, by simp only [V, truth, if_pos ((op e he).2 h)]; omega⟩
    rw [Ex.val_sub, Ex.val_sum, sum_congr rfl (g := fun k => if x = k then 1 else 0) fun k _ => by have := Hv e j hj k; rw [is] at this; simpa [ofPush, onPair, cell, pairIx, keyIx, truth] using this]
    simp [show x < (P.push j).count - 1 + 1 by omega]
  refine ⟨.all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_append.2 ⟨(lk e he).zero, ?_⟩, nofun, nofun⟩, List.forall_mem_map.2 fun j m e he => ⟨?_, nofun, List.forall_mem_singleton.2 ?_⟩⟩), fun e he => ⟨List.forall_mem_cons.2 ⟨residue_zero ?_, List.forall_mem_map.2 fun j m => residue_zero ?_⟩, nofun, nofun⟩⟩
  · have g := gv e he; have s := sc e he
    simp only [List.forall_mem_cons]
    refine ⟨residue_zero (by rw [g.1, val_open ok he K N]), residue_zero (by rw [Ex.val_mul, g.1, g.2.1, val_later ok he K]; simp [truth, ite_and]; split_ifs <;> rfl), residue_zero (by rw [Ex.val_sub, g.1, g.2.1, g.2.2]; simp only [truth]; split_ifs <;> simp_all),
      residue_zero (by rw [s.1]; simpa [onPair, cell] using fs _), residue_zero (by rw [s.2, ← cv]; cases t : P.total <;> simp [t, onPair, cell]), nofun⟩
  · have hj := List.mem_range.1 m; have p := pu ⟨j, by omega⟩; have g := (gv e he).1; have l := vals e (pairIx Z B)
    have f (key) : (ofPush Z B i j key).val L e = L ⟨.cell, 128 * i + j, key⟩ (vals e (pairIx Z B)) := by simp [ofPush, onPair, cell]
    simp only [List.forall_mem_cons]
    refine ⟨residue_zero (by rw [f, p.1, dv e he j hj]), residue_zero (by rw [Ex.val_mul, f, f, Int.cast_mul, p.2.1, p.1, g, tr (op e he), Int.cast_mul]), residue_zero ?_, residue_zero ?_, nofun⟩
    · rw [Ex.val_sub, Ex.val_add, Ex.val_mul, f, f, Int.cast_sub, Int.cast_add, p.2.2.1, p.2.1, g, Ex.val_total, List.map_map]
      by_cases h : Open P Z B Y L i e
      · rw [List.map_congr_left (g := phiOf P (o (vals e (pairIx Z B)))) fun k m => by simp [g, truth, h, (good e he h).2.phi ok K hj k m]]
        simp [V, X, D, labelOf, truth, h, (op e he).2 h]; ring
      · rw [List.sum_eq_zero (by simp +contextual [g, truth, h, eq_comm (b := (0 : ℤ))])]; simp [V, truth, h, op e he]
    · have x := Hv e j hj (e (label P j))
      rw [Ex.val_mul, Ex.val_mul, f, show (ofPush Z B i j "pairs/H" [.on [label P j]]).val L e = _ by simpa [ofPush, onPair, cell] using x, Int.cast_mul, Int.cast_mul, p.2.2.1, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, K.index j hj _ (he _)]
      unfold truth; split_ifs with q; exacts [by rw [← q], by simp]
  · have := Hv e j (List.mem_range.1 m) (e (label P j)); simp only [vals_append, vals_cons, vals_nil, Ix.val_one, this, truth]; split_ifs <;> simp
  · have hk : e (octave P.octaves) < 176 := by have := he (octave P.octaves); simp only [octave_top, Setting.octaves] at this ⊢; split_ifs at this ⊢ <;> omega
    have := fl (vals e (pairIx Z B) ++ [e (octave P.octaves)]); simp only [tk e [e (octave P.octaves)], List.getD_cons_zero, op e he, lt] at this
    rw [show Ex.val L _ e = L ⟨.cell, i, "pairs/low"⟩ (vals e (pairIx Z B) ++ [e (octave P.octaves)]) by simp [onPair, cell], this, Ex.val_sum]
    have g (k) : (gate Z B i "0").val L (update e step k) = truth (Open P Z B Y L i e ∧ ¬Later P B e) := by simpa [gate, onPair, cell, pairIx, keyIx] using (gv e he).2.2
    split_ifs with h q; rotate_right; · simp [g, truth, h]
    all_goals
      have p := good e he h.1
      rw [sum_congr rfl (g := fun m => if (X (vals e (pairIx Z B)) 0).toNat = 256 * e (octave P.octaves) + m then (curve.getD m 0 : ℤ) else 0) fun m hm => by
        have hm : m < 256 := mem_range.1 hm
        rw [Ex.val_mul, Ex.val_mul, g, (p.2 0 (by omega)).2 _ _ (by simp [pairIx, keyIx]) (by simp) (by simp only [Setting.push]; split_ifs <;> simp <;> omega), (ho _ 0 ps.1).1]
        simp [datum, K.lo _ (he (octave P.octaves)) m hm, mul_comm, truth, h, X], step_top, sum_cut (show 0 < 256 by omega)]
      simp only [q, if_true, if_false]
  · have hj := List.mem_range.1 m; have g := gv e he; have sz := push_sizes ok hj
    by_cases h : Open P Z B Y L i e; swap; · split_ifs <;> simp [g, truth, h]
    have p := good e he h; have z := p.1 j hj
    have u (n) (n0 : 0 < n) (hn : (P.push j).lift - 1 + n ≤ (P.push j).count) (q : X (vals e (pairIx Z B)) j < n) : (inTable P Z B i j n).val L e = 1 :=
      Eq.trans (by simp [inTable]) ((p.2.sum hj n0 hn (x := 1) (f := 1) fun _ _ => rfl).trans (by rw [(ho _ j hj).1]; exact if_pos (show (X _ j).toNat < n by omega)))
    by_cases q : Later P B e <;> split_ifs at z ⊢ <;> simp_all [truth]
end KL.Far
