-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The carry of implicit sums, as a lead. -/
import Chain.CarryTwins
import Chain.CarryMath
import Floats.HonestResting
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset Chain Model Bfloat
variable [M : Far]
section
variable [Setting]
def Rest.fold (x : Rest) : Fold.V := ⟨x.left[0]!, x.left[1]!, x.left[2]!, x.left[3]!, { x.next with place := x.next.place - 2 }⟩
def Rest.Folds (x : Rest) (region : Option ℕ) : Prop := x.cells = [] ∧ (region.isSome → x.fold.Fine) ∧ x.unseen = region.elim 0 x.fold.unseen
def _root_.Readable.Chain.carryDuty (region : Option ℕ) : Duty :=
  ⟨[], region.elim 0 2, (·.Folds region), fun x Θ _ v => ∀ n ∈ region, x.fold.Right (Θ n) v⟩
theorem _root_.Readable.Chain.carried_fold {region} {z : LateClaim.V} (h : (carryDuty region).Post z.rest) :
    let D := carryDuty region; let y := Chain.foldOf.V z; z.cells = [] ∧ z.rest.last D.more = region.elim [] (fun _ => y.words) ∧
    (region.isSome → y.Fine) ∧ ∀ Θ u v, D.Owed z.rest Θ u v ↔ ∀ n ∈ region, y.Right (Θ n) v := ⟨h.1, by cases region <;> rfl, h.2.1, fun _ _ _ => .rfl⟩
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fold.V)
theorem map_implied (y) : φ (x.implied y) = x.implied (φ <| y ·) := by simp [Fold.V.implied, Fold.V.weigh, map_wholeAt]
theorem number_congr [Halved R] [Halved S] {v w} (h : ∀ y ∈ x.words, ∀ i < cardCount, ∀ j < 8, w y [i, j] = φ (v y [i, j])) :
    x.number w = φ (x.number v) := by
  have k y m i (lt : i ∈ range _) : numberOf (w y) i = φ (numberOf (v y) i) :=
    map_numberOf φ .. ▸ sum_congr rfl fun j u => by rw [h y m i (mem_range.1 lt) j (mem_range.1 u)]
  rw [Fold.V.number, sum_congr rfl fun i m => by rw [k _ (.head _) i m, k _ (.tail _ (.head _)) i m]]
  simp only [Fold.V.number, map_sum, map_add, map_mul, map_pow, map_ofNat]
end
theorem _root_.Readable.Chain.Framed.rows (f : Framed) : volume tokens = 2 ^ 17 ∧ bands * g = 2 ^ 17 ∧ 2 ^ log2 g = g ∧ log2 g ≤ 17 ∧ bands ≠ 1 := by
  have : volume tokens = 2 ^ 17 := by
    simp [Model.tokens, position, Model.card, cardAxis, slot, pos, axis, Outline.spanAxes, volume, Outline.cards, Outline.slots, f.cards, f.slots, f.spans]
  unfold bands; rw [this]; obtain e | e := f.g <;> rw [e] <;> decide +kernel
namespace Mod
open TermOf
variable [Setting] {region : ℕ}
theorem sum_listSum {α} (l : List α) (s : Finset ℕ) (f : ℕ → α → F) : ∑ i ∈ s, (l.map (f i)).sum = (l.map fun t => ∑ i ∈ s, f i t).sum := by
  induction l <;> simp [sum_add_distrib, *]
theorem sum_rows {a b c} (f : ℕ → F) : ∑ i ∈ range (a * b * c), f i = ∑ k ∈ range c, ∑ i ∈ range a, ∑ j ∈ range b, f (c * (b * i + j) + k) := by
  rw [KL.sum_range_mul, sum_comm]; simp only [KL.sum_range_mul]
theorem implicit_val {a : Atom.V} {k θ η} (g : a.Good) (axes : a.axes = axesOf k) (e : a.parts == (Dy.Chain.limbsOf.V region k).map (·.toM))
    (r : InRange η) : a.val θ ((axesOf k).map η) = wholeAt (θ region) k (index (axesOf k) η) * oneHalf ^ unitOf k := by
  have alike {l m : List TermV} (a : ∀ t ∈ l, t.Good) (b : ∀ t ∈ m, t.Good) (e : l == m) : sumVal θ (axesOf k) l η = sumVal θ (axesOf k) m η := by
    induction l generalizing m <;> cases m <;> try cases e
    · rfl
    rename_i ih _ _; rw [List.forall_mem_cons] at a b; replace e := Bool.and_eq_true_iff.1 e
    rw [sumVal, sumVal, alike_val a.1 b.1 e.1, ih a.2 b.2 e.2]
  rw [← axes, g.fine.parts (fun n => by rw [n] at e; cases e) θ η r, axes, alike (Atom.V.good_iff.1 g).2 (List.forall_mem_map.2 fun t m =>
    (limbs_good (axes ▸ g.fine.nodup) (fun v m => (g.fine.axes v (axes ▸ m)).1) t m).toM) e, ← Dy.tabsM_lift θ, Dy.sumVal_toM, limbs_val]
  simp only [impliedAt, map_wholeAt, map_mul, map_pow, Halved.map_half, Dy.tabsM_lift, Dya.into_lift]
variable [Walk] {I G lucky} {x : LateClaim.V} {d w r} {l : List (TermV × ℕ × ℕ)} in
theorem goes_carry (f : Framed) (Φ : Floor I lucky) (S : Since I G) (h : ∀ t ∈ l, t.1.Good) (s : StandsOn I d w r) :
    Goes (Chain.carry.V region x l) d w fun y d' w' => d' = d ∧ StandsOn I d w' r ∧ ∃ (z : Fold.V) (left numbers : _),
      y = { x with next := x.next.later 2, numbers := x.numbers ++ numbers, left, unseen := z.unseen region } ∧
      left.map (·.held) = [z.a, z.onM, z.c0, z.c] ∧ z.low = x.next ∧ z.Fine ∧ numbers.map (·.2) = z.words ∧ (∀ y ∈ numbers, y.1.Residue) ∧
      ∀ θ words, z.number words = z.implied (θ region) → onWords numbers words = aged G (l.map fun t => (t.2.2, (t.1.val · [] 0))) θ := by
  unfold Chain.carry.V
  obtain _ | ⟨⟨first, i, age⟩, l⟩ := l; · exact .fail
  have one : (first, i, age) ∈ _ :: l := .head _
  dsimp -zeta only; generalize (first, i, age) :: l = l at *
  extract_lets rows parted point n kind onHead weights; refine .bind (.get ?_); extract_lets vectors coinsOn
  refine .bind (.require fun req => .bind (Φ.make makes_evaluable s fun _ w shown s => ?_))
  obtain ⟨perm, coins, each⟩ := of_decide_eq_true req; obtain ⟨vol, all, two, le, many⟩ := f.rows
  simp only [List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons, List.isPerm_iff] at perm coins each
  rw [eqArray.V, if_neg many]
  refine .bind (.liftPure (.bind (.liftPure (.bind (.liftPure (.bind (.liftPure (.bind (.liftPure (.bind (.lift (Walk.mono (S s.2.2) ?_))))))))))))
  rintro _ w ⟨rfl, s'⟩
  refine .bind (Φ.make makes_foldNumbers ⟨s.1, s.2.1, s'⟩ fun N w ⟨a, b, total⟩ s => .pure ⟨rfl, s, _, _, _, rfl, rfl, rfl,
    ⟨by simp only [List.forall_mem_cons, (residue_define _).short]; simp, rfl⟩, a, b, fun θ words right => ?_⟩)
  have few : n ≤ 2 := by unfold n curves; split <;> simp
  have form t (m : t ∈ l) : ∃ c a fs, t.1 = ⟨c, (a, axesOf (kind t.1)) :: fs⟩ ∧ a.axes = axesOf (kind t.1) ∧ AllShown fs ∧
      a.parts == (Dy.Chain.limbsOf.V region (kind t.1)).map (·.toM) := by
    obtain ⟨-, -, lt, a, b, -⟩ := each t m
    have := List.findIdx_getElem (w := show kind t.1 < (List.range 3).length by simp; omega)
    obtain ⟨⟨c, _ | ⟨⟨y, vs⟩, fs⟩⟩, _⟩ := t; · cases b
    exact ⟨c, y, fs, congrArg (fun v => TermOf.mk c ((y, v) :: fs)) b, a, fun f k => shown f (List.mem_flatMap.2 ⟨_, m, k⟩), by simpa [kind] using this⟩
  have sub : point ⊆ first.factors.tail := by simp [point, parted]
  have good : Goods point := (h _ one).sub .one fun _ m => List.mem_of_mem_tail (sub m)
  obtain ⟨once, pos⟩ : rows.Nodup ∧ 0 < volume heads := by
    obtain ⟨_, a, _, e, axes, -⟩ := form _ one; have g := ((e ▸ h _ one).atoms _ (.head _)).fine
    exact ⟨(axes ▸ g.nodup).of_append_left, Defer.volume_pos fun v m => (g.axes v (by simp [axes, axesOf, m])).1⟩
  let P i := onHead (i % volume heads) * eqAtV (tokens.reverse.flatMap coinsOn) (i / volume heads)
  have at' η (r : InRange η) : prodVal θ point η = P (index rows η) := by
    have lt := index_lt r pos
    rw [prodVal_point (E := (eqAtV <| coinsOn ·)) once perm fun y m v k e => ?_, ← (eqAtV_index (coins · · |>.2) r).2,
      ← vector_at (tidy := false) (good.sub .one (List.filter_subset_self _)) (fun y m => shown y (List.mem_flatMap.2 ⟨_, one, sub (List.mem_filter.1 m).1⟩))
      once.of_append_right pos r, index_append]
    · simp only [P, Nat.mul_add_mod, Nat.mul_add_div pos, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, add_zero, onHead]
    have ne := (coins v k).1; unfold coinsOn at ne ⊢
    cases z : vectors.find? _ with | none => simp [z] at ne | some u => ?_
    obtain ⟨y', m', q⟩ := List.any_eq_true.1 (List.find?_some z :)
    obtain ⟨gu, _, known, val⟩ := s.1.vectors u (by simpa [vectors] using List.mem_of_find?_eq_some z)
    have same := alike_factor (θ := θ) (good.atoms _ m') gu q
    cases List.inj_on_of_nodup_map (perm.nodup_iff.2 (once.map fun _ _ => List.singleton_inj.1)) m m' (e.trans same.1.symm)
    rw [z] at ne; rw [same.2, val_known known]; refine val ne _ ?_
    rw [← ((good.atoms _ m).alike (θ := θ) gu (Bool.and_eq_true_iff.1 q).1).1, volume, ← sizes, ← (good.vars _ m).1, e]
    simpa [sizes] using r v ((coins v k).2 ▸ by positivity)
  let T i k (t : TermV × ℕ × ℕ) := let B := if k = 2 then coordinates else []
    ∑ j ∈ range (volume B), vector.V ⟨t.1.coef / 2 ^ unitOf k, (parted t.1).2⟩ B j false * wholeAt (θ region) k (volume B * i + j)
  have val t (m : t ∈ l) : t.1.val θ [] 0 = ∑ i ∈ range (volume rows), P i * T i (kind t.1) t := by
    obtain ⟨c, a, fs, e, axes, known, parts⟩ := form t m; have g := h t m; have p := (each t m).1
    simp only [T, parted, List.partition_eq_filter_filter] at p ⊢; generalize kind t.1 = k at *; rw [e] at g p ⊢
    have ga := g.atoms _ (.head _)
    refine val_parted g (axes ▸ ga.fine.nodup :) known good p (fun v m => ?_) fun η r => ⟨at' η r, implicit_val ga axes parts r⟩
    obtain ⟨y, k, m⟩ := mem_variablesOf.1 m; obtain ⟨u, k, e⟩ := List.mem_map.1 (perm.subset (List.mem_map_of_mem k))
    exact List.mem_singleton.1 (e ▸ m) ▸ k
  rw [total, right, aged, List.map_map, List.map_congr_left (g := fun t => G[age]?.getD 1 * ∑ i ∈ range (volume rows), P i * T i (kind t.1) t)
    fun t m => by simp only [Function.comp, val t m, (each t m).2.1], List.sum_map_mul_left, ← sum_listSum, volume_append, vol, ← all,
    sum_rows, Fold.V.implied, Fold.V.weigh]
  refine congrArg _ (sum_congr rfl fun head a => sum_congr rfl fun band b => sum_congr rfl fun m e => ?_)
  rw [mem_range] at a b e
  have entry {k j} {u : ℕ → F} (lt : j < k) : (((ArrV.residue ⟨[k], onFirst fun i => onNone (u i)⟩).held [j]).valMinAbs : F) = u j :=
    ((residue_define _).lift _).trans (Sumcheck.held_one _ lt)
  have lt : bands * head + band < volume heads * bands := by nlinarith
  rw [List.sum_map_mul_left, sum_kinds l (kind ·.1) n few (each · · |>.2.2.1) (T _), entry lt, entry e]
  refine congrArg₂ _ ?_ (congrArg₂ _ (sum_congr rfl fun k m => ?_) ?_)
  · simp only [P, mul_assoc, sum_split lt, Nat.mul_add_mod, Nat.mul_add_div pos, Nat.mul_add_div (Nat.zero_lt_of_lt b), Nat.mod_eq_of_lt, Nat.div_eq_of_lt, a, b,
      add_zero, List.splitAt_eq]
    erw [Sumcheck.held_one _ b]
    rw [mul_comm (eqAtV ..), ← eqAtV_split _ _ (two ▸ e :) ?_, two]
    rwa [Nat.pow_right_injective le_rfl ((eqAtV_index (coins · · |>.2) .zero).1.trans vol)]
  · rw [mem_range] at m
    rw [entry m, show List.sum _ = ∑ j ∈ range n, (if k = j then 1 else 0) * weights j [] 0 from rfl]
    simp [T, weights, m, show k ≠ 2 by omega, List.sum_map_mul_right]
  · rw [sum_congr rfl fun j m => by rw [entry (mem_range.1 m)]]
    simp only [T, if_true, ← sum_listSum, weights, List.sum_map_mul_right]
theorem runs_carry (f : Framed) {region held} : Runs [] ⟨[], region.elim 0 2, (·.Folds region), fun x θ _ v =>
    ∀ n ∈ region, x.fold.number v = x.fold.implied (θ n)⟩ (Chain.carryRun.V region) held := by
  intro _ R I J _ _ d w r _ _ _ _ pass old none s
  obtain rfl := pass.2.resolve_right nofun
  refine .pure ⟨⟨rfl, rfl⟩, [], [], nofun, old, s.congr fun _ => by simp [aged, Descent.V.aged, none],
    fun I G _ x x₀ back l d w r Φ S good ok k ⟨a, b, _, cells, blank⟩ s => ?_⟩
  rw [List.append_nil] at a b; replace k : x.From x₀ := by convert k using 1 <;> [rw [← a]; rw [← b]]
  simp only [List.partition_eq_filter_filter, List.append_nil]
  refine (goes_addMatrices Φ S good (fun t m => ok t (List.mem_filter.1 m).1) k s).then ?_
  rintro y _ w ⟨rfl, s, k, e, v⟩
  cases region with
  | none => exact .pure ⟨rfl, s, ⟨k.1.made, k.2⟩, ⟨congrArg (List.map _) (e.2.2.trans cells), nofun, e.2.1.trans blank⟩,
      fun θ z words lim _ u _ => by simpa [Function.comp_def] using (v θ z words lim u).2⟩
  | some n => ?_
  refine (goes_carry f Φ S (fun t m => ok t (List.mem_filter.1 m).1) s).mono ?_
  rintro _ _ w ⟨rfl, s, z, left, N, rfl, held, low, fine, words, residues, val⟩
  have same {u c} : Rest.fold ⟨left.map (·.held), u, y.next.later 2, c⟩ = z := by rw [held, ← low]; rfl
  have next : y.next = x₀.next.later (y.carried.map Carried.V.held).length := k.1.next.1
  refine ⟨rfl, s, ⟨{ k.1 with fine := { k.1.fine with numbers := ?_ }, numbers := ?_, next := ⟨?_, k.1.next.2⟩ }, k.2⟩,
    ⟨congrArg (List.map _) (e.2.2.trans cells), fun _ => (congrArg Fold.V.Fine same).mpr fine, congrArg (·.unseen n) same.symm⟩, fun θ z v' lim _ u right => ?_⟩
  · exact List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.1 k.1.fine.numbers, fun a m =>
      show a.1.held.Under (KL.oddPart (y.q.raw [0])) from k.2 ▸ (residues a m).under⟩)
  · have := k.1.made.numbers
    simp [LateClaim.V.out, LateSum.V.out, Function.comp_def, words, Fold.V.words, low, next, List.range_succ, Number.later] at this ⊢
    simp [this, add_assoc]
  · simp [LateClaim.V.out, next, Number.later, add_assoc]
  rw [worth_numbers, (v θ z v' lim u).2, val θ v' ((congrArg (fun z : Fold.V => z.number v' = z.implied (θ n)) same).mp (right n rfl)), add_assoc, aged, aged, aged, ← List.sum_append, ← List.map_append,
    ← List.map_append]
  exact congrArg _ (((List.perm_append_comm.trans (List.filter_append_perm ..)).map _).map _).sum_eq
end Mod
variable [Setting] {region : Option ℕ} {held : List ℕ}
theorem _root_.Readable.Chain.does_carrying (f : Framed) {region held} : (carrying.V region held).Does (carryDuty region) :=
  ⟨fun q _ n => letI := lateAt q n; ⟨_, _, Mod.runs_carry f, fun Θ old _ => ⟨rfl, fun x _ v w e _ right n m => by
    rw [number_congr (Dya.into _) x.fold (v := (v · ·)) (w := w) fun y _ i a j b => by rw [e y i a j b, map_intCast], right n m, map_implied]; rfl⟩⟩,
    nofun, nofun, fun x p _ _ => by simp [p.1]⟩
theorem implied_le (f : Framed) (small : M.frame.heads ≤ 256) {x : Fold.V} (h : x.Fine) {y : List ℕ → ℤ} (short : ∀ l, |y l| ≤ 2 ^ 127) :
    |x.implied y| ≤ 2 ^ 1000 := by
  have add {n b : ℕ} {u : ℕ → ℤ} (k : ℕ) (le : n ≤ 2 ^ k) (h : ∀ i < n, |u i| ≤ 2 ^ b) : |∑ i ∈ range n, u i| ≤ 2 ^ (k + b) :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun i m => h i (mem_range.1 m)).trans (by
      rw [card_range, nsmul_eq_mul, pow_add]; gcongr; exact_mod_cast le))
  have mul {a b : ℕ} {u v : ℤ} (h : |u| ≤ 2 ^ a) (g : |v| ≤ 2 ^ b) : |u * v| ≤ 2 ^ (a + b) := by rw [abs_mul, pow_add]; gcongr
  have whole k n : |wholeAt y k n| ≤ _ := add 2 le_rfl fun l _ => mul (a := 360) (by rw [abs_pow, abs_two]; gcongr; exacts [one_le_two, by omega]) (short _)
  have res a m := under_least (h.short a m); simp only [List.forall_mem_cons] at res
  have all := f.rows.2.1
  refine (add 8 ((volume_splitAxis (by simp)).trans_le small) fun _ _ => add 17 (all ▸ Nat.le_of_dvd (by omega) ⟨_, rfl⟩) fun _ _ =>
    add 17 (all ▸ Nat.le_of_dvd (by omega) ⟨_, mul_comm ..⟩) fun _ _ => mul (b := 623) (mul (res.1 _) (res.2.1 _)) ((abs_add_le ..).trans ((add_le_add
    (add 7 (by unfold curves; split <;> simp) fun _ _ => mul (res.2.2.1 _) (whole ..)) (add 7 (by decide +kernel) fun _ _ =>
      mul (res.2.2.2.1 _) (whole ..))).trans_eq (by rw [pow_succ _ 622, mul_two])))).trans (by gcongr <;> omega)
set_option exponentiation.threshold 1000 in
theorem halves {n : ℤ} (h : |n| ≤ 2 ^ 1000) : |n % 2 ^ 512| < 2 ^ 575 ∧ |n / 2 ^ 512| < 2 ^ 575 := by simp only [abs_le, abs_lt] at *; omega
attribute [-instance] Readable.Direct.decoded
theorem _root_.Readable.Chain.kept_carrying (f : Framed) (small : M.frame.heads ≤ 256) (cards : cardCount = M.cards) {a : Spot'} {named}
    (sheer : ∀ i ∈ held ++ region.toList, a.Sheer i) (off : ∀ n ∈ region, ∀ w ∈ weightsOf named, w.1 ≠ n) :
    (carryDuty region).Kept (carrying.V region held) a.L a.θ (exactly named <| a.θ ·) := by
  rw [List.forall_mem_append] at sheer
  refine ⟨(sheer.1 · · |>.2.1), fun h p i m l e => ?_, ⟨0, fun _ _ _ _ _ => rfl, nofun, fun _ _ => ⟨by simp, nofun⟩⟩, fun x ⟨_, fine, e⟩ => ?_⟩
  · rw [exactly, if_neg (by omega)]; exact ((sheer.1 i m).2.2 h p l e).imp (by simp [·, Dya.lift]) (by simp [·, Dya.lift])
  rw [e]; cases region with | none => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ => ⟨by simp, nofun⟩⟩ | some n => ?_
  refine ⟨fun h h' p q u => ?_, fun h _ => ?_⟩
  · unfold Fold.V.unseen; simp only [Option.elim, (sheer.2 n (.head _)).2.1 h h' p q u]
  have le := implied_le f small (fine rfl) (y := fun l => (a.θ h n l).valMinAbs) fun l => by
    rw [← (a.θ h n l).coe_valMinAbs, least_signed]; exact signed_le _
  have range n k : -2 ^ 72 ≤ wordOf n k ∧ wordOf n k < 2 ^ 72 := by simpa using wordOf_range n k
  simp only [Option.elim, Fold.V.unseen, apply_ite ZMod.valMinAbs, least_word (range ..), ZMod.valMinAbs_zero, List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine ⟨fun _ _ => by split; exacts [range .., by simp], fun v e _ u => ?_⟩; cases u
  set N := x.fold.implied fun l => (a.θ h n l).valMinAbs
  have spelt y (m : y ∈ x.last 2) {k : ℤ} (lt : |k| < 2 ^ 575) (u : (if y.place = x.fold.low.place then N % 2 ^ 512 else N / 2 ^ 512) = k) :
      ∑ i ∈ Finset.range cardCount, 2 ^ 133 * numberOf (R := Dya) (v y ·) i = (k : Dya) := by
    rw [sum_eq_single_of_mem 0 (by simp [cards, f.cards]) fun i a ne => by simp +contextual [numberOf, sum_eq_zero, e y m i (mem_range.1 a), ne],
      numberOf, ← sum_mul, mul_left_comm, mul_comm (2 ^ 133), Halved.half_pow, mul_one, ← sum_wordOf lt]; push_cast
    exact sum_congr rfl fun j b => by rw [e y m 0 (by simp [cards, f.cards]) j (mem_range.1 b), if_pos rfl, u, pow_mul, pow_mul, mul_comm]; norm_num
  simp only [Fold.V.Right, Fold.V.number, sum_add_distrib, add_comm 133, pow_add, mul_assoc, ← mul_sum (a := (2 : Dya) ^ 512)]
  rw [spelt x.fold.low (.head _) (halves le).1 (if_pos rfl), spelt x.fold.low.later (.tail _ (.head _)) (halves le).2 (if_neg (by simp [Number.later]))]
  rw [← Int.cast_two (R := Dya), ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_add, Int.emod_add_mul_ediv]
  refine (map_implied (Int.castRingHom Dya) ..).trans (congrArg _ (funext fun l => .symm ?_))
  exact if_neg fun k => off n rfl _ k.2 rfl
theorem Dy.makes_residues {x : Fold.V} (h : x.Fine) :
    Makes (Dy.Chain.Fold.residues.V x) (Dy.Shows · coordinates fun η => (x.c [index coordinates η]).valMinAbs) :=
  Dy.makes_vectorOn (fun v m => bare_axesOf 2 v (List.mem_append_right _ m)) fun _ =>
    .int ((under_least (h.short _ (by simp)) _).trans (by norm_num))
end Readable.Direct
