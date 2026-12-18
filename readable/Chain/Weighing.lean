-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The binary claim gains that the elements M are right. -/
import Chain.SwitchMath
import Direct.BinaryClaimHonest
import Direct.TensorBasics
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State
open Finset Direct Binary.V
variable [Setting] {μ : Meanings} {Ω : Hashes} {W : Roots} {θ : Tabs Direct.F} {b b' b'' : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V}
  {s s' s'' : State}
local notation "c" => Setting.parameters.cards
theorem sum_keys {α κ : Type} [DecidableEq κ] {K : List κ} (once : K.Nodup) (key : α → κ) (f : κ → α → E) : ∀ {l : List α}, (∀ x ∈ l, key x ∈ K) →
    (K.map fun t => ((l.filter (key · = t)).map (f t)).sum).sum = (l.map fun x => f (key x) x).sum
  | [], _ => by simp
  | x :: l, h => by
    have one : (K.map fun t => if key x = t then f t x else 0).sum = f (key x) x := by rw [← List.sum_toFinset _ once]; simp [h x (.head _)]
    rw [List.map_cons, List.sum_cons, ← sum_keys once key f fun y m => h y (.tail _ m), ← one, ← List.sum_map_add]
    exact congrArg _ (List.map_congr_left fun t _ => by by_cases e : key x = t <;> simp [e])
def Switched.V.weight (x : Switched.V) (eta : ℕ → E) (card word : ℕ) : E := overAll x.W.words.shape.tail.dropLast fun l =>
  -(∑ n ∈ range 128, eta n * bitOf (bitAt x.W.bits (card :: l) n)) * ∑ h ∈ range 2, (if word = 2 * x.pair (card :: l) + h then 1 else 0) * Bin.y ^ h
theorem onWords_eq (x : Switched.V) (eta) : Switched.onWords.V x eta = pure (x.table, x.weight eta) := by
  refine congrArg (fun w : ℕ → ℕ → E => (pure (x.table, w) : Direct.V _)) (funext₂ fun card word => congrArg _ (funext fun l => ?_))
  rw [mul_sum]; refine sum_congr rfl fun h _ => ?_
  generalize (if word = _ then 1 else 0 : E) = u
  rw [← sum_neg_distrib, sum_mul]
  refine (sum_divMod 2 64 fun j g k => -u * Bin.y ^ h * eta j * Direct.parities x.W.bits (k :: card :: l ++ [g])).trans ?_
  exact sum_congr rfl fun n _ => by rw [Direct.parities, (bits_bit ..).least, bitAt]; simp only [Int.cast_natCast, List.cons_append]; ring
theorem Switched.V.value {x : Switched.V} (h : x.table.Worded θ Ω) (whole : 128 ∣ x.table.J2 * x.table.rows) (eta) :
    Direct.onWords x.table (fun card j1 a k => x.weight eta card (x.table.J2 * x.table.rows / 2 * (x.table.A * j1 + a) + k)) Ω =
      -∑ n ∈ range 128, eta n * elementM θ [x] n := by
  have left (a : E) (ns f) : a * overAll ns f = overAll ns (a * f ·) := map_overAll (.mulLeft a) ..
  simp only [Direct.onWords, weight, elementM, List.map_singleton, List.sum_singleton, Switched.V.over, mul_sum (range c), mul_comm (overAll ..), left]
  rw [sum_comm (s := range 128), neg_eq_neg_one_mul, mul_sum]; simp only [sum_overAll', left]
  refine congrArg _ (funext fun l => sum_congr rfl fun card hc => ?_)
  simp only [mul_left_comm (Ω ..), ← mul_sum]; simp only [mul_comm (Ω ..), worded_pair h whole (mem_range.1 hc)]
  simp [sum_mul, mul_assoc]
abbrev Group := ℕ × List Switched.V × WordsG.V
def Group.bits (x : Group) (b : Binary.V) : SecretV := b.spelled[x.1]!.bits
def Group.Right (x : Group) (b : Binary.V) (μ : Meanings) (θ : Tabs Direct.F) : Prop := ∀ n < 128, spell 128 ((x.bits b).numbered μ · n) = elementM θ x.2.1 n
def Group.Worded (x : Group) (θ : Tabs Direct.F) (Ω : Hashes) : Prop := ∀ y ∈ x.2.1, y.table.Worded θ Ω
theorem bits_same (e : b'.spelled.toList.map (·.bits) = b.spelled.toList.map (·.bits)) (x : Group) : x.bits b' = x.bits b := by
  have := congrArg (·[x.1]?) e; simp only [Group.bits, getElem!_def, List.getElem?_map, Array.getElem?_toList] at this ⊢
  revert this; cases b'.spelled[x.1]? <;> cases b.spelled[x.1]? <;> simp
variable [Judge]
variable (μ Ω W θ b s) in
structure Weighs (l : List Group) (b' : Binary.V) (s' : State) : Prop where
  (gains : Gains s s' 0) (shaped : b'.Shaped s') (same : b' = { b with spelled := b'.spelled, terms := b'.terms })
  (spelled : b'.spelled.toList.map (·.bits) = b.spelled.toList.map (·.bits)) (bits : b'.Bits μ → b.Bits μ ∧ ∀ x ∈ l, (x.bits b).Bits (128 / c) 128 μ)
  each : ∀ x ∈ l, ((x.bits b).Reads ∧ Even (x.bits b).key ∧ s'.Fixed (x.bits b).key) ∧ ∀ y ∈ x.2.1, b.Open y.table ∧ 128 ∣ y.table.J2 * y.table.rows
  sound : Strictly → (∀ x ∈ l, x.Worded θ Ω) → b'.worth μ Ω W = 0 → b.worth μ Ω W = 0 ∧ ∀ x ∈ l, x.Right b μ θ
  honest : ∀ μ Ω W θ, (∀ x ∈ l, x.Worded θ Ω ∧ x.Right b μ θ) → b'.worth μ Ω W = b.worth μ Ω W
theorem Weighs.trans {l l'} (h : Weighs μ Ω W θ b s l b' s') (g : Weighs μ Ω W θ b' s' l' b'' s'') : Weighs μ Ω W θ b s (l ++ l') b'' s'' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
  simp only [Group.Right, bits_same h.spelled, show b'.Open = b.Open by rw [h.same]; rfl] at g5 g6 g7 g8
  refine ⟨h.gains.then g1, g2, by rw [g3, h.same], g4.trans h.spelled, ?_, ?_, ?_, ?_⟩ <;> simp only [List.forall_mem_append]
  exacts [fun z => (h.bits (g5 z).1).imp_right (⟨·, (g5 z).2⟩), ⟨fun x m => (h.each x m).imp_left (.imp_right (.imp_right (g1.keeps _))), g6⟩,
    fun u v z => (h.sound u v.1 (g7 u v.2 z).1).imp_right (⟨·, (g7 u v.2 z).2⟩), fun _ _ _ _ v => (g8 _ _ _ _ v.2).trans (h.honest _ _ _ _ v.1)]
variable (μ Ω W θ) (dvd : c ∣ 128) (fine : s.Fine) (ok : b.Shaped s)
include dvd fine ok
theorem wp_weighGroup {x : Group} (shape : (x.bits b).shape = [c, 128 / c, 128]) :
    wp (weighGroup.V x.1 x.2.1) (b, q, i, o, s) fun _ p => ∃ b' s', p = (b', q, i, o, s') ∧ Weighs μ Ω W θ b s [x] b' s' := by
  let gap (μ θ n) := spell 128 ((x.bits b).numbered μ · n) - elementM θ x.2.1 n
  have coins {Q} (h : ∀ (k : ℕ → E) s', Gains s s' 0 → (Strictly → b.worth μ Ω W + ∑ n ∈ range 128, k n * gap μ θ n = 0 →
      b.worth μ Ω W = 0 ∧ ∀ n < 128, gap μ θ n = 0) → Q k s') : wp (laterCoinsE.V "eta" 128) s Q := by
    by_cases e : Strictly; swap; · exact wp_laterCoinsE_all fun _ => h _ _ (.refl fine) (absurd · e)
    cases e; exact wp_laterCoinsE (fun _ : Unit => _) (fun _ => gap μ θ) fun _ luck => h _ _ (.refl fine) fun _ z => luck (fun _ => z) ()
  delta weighGroup.V; wp_step
  refine coins fun eta s₁ g₁ luck => ?_
  wp_step
  refine wp_weighSpelled g₁.fine fun F s₂ e g₂ fixed => ?_
  rw [mapM_values _ fun y _ => onWords_eq y eta]; wp_step
  let b₁ := b.weigh x.1 fun card j => eta (128 / c * card + j)
  let f (Ω t) (y : Switched.V) := Direct.onWords t (fun card j1 a k => y.weight eta card (t.J2 * t.rows / 2 * (t.A * j1 + a) + k)) Ω
  refine wp_mono (wp_for (fun l p => ∃ b', p = (b', q, i, o, s₂) ∧ (∀ t ∈ l, b.Open t ∧ 128 ∣ t.J2 * t.rows) ∧
    b₁.Adds b' fun Ω => (l.map fun t => ((x.2.1.filter (·.table = t)).map (f Ω t)).sum).sum) ⟨_, rfl, nofun, .refl⟩ ?_) ?_
  · rintro l t - _ - ⟨b', rfl, all, adds⟩
    refine wp_bind (wp_weighInRow fun _ u v w => wp_pure ⟨rfl, _, rfl, List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2
      ⟨by rwa [adds.same] at v, u⟩⟩, (adds.trans w).congr fun Ω => ?_⟩)
    simp only [Pi.add_apply, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.filter_map, List.map_map, Function.comp_def, f]
    generalize List.filter _ _ = l
    rw [add_right_inj]
    induction l with
    | nil => simp [Direct.onWords]
    | cons y l ih => simp only [List.map_cons, List.sum_cons, ← ih]; simp only [Direct.onWords, add_mul, sum_add_distrib]
  rintro - _ ⟨b', rfl, all, adds⟩
  have is : x.bits b = F.bits := by simp only [Group.bits, getElem!_def, e]
  have mem := List.mem_of_getElem? (Array.getElem?_toList.trans e)
  replace all y (m : y ∈ x.2.1) := all _ (List.mem_eraseDups.2 (List.mem_map_of_mem m))
  have worth μ Ω W θ (u : x.Worded θ Ω) : b'.worth μ Ω W = b.worth μ Ω W + ∑ n ∈ range 128, eta n * gap μ θ n := by
    rw [adds.worth, worth_weigh e, sum_keys (nodup_dedup _) _ _ fun y m => List.mem_eraseDups.2 (List.mem_map_of_mem m),
      List.map_congr_left fun y m => Switched.V.value (u y m) (all y m).2 eta, Spelled.V.under, ← is, shape,
      show [c, 128 / c, 128][1]! = 128 / c from rfl, sum_divMod _ _ fun n card j => eta n * F.element μ card j, Nat.mul_div_cancel' dvd]
    simp only [gap, is, mul_sub, sum_sub_distrib]; rw [add_assoc, sub_eq_add_neg]; congr 2
    induction x.2.1 with
    | nil => simp [elementM]
    | cons y l ih => simp only [List.map_cons, List.sum_cons, ih]; simp only [elementM, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        add_zero, mul_add, sum_add_distrib, neg_add]
  refine wp_pure ⟨_, _, rfl, g₁.then g₂, adds.shaped ((ok.mono fun _ _ => (g₁.then g₂).keeps _).weigh e fixed), by rw [adds.same]; rfl,
    by rw [adds.same]; exact bits_weighed .., ?_, ?_, ?_, ?_⟩ <;> simp only [List.forall_mem_singleton]
  · rw [adds.same]; refine fun z => ⟨Bits.weigh z, ?_⟩
    have := z.2 trivial ⟨F.bits, _ :: F.weights⟩ (List.mem_of_getElem? (i := x.1) (by
      rw [Array.getElem?_toList]; exact (Array.getElem?_modify ..).trans ((if_pos rfl).trans (congrArg _ e)))) nofun
    rwa [← is, shape] at this
  · exact ⟨is ▸ ⟨(ok.spelled F mem).1.1, (ok.spelled F mem).2.1, fixed⟩, all⟩
  · exact fun l u z => (luck l (worth _ _ _ _ u ▸ z)).imp_right fun v n a => sub_eq_zero.1 (v n a)
  · exact fun _ _ _ _ u => by rw [worth _ _ _ _ u.1, sum_eq_zero fun n a => mul_eq_zero_of_right _ (sub_eq_zero.2 (u.2 n (mem_range.1 a))), add_zero]
theorem wp_weighGroups {l : List Group} (shape : ∀ x ∈ l, (x.bits b).shape = [c, 128 / c, 128]) :
    wp (weighGroups.V l) (b, q, i, o, s) fun out p => out = l.map (fun x => (x.bits b, x.2.2.bits)) ∧
      ∃ b' s', p = (b', q, i, o, s') ∧ Weighs μ Ω W θ b s l b' s' := by
  refine wp_mapM (fun l out p => out = l.map (fun x : Group => (x.bits b, x.2.2.bits)) ∧ ∃ b' s', p = (b', q, i, o, s') ∧ Weighs μ Ω W θ b s l b' s')
    ⟨rfl, _, _, rfl, .refl fine, ok, rfl, rfl, by simp, nofun, by simp, fun _ _ _ _ _ => rfl⟩ ?_
  rintro l x _ _ _ rfl ⟨rfl, b', s', rfl, h⟩
  wp_use wp_weighGroup μ Ω W θ dvd h.gains.fine h.shaped (bits_same h.spelled x ▸ shape x (by simp))
  rintro - _ ⟨_, _, rfl, g⟩; wp_step
  exact ⟨by rw [List.map_append, List.map_singleton, ← bits_same (h.trans g).spelled]; rfl, _, _, rfl, h.trans g⟩
end Readable.Chain
