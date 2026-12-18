-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMamba.lean: the block's rules force x, B, C and the walk's words on the card of a group. After HybridMamba. -/
import KL.ReachMambaState
import KL.ReachSuperKit
import KL.HybridMamba
import KL.ReachMambaSizes
namespace KL.Reach.MambaRules
open Super
open Super.MambaRules hiding Extra weights
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq earlier In Has
open Nemotron.Axis hiding d group head
open Super.Hybrid (Shape Source d group head)
open Super.Hybrid.MambaRules (weights Extra conv_le)
variable [Shape] [Deal] {κ i g γ ρ N : ℕ} {W : World} {e : Env} {S : Source} {r : ℕ → Row} {finer : Bool} {w : Layer} {fs : List Var}
omit [Deal] in
theorem sized {l} (F : Hybrid.Kept weights w) (key axes A) (hl : List.Forall₂ (· ≤ ·) l (tops axes)) (h : ∃ q ∈ weights, q.key = key ∧ q.lines ++ q.line = axes ∧ -A ≤ q.least ∧ q.most ≤ A := by
    simp [KL.Super.Hybrid.MambaRules.weights, KL.Super.Hybrid.MambaRules.channels, KL.Super.Hybrid.MambaRules.heads, KL.Super.Hybrid.MambaRules.states]) : |w key l| ≤ A := Hybrid.sized F key axes A hl h
omit [Deal] in
theorem owned_val (a : Ex) : (owned a).val W e = if e room.card ≤ group.top then a.val W (Function.update e group (e room.card)) else 0 := by simp [owned]
omit [Shape] [Deal] in
theorem map_off {v : Var} {k} (h : ∀ u ∈ fs, u.name ≠ v.name) : fs.map (Function.update e v k) = fs.map e := List.map_congr_left fun u m => update_other (h u m)
/-- Card g has the group γ of the weights w. -/
def Sees (W : World) (i g : ℕ) (w : Layer) (γ : ℕ) : Prop := ∀ k l, (if g ≤ group.top then W.weights i k (g :: l) else 0) = w k (γ :: l)
theorem Sees.mine (h : Sees W i g w γ) (he : In g ρ N e) (k) (hf : ∀ v ∈ fs, v.name ≠ 8 := by simp) : (mine i k fs).val W e = w k (γ :: fs.map e) := by
  rw [MambaRules.mine, owned_val, ← h, he.card]; simp [map_off (v := group) hf]
theorem Sees.across (h : Sees W i g w γ) (ok : Deal.ok) (he : In g ρ N e) {n} (hn : N ≤ n) (x : Carried S W ρ n r) (copy name) (hf : ∀ v ∈ fs, v.name ≠ 8 ∧ v.name ≠ 6 ∧ v.name ≠ 28 := by simp) :
    (across i S copy name fs).val W e = W (cell i copy) (spot g (start ρ + tick e) (fs.map e)) - Hybrid.onStream (r (tick e)) (w name) (γ :: fs.map e) := by
  have p := rows he.ok; have c := x _ p.1 _ p.2.1 he.request
  rw [MambaRules.across, Ex.val_sub, stored, Ex.val_leaf, he.here ok, owned_val, he.card]
  refine congrArg₂ _ rfl ?_
  have z := h name
  split_ifs at z ⊢; swap; · simp [Hybrid.onStream, coded, line, ← z]
  rw [val_coded (m := 2) (X := (r (tick e)).feature streamCode) (fun a ha j hj => by simpa [Ix.val, ← row.eq_1, tick] using c.feature (seats_lt.2 ⟨by omega, he.row.trans_le hn⟩) ha hj) (by simp)
    fun a j => by simp [map_off (v := d) fun u m => (hf u m).2.1, map_off (v := byte 3) fun u m => (hf u m).2.2]]
  simp [Hybrid.onStream, coded, line, ← z, map_off (v := group) fun u m => (hf u m).1]
/-- A copy has the sums on the stream. -/
def Crossed (W : World) (i g ρ N : ℕ) (r : ℕ → Row) (w : Layer) (γ : ℕ) (copy name : String) (fs : List Var) : Prop :=
  ∀ t < N, ∀ l, List.Forall₂ (· ≤ ·) l (tops fs) → W (cell i copy) (spot g (start ρ + t) l) = Hybrid.onStream (r t) (w name) (γ :: l)
/-- What the proofs of a block share. -/
structure Base (W : World) (i g ρ N : ℕ) (r : ℕ → Row) (w : Layer) (γ : ℕ) : Prop where
  (has : Has g ρ N) (based : Based data W) (sees : Sees W i g w γ) (live : γ ≤ group.top) (kept : Hybrid.Kept weights w) (extra : Extra w)
  (xs : Crossed W i g ρ N r w γ "mamba/x_across" "x" [head, channel]) (bcs : Crossed W i g ρ N r w γ "mamba/bc_across" "bc" [side, state])
  (zs : Crossed W i g ρ N r w γ "mamba/z_across" "z" [head, channel]) (sums : Crossed W i g ρ N r w γ "mamba/steps/summed" "step" [head])
/-- The block's rules, stage by stage. -/
structure Inputs (W i g ρ N r w γ) (finer : Bool) (κ : ℕ) : Prop extends Base W i g ρ N r w γ where
  (x : (xTab i κ finer).own.Hold W) (bc : (bcTab i).own.Hold W) (choices : (choiceRules i).Hold W)
structure Steps (W i g ρ N r w γ finer κ) : Prop extends Inputs W i g ρ N r w γ finer κ where
  (step : (stepTab i).own.Hold W) (weigh : (weightTab i).own.Hold W) (gain : (gainTab i).own.Hold W) (words : (stateRules i).Hold W)
def stateOf (W : World) (i g h J k : ℕ) : ℤ := W (cell i "mamba/steps/state") (k :: spot g J [h])
omit [Shape] in
theorem In.looks (he : In g ρ N e) (J) (hf : ∀ v ∈ fs, 6 ≤ v.name ∧ v.name < 211 := by simp) : vals (look e J) (earlier fs) = spot g J (fs.map e) := by rw [vals_look, map_look hf, he.card]
theorem earlier_bits (he : In g ρ N e) (J) : (stateAt i (earlier [head])).bits W (look e J) = stateOf W i g (e head) J := funext fun _ => congrArg (W _ <| _ :: ·) (he.looks J)
namespace Base
variable (H : Base W i g ρ N r w γ) (he : In g ρ N e)
include H he
theorem stored_val (j k fs) : (stored room j k (up :: fs)).val W e = W (cell j k) (spot g (start ρ + tick e) (fs.map e)) := congrArg _ (he.here H.has.ok fs)
theorem own_bits : (own i).bits W e = stateOf W i g (e head) (start ρ + tick e) := funext fun _ => congrArg (W _ <| _ :: ·) (he.here H.has.ok _)
theorem conv_val {name copy} (x : Crossed W i g ρ N r w γ copy name fs) (hf : ∀ v ∈ fs, 8 < v.name ∧ v.name < 211 := by simp) : (convolved i name copy fs).val W e = Hybrid.Mamba.conv w r name (γ :: fs.map e) (tick e) := by
  rw [convolved, Ex.val_add, Ex.val_sum, Hybrid.Mamba.conv, Ex.val_mul, H.sees.mine he _ fun v m => (hf v m).1.ne']
  refine congrArg₂ _ (sum_congr rfl fun k hk => ?_) rfl
  have p := he.update (v := tap) (Nat.le_of_lt_succ (mem_range.1 hk)); have u : fs.map (Function.update e tap k) = fs.map e := map_off fun v m => by have := hf v m; simp; omega
  have := he.row; have := H.has.le; have k4 : k < 4 := mem_range.1 hk
  rw [recent_val H.based H.has.ok p.ok, p.text, tick_update (by simp), update_self]
  split_ifs with c; swap; · simp
  have q : In g ρ N (look (Function.update e tap k) (start ρ + tick e + k - 3)) := ⟨look_ok H.has.ok p.ok (by omega), by simp [he.card], by simp [he.request], by simpa [tick] using he.row⟩
  have hg (v : Var) (m : v ∈ fs) : 6 ≤ v.name ∧ v.name < 211 := by have := hf v m; omega
  rw [Ex.val_mul, H.sees.mine q _ (List.forall_mem_append.2 ⟨fun v m => (hf v m).1.ne', by simp⟩), Ex.val_leaf, p.looks _ hg, u, show start ρ + tick e + k - 3 = start ρ + (tick e + k - 3) by omega,
    x _ (by omega) _ (Ok.tops he.ok fs)]
  simp [map_look hg, u]
/-- The log's argument and the rate. -/
theorem argument_val : let x := w "step_scale" [γ, e head] * Hybrid.onStream (r (tick e)) (w "step") [γ, e head] + w "step_bias" [γ, e head]
    (argument i).val W e = x ∧ |x| ≤ 2 ^ 40 ∧ (rate i).val W e = 16 * w "rate" [γ, e head] ∧ |w "rate" [γ, e head]| ≤ 2 ^ 24 := by
  have F := H.kept; have := H.live; have := he.ok head
  have l1 := abs_mul_le (sized F "step_scale" [group, head] 63 (l := [γ, e head]) (by shape)) (Hybrid.onStream_le (ρ := r (tick e)) fun c hc j hj => sized F "step" [group, head, byte 3, d] _ (l := [γ, e head] ++ [c] ++ [j]) (by shape))
  refine ⟨?_, (abs_add_le' l1 (sized F "step_bias" [group, head] (2 ^ 24) (l := [γ, e head]) (by shape))).trans (by norm_num), congrArg (16 * ·) (H.sees.mine he _), sized F "rate" [group, head] (2 ^ 24) (by shape)⟩
  rw [argument, Ex.val_add, Ex.val_mul, H.sees.mine he, H.sees.mine he, heads, H.stored_val he, H.sums _ he.row _ (Ok.tops he.ok _)]; rfl
theorem squares_val (h : ∀ k ≤ 127, W (cell i "mamba/bc/silu") (spot g (start ρ + tick e) [e side, k]) = Hybrid.Mamba.long w r (tick e) γ (e side) k) : let full := stored room i "mamba/bc/silu" states
    ((16 * .tie (var side) (num 0) + .tie (var side) (num 1)) * .sum state (full * full) : Ex).val W e = Hybrid.Mamba.squares w r (tick e) γ (e side) :=
  congrArg₂ (· * ·) (by have : e side ≤ 1 := he.ok side; simp; omega) (sum_congr rfl fun j hj => by
    rw [Ex.val_mul, states, H.stored_val (he.update (Nat.le_of_lt_succ (mem_range.1 hj)))]; simp [h j (Nat.le_of_lt_succ (mem_range.1 hj))])
end Base
namespace Inputs
variable (H : Inputs W i g ρ N r w γ finer κ)
include H
theorem x_is : ∀ t < N, ∀ h ≤ head.top, ∀ c ≤ 63, W (cell κ "mamba/x/silu") (spot g (start ρ + t) [h, c]) = Hybrid.Mamba.x finer w r t γ h c :=
  H.has.index2 head channel fun e he => by
  have p := H.x e he.ok; have F := H.kept; have := H.live; have := he.ok head; have := he.ok channel
  obtain ⟨b, z⟩ := laid_at p
  have := Silu.forces (Silu.all_ok.1 finer) b z (abs_le.2 (p.within _ (.head _))) (by
    rw [H.conv_val he H.xs]
    exact conv_le (fun c hc j hj => sized F "x" [group, head, channel, byte 3, d] _ (by shape)) (fun k hk => sized F "x_taps" [group, head, channel, tap] _ (by shape)) (sized F "x_bias" [group, head, channel] _ (by shape))) (by cases finer <;> decide)
  rw [H.conv_val he H.xs] at this
  exact (H.stored_val he _ _ [head, channel]).symm.trans this
theorem long_is : ∀ t < N, ∀ d ≤ 1, ∀ k ≤ 127, W (cell i "mamba/bc/silu") (spot g (start ρ + t) [d, k]) = Hybrid.Mamba.long w r t γ d k :=
  H.has.index2 side state fun e he => by
  have p := H.bc e he.ok; have F := H.kept; have := H.live; have := he.ok side; have := he.ok state
  obtain ⟨b, z⟩ := laid_at p
  have := Silu.forces Silu.all_ok.2.1 b (fun r m => z r (.tail _ m)) (abs_le.2 (p.within _ (.head _))) (by
    rw [H.conv_val he H.bcs]
    exact conv_le (fun c hc j hj => sized F "bc" [group, side, state, byte 3, d] _ (by shape)) (fun k hk => sized F "bc_taps" [group, side, state, tap] _ (by shape)) (sized F "bc_bias" [group, side, state] _ (by shape))) (by decide)
  rw [H.conv_val he H.bcs] at this
  exact (H.stored_val he _ _ [side, state]).symm.trans this
theorem choice_is (he : In g ρ N e) (v) : ((upTo 48).pick (MambaRules.choices i (.on [side])) 0 v).val W e = v (Hybrid.Mamba.choice w r (tick e) γ (e side)) := by
  obtain ⟨b, z⟩ := laid_at (H.choices e he.ok)
  simp only [List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨E, p⟩ := Pieces.lay (upTo_ok (n := 48) (by omega) (by omega)) b z.2 (by decide)
  have q1 := z.1.1; have q2 := z.1.2.1; have l := Hybrid.Mamba.squares_is w r (tick e) γ (e side)
  rw [Ex.val_sub, H.squares_val he (H.long_is _ he.row _ (he.ok side))] at q1
  simp only [Ex.val_sub, Ex.val_add, Ex.val_one, Cell.val_number, p.pick] at q1 q2 ⊢
  have u : _ ≤ 47 := p.le; have f := (Shorter.facts _ u).1; have : Shorter.floor 48 < _ := (Shorter.facts 47 le_rfl).1.2.2.1; have := b.spell 47 50; have := b.spell 97 50
  have e1 := zero_of_le q1 (by omega) (by omega); have e2 := zero_of_le q2 (by omega) (by omega)
  exact congrArg v (Nat.findGreatest_eq_iff.2 ⟨u, fun _ => by unfold Hybrid.Mamba.squares at e1; omega, fun k hk hk' => not_le.2 (by have := f.2.2.2 k hk' hk; unfold Hybrid.Mamba.squares at e1; omega)⟩).symm
theorem exponent_val (he : In g ρ N e) {d} (hd : d ≤ 1) : let x := Shorter.exponent (Hybrid.Mamba.choice w r (tick e) γ d); (exponent i d).val W e = x ∧ 0 ≤ x ∧ x ≤ 2 ^ 26 := by
  have := H.choice_is (he.update (v := side) hd) Shorter.exponent; have f (x) := (Shorter.facts _ (Shorter.choice_le x)).2.1
  simp only [Pieces.pick, Ex.val_add, Cell.val_form, exponent, Ex.val_num, show (MambaRules.choices i (.on [side])).bits W (Function.update e side d) = (MambaRules.choices i (.num d)).bits W e by
    simp [funext_iff, Cell.bits, Reach.MambaRules.choices]] at this ⊢
  exact ⟨by simpa using this, (f _).1, (f _).2.1.trans (by norm_num)⟩
theorem bc_is : ∀ t < N, ∀ d ≤ 1, ∀ k ≤ 127, W (cell i "mamba/bc/shifted") (spot g (start ρ + t) [d, k]) = Hybrid.Mamba.bc w r t γ d k :=
  H.has.index2 side state fun e he => by
  have p := H.bc e he.ok
  obtain ⟨b, z⟩ := laid_at p
  have x : (stored room i "mamba/bc/silu" states).val W e = _ := (H.stored_val he _ _ [side, state]).trans (H.long_is _ he.row _ (he.ok side) _ (he.ok state))
  have := shifted_forces b (z _ (.head _)) (abs_le.2 (p.within _ (.tail _ (.head _)))) (by
    rw [Ex.val_mul, x, H.choice_is he]; exact (abs_mul_le (Hybrid.Mamba.long_le ..) (Shorter.facts _ (Shorter.choice_le _)).2.1.2.2).trans (by norm_num))
  rw [Ex.val_mul, x, H.choice_is he] at this; exact (H.stored_val he _ _ [side, state]).symm.trans this
end Inputs
namespace Steps
variable (H : Steps W i g ρ N r w γ finer κ)
include H
theorem state_bits : ∀ t < N, ∀ h ≤ head.top, Bits (stateOf W i g h (start ρ + t)) 213 := H.has.index1 head fun e he => H.own_bits he ▸ fun k hk => (laid_at (H.words e he.ok)).1 k (by omega)
theorem level_is (he : In g ρ N e) : let u := (gains i).bits W e; let A := (wordsOf ((own i).bits W e)).depth / 16 + (Hybrid.Far.Mamba.token w r γ (e head) (tick e)).lift
    above.Lay u 178 (A / 2 ^ 22 - w "floor" [γ, e head]) ∧ spell ((own i).bits W e) 43 42 = gaining.value A ∧ spell u 185 45 - 2 ^ 44 = 2 ^ 41 * w "skip" [γ, e head] / gaining.value A := by
  have b := (laid_at (H.gain e he.ok)).1
  obtain ⟨A, X, ⟨a1, a2, a3⟩, ⟨x1, x2⟩, k1, k2, k3⟩ := gain_lay b (H.gain e he.ok).zero
  obtain ⟨b', z⟩ := laid_at (H.words e he.ok)
  have l := H.exponent_val he le_rfl; have f := Hybrid.Mamba.floor_le H.kept H.live (he.ok head) H.extra; have d := (holds (H.words e he.ok)).1; have x := (above_val x2).1
  simp only [Ex.val_add, Ex.val_sub, Ex.val_num, l.1, (deep_val fun k hk => b' k (by omega)).2, H.sees.mine he _ (fs := [head]), List.map] at a2 x1 k3
  have e1 := eq_of_near a2 (by omega) (abs_le.2 (by omega)); rw [abs_le] at a1
  obtain rfl := eq_of_near x1 (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have q := skip_is (a := A) ⟨f.1, f.2, by omega⟩ (H.extra _ H.live _ (he.ok head)).2; have p := gaining.within_le A 4092 8185; have u := abs_le.1 q.2
  have y := z _ (.tail _ (.tail _ (.head _))); have := gaining_le A; have := b'.spell 43 42; have := b.spell 230 13; have := b.spell 243 13
  rw [Ex.val_sub, (a3.vals Doubling.all_ok.2.2 b).2.2.1, Cell.val_number] at y
  simp only [Hybrid.Far.Mamba.token, ← e1, q.1]
  exact ⟨x2, by have := zero_of_le y (by omega) (by omega); omega,
    (floor_eq (r := spell ((gains i).bits W e) 230 13) (by linear_combination -eq_of_near k3 (by omega) (abs_le.2 (by omega))) (by omega) (by omega)).1.symm⟩
theorem step_is : ∀ t < N, ∀ h ≤ head.top, let f := w "floor" [γ, h]; let k := Hybrid.Far.Mamba.token w r γ h t; let x t := wordsOf (stateOf W i g h (start ρ + t))
    (x t).Keeps wider ∧ (x t).Ranged f k ∧ prime ∣ (x t).low wider f k - if t = 0 then St.beside wider 0 0 0 2 0 0 (-2 ^ 29) else (x (t - 1)).before wider := H.has.index1 head fun e he => by
  have st := H.words e he.ok; have f := holds st
  obtain ⟨b, z⟩ := laid_at (H.step e he.ok)
  obtain ⟨b', z'⟩ := laid_at (H.weigh e he.ok)
  obtain ⟨A, D, ⟨a0, a1, a3⟩, ⟨b0, b1⟩, ⟨-, c1⟩, d0⟩ := steps_low (fun k hk => b k (by omega)) z
  obtain ⟨E, a2, b2, c2⟩ := Doubling.lay laid_ok.2 b' z' (by decide)
  obtain ⟨l1, l2, l3, l4⟩ := H.argument_val he
  have l5 := H.exponent_val he zero_le_one; have l6 := f.1; have u := (H.level_is he).1
  rw [l1] at b0
  simp only [Ex.val_sub, Ex.val_add, Ex.val_num, l3, d0, l5.1, (deep_val fun k hk => (laid_at st).1 k (by omega)).2] at b1 b2
  rw [abs_le] at a3 l4
  obtain rfl := eq_of_near b0 (by omega) (by omega)
  obtain rfl := eq_of_near b1 (by omega) (abs_le.2 (by omega))
  obtain rfl : E = (Hybrid.Far.Mamba.token w r γ (e head) (tick e)).height - (wordsOf ((own i).bits W e)).depth / 16 := by
    rw [eq_of_near b2 (by omega) (abs_le.2 (by omega))]; simp only [Hybrid.Far.Mamba.token, Hybrid.Mamba.log]; ring
  have law := (laid_at st).2 _ (.head _); have law' := (laid_at st).2 _ (.tail _ (.head _)); have v := now_val b b' c1 rfl c2 u
  rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, previous_val H.based H.has.ok he.ok, opens_val H.based he.ok, Ex.val_num, he.text] at law law'
  rw [v.1] at law; rw [v.2] at law'
  simp only [← H.own_bits he]
  refine ⟨f, ⟨(under_low c2).1, sub_nonneg.1 (above_val u).1.1, fading_le ..⟩, (dvd_add law (law'.mul_left (2 ^ (73 + 2 * wider)))).trans (dvd_of_eq ?_)⟩
  split_ifs with c; · rw [St.beside]; ring
  have p := earlier_bits (W := W) (i := i) he (start ρ + tick e - 1); have q := p ▸ (show start ρ + (tick e - 1) = start ρ + tick e - 1 by omega) ▸ H.state_bits (tick e - 1) (by have := he.row; omega) _ (he.ok head)
  rw [before_val q, (deep_val q).1, p, show start ρ + tick e - 1 = start ρ + (tick e - 1) by omega]; ring
/-- **The state's words are the walk's**, by induction over the request's rows. -/
theorem walks {t h} (ht : t < N) (hh : h ≤ head.top) : let x j := wordsOf (stateOf W i g h (start ρ + j)); let u := Hybrid.Far.Mamba.words w r γ h
    ((x t).Is (u t) ∧ Low.carried u t = (if t = 0 then 0 else (x (t - 1)).carry 0) ∧ (t ≠ 0 → (u t).bucket = (u (t - 1)).bucket + (x t).jump)) ∧ (0 ≤ (x t).age ∧ 0 ≤ (x t).length ∧ (x t).age + (x t).length ≤ t) ∧
    ∀ j ≤ t, ((u j).bucket = (u t).bucket ↔ t - (x t).age ≤ j) ∧ ((u j).bucket + 1 = (u t).bucket ↔ t - (x t).age - (x t).length ≤ j ∧ j < t - (x t).age) := by
  intro x u
  have T := Low.far_recurrence wider_le (S := x) (fun j hj => H.step_is j hj h hh) t ht
  have f := (H.step_is t ht h hh).1
  exact ⟨T.1, ⟨by simp only [St.Keeps, St.Holds, St.age, x] at f ⊢; omega, by simp only [St.Keeps, St.Holds, St.length, x] at f ⊢; omega, T.2.1⟩, T.2.2⟩
theorem gain_val (he : In g ρ N e) : let G := Hybrid.Far.Mamba.gain w r (tick e) γ (e head)
    spell ((own i).bits W e) 43 42 = G ∧ spell ((gains i).bits W e) 185 45 - 2 ^ 44 = 2 ^ 41 * w "skip" [γ, e head] / G := by
  have := (H.level_is he).2; rwa [((congrArg (wordsOf · |>.depth)) (H.own_bits he)).trans (H.walks he.row (he.ok head)).1.1.1] at this
theorem stride_val (he : In g ρ N e) {c} (hc : c ∈ [13, 21] := by simp) : (stride i c).val W e = Low.step (Hybrid.Far.Mamba.words w r γ (e head)) c (tick e) := by
  obtain ⟨⟨-, i2⟩, i4, -⟩ := (H.walks he.row (he.ok head)).1
  have p := H.own_bits he; have := he.row
  rw [stride, Ex.val_sub, previous_val H.based H.has.ok he.ok, (carry_val (p ▸ H.state_bits _ he.row _ (he.ok head)) (p ▸ (H.step_is _ he.row _ (he.ok head)).1) hc).2, p, i2, Low.step, i4, he.text]
  split_ifs with z; · rw [Int.zero_ediv]
  have q := earlier_bits (W := W) (i := i) he (start ρ + (tick e - 1))
  rw [show start ρ + tick e - 1 = start ρ + (tick e - 1) by omega, (carry_val (q ▸ H.state_bits _ (by omega) _ (he.ok head)) (q ▸ (H.step_is _ (by omega) _ (he.ok head)).1) hc).1, q]
theorem weight_val (he : In g ρ N e) : let s c := Low.step (Hybrid.Far.Mamba.words w r γ (e head)) c (tick e)
    (weightRule i).val W e = W (cell i "mamba/steps/weights") (spot g (start ρ + tick e) [e head, e window]) - if e window = 0 then s 13 else s 21 := by
  have k : e window ≤ 1 := he.ok _
  rw [weightRule, Ex.val_sub]; refine congrArg₂ _ (H.stored_val he _ _ [head, window]) ?_
  simp only [Ex.val_add, Ex.val_mul, Ex.val_tie, val_var, val_num, H.stride_val he (c := 13), H.stride_val he (c := 21)]
  split_ifs <;> first | (exfalso; omega) | simp
end Steps
end KL.Reach.MambaRules
