-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridMamba.lean: the Mamba block's rules force x, B, C and the walk's words. After SuperMamba. -/
import KL.HybridState
import KL.HybridMambaSizes
import KL.SuperMamba
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Nemotron.Axis
open KL.Mamba (look look_ok keys_val row_lt data_val inside_val previous_val map_look map_update known)
variable [Shape] {κ : ℕ} {ε : Ex} {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Source} {r : ℕ → Row} {L : Starts} {finer : Bool}

/-- What the proofs of a block share. -/
structure Base (W : World) (B : Batch) (L : Starts) (i a s n : ℕ) (S : Source) (r : ℕ → Row) : Prop where
  (slots : B.broad) (has : Has B a s n) (based : Based (data B) W) (lays : Lays B L W) (kept : Kept weights (W.weights i)) (extra : Extra (W.weights i)) (carries : Carries S B W a s n r)
/-- The block's rules, stage by stage. -/
structure Inputs (W B L i a s n S r) (finer : Bool) (κ : ℕ) : Prop extends Base W B L i a s n S r where
  (x : (xTab B i κ finer S).own.Hold W) (bc : (bcTab B i S).own.Hold W) (choices : (choiceRules B i).Hold W)
structure Steps (W B L i a s n S r finer κ) : Prop extends Inputs W B L i a s n S r finer κ where
  (step : (stepTab B i S).own.Hold W) (weigh : (weightTab B i).own.Hold W) (gain : (gainTab B i).own.Hold W) (state : (stateRules B i).Hold W)
namespace Base
variable (H : Base W B L i a s n S r)
include H
theorem wide : B.broad := H.slots
theorem theirs : Based (KL.Mamba.data B) W := H.based.mono (List.subset_append_left ..)
theorem conv_val (he : In B a s n e) {fs : List Var} (hf : ∀ v ∈ fs, 8 ≤ v.name ∧ v.name ≠ 28) (name) :
    (convolved B i S name fs).val W e = Mamba.conv (W.weights i) (request B L a s r (row B e)) name (fs.map e) (row B e - B.start L a s (row B e)) := by
  have hB := H.wide; have l := start_le (B := B) (L := L) (a := a) (s := s) (t := row B e)
  obtain ⟨h, -⟩ := data_val H.theirs
  have q := row_lt hB he.ok; have := he.row; have hg := fun v m => (hf v m).1
  rw [convolved, Ex.sums_cons, Ex.val_add, Ex.val_sum, Mamba.conv]
  refine congrArg₂ _ (sum_congr rfl fun k hk => ?_) (by simp)
  have hk : k < 4 := mem_range.1 hk
  have x (j) : (Ix.on [tap, B.span, pos]).val (look B (Function.update e tap k) j) = 32 * B.spans * k + row B e := by
    simp [Ix.val, row, show B.spans - 1 + 1 = B.spans by omega, mul_comm]
  have := Nat.mul_le_mul_left (32 * B.spans) (show k ≤ 3 by omega)
  rw [keys_val hB, sum_congr rfl fun j hj => by
    have := mem_range.1 hj
    simp [known, x, Nat.div_add_mod, h _ (show 32 * B.spans * k + row B e ≤ _ by omega) j (by omega), (inside_val hB H.theirs (look_ok (he.ok.update (v := tap) (Nat.le_of_lt_succ hk)) this) H.lays).1, he.card, he.slot,
      map_look hg, map_update hg, Nat.mod_eq_of_lt q.2.2, Nat.mul_add_div (show 0 < 32 * B.spans by omega), Nat.div_eq_of_lt q.2.2]; rfl]
  split_ifs with c
  · simp only [sum_ite_eq', mem_range, show row B e + k - 3 < 32 * B.spans by omega, if_true]
    have u {e : Env} (c) : fs.map (Function.update e (byte 3) c) = fs.map e := List.map_congr_left fun x hx => update_other (hf x hx).2
    rw [val_coded (m := 2) (X := (r (row B e + k - 3)).feature streamCode) (fun c hc j hj => by simpa [he.card, he.slot, Nat.div_add_mod] using H.carries.feature (by omega) hc hj) (by simp) fun c j => by simp [map_update hg, u],
      vals_each, map_look hg, map_update hg (by simp), request, show B.start L a s (row B e) + (row B e - B.start L a s (row B e) + k - 3) = row B e + k - 3 by omega]; rfl
  · simp
theorem opening_val (he : In B a s n e) : (opening B).val W e = if B.start L a s (row B e) = row B e then 1 else 0 := by
  have q := row_lt H.wide he.ok
  by_cases p : B.packed
  · rw [opening, if_pos p, Ex.val_mul, val_starts H.wide H.lays he.ok p, he.card, he.slot]; simp only [Batch.start, row, Ex.val_tie, val_var, val_num] at *; split_ifs <;> omega
  · rw [opening, if_neg p, Ex.val_tie, Nemotron.row_eq]; simp [Batch.start, Batch.first, p, eq_comm]
/-- The log's argument and the rate. -/
theorem argument (he : In B a s n e) : let w := W.weights i; let x := w "step_scale" [e group, e head] * onStream (r (row B e)) (w "step") [e group, e head] + w "step_bias" [e group, e head]
    (matrix i "step_scale" heads * timesCoded i (S.features B) "step" (each heads) d + matrix i "step_bias" heads).val W e = x ∧ |x| ≤ 2 ^ 40 ∧ (rate i).val W e = 16 * w "rate" [e group, e head] ∧ |w "rate" [e group, e head]| ≤ 2 ^ 24 := by
  have F := H.kept
  have l1 := abs_mul_le (sized F "step_scale" [group, head] 63 (l := [e group, e head]) (by shape)) (onStream_le (ρ := r (row B e)) fun c hc j hj => sized F "step" [group, head, byte 3, d] _ (l := [e group, e head] ++ [c] ++ [j]) (by shape))
  refine ⟨?_, (abs_add_le' l1 (sized F "step_bias" [group, head] (2 ^ 24) (l := [e group, e head]) (by shape))).trans (by norm_num), by simp [rate, heads], sized F "rate" [group, head] (2 ^ 24) (by shape)⟩
  simp only [Ex.val_add, Ex.val_mul, val_matrix, H.carries.coded he "step" (each heads) (by simp [heads]), vals_each]; rfl
end Base
theorem own_bits (he : In B a s n e) : (own B i).bits W e = stateOf W i a s (e group) (e head) (row B e) := by simp [funext_iff, Cell.bits, own, stateAt, stateOf, heads, he.card, he.slot]
theorem earlier_bits (he : In B a s n e) (j) : (stateAt i (earlier B heads)).bits W (look B e j) = stateOf W i a s (e group) (e head) j := by
  simp [funext_iff, Cell.bits, stateAt, stateOf, heads, he.card, he.slot, Nat.div_add_mod]
theorem conv_le {w : Layer} {ρ key l t} (h : ∀ c ≤ 2, ∀ j ≤ d.top, |w key (l ++ [c] ++ [j])| ≤ 2 ^ 7) (h1 : ∀ k ≤ 3, |w (key ++ "_taps") (l ++ [k])| ≤ 2 ^ 24) (h2 : |w (key ++ "_bias") l| ≤ 2 ^ 24) :
    |Mamba.conv w ρ key l t| ≤ 2 ^ 120 :=
  (abs_add_le' (abs_sum_le fun k hk => abs_mul_le (h1 k (by omega)) (B := 2 ^ 29) (by split_ifs; exacts [onStream_le h, by simp])) (abs_mul_le le_rfl h2)).trans (by norm_num)
theorem squares_val (he : In B a s n e) {w ρ τ} (h : ∀ k ≤ 127, W (cell i "mamba/bc/silu") [a, s, row B e, e group, e side, k] = Mamba.long w ρ τ (e group) (e side) k) : let full := stored B i "mamba/bc/silu" states
    ((16 * .tie (var side) (num 0) + .tie (var side) (num 1)) * .sum state (full * full) : Ex).val W e = Mamba.squares w ρ τ (e group) (e side) :=
  congrArg₂ (· * ·) (by have : e side ≤ 1 := he.ok side; simp; omega) (sum_congr rfl fun j hj => by simp [states, he.card, he.slot, h j (Nat.le_of_lt_succ (mem_range.1 hj))])
namespace Inputs
variable (H : Inputs W B L i a s n S r finer κ)
include H
theorem x_is : ∀ t < n, ∀ g ≤ group.top, ∀ h ≤ head.top, ∀ c ≤ 63, W (cell κ "mamba/x/silu") [a, s, t, g, h, c] = Mamba.x finer (W.weights i) (request B L a s r t) (t - B.start L a s t) g h c :=
  H.has.index3 group head channel fun e he => by
  have p := H.x e he.ok; have F := H.kept
  obtain ⟨b, z⟩ := laid_at p
  have := Silu.forces (Silu.all_ok.1 finer) b z (abs_le.2 (p.within _ (.head _))) (by
    rw [H.conv_val he (by simp [channels])]
    exact conv_le (fun c hc j hj => sized F "x" [group, head, channel, byte 3, d] _ (by simp only [channels]; shape)) (fun k hk => sized F "x_taps" [group, head, channel, tap] _ (by simp only [channels]; shape))
      (sized F "x_bias" [group, head, channel] _ (by simp only [channels]; shape))) (by cases finer <;> decide)
  rw [H.conv_val he (by simp [channels])] at this
  simpa [channels, he.card, he.slot, Mamba.x] using this
theorem long_is : ∀ t < n, ∀ g ≤ group.top, ∀ d ≤ 1, ∀ k ≤ 127, W (cell i "mamba/bc/silu") [a, s, t, g, d, k] = Mamba.long (W.weights i) (request B L a s r t) (t - B.start L a s t) g d k :=
  H.has.index3 group side state fun e he => by
  have p := H.bc e he.ok; have F := H.kept
  obtain ⟨b, z⟩ := laid_at p
  have := Silu.forces Silu.all_ok.2.1 b (fun r m => z r (.tail _ m)) (abs_le.2 (p.within _ (.head _))) (by
    rw [H.conv_val he (by simp [states])]
    exact conv_le (fun c hc j hj => sized F "bc" [group, side, state, byte 3, d] _ (by simp only [states]; shape)) (fun k hk => sized F "bc_taps" [group, side, state, tap] _ (by simp only [states]; shape))
      (sized F "bc_bias" [group, side, state] _ (by simp only [states]; shape))) (by decide)
  rw [H.conv_val he (by simp [states])] at this
  simpa [states, he.card, he.slot, Mamba.long] using this
theorem choice_is (he : In B a s n e) (v) : ((upTo 48).pick (MambaRules.choices B i (.on [side])) 0 v).val W e = v (Mamba.choice (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) (e side)) := by
  obtain ⟨b, z⟩ := laid_at (H.choices e he.ok)
  simp only [List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨E, p⟩ := Pieces.lay (upTo_ok (n := 48) (by omega) (by omega)) b z.2 (by decide)
  have q1 := z.1.1; have q2 := z.1.2.1; have l := Mamba.squares_is (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) (e side)
  rw [Ex.val_sub, squares_val he (H.long_is _ he.row _ (he.ok group) _ (he.ok side))] at q1
  simp only [Ex.val_sub, Ex.val_add, Ex.val_one, Cell.val_number, p.pick] at q1 q2 ⊢
  have u : _ ≤ 47 := p.le; have f := (Shorter.facts _ u).1; have : Shorter.floor 48 < _ := (Shorter.facts 47 le_rfl).1.2.2.1; have := b.spell 47 50; have := b.spell 97 50
  have e1 := zero_of_le q1 (by omega) (by omega); have e2 := zero_of_le q2 (by omega) (by omega)
  exact congrArg v (Nat.findGreatest_eq_iff.2 ⟨u, fun _ => by unfold Mamba.squares at e1; omega, fun k hk hk' => not_le.2 (by have := f.2.2.2 k hk' hk; unfold Mamba.squares at e1; omega)⟩).symm
theorem exponent_val (he : In B a s n e) {d} (hd : d ≤ 1) : let x := Shorter.exponent (Mamba.choice (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) d)
    (exponent B i d).val W e = x ∧ 0 ≤ x ∧ x ≤ 2 ^ 26 := by
  have := H.choice_is (he.update (v := side) hd) Shorter.exponent; have f (x) := (Shorter.facts _ (Shorter.choice_le x)).2.1
  simp only [Pieces.pick, Ex.val_add, Cell.val_form, exponent, Ex.val_num, show (MambaRules.choices B i (.on [side])).bits W (Function.update e side d) = (MambaRules.choices B i (.num d)).bits W e by
    simp [funext_iff, Cell.bits, MambaRules.choices]] at this ⊢
  exact ⟨by simpa using this, (f _).1, (f _).2.1.trans (by norm_num)⟩
theorem bc_is : ∀ t < n, ∀ g ≤ group.top, ∀ d ≤ 1, ∀ k ≤ 127, W (cell i "mamba/bc/shifted") [a, s, t, g, d, k] = Mamba.bc (W.weights i) (request B L a s r t) (t - B.start L a s t) g d k :=
  H.has.index3 group side state fun e he => by
  have p := H.bc e he.ok
  obtain ⟨b, z⟩ := laid_at p
  have x : (stored B i "mamba/bc/silu" states).val W e = _ := (show _ = _ by simp [states, he.card, he.slot]).trans (H.long_is _ he.row _ (he.ok group) _ (he.ok side) _ (he.ok state))
  have := shifted_forces b (z _ (.head _)) (abs_le.2 (p.within _ (.tail _ (.head _)))) (by
    rw [Ex.val_mul, x, H.choice_is he]; exact (abs_mul_le (Mamba.long_le ..) (Shorter.facts _ (Shorter.choice_le _)).2.1.2.2).trans (by norm_num))
  rw [Ex.val_mul, x, H.choice_is he] at this; simpa [states, he.card, he.slot, Mamba.bc] using this
end Inputs
namespace Steps
variable (H : Steps W B L i a s n S r finer κ)
include H
theorem state_bits : ∀ t < n, ∀ g ≤ group.top, ∀ h ≤ head.top, Bits (stateOf W i a s g h t) 213 := H.has.index2 group head fun e he => own_bits he ▸ fun k hk => (laid_at (H.state e he.ok)).1 k (by omega)
theorem level_is (he : In B a s n e) : let g := (gains B i).bits W e; let w := W.weights i
    let A := (MambaRules.read (more B) ((own B i).bits W e)).depth / 16 + (Mamba.token w (request B L a s r (row B e)) (e group) (e head) (row B e - B.start L a s (row B e))).lift
    above.Lay g 178 (A / 2 ^ 22 - w "floor" [e group, e head]) ∧ spell ((own B i).bits W e) 43 42 = gaining.value A ∧ spell g 185 45 - 2 ^ 44 = 2 ^ 41 * w "skip" [e group, e head] / gaining.value A := by
  have b := (laid_at (H.gain e he.ok)).1
  obtain ⟨A, X, ⟨a1, a2, a3⟩, ⟨x1, x2⟩, k1, k2, k3⟩ := gain_lay b (H.gain e he.ok).zero
  obtain ⟨b', z⟩ := laid_at (H.state e he.ok)
  have l := H.exponent_val he le_rfl; have f := Mamba.floor_le H.kept (he.ok group) (he.ok head) H.extra; have d := (holds (H.state e he.ok)).1; have x := (above_val x2).1
  simp only [Ex.val_add, Ex.val_sub, Ex.val_num, l.1, (carried_val (m := more B) fun k hk => b' k (by omega)).2.2.2.2.2, val_matrix, show heads.map e = [e group, e head] from rfl] at a2 x1 k3
  have e1 := eq_of_near a2 (by omega) (abs_le.2 (by omega)); rw [abs_le] at a1
  obtain rfl := eq_of_near x1 (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have q := skip_is (a := A) ⟨f.1, f.2, by omega⟩ (H.extra _ (he.ok group) _ (he.ok head)).2; have p := gaining.within_le A 4092 8185; have u := abs_le.1 q.2
  have y := z _ (.tail _ (.head _)); have := gaining_le A; have := b'.spell 43 42; have := b.spell 230 13; have := b.spell 243 13
  rw [Ex.val_sub, (a3.vals Doubling.all_ok.2.2 b).2.2.1, Cell.val_number] at y
  simp only [Mamba.token, ← e1, q.1]
  exact ⟨x2, by have := zero_of_le y (by omega) (by omega); omega,
    (floor_eq (r := spell ((gains B i).bits W e) 230 13) (by linear_combination -eq_of_near k3 (by omega) (abs_le.2 (by omega))) (by omega) (by omega)).1.symm⟩
theorem step_is : ∀ t < n, ∀ g ≤ group.top, ∀ h ≤ head.top, let τ := t - B.start L a s t; let f := W.weights i "floor" [g, h]; let k := Mamba.token (W.weights i) (request B L a s r t) g h τ; let x t := MambaRules.read (more B) (stateOf W i a s g h t)
    (x t).Holds (more B) ∧ (x t).Ranged f k ∧ prime ∣ (x t).now (more B) f k - if τ = 0 then St.beside (more B) 0 0 0 2 0 0 (-2 ^ 29) else (x (t - 1)).before (more B) := H.has.index2 group head fun e he => by
  have st := H.state e he.ok; have f := holds st
  obtain ⟨b, z⟩ := laid_at (H.step e he.ok)
  obtain ⟨b', z'⟩ := laid_at (H.weigh e he.ok)
  obtain ⟨A, D, ⟨a0, a1, a3⟩, ⟨b0, b1⟩, ⟨-, c1⟩, d0⟩ := steps_lay (fun k hk => b k (by omega)) z
  obtain ⟨E, a2, b2, c2⟩ := Doubling.lay Doubling.all_ok.2.1 b' z' (by decide)
  obtain ⟨l1, l2, l3, l4⟩ := H.argument he
  have l5 := H.exponent_val he zero_le_one; have l6 := f.1; have g := (H.level_is he).1
  rw [l1] at b0
  simp only [Ex.val_sub, Ex.val_add, Ex.val_num, l3, d0, l5.1, (carried_val (m := more B) fun k hk => (laid_at st).1 k (by omega)).2.2.2.2.2] at b1 b2
  rw [abs_le] at a3 l4
  obtain rfl := eq_of_near b0 (by omega) (by omega)
  obtain rfl := eq_of_near b1 (by omega) (abs_le.2 (by omega))
  obtain rfl : E = (Mamba.token (W.weights i) (request B L a s r (row B e)) (e group) (e head) (row B e - B.start L a s (row B e))).height - (MambaRules.read (more B) ((own B i).bits W e)).depth / 16 := by
    rw [eq_of_near b2 (by omega) (abs_le.2 (by omega))]; simp only [Mamba.token, Mamba.log, request_self]; ring
  have law := (laid_at st).2 _ (.head _); have le := start_le (B := B) (L := L) (a := a) (s := s) (t := row B e)
  rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, now_val b b' c1 (by simp only [Mamba.token, Mamba.log, request_self]) c2 g, previous_val H.wide H.theirs he.ok H.lays, H.opening_val he, he.card, he.slot] at law
  simp only [← own_bits he]
  refine ⟨f, ⟨(under_val c2).1, sub_nonneg.1 (above_val g).1.1, (decaying_le _).imp_right (·.trans (by norm_num))⟩, ?_⟩
  by_cases c : B.start L a s (row B e) = row B e
  · rw [if_neg (by simp [c]), if_pos c, mul_one, sub_zero] at law; rw [if_pos (by omega)]; simpa [St.beside, sub_eq_add_neg] using law
  rw [if_pos ⟨by omega, by simpa⟩, if_neg c, before_val (earlier_bits he _ ▸ H.state_bits _ (by have := he.row; omega) _ (he.ok group) _ (he.ok head)), earlier_bits he, mul_zero, sub_zero] at law
  rw [if_neg (by omega)]; exact law
/-- **The state's words are the walk's**, by induction over the request's rows. -/
theorem walks {t g h} (ht : t < n) (hg : g ≤ group.top) (hh : h ≤ head.top) : let τ := t - B.start L a s t; let x j := MambaRules.read (more B) (stateOf W i a s g h j); let w := Mamba.words (W.weights i) (request B L a s r t) g h
    ((x t).Is (w τ) ∧ (w τ).near = (w τ).total / 2 ^ 17 - (if τ = 0 then 0 else (x (t - 1)).carry 17) ∧ (w τ).far = (w τ).total / 2 ^ 25 - if τ = 0 then 0 else (x (t - 1)).carry 25) ∧
    (0 ≤ (x t).age ∧ 0 ≤ (x t).length ∧ (x t).age + (x t).length ≤ τ) ∧ ∀ j ≤ τ, (w τ).reads (w j) = if τ - (x t).age ≤ j then (w j).near else if τ - (x t).age - (x t).length ≤ j then (w j).far else 0 := by
  intro τ x w
  have le : B.start L a s t ≤ t := start_le
  have T := recurrence (W.weights i "floor" [g, h]) (Mamba.token (W.weights i) (request B L a s r t) g h) (show more B ≤ 3 by have := more_is (B := B); omega) (S := fun j => x (B.start L a s t + j)) (n := τ + 1) (fun j hj => by
    have := H.step_is (B.start L a s t + j) (by omega) g hg h hh
    rw [request_between (t := t) (by omega) (by omega), start_between (t := t) (r := _ + j) (by omega) (by omega), Nat.add_sub_cancel_left] at this
    exact ⟨this.1, this.2.1, by by_cases c : j = 0; exacts [by simpa only [c, if_true] using this.2.2, by rw [show _ + (j - 1) = B.start L a s t + j - 1 by omega]; exact this.2.2]⟩) τ (by omega)
  have f := (H.step_is t ht g hg h hh).1
  simp only [show B.start L a s t + τ = t by omega] at T
  refine ⟨?_, ⟨by simp only [St.Holds, St.age, x] at f ⊢; omega, by simp only [St.Holds, St.length, x] at f ⊢; omega, T.2.1⟩, fun j hj => ?_⟩
  · by_cases c : τ = 0; exacts [by simpa only [if_pos c, w, Mamba.words] using T.1, by rw [show t - 1 = B.start L a s t + (τ - 1) by omega]; exact T.1]
  have : ((w j).bucket = (w τ).bucket ↔ τ - (x t).age ≤ j) ∧ ((w j).bucket + 1 = (w τ).bucket ↔ τ - (x t).age - (x t).length ≤ j ∧ j < τ - (x t).age) := T.2.2 j hj
  exact if_congr this.1 rfl rfl |>.trans (by split_ifs <;> first | rfl | (exfalso; omega))
theorem gain_val (he : In B a s n e) : let G := Mamba.gain (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) (e head)
    spell ((own B i).bits W e) 43 42 = G ∧ spell ((gains B i).bits W e) 185 45 - 2 ^ 44 = 2 ^ 41 * W.weights i "skip" [e group, e head] / G := by
  have := (H.level_is he).2; rwa [((congrArg (MambaRules.read (more B) · |>.depth)) (own_bits he)).trans (H.walks he.row (he.ok group) (he.ok head)).1.1.1] at this
theorem weight_val (he : In B a s n e) : let w := Mamba.words (W.weights i) (request B L a s r (row B e)) (e group) (e head) (row B e - B.start L a s (row B e))
    (weightRule B i).val W e = W (cell i "mamba/steps/weights") [a, s, row B e, e group, e head, e window] - if e window = 0 then w.near else w.far := by
  obtain ⟨⟨-, i2⟩, i4⟩ := (H.walks he.row (he.ok group) (he.ok head)).1
  have le := start_le (B := B) (L := L) (a := a) (s := s) (t := row B e); have k : e window ≤ 1 := he.ok _
  have f := (H.step_is _ he.row _ (he.ok group) _ (he.ok head)).1; have v := carried_val (m := more B) (own_bits he ▸ H.state_bits _ he.row _ (he.ok group) _ (he.ok head))
  have z : (MambaRules.read (more B) (stateOf W i a s (e group) (e head) (row B e))).keptTotal = 0 ∨ (MambaRules.read (more B) (stateOf W i a s (e group) (e head) (row B e))).lostTotal = 0 := by simp only [St.Holds, St.same] at f; omega
  rw [weightRule, Ex.val_sub]; refine congrArg₂ _ (by simp [heads, he.card, he.slot]) ?_
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_tie, val_var, val_num, previous_val H.wide H.theirs he.ok H.lays, v, own_bits he, he.card, he.slot, i4, ← i2, St.total]
  clear f v i2 i4
  by_cases c : B.start L a s (row B e) = row B e
  · simp only [c, bne_self_eq_false, Bool.false_eq_true, and_false, if_false, Nat.sub_self, if_true]; split_ifs <;> omega
  have u := carried_val (m := more B) (earlier_bits he (row B e - 1) ▸ H.state_bits _ (by have := he.row; omega) _ (he.ok group) _ (he.ok head))
  simp only [if_pos (show 0 < row B e ∧ (B.start L a s (row B e) != row B e) = true from ⟨by omega, by simpa⟩), u.2.1, u.2.2.1, earlier_bits he, if_neg (show ¬ row B e - B.start L a s (row B e) = 0 by omega)]
  clear u; split_ifs <;> omega
end Steps
end KL.Super.Hybrid.MambaRules
