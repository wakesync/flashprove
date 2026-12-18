-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridFillSteps.lean: a Mamba block's honest tables, which keep the rules up to the walk. After SuperFillSteps. -/
import KL.HybridMamba
import KL.SuperFillSteps
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules hiding honestAt level table store
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Nemotron.Axis
open KL.Mamba (row_lt previous_val)
variable [Shape] {κ : ℕ} {ε : Ex} {W : World} {B : Batch} {i a s : ℕ} {e : Env} {S : Source} {r : ℕ → ℕ → ℕ → Row} {L : Starts} {finer : Bool}

section
open Hybrid.Mamba
variable (finer) (w : Layer) (ρ : ℕ → Row) (τ : ℕ)
abbrev honestAt (g h : ℕ) : St := honestWords (w "floor" [g, h]) (token w ρ g h) τ
abbrev level (g h : ℕ) : ℤ := (words w ρ g h τ).depth / 16 + (token w ρ g h τ).lift
/-- At the row t, which is τ in the request ρ. -/
def table (m t : ℕ) : ℕ → List ℕ → List (ℕ × ℤ)
  | 0, [g, h, c] => (xSilu finer).fields (conv w ρ "x" [g, h, c] τ) []
  | 1, [g, k, j] => bcSilu.fields (conv w ρ "bc" [g, k, j] τ) [remainder 15 (long w ρ τ g k j * Shorter.factor (choice w ρ τ g k))]
  | 2, [g, k] => (upTo 48).fields (choice w ρ τ g k) [(50, Shorter.floor (choice w ρ τ g k + 1) - 1 - squares w ρ τ g k), (50, squares w ρ τ g k - Shorter.floor (choice w ρ τ g k))]
  | 3, [g, h] => logStep.knots.fields (w "step_scale" [g, h] * onStream (ρ τ) (w "step") [g, h] + w "step_bias" [g, h])
      (decaying.fields (log w ρ g h τ + 16 * w "rate" [g, h]) [])
  | 4, [g, h] => stateFields m (honestAt w ρ τ g h) (gain w ρ τ g h)
  | 5, [g, h] => let A := level w ρ τ g h
    gaining.fields A (above.fields (A / 2 ^ 22 - w "floor" [g, h]) (divided 45 13 (w "skip" [g, h] * 2 ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1)) + 2 ^ 44 * gaining.within A) (gaining.within A)))
  | 6, [g, h, k, j] => let x := t - (honestAt w ρ τ g h).age - if k = 1 then (honestAt w ρ τ g h).length else 0
    [(min m 1, if j = (x / 1024).toNat then 1 else 0), (1, if j = (x / 32 % 32).toNat then 1 else 0), (1, if j = (x % 32).toNat then 1 else 0)]
  | 7, [g, h, c] => remainder 30 (scanned finer w ρ τ g h c + 2 ^ 41 * w "skip" [g, h] / gain w ρ τ g h * x finer w ρ τ g h c) ::
      (zSilu finer).fields (w "z_scale" [g, h, c] * onStream (ρ τ) (w "z") [g, h, c]) [remainder (Gate.cut finer) (gated finer w ρ τ g h c * Gate.multiplier finer (gain w ρ τ g) (gated finer w ρ τ g) h)]
  | 8, [g, h] => rooting 52 6 (∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c) []
  | 9, [g] => let l := Gate.length (gain w ρ τ g) (gated finer w ρ τ g); rooting 63 0 (∑ h ∈ range (head.top + 1), l h * l h + Shape.least) []
  | 10, [g] => divided 53 63 (Gate.unit finer) (Gate.whole (gain w ρ τ g) (gated finer w ρ τ g))
  | 11, [g, h] => [(95, Gate.unit finer / Gate.whole (gain w ρ τ g) (gated finer w ρ τ g) * gain w ρ τ g h)]
  | 12, [g, h] => weighing.fields ((token w ρ g h τ).height - (words w ρ g h τ).depth / 16) []
  | 13, [g, h] => [(94, root 6 (∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c) * gain w ρ τ g h + 2 ^ 34)]
  | _, _ => []
def store : ℕ → List ℕ → ℤ
  | 0, [g, h, c] => x finer w ρ τ g h c | 1, [g, k, j] => long w ρ τ g k j | 2, [g, k, j] => bc w ρ τ g k j | 3, [g, h, c] => y finer w ρ τ g h c
  | 4, [g, h, c] => (zSilu finer).value (w "z_scale" [g, h, c] * onStream (ρ τ) (w "z") [g, h, c]) | 5, [g, h, c] => gated finer w ρ τ g h c | 6, [g, h, c] => out finer w ρ τ g h c
  | 7, [g, h] => ∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c | 8, [g, h, k] => if k = 0 then (words w ρ g h τ).near else (words w ρ g h τ).far | _, _ => 0
end
set_option hygiene false
/-- x and the gate lie with their kind. -/
def tableAt (i κ : ℕ) : ℕ → ℕ | 1 | 2 | 3 | 4 | 5 | 6 | 12 => i | _ => κ
def storeAt (i κ : ℕ) : ℕ → ℕ | 1 | 2 | 8 => i | _ => κ
structure Ready (W : World) (B : Batch) (L : Starts) (i : ℕ) (S : Source) (r : ℕ → ℕ → ℕ → Row) (finer : Bool) (κ : ℕ) (ε : Ex) : Prop where
  least : ∀ e, ε.val W e = Shape.least
  ok : B.broad
  short : ∀ a s t, Short (r a s t)
  base : ∀ {a s e}, In B a s (32 * B.spans) e → Base W B L i a s (32 * B.spans) S (r a s)
  tables : ∀ k < 14, ∀ {a s e} (t : Cell) l, t.table = cell (tableAt i κ k) (tableKeys.getD k "") → vals e t.ixs = a :: s :: row B e :: l → (∀ n, Bits (t.bits W e) n) ∧ Spells (t.bits W e) 0 (table finer w₀ ρ₀ τ₀ (more B) (row B e) k l)
  stores : ∀ k < 9, ∀ {a s e} l, |store finer w₀ ρ₀ τ₀ k l| ≤ 2 ^ 126 → W (cell (storeAt i κ k) (storeKeys.getD k "")) (a :: s :: row B e :: l) = store finer w₀ ρ₀ τ₀ k l
namespace Ready
variable (H : Ready W B L i S r finer κ ε)
include H
theorem all {R : Rules} (h : ∀ {a s e}, In B a s (32 * B.spans) e → R.At W e) : R.Hold W := fun _ he => h ⟨he, rfl, rfl, (row_lt H.ok he).2.2⟩
variable (he : In B a s (32 * B.spans) e)
include he
theorem held (k fs) {A} (h : |store finer w₀ ρ₀ τ₀ k (List.map e fs)| ≤ A) (hk : k < 9 ∧ A ≤ 2 ^ 126 := by norm_num) : let v := (stored B (storeAt i κ k) (storeKeys.getD k "") fs).val W e
    v = store finer w₀ ρ₀ τ₀ k (fs.map e) ∧ ∀ A', A ≤ A' → -A' ≤ v ∧ v ≤ A' := by
  rw [stored, Ex.val_leaf, tok_at he, H.stores k hk.1 _ (h.trans hk.2)]; exact ⟨rfl, fun _ l => abs_le.1 (h.trans l)⟩
theorem chosen : (choiceRules B i).At W e ∧ (upTo 48).Lay ((choices B i (.on [side])).bits W e) 0 (Mamba.choice w₀ ρ₀ τ₀ (e group) (e side)) := by
  obtain ⟨b, z⟩ := H.tables 2 (by omega) (a := a) (s := s) (e := e) (choices B i (.on [side])) [e group, e side] rfl (by simp [choices, he.card, he.slot])
  have q := Mamba.squares_is w₀ ρ₀ τ₀ (e group) (e side); have u := Shorter.choice_is q.1 q.2; have l := Shorter.choice_le (Mamba.squares w₀ ρ₀ τ₀ (e group) (e side)); have f := (Shorter.facts _ l).1
  obtain ⟨p, s1, s2, s3⟩ := upTo_of (by omega) (by omega) b z ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_of_le l⟩
  replace s1 : spell _ 47 50 = _ - _ - _ := s1 (by simp only [Mamba.choice, Mamba.squares] at *; omega) (by simp only [Mamba.choice, Mamba.squares] at *; omega)
  replace s2 : spell _ 97 50 = _ - _ := s2 (by simp only [Mamba.choice, Mamba.squares] at *; omega) (by simp only [Mamba.choice, Mamba.squares] at *; omega)
  refine ⟨laid_of b (fun _ => s3 1) (List.forall_mem_append.2 ⟨?_, p.keeps (upTo_ok (by omega) (by omega)) b⟩), p⟩
  simp only [List.forall_mem_cons, Ex.val_sub, squares_val (i := i) he fun k _ => H.stores 1 (by omega) [_, _, k] ((Mamba.long_le ..).trans (by norm_num))]
  simp only [Ex.val_add, Ex.val_one, Cell.val_number, p.pick, (upTo_is (by omega) p).2.2, Int.toNat_natCast, s1, s2]
  exact ⟨by ring, by ring, nofun⟩
omit H in
theorem bc_le : |store finer w₀ ρ₀ τ₀ 2 (states.map e)| ≤ 2 ^ 13 := (entry_le (by omega) (Mamba.bc_short ..) (Nat.lt_succ_of_le (he.ok state))).trans (by omega)
theorem inputs : Inputs W B L i a s (32 * B.spans) S (r a s) finer κ := by
  refine ⟨H.base he, H.all fun {a s e} he => ?_, H.all fun {a s e} he => ?_, H.all fun he => (H.chosen he).1⟩
  · obtain ⟨b, z⟩ := H.tables 0 (by omega) (entry B κ _ channels) _ rfl (tok_at he _)
    have v := H.held he 0 channels (A := 2 ^ 21) ((Mamba.x_le ..).trans (by split <;> omega)); have l := abs_lt.1 (Mamba.x_fits τ₀ (H.base he).kept (he.ok group) (he.ok head) (ρ := ρ₀) (fun _ => H.short ..) (he.ok channel)).1
    exact laid_of b nofun (Silu.all_of (Silu.all_ok.1 finer) (by cases finer <;> exact ⟨l.1.le, l.2⟩) b z ((H.base he).conv_val he (by simp [channels]) _) v.1).1 (List.forall_mem_singleton.2 (v.2 _ (by norm_num)))
  obtain ⟨b, z⟩ := H.tables 1 (by omega) (entry B i _ states) _ rfl (tok_at he _)
  have v := H.held he 1 states (Mamba.long_le ..); have u := H.held he 2 states (bc_le he); have p := (H.chosen he).2
  have l := abs_lt.1 (Mamba.long_fits τ₀ (H.base he).kept (he.ok group) (ρ := ρ₀) (fun _ => H.short ..) (he.ok side) (he.ok state))
  obtain ⟨z, s', -⟩ := Silu.all_of Silu.all_ok.2.1 ⟨l.1.le, l.2⟩ b z ((H.base he).conv_val he (fs := states) (by simp [states]) _) v.1
  exact laid_of b nofun (List.forall_mem_cons.2 ⟨shifted_of s' (by rw [Ex.val_mul, p.pick, (upTo_is (by omega) p).2.2]; exact congrArg (· * _) v.1) u.1, z⟩)
    (List.forall_mem_cons.2 ⟨v.2 _ (by norm_num), List.forall_mem_singleton.2 (u.2 _ (by norm_num))⟩)
theorem fits : (0 ≤ w₀ "floor" [e group, e head] ∧ w₀ "floor" [e group, e head] ≤ 9) ∧ (∀ j, (Mamba.token w₀ ρ₀ (e group) (e head) j).Fits) ∧ τ₀ < 8192 ∧ ((τ₀ : ℕ) : ℤ) < 2 ^ (10 + more B) :=
  have I := H.base he; ⟨Mamba.floor_le I.kept (he.ok group) (he.ok head) I.extra, fun j => Mamba.token_fits j I.kept (he.ok group) (he.ok head) fun _ => H.short .., by
    have := he.row; have := H.ok.2.2.2.2; rcases more_is (B := B) with ⟨m, _⟩ | ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] <;> omega⟩
theorem state_is : let b := (own B i).bits W e; (∀ n, Bits b n) ∧ MambaRules.read (more B) b = honestAt w₀ ρ₀ τ₀ (e group) (e head) ∧ spell b 43 42 = Mamba.gain w₀ ρ₀ τ₀ (e group) (e head) ∧ spell b (213 + 5 * more B) (3 - more B) = 0 :=
  have f := H.fits he; (H.tables 4 (by omega) (own B i) _ rfl (tok_at he _)).imp_right (read_of (by have := more_is (B := B); omega) (honest_words f.1 f.2.1 f.2.2.1 f.2.2.2).1 (gaining_le _))
theorem depth_val : ((own B i).number 4 28).val W e = (Mamba.words w₀ ρ₀ (e group) (e head) τ₀).depth / 16 := by rw [(carried_val (m := more B) ((H.state_is he).1 _)).2.2.2.2.2, (H.state_is he).2.1]; rfl
theorem stepped : ((stepTab B i S).own.At W e ∧ (weightTab B i).own.At W e) ∧ decaying.Lay ((steps B i).bits W e) 78 (Mamba.log w₀ ρ₀ (e group) (e head) τ₀ + 16 * w₀ "rate" [e group, e head]) ∧
    weighing.Lay ((weighed B i).bits W e) 0 ((Mamba.token w₀ ρ₀ (e group) (e head) τ₀).height - (Mamba.words w₀ ρ₀ (e group) (e head) τ₀).depth / 16) := by
  obtain ⟨b, z⟩ := H.tables 3 (by omega) (steps B i) _ rfl (tok_at he _)
  obtain ⟨b', z'⟩ := H.tables 12 (by omega) (weighed B i) _ rfl (tok_at he _)
  have I := H.inputs he; have f := H.fits he; have y := walk_within f.1 f.2.1 (t := τ₀) f.2.2.1; have k := (f.2.1 τ₀).1
  obtain ⟨l, q, l'⟩ := Mamba.log_fits τ₀ I.kept (he.ok group) (he.ok head) (ρ := ρ₀) fun _ => H.short ..
  rw [abs_le] at l l'
  obtain ⟨z1, v1, s1⟩ := Curve.fill logStep_ok b z ((I.argument he).1.trans (by rw [request_self])) ⟨le_trans (by decide) l.1, l.2.trans_lt (by decide)⟩
  obtain ⟨z2, L2, s2⟩ := Doubling.fill (f := 78) (a := logStep.out (steps B i) 0 + rate i) Doubling.all_ok.1 b s1 (by rw [Ex.val_add, v1, (I.argument he).2.2.1]; rfl) ⟨show -81 ≤ _ by omega, show _ < 5 + 2 ^ 6 by omega⟩
  obtain ⟨z3, L3, s3⟩ := Doubling.fill (f := 0) (a := decaying.argument (steps B i) 78 - rate i + (exponent B i 0 + .num (2 ^ 22 * 44)) - (own B i).number 4 28) Doubling.all_ok.2.1 b' z' (by
    simp only [Ex.val_sub, Ex.val_add, Ex.val_num, (L2.vals Doubling.all_ok.1 (b 100)).1, (I.argument he).2.2.1, (I.exponent_val he zero_le_one).1, H.depth_val he, Mamba.token]; ring)
    ⟨show -70 ≤ _ by have := y.1.2.1; unfold Mamba.words; omega, y.2.2.1⟩
  exact ⟨⟨laid_of b (fun _ => s2 1) (List.forall_mem_append.2 ⟨z1, z2⟩), laid_of b' (fun _ => s3 1) z3⟩, L2, L3⟩
theorem gained : let A := level w₀ ρ₀ τ₀ (e group) (e head)
    (gainTab B i).own.At W e ∧ (gaining.out (gains B i) 0).val W e = gaining.value A ∧ above.Lay ((gains B i).bits W e) 178 (A / 2 ^ 22 - w₀ "floor" [e group, e head]) := by
  intro A
  obtain ⟨b, z⟩ := H.tables 5 (by omega) (gains B i) _ rfl (tok_at he _)
  have I := H.inputs he; have f := H.fits he; have p := gaining.within_le A 4092 8185; have q : |_ * (2 : ℤ) ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1))| ≤ _ := (Mamba.skip_le ρ₀ τ₀ I.kept (he.ok group) (he.ok head) I.extra).2
  have y : w₀ "floor" [e group, e head] ≤ A / 2 ^ 22 ∧ A / 2 ^ 22 < 64 := ⟨(walk_total ..).2.2, by
    have := (walk_within f.1 f.2.1 (t := τ₀) f.2.2.1).1.2.1; have := (f.2.1 τ₀).2.2.2.2.2; simp only [A, level, Mamba.words]; omega⟩
  obtain ⟨z1, L1, s1⟩ := Doubling.fill (A := A) (a := (own B i).number 4 28 + (exponent B i 1 - .num (2 ^ 22 * 22))) Doubling.all_ok.2.2 b z (by
    rw [Ex.val_add, Ex.val_sub, H.depth_val he, (I.exponent_val he le_rfl).1]; rfl) ⟨show -64 ≤ _ by omega, show _ < 29 + 2 ^ 6 by omega⟩
  have L2 := Pieces.lay_of (f := 178) (A := A / 2 ^ 22 - _) above_ok b s1 (show 0 ≤ _ by omega) (show _ < 8 + 2 ^ 6 by omega); have v := L1.vals Doubling.all_ok.2.2 (b 22)
  rw [abs_le] at q
  have d := (divide_of (f := 185) (D := gaining.within A) (N := _ * 2 ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1)) + 2 ^ 44 * gaining.within A) s1.2.2 (Ex.val_num ..) (Ex.val_num ..) (by omega) (by omega) (by omega) (by omega)).1
  refine ⟨laid_of b nofun (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨z1, List.forall_mem_cons.2 ⟨by simp [L2.value, v, heads], L2.keeps above_ok b⟩⟩, ?_⟩), v.2.2.1, L2⟩
  simp only [divide, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, v, Doubling.byOctave, L1.octave.pick, val_matrix, sub_eq_zero] at d ⊢
  exact ⟨d.1, by rw [← d.1]; exact d.2.1.trans (by rw [d.1]; rfl), nofun⟩
theorem walked : Steps W B L i a s (32 * B.spans) S (r a s) finer κ := by
  refine ⟨H.inputs he, H.all fun he => (H.stepped he).1.1, H.all fun he => (H.stepped he).1.2, H.all fun he => (H.gained he).1, H.all fun {a s e} he => ?_⟩
  obtain ⟨b, x, g, z⟩ := H.state_is he
  have f := H.fits he; have y := honest_words f.1 f.2.1 (t := τ₀) (m := more B) f.2.2.1 f.2.2.2; have I := H.base he; have p := H.stepped he; have q := H.gained he; have le := start_le (B := B) (L := L) (a := a) (s := s) (t := row B e)
  refine laid_of b (fun _ => z) (List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨by rw [Ex.val_sub, q.2.1, Cell.val_number, g]; exact sub_self _, fun q k => state_of b (x ▸ y.1) q k rfl⟩⟩)
  rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, now_val (k := Mamba.token w₀ ρ₀ (e group) (e head) τ₀) (laid_at p.1.1).1 (laid_at p.1.2).1 p.2.1 rfl (x ▸ p.2.2) (by rw [x]; exact q.2.2), x, y.2, previous_val I.wide I.theirs he.ok I.lays, I.opening_val he, he.card, he.slot]
  by_cases c : B.start L a s (row B e) = row B e
  · rw [if_pos (by omega), if_neg (by simp [c]), if_pos c]; simp [St.beside]
  have u := I.has.index2 (P := fun t g h => Bits (stateOf W i a s g h t) 213 ∧ MambaRules.read (more B) (stateOf W i a s g h t) = honestAt w₀ (request B L a s (r a s) t) (t - B.start L a s t) g h) group head
    (fun e he => own_bits he ▸ ⟨(H.state_is he).1 _, (H.state_is he).2.1⟩) (by simp) (row B e - 1) (by have := he.row; omega) _ (he.ok group) _ (he.ok head)
  rw [if_neg (by omega), if_pos ⟨by omega, by simpa⟩, if_neg c, before_val (earlier_bits he _ ▸ u.1), earlier_bits he, u.2, request_between (t := row B e) (j := _ - 1) (by omega) (by omega),
    start_between (t := row B e) (r := _ - 1) (by omega) (by omega), Nat.sub_right_comm]; simp
end Ready
end KL.Super.Hybrid.MambaRules
