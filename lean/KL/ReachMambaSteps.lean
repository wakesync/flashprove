-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaSteps.lean: the block's honest tables, which keep the rules up to the walk. Cards past the last group have those of zero weights. After HybridFillSteps. -/
import KL.ReachMamba
import KL.HybridFillSteps
namespace KL.Super.Hybrid.Far.Mamba
open Finset Spec Super.MambaRules
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Hybrid.Mamba (conv x long choice bc log squares)
variable [Shape] (finer : Bool) (w : Layer) (ρ : ℕ → Row) (τ : ℕ)
abbrev honestAt (g h : ℕ) : St := Low.honestWords (w "floor" [g, h]) (token w ρ g h) τ
abbrev level (g h : ℕ) : ℤ := (words w ρ g h τ).depth / 16 + (token w ρ g h τ).lift
/-- But for the state and the marks. -/
def table : ℕ → List ℕ → List (ℕ × ℤ)
  | 0, [g, h, c] => (xSilu finer).fields (conv w ρ "x" [g, h, c] τ) []
  | 1, [g, k, j] => bcSilu.fields (conv w ρ "bc" [g, k, j] τ) [remainder 15 (long w ρ τ g k j * Shorter.factor (choice w ρ τ g k))]
  | 2, [g, k] => (upTo 48).fields (choice w ρ τ g k) [(50, Shorter.floor (choice w ρ τ g k + 1) - 1 - squares w ρ τ g k), (50, squares w ρ τ g k - Shorter.floor (choice w ρ τ g k))]
  | 3, [g, h] => logStep.knots.fields (w "step_scale" [g, h] * onStream (ρ τ) (w "step") [g, h] + w "step_bias" [g, h])
      (fading.laid.fields (log w ρ g h τ + 16 * w "rate" [g, h]) [])
  | 5, [g, h] => let A := level w ρ τ g h
    gaining.fields A (above.fields (A / 2 ^ 22 - w "floor" [g, h]) (divided 45 13 (w "skip" [g, h] * 2 ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1)) + 2 ^ 44 * gaining.within A) (gaining.within A)))
  | 7, [g, h, c] => remainder 34 (scanned finer w ρ τ g h c + 16 * (2 ^ 41 * w "skip" [g, h] / gain w ρ τ g h) * x finer w ρ τ g h c) ::
      (zSilu finer).fields (w "z_scale" [g, h, c] * onStream (ρ τ) (w "z") [g, h, c]) [remainder (Gate.cut finer) (gated finer w ρ τ g h c * Gate.multiplier finer (gain w ρ τ g) (gated finer w ρ τ g) h)]
  | 8, [g, h] => rooting 52 6 (∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c) []
  | 9, [g] => let l := Gate.length (gain w ρ τ g) (gated finer w ρ τ g); rooting 63 0 (∑ h ∈ range (head.top + 1), l h * l h + Shape.least) []
  | 10, [g] => divided 53 63 (Gate.unit finer) (Gate.whole (gain w ρ τ g) (gated finer w ρ τ g))
  | 11, [g, h] => [(95, Gate.unit finer / Gate.whole (gain w ρ τ g) (gated finer w ρ τ g) * gain w ρ τ g h)]
  | 12, [g, h] => lighter.laid.fields ((token w ρ g h τ).height - (words w ρ g h τ).depth / 16) []
  | 13, [g, h] => [(94, root 6 (∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c) * gain w ρ τ g h + 2 ^ 34)]
  | _, _ => []
def store : ℕ → List ℕ → ℤ
  | 0, [g, h, c] => x finer w ρ τ g h c | 1, [g, k, j] => long w ρ τ g k j | 2, [g, k, j] => bc w ρ τ g k j | 3, [g, h, c] => y finer w ρ τ g h c
  | 4, [g, h, c] => (zSilu finer).value (w "z_scale" [g, h, c] * onStream (ρ τ) (w "z") [g, h, c]) | 5, [g, h, c] => gated finer w ρ τ g h c | 6, [g, h, c] => out finer w ρ τ g h c
  | 7, [g, h] => ∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c
  | 8, [g, h, k] => let s c := Low.step (words w ρ g h) c τ; if k = 0 then s 13 else s 21 | _, _ => 0
end KL.Super.Hybrid.Far.Mamba
namespace KL.Reach.MambaRules
open Super
open Super.MambaRules hiding Extra weights honestAt level table store
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq earlier In Has
open Nemotron.Axis hiding d group head
open Super.Hybrid (Shape Source d group head)
open Super.Hybrid.MambaRules (weights Extra tableAt storeAt)
open Super.Hybrid.Far.Mamba (honestAt level store)
variable [Shape] [Deal] {κ i g ρ : ℕ} {ε : Ex} {W : World} {e : Env} {X : ℕ → ℕ → Row} {finer : Bool} {w : Layer}
omit [Shape] in
theorem words_of {b x G} (ok : Deal.ok) (h : St.Keeps x wider) (hG : 0 ≤ G ∧ G ≤ 2 ^ 29 * 8185) (s : Spells b 0 (stateFields wider { x with depth := x.depth % 2 ^ 32 } G ++ [(1, x.depth / 2 ^ 32)])) :
    wordsOf b = x ∧ spell b 43 42 = G ∧ spell b (214 + 5 * wider) ((10 - wider) % 4) = 0 := by
  obtain ⟨m0, m1⟩ := (wider_is ok).1
  unfold wordsOf; generalize wider = m at *
  interval_cases m
  all_goals
    simp only [stateFields, List.cons_append, List.nil_append, Spells, spell_one, St.Keeps, St.Holds, Nat.reduceAdd, Nat.reduceMul] at h s ⊢
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, g, s9, s10, s11, s12, s13, s14, s15, s16, z⟩ := s
    obtain ⟨h0, h1, h2, h3, -⟩ := h
    refine ⟨?_, g hG.1 (by omega), z _⟩
    simp only [Super.MambaRules.read, Nat.reduceAdd, Nat.reduceMul]
    rw [s0 (by omega) (by omega), s1 (by omega) (by omega), s2 (by omega) (by omega), s3 (by omega) (by omega), s4 (by omega) (by omega), s5 (by omega) (by omega), s6 (by omega) (by omega), s7 (by omega) (by omega),
      s8 (by omega) (by omega), s9 (by omega) (by omega), s10 (by omega) (by omega), s11 (by omega) (by omega), s12 (by omega) (by omega), s13 (by omega) (by omega), s14 (by omega) (by omega), s15 (by omega) (by omega), s16 (by omega) (by omega),
      Int.emod_add_mul_ediv]
/-- At the row T of the text, which is τ in the request r. -/
def table (finer : Bool) (w : Layer) (r : ℕ → Row) (τ T : ℕ) : ℕ → List ℕ → List (ℕ × ℤ)
  | 4, [g, h] => let x := honestAt w r τ g h
    stateFields wider { x with depth := x.depth % 2 ^ 32 } (Hybrid.Far.Mamba.gain w r τ g h) ++ [(1, x.depth / 2 ^ 32)]
  | 6, [g, h, k, j] => let x := T - (honestAt w r τ g h).age - if k = 1 then (honestAt w r τ g h).length else 0
    [x / 8192, x / 1024 % 8, x / 32 % 32, x % 32].map fun y => (1, if j = y.toNat then 1 else 0)
  | k, l => Hybrid.Far.Mamba.table finer w r τ k l
/-- What card g has of the weights. -/
def seenAt (w : Layer) (g : ℕ) : Layer := if g ≤ group.top then w else 0
def groupAt (g : ℕ) : ℕ := if g ≤ group.top then g else 0
set_option hygiene false
scoped notation "w₁" => seenAt w g
scoped notation "γ₁" => groupAt g
scoped notation "ρ₁" => X ρ
scoped notation "τ₁" => tick e
scoped notation "whole₁" => 8192 * Deal.n
structure Ready (W : World) (i : ℕ) (w : Layer) (X : ℕ → ℕ → Row) (finer : Bool) (κ : ℕ) (ε : Ex) : Prop where
  least : ∀ e, ε.val W e = Shape.least
  ok : Deal.ok
  short : ∀ ρ t, Hybrid.Short (X ρ t)
  base : ∀ {g ρ e}, In g ρ whole₁ e → Base W i g ρ whole₁ ρ₁ w₁ γ₁
  tables : ∀ k < 14, ∀ {g ρ e}, In g ρ whole₁ e → ∀ (t : Cell) l, t.table = cell (tableAt i κ k) (tableKeys.getD k "") → vals e t.ixs = spot g (start ρ + τ₁) l →
    (∀ n, Bits (t.bits W e) n) ∧ Spells (t.bits W e) 0 (table finer w₁ ρ₁ τ₁ (start ρ + τ₁) k (γ₁ :: l))
  stores : ∀ k < 9, ∀ {g ρ e}, In g ρ whole₁ e → ∀ l, |store finer w₁ ρ₁ τ₁ k (γ₁ :: l)| ≤ 2 ^ 126 → W (cell (storeAt i κ k) (storeKeys.getD k "")) (spot g (start ρ + τ₁) l) = store finer w₁ ρ₁ τ₁ k (γ₁ :: l)
omit [Shape] in
theorem in_all (ok : Deal.ok) (he : Ok e) : In (e room.card) (Deal.request (e up)) whole₁ e :=
  ⟨he, rfl, rfl, by have := Deal.chunk_lt (a := e up) (s := e room.slot) ok; have := rows he; unfold tick Deal.time; omega⟩
namespace Ready
variable (H : Ready W i w X finer κ ε)
include H
theorem all {R : Rules} (h : ∀ {g ρ e}, In g ρ whole₁ e → R.At W e) : R.Hold W := fun _ he => h (in_all H.ok he)
variable (he : In g ρ whole₁ e)
include he
theorem held (k fs) {A} (h : |store finer w₁ ρ₁ τ₁ k (γ₁ :: List.map e fs)| ≤ A) (hk : k < 9 ∧ A ≤ 2 ^ 126 := by norm_num) : let v := (stored room (storeAt i κ k) (storeKeys.getD k "") (up :: fs)).val W e
    v = store finer w₁ ρ₁ τ₁ k (γ₁ :: fs.map e) ∧ ∀ A', A ≤ A' → -A' ≤ v ∧ v ≤ A' := by
  rw [(H.base he).stored_val he, H.stores k hk.1 he _ (h.trans hk.2)]; exact ⟨rfl, fun _ l => abs_le.1 (h.trans l)⟩
theorem chosen : (choiceRules i).At W e ∧ (upTo 48).Lay ((choices i (.on [side])).bits W e) 0 (Hybrid.Mamba.choice w₁ ρ₁ τ₁ γ₁ (e side)) := by
  obtain ⟨b, z⟩ := H.tables 2 (by omega) he (choices i (.on [side])) [e side] rfl (he.here H.ok [side])
  have q := Hybrid.Mamba.squares_is w₁ ρ₁ τ₁ γ₁ (e side); have u := Shorter.choice_is q.1 q.2; have l := Shorter.choice_le (Hybrid.Mamba.squares w₁ ρ₁ τ₁ γ₁ (e side)); have f := (Shorter.facts _ l).1
  obtain ⟨p, s1, s2, s3⟩ := upTo_of (by omega) (by omega) b z ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.lt_succ_of_le l⟩
  replace s1 : spell _ 47 50 = _ - _ - _ := s1 (by simp only [Hybrid.Mamba.choice, Hybrid.Mamba.squares] at *; omega) (by simp only [Hybrid.Mamba.choice, Hybrid.Mamba.squares] at *; omega)
  replace s2 : spell _ 97 50 = _ - _ := s2 (by simp only [Hybrid.Mamba.choice, Hybrid.Mamba.squares] at *; omega) (by simp only [Hybrid.Mamba.choice, Hybrid.Mamba.squares] at *; omega)
  refine ⟨laid_of b (fun _ => s3 1) (List.forall_mem_append.2 ⟨?_, p.keeps (upTo_ok (by omega) (by omega)) b⟩), p⟩
  simp only [List.forall_mem_cons, Ex.val_sub, (H.base he).squares_val he fun k _ => H.stores 1 (by omega) he [_, k] ((Hybrid.Mamba.long_le ..).trans (by norm_num))]
  simp only [Ex.val_add, Ex.val_one, Cell.val_number, p.pick, (upTo_is (by omega) p).2.2, Int.toNat_natCast, s1, s2]
  exact ⟨by ring, by ring, nofun⟩
omit H in
theorem bc_le : |store finer w₁ ρ₁ τ₁ 2 (γ₁ :: [side, state].map e)| ≤ 2 ^ 13 := (entry_le (by omega) (Hybrid.Mamba.bc_short ..) (Nat.lt_succ_of_le (he.ok state))).trans (by omega)
theorem inputs : Inputs W i g ρ whole₁ ρ₁ w₁ γ₁ finer κ := by
  refine ⟨H.base he, H.all fun {g ρ e} he => ?_, H.all fun {g ρ e} he => ?_, H.all fun he => (H.chosen he).1⟩
  · obtain ⟨b, z⟩ := H.tables 0 (by omega) he (entry room κ _ channels) _ rfl (he.here H.ok _)
    have v := H.held he 0 [head, channel] (A := 2 ^ 21) ((Hybrid.Mamba.x_le ..).trans (by split <;> omega)); have l := abs_lt.1 (Hybrid.Mamba.x_fits τ₁ (H.base he).kept (H.base he).live (he.ok head) (ρ := ρ₁) (fun _ => H.short ..) (he.ok channel)).1
    exact laid_of b nofun (Silu.all_of (Silu.all_ok.1 finer) (by cases finer <;> exact ⟨l.1.le, l.2⟩) b z ((H.base he).conv_val he (H.base he).xs) v.1).1 (List.forall_mem_singleton.2 (v.2 _ (by norm_num)))
  obtain ⟨b, z⟩ := H.tables 1 (by omega) he (entry room i _ states) _ rfl (he.here H.ok _)
  have v := H.held he 1 [side, state] (Hybrid.Mamba.long_le ..); have u := H.held he 2 [side, state] (bc_le he); have p := (H.chosen he).2
  have l := abs_lt.1 (Hybrid.Mamba.long_fits τ₁ (H.base he).kept (H.base he).live (ρ := ρ₁) (fun _ => H.short ..) (he.ok side) (he.ok state))
  obtain ⟨z, s', -⟩ := Silu.all_of Silu.all_ok.2.1 ⟨l.1.le, l.2⟩ b z ((H.base he).conv_val he (H.base he).bcs) v.1
  exact laid_of b nofun (List.forall_mem_cons.2 ⟨shifted_of s' (by rw [Ex.val_mul, p.pick, (upTo_is (by omega) p).2.2]; exact congrArg (· * _) v.1) u.1, z⟩)
    (List.forall_mem_cons.2 ⟨v.2 _ (by norm_num), List.forall_mem_singleton.2 (u.2 _ (by norm_num))⟩)
theorem fits : (0 ≤ w₁ "floor" [γ₁, e head] ∧ w₁ "floor" [γ₁, e head] ≤ 9) ∧ (∀ j, (Hybrid.Far.Mamba.token w₁ ρ₁ γ₁ (e head) j).Fits) ∧ τ₁ < 2 ^ 17 ∧ ((τ₁ : ℕ) : ℤ) < 2 ^ (10 + wider) :=
  have I := H.base he; ⟨Hybrid.Mamba.floor_le I.kept I.live (he.ok head) I.extra, fun j => Hybrid.Far.Mamba.token_fits j I.kept I.live (he.ok head) fun _ => H.short .., by
    have := he.row; have := I.has.le; have := (wider_is H.ok).2; omega⟩
theorem state_is : let b := (own i).bits W e; let x := honestAt w₁ ρ₁ τ₁ γ₁ (e head)
    (∀ n, Bits b n) ∧ wordsOf b = x ∧ spell b 43 42 = Hybrid.Far.Mamba.gain w₁ ρ₁ τ₁ γ₁ (e head) ∧ spell b (214 + 5 * wider) ((10 - wider) % 4) = 0 :=
  have f := H.fits he; (H.tables 4 (by omega) he (own i) _ rfl (he.here H.ok _)).imp_right (words_of H.ok (Low.far_words f.1 f.2.1 f.2.2.1 f.2.2.2).1 (gaining_le _))
theorem depth_val : (deep (own i) 4).val W e = (Hybrid.Far.Mamba.words w₁ ρ₁ γ₁ (e head) τ₁).depth / 16 := by rw [(deep_val ((H.state_is he).1 _)).2, (H.state_is he).2.1]; rfl
theorem stepped : ((stepTab i).own.At W e ∧ (weightTab i).own.At W e) ∧ fading.laid.Lay ((steps i).bits W e) 78 (Hybrid.Mamba.log w₁ ρ₁ γ₁ (e head) τ₁ + 16 * w₁ "rate" [γ₁, e head]) ∧
    lighter.laid.Lay ((weighed i).bits W e) 0 ((Hybrid.Far.Mamba.token w₁ ρ₁ γ₁ (e head) τ₁).height - (Hybrid.Far.Mamba.words w₁ ρ₁ γ₁ (e head) τ₁).depth / 16) := by
  obtain ⟨b, z⟩ := H.tables 3 (by omega) he (steps i) _ rfl (he.here H.ok _)
  obtain ⟨b', z'⟩ := H.tables 12 (by omega) he (weighed i) _ rfl (he.here H.ok _)
  have I := H.inputs he; have f := H.fits he; have y := Low.far_within f.1 f.2.1 (t := τ₁) f.2.2.1; have k := (f.2.1 τ₁).1
  obtain ⟨l, q, l'⟩ := Hybrid.Mamba.log_fits τ₁ I.kept (H.base he).live (he.ok head) (ρ := ρ₁) fun _ => H.short ..
  rw [abs_le] at l l'
  obtain ⟨z1, v1, s1⟩ := Curve.fill logStep_ok b z (I.argument_val he).1 ⟨le_trans (by decide) l.1, l.2.trans_lt (by decide)⟩
  obtain ⟨z2, L2, s2⟩ := Doubling.fill (f := 78) (a := logStep.out (steps i) 0 + rate i) laid_ok.1 b s1 (by rw [Ex.val_add, v1, (I.argument_val he).2.2.1]; rfl) ⟨show -89 ≤ _ by omega, show _ < 5 + 2 ^ 6 by omega⟩
  obtain ⟨z3, L3, s3⟩ := Doubling.fill (f := 0) (a := fading.laid.argument (steps i) 78 - rate i + (exponent i 0 + .num (2 ^ 22 * 44)) - deep (own i) 4) laid_ok.2 b' z' (by
    simp only [Ex.val_sub, Ex.val_add, Ex.val_num, (L2.vals laid_ok.1 (b 100)).1, (I.argument_val he).2.2.1, (I.exponent_val he zero_le_one).1, H.depth_val he, Hybrid.Far.Mamba.token]; ring)
    ⟨show -78 ≤ _ by have := y.1.2.1; unfold Hybrid.Far.Mamba.words; omega, y.2.2.1⟩
  exact ⟨⟨laid_of b (fun _ => s2 1) (List.forall_mem_append.2 ⟨z1, z2⟩), laid_of b' (fun _ => s3 1) z3⟩, L2, L3⟩
theorem gained : let A := level w₁ ρ₁ τ₁ γ₁ (e head)
    (gainTab i).own.At W e ∧ (gaining.out (gains i) 0).val W e = gaining.value A ∧ above.Lay ((gains i).bits W e) 178 (A / 2 ^ 22 - w₁ "floor" [γ₁, e head]) := by
  intro A
  obtain ⟨b, z⟩ := H.tables 5 (by omega) he (gains i) _ rfl (he.here H.ok _)
  have I := H.inputs he; have f := H.fits he; have p := gaining.within_le A 4092 8185; have q : |_ * (2 : ℤ) ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1))| ≤ _ := (Hybrid.Far.Mamba.skip_le ρ₁ τ₁ I.kept (H.base he).live (he.ok head) I.extra).2
  have y : w₁ "floor" [γ₁, e head] ≤ A / 2 ^ 22 ∧ A / 2 ^ 22 < 72 := ⟨(Low.walk_total ..).2.2, by
    have := (Low.far_within f.1 f.2.1 (t := τ₁) f.2.2.1).1.2.1; have := (f.2.1 τ₁).2.2.2.2.2; simp only [A, level, Hybrid.Far.Mamba.words]; omega⟩
  obtain ⟨z1, L1, s1⟩ := Doubling.fill (A := A) (a := deep (own i) 4 + (exponent i 1 - .num (2 ^ 22 * 22))) Doubling.all_ok.2.2 b z (by
    rw [Ex.val_add, Ex.val_sub, H.depth_val he, (I.exponent_val he le_rfl).1]; rfl) ⟨show -64 ≤ _ by omega, show _ < 29 + 2 ^ 6 by omega⟩
  have L2 := Pieces.lay_of (f := 178) (A := A / 2 ^ 22 - _) above_ok b s1 (show 0 ≤ _ by omega) (show _ < 8 + 2 ^ 6 by omega); have v := L1.vals Doubling.all_ok.2.2 (b 22)
  rw [abs_le] at q
  have d := (divide_of (f := 185) (D := gaining.within A) (N := _ * 2 ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1)) + 2 ^ 44 * gaining.within A) s1.2.2 (Ex.val_num ..) (Ex.val_num ..) (by omega) (by omega) (by omega) (by omega)).1
  refine ⟨laid_of b nofun (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨z1, List.forall_mem_cons.2 ⟨by rw [Ex.val_sub, L2.value, Ex.val_sub, I.sees.mine he]; simp [v], L2.keeps above_ok b⟩⟩, ?_⟩), v.2.2.1, L2⟩
  simp only [divide, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, v, Doubling.byOctave, L1.octave.pick, I.sees.mine he _ (fs := [head]), sub_eq_zero] at d ⊢
  exact ⟨d.1, by rw [← d.1]; exact d.2.1.trans (by rw [d.1]; rfl), nofun⟩
theorem walked : Steps W i g ρ whole₁ ρ₁ w₁ γ₁ finer κ := by
  refine ⟨H.inputs he, H.all fun he => (H.stepped he).1.1, H.all fun he => (H.stepped he).1.2, H.all fun he => (H.gained he).1, H.all fun {g ρ e} he => ?_⟩
  obtain ⟨b, x, u, z⟩ := H.state_is he
  have f := H.fits he; have y := Low.far_words f.1 f.2.1 (t := τ₁) (m := wider) f.2.2.1 f.2.2.2; have I := H.base he; have p := H.stepped he; have q := H.gained he
  have v := now_val (t := own i) (k := Hybrid.Far.Mamba.token w₁ ρ₁ γ₁ (e head) τ₁) (laid_at p.1.1).1 (laid_at p.1.2).1 p.2.1 rfl (by rw [x]; exact p.2.2) (by rw [x]; exact q.2.2)
  have k : (wordsOf ((own i).bits W e)).Keeps wider := x ▸ y.1
  have o (c : ¬τ₁ = 0) : let t := stateAt i (earlier [head]); let e' := look e (text e - 1); Bits (t.bits W e') 213 ∧ wordsOf (t.bits W e') = honestAt w₁ ρ₁ (τ₁ - 1) γ₁ (e head) := by
    dsimp only; rw [earlier_bits he, he.text, show start ρ + τ₁ - 1 = start ρ + (τ₁ - 1) by omega]
    exact I.has.index1 (P := fun t h => Bits (stateOf W i g h (start ρ + t)) 213 ∧ wordsOf (stateOf W i g h (start ρ + t)) = honestAt w₁ ρ₁ t γ₁ h) head
      (fun e he => I.own_bits he ▸ ⟨(H.state_is he).1 _, (H.state_is he).2.1⟩) (by simp) _ (by have := he.row; omega) _ (he.ok head)
  dsimp only at v; rw [x, y.2.1, y.2.2] at v
  refine laid_of b (fun _ => z) (List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨by rw [Ex.val_sub, q.2.1, Cell.val_number, u]; exact sub_self _,
    fun q m => state_of (m := wider) b ⟨⟨((b 32).spell 0 32).1, ((b 32).spell 0 32).2, k.2.1.2.2⟩, k.2.2⟩ q m rfl⟩⟩⟩) <;>
    rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, previous_val I.based H.ok he.ok, opens_val I.based he.ok, Ex.val_num] <;> [rw [v.1]; rw [v.2]] <;> split_ifs with c
  · rw [St.beside]; ring
  · rw [before_val (o c).1, (o c).2]; ring
  · ring
  · rw [(deep_val (o c).1).1, (o c).2]; ring
end Ready
end KL.Reach.MambaRules
