-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperFillSteps.lean: a Mamba block's honest tables, which keep the rules up to the walk. -/
import KL.SuperMamba
import KL.SuperFillSilu
namespace KL.Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Nemotron.Axis
open KL.Mamba (row_lt previous_val)
variable {W : World} {B : Batch} {i a s : ℕ} {e : Env} {S : Site} {r : ℕ → ℕ → ℕ → Row} {L : Starts} {finer : Bool}

def stateFields (m : ℕ) (x : St) (gain : ℤ) : List (ℕ × ℤ) := [(32, x.depth), (4, x.offset), (1, x.one), (1, x.two), (1, x.forced), (1, x.some), (1, x.both), (1, x.comingOne), (1, x.comingTwo), (42, gain),
  (39, x.keptTotal), (39, x.lostTotal), (10 + m, x.keptAge), (10 + m, x.movedAge), (10 + m, x.lostAge), (10 + m, x.keptLength), (10 + m, x.lostLength)]
theorem read_of {b x G m} (hm : m ≤ 3) (h : x.Holds m) (hG : 0 ≤ G ∧ G ≤ 2 ^ 29 * 8185) (s : Spells b 0 (stateFields m x G)) : read m b = x ∧ spell b 43 42 = G ∧ spell b (213 + 5 * m) (3 - m) = 0 := by
  interval_cases m
  all_goals
    simp only [stateFields, Spells, spell_one, St.Holds, Nat.reduceAdd] at h s
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, g, s9, s10, s11, s12, s13, s14, s15, z⟩ := s
    obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨?_, g hG.1 (by omega), z _⟩
    rw [read, s0 (by omega) (by omega), s1 (by omega) (by omega), s2 (by omega) (by omega), s3 (by omega) (by omega), s4 (by omega) (by omega), s5 (by omega) (by omega), s6 (by omega) (by omega), s7 (by omega) (by omega),
      s8 (by omega) (by omega), s9 (by omega) (by omega), s10 (by omega) (by omega), s11 (by omega) (by omega), s12 (by omega) (by omega), s13 (by omega) (by omega), s14 (by omega) (by omega), s15 (by omega) (by omega)]
theorem state_of {t : Cell} {y m} (h : ∀ w, Bits (t.bits W e) w) (x : (read m (t.bits W e)).Holds m) : ∀ r ∈ [t.plane 38 * jumps.pick t 32 (fun j => if j = 0 then 1 else 0), (jumps.value t 32 - t.plane 38) * t.plane 40,
    (1 - coming t 0) * (t.number 85 39 + t.number 163 (10 + m) + t.number (193 + 3 * m) (10 + m)), coming t 0 * (t.number 124 39 + t.number (203 + 4 * m) (10 + m)), (1 - coming t 1) * t.number (173 + m) (10 + m), (1 - coming t 2) * t.number (183 + 2 * m) (10 + m)] ++
    jumps.entry t 32 ++ (upTo 3).entry t 41, y = r.val W e → y = 0 := by
  have o : spell (t.bits W e) 32 4 = t.bits W e 32 + 2 * t.bits W e 33 + 4 * t.bits W e 34 + 8 * t.bits W e 35 := by simp [spell, sum_range_succ]
  have := h 40 32 (by omega); have := h 40 33 (by omega); have := h 40 34 (by omega); have := h 40 35 (by omega)
  simp only [St.Holds, St.jump, St.same, read] at x
  simp only [List.forall_mem_append, List.forall_mem_cons, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_one, coming_val, jump_val, Cell.val_number, Cell.val_plane]
  simp [jumps, upTo, Pieces.entry, Pieces.pick, Pieces.width, List.range_succ, weigh, sum_range_succ]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> rintro rfl <;> rw [mul_eq_zero] <;> omega
def tableKeys : List String := ["mamba/x/table", "mamba/bc/table", "mamba/bc/words", "mamba/steps/step_words", "mamba/steps/state", "mamba/steps/gain_words", "mamba/steps/marks",
  "mamba/gate/table", "mamba/gate/lengths", "mamba/gate/root", "mamba/gate/factor", "mamba/gate/multipliers", "mamba/steps/weight_words", "mamba/gate/length"]
def storeKeys : List String := ["mamba/x/silu", "mamba/bc/silu", "mamba/bc/shifted", "mamba/gate/y", "mamba/gate/silu", "mamba/gate/sums", "mamba/gate/normed", "mamba/gate/squares", "mamba/steps/weights"]
section
open Super.Mamba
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
    [(m, if j = (x / 1024).toNat then 1 else 0), (1, if j = (x / 32 % 32).toNat then 1 else 0), (1, if j = (x % 32).toNat then 1 else 0)]
  | 7, [g, h, c] => remainder 30 (scanned finer w ρ τ g h c + 2 ^ 41 * w "skip" [g, h] / gain w ρ τ g h * x finer w ρ τ g h c) ::
      (zSilu finer).fields (w "z_scale" [g, h, c] * onStream (ρ τ) (w "z") [g, h, c]) [remainder (Gate.cut finer) (gated finer w ρ τ g h c * Gate.multiplier finer (gain w ρ τ g) (gated finer w ρ τ g) h)]
  | 8, [g, h] => rooting 52 6 (∑ c ∈ range 64, gated finer w ρ τ g h c * gated finer w ρ τ g h c) []
  | 9, [g] => let l := Gate.length (gain w ρ τ g) (gated finer w ρ τ g); rooting 63 0 (∑ h ∈ range 16, l h * l h + 2 ^ 42 / 100000) []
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
scoped notation "w₀" => W.weights i
scoped notation "ρ₀" => request B L a s (r a s) (row B e)
scoped notation "τ₀" => row B e - B.start L a s (row B e)
structure Ready (W : World) (B : Batch) (L : Starts) (i : ℕ) (S : Site) (r : ℕ → ℕ → ℕ → Row) (finer : Bool) : Prop where
  ok : B.wide
  short : ∀ a s t, Short (r a s t)
  base : ∀ {a s e}, In B a s (32 * B.spans) e → Base W B L i a s (32 * B.spans) S (r a s)
  tables : ∀ k < 14, ∀ {a s e} (t : Cell) l, t.table = cell i (tableKeys.getD k "") → vals e t.ixs = a :: s :: row B e :: l → (∀ n, Bits (t.bits W e) n) ∧ Spells (t.bits W e) 0 (table finer w₀ ρ₀ τ₀ (more B) (row B e) k l)
  stores : ∀ k < 9, ∀ {a s e} l, |store finer w₀ ρ₀ τ₀ k l| ≤ 2 ^ 126 → W (cell i (storeKeys.getD k "")) (a :: s :: row B e :: l) = store finer w₀ ρ₀ τ₀ k l
theorem tok_at {n} (he : In B a s n e) (fs) : vals e (tok B fs) = a :: s :: row B e :: fs.map e := by rw [vals_tok, he.card, he.slot]
end KL.Super.MambaRules
