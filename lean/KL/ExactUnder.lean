-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactUnder.lean: residues as numbers under q, and division modulo q. -/
import KL.ExactChart
import KL.PrimeLaw
set_option linter.unusedSectionVars false
namespace KL
open Finset Function RulesKit
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact} {q : Option ℕ}
theorem late_ring (σ : Leaves (ZMod p)) : ∀ q : Option ℕ, ∃ (F : Type) (_ : CommRing F) (half : F), half * 2 = 1 ∧ ∀ (c : Claim) n, c.Late σ q n ↔ c.On (ints σ half) n
  | none => ⟨ℚ, inferInstance, 2⁻¹, by norm_num, fun _ _ => .rfl⟩
  | some _ => ⟨_, _, _, half_two (oddPart_odd _).1, fun _ _ => .rfl⟩
theorem residue_back {a : ZMod p} {id l} {b : ZMod (oddPart a)} (h : σ id l = b.val) : residues σ (oddPart a) (8 * id) l = b := by
  have := (@ZMod.val_lt (oddPart a) ⟨Nat.succ_ne_zero _⟩ b).trans (RulesKit.oddPart_odd a).2
  rw [residues, RulesKit.ints_int, h, ← Int.cast_natCast (R := ZMod p), RulesKit.least_cast (by omega) (by exact_mod_cast this.le), Int.cast_natCast, @ZMod.natCast_zmod_val (oddPart _) ⟨Nat.succ_ne_zero _⟩]
theorem sumT_scaled {F : Type} [CommRing F] {τ : Leaves F} {ρ e} {f : Factor} (h : varsOf [f] = []) (ts : List Term) : sumT τ e (ts.map (Term.times f 1)) ρ = f.1.val τ ρ (f.2.map (Aff.val e)) * sumT τ e ts ρ := by
  induction ts with
  | nil => simp
  | cons t ts ih => rw [List.map_cons, sumT_cons, sumT_cons, ih, Term.val_times' _ _ _ fun a x v y => absurd (mem_varsOf (fs := [f]).2 ⟨f, .head _, a, x, y⟩) (h ▸ List.not_mem_nil)]; ring
theorem coins_unit {k coins ts} (large : largePrime k) (h : ∀ c ∈ coins, withinF (σ c.1) [c.2] 2 (2 ^ 125 + 1)) (e : ofCoins coins ts) : IsUnit (sumT (residues σ k) (fun _ => 0) ts (coinsAt (residues σ k))) := by
  have := Fact.mk large.1; have big := large.2
  have coin (c) (m : c ∈ coins) {i} (le : i ≤ c.2) : residues σ k (8 * c.1) [i] ≠ 0 ∧ 1 - residues σ k (8 * c.1) [i] ≠ 0 := by
    obtain ⟨n, lo, hi, e⟩ := h c m [i] (.cons le .nil)
    rw [residues, RulesKit.ints_int, e, RulesKit.least_cast (by omega) (by omega), ← Int.cast_one, ← Int.cast_sub]
    constructor <;> refine mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 fun d => ?_ <;> have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega) <;> omega
  unfold ofCoins at e; split at e; swap; · cases e
  obtain ⟨sign, all⟩ := of_decide_eq_true e
  rw [sumT_cons, sumT_nil, add_zero, Term.val_flat]
  refine (mul_ne_zero (by rcases sign with rfl | rfl <;> simp) (List.prod_ne_zero fun z => ?_)).isUnit
  obtain ⟨f, m, z⟩ := List.mem_map.1 z
  have := List.all_eq_true.1 all f m
  unfold isCoin at this; split at this
  iterate 2 obtain ⟨c, hc, rfl, le⟩ := of_decide_eq_true this; exact (coin c hc le).1 z
  iterate 2
    obtain ⟨c, m, e⟩ := of_decide_eq_true this; have := coin c m (Nat.zero_le _)
    simp only [Head.val, coinsAt, e] at z; first | exact pow_ne_zero _ this.1 z | (split at z <;> simp only [this] at z)
  cases this
theorem prime_debts {n x} (h : σ n = Made.prime.val G.gen x) : ∀ d ∈ primeDebts n, d.Holds G σ := by
  have := primeOf_range x; have := Big.low (p := p)
  have e : σ n [0] = (primeOf x : ℤ) := by rw [h, Made.val, clip_inside (show In [0] Made.prime.shape from .cons le_rfl .nil), Int.cast_natCast]
  refine List.forall_mem_cons.2 ⟨fun l hl => ⟨primeOf x, by omega, by omega, ?_⟩, List.forall_mem_singleton.2 fun _ => holds_equal.2 fun _ _ _ _ => ?_⟩
  · obtain _ | ⟨a, ⟨⟩⟩ := hl; rw [Nat.le_zero.1 a, e]
  · simp only [Head.val, List.map_cons, List.map_nil, val_num, sumT_cons, sumT_nil, val_one, ints_int, e, least_cast (n := primeOf x) (by omega) (by omega)]
    simp only [ints, view_at n (show 1 < 8 by decide), e, oddPart, Int.cast_natCast, ZMod.val_cast_of_lt (show primeOf x < p by omega), Int.cast_one, one_mul, add_zero, Nat.cast_inj]; omega
theorem modulus_of {n} (h : ∀ d ∈ primeDebts n, d.Holds G σ) : σ n [0] = oddPart (σ n [0]) ∧ 2 ^ 125 ≤ oddPart (σ n [0]) ∧ oddPart (σ n [0]) ≤ 15 * 2 ^ 122 := by
  obtain ⟨k, lo, hi, e⟩ := h _ (.head _) [0] (.cons le_rfl .nil)
  have := holds_equal.1 (h _ (.tail _ (.head _)) nofun) _ ok_zero 0 nofun
  simp only [Head.val, List.map_cons, List.map_nil, val_num, sumT_cons, sumT_nil, val_one, ints_int] at this
  simp only [ints, view_at n (show 1 < 8 by decide), Int.cast_one, one_mul, add_zero] at this
  rw [← Int.cast_natCast, Int.cast_inj, congrArg ZMod.valMinAbs e, least_cast (by omega) (by omega)] at this
  exact ⟨by rw [← Int.cast_natCast, ← this, e], by omega, by omega⟩
theorem residue_under {id n params body} (h : (Fact.is id (.residue n params body)).Says G σ ρ) (l) : ∃ b : ZMod (oddPart (σ n [0])), σ id l = b.val ∧ b.val < oddPart (σ n [0]) := by
  have lt := @ZMod.val_lt (oddPart (σ n [0])) ⟨Nat.succ_ne_zero _⟩
  rw [show σ id = _ from h, Ghost.val, clip]; split
  exacts [⟨_, rfl, lt _⟩, ⟨0, by simp, lt _⟩]
open Classical in
theorem inverse_val {id n x flag} (h : (Fact.is id (.inverse n x flag)).Says G σ ρ) : let k := oddPart (σ n [0]); let a := residues σ k (8 * x) []
    σ id [] = if flag then if a ^ (k - 2) * a = 1 then 1 else 0 else ((a ^ (k - 2)).val : ZMod p) := by
  rw [show σ id = _ from h, Ghost.val, Ghost.shape, clip_inside .nil]
theorem holds_under {a b n vs} : (underForm a b n vs).Holds σ ρ now ↔ ∀ e, Ok e →
    σ a (vs.map e) = ((List.range 125).map fun k => 2 ^ k * σ b (k :: vs.map e)).sum + (σ n [0] - 2 ^ 125) * σ b (125 :: vs.map e) := by
  simp only [underForm, holds_equal, val_leaf, sumT_append, sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, val_one, Head.val_leaf, List.map_cons, val_num, map_val_var, List.map_nil]
  simp only [sumT, List.map_map, comp_def, val_one, Head.val_leaf, List.map_cons, val_num, val_var, all_ext]
  refine forall₂_congr fun e _ => Eq.congr_right ?_
  push_cast; ring_nf
variable (hf : ∀ f ∈ facts, f.Says G σ ρ)
include hf
theorem residueTop_sound {id params body} : Sound G σ ρ now ((Exact.residueTop id params body).apply facts q) := by
  rcases q with _ | n; · nofun
  refine sound_when fun h1 h => ⟨nofun, List.forall_mem_singleton.2 fun l _ => ?_⟩
  obtain ⟨b, e, lt⟩ := residue_under (hf _ h1) l
  have := modulus_of h.2
  exact ⟨b.val, by omega, by omega, e.trans (Int.cast_natCast _).symm⟩
theorem cleared_sound {id params body as n} : Sound G σ ρ now ((Exact.cleared id params body as n).apply facts q) := sound_when fun ⟨x, e, h1⟩ h => by
  cases e
  refine ⟨List.forall_mem_singleton.2 (holds_zero.2 fun e he => ?_), nofun⟩
  obtain ⟨b, v, -⟩ := residue_under (hf _ h1) (as.map (Aff.val e))
  have := h.2 _ (.head _) nofun e he _ (.refl _ _)
  simp only [zero, cube_nil, sumT_cons, sumT_nil, val_one, Head.val_leaf, residue_back v, Int.cast_one, one_mul, add_zero] at this
  rw [v, this, ZMod.val_zero, Nat.cast_zero]
theorem byUnder_sound {a b x params body j vs m} : Sound G σ ρ now ((Exact.byUnder a b x params body j vs m).apply facts q) := by
  rcases q with _ | n; · nofun
  refine sound_when fun ⟨h1, top, out⟩ h => ⟨List.forall_mem_singleton.2 (holds_same.2 fun e he => ?_), nofun⟩
  obtain ⟨y, v, -⟩ := residue_under (hf _ h1) (vs.map e)
  obtain ⟨odd, lo, hi⟩ := modulus_of fun d m => h.2 d (.tail _ m)
  have bit k (le : k ≤ 125) : σ b (k :: vs.map e) = 0 ∨ σ b (k :: vs.map e) = 1 := by
    simpa [map_update out] using holds_bits.1 (h.1 _ (.head _)) (update e j k) (he.update (top ▸ le))
  have low := (spelled_val (w := 125) (by omega) (fun k hk => bit k hk.le) rfl).1
  have form := holds_under.1 (h.1 _ (.tail _ (.head _))) e he
  generalize List.sum (α := ZMod p) _ = s at low form
  obtain ⟨N, lt, val⟩ : ∃ N < oddPart (σ n [0]), σ a (vs.map e) = N := by
    rcases bit 125 le_rfl with z | z <;> rw [form, z]
    · exact ⟨s.val, by omega, by simp⟩
    · exact ⟨s.val + (oddPart (σ n [0]) - 2 ^ 125), by omega, by rw [Nat.cast_add, Nat.cast_sub lo, ← odd, ZMod.natCast_zmod_val, mul_one, Nat.cast_pow]; rfl⟩
  have := holds_equal.1 (h.2 _ (.head _) nofun) e he _ (.refl _ _)
  rw [← ZMod.val_cast_of_lt lt] at val
  simp only [sumT_cons, sumT_nil, val_one, val_leaf, residue_back v, residue_back val, Int.cast_one, one_mul, add_zero] at this
  rw [val, v, this]
theorem underIs_sound {b x params body j vs} : Sound G σ ρ now ((Exact.underIs b x params body j vs).apply facts q) := by
  rcases q with _ | n; · nofun
  refine sound_when fun ⟨h1, h2⟩ h => ⟨List.forall_mem_cons.2 ⟨holds_bits.2 fun e _ => ?_, List.forall_mem_singleton.2 (holds_under.2 fun e he => ?_)⟩, nofun⟩
  · rw [show σ b = _ from hf _ h2, Ghost.val, binaryF, clip]; split_ifs <;> simp
  obtain ⟨y, v, lt⟩ := residue_under (hf _ h1) (vs.map e)
  obtain ⟨odd, lo, hi⟩ := modulus_of h.2
  have := Big.low (p := p)
  generalize y.val = N at v lt
  obtain ⟨M, hM⟩ : ∃ M, M = if N < 2 ^ 125 then N else N + 2 ^ 126 - oddPart (σ n [0]) := ⟨_, rfl⟩
  have bit k (le : k ≤ 125) : σ b (k :: vs.map e) = if M.testBit k then 1 else 0 := by
    rw [show σ b = _ from hf _ h2, Ghost.val, binaryF, clip_inside (.cons le (In.env he vs)), List.tail_cons, List.headD_cons, v, ZMod.val_cast_of_lt (by omega), ← ZMod.val_cast_of_lt (show M < p by split at hM <;> omega), hM]
    congr 4; split
    exacts [rfl, by rw [Nat.cast_sub (by omega), ← odd]; push_cast; ring]
  rw [List.map_congr_left (g := fun k => ((2 ^ k * if M.testBit k then 1 else 0 : ℕ) : ZMod p)) fun k m => by rw [bit k (List.mem_range.1 m).le]; simp, ← comp_def, ← List.map_map, ← Nat.cast_list_sum, sum_bits, bit _ le_rfl, v, Nat.testBit_eq_decide_div_mod_eq]
  split at hM
  · rw [Nat.mod_eq_of_lt (by omega), if_neg (by simp; omega), hM]; simp
  · rw [show M % 2 ^ 125 = N + 2 ^ 125 - oddPart (σ n [0]) by omega, if_pos (by simp; omega), Nat.cast_sub (by omega), ← odd]; push_cast; ring
theorem inverts_sound {y ok x fs m} : Sound G σ ρ now ((Exact.inverts y ok x fs m).apply facts q) := sound_when fun ⟨n, e, h1, h2⟩ h => by
  cases e
  have bit := inverse_val (hf _ h2)
  refine ⟨nofun, List.forall_mem_cons.2 ⟨fun g e he r hr => ?_, List.forall_mem_singleton.2 fun l hl => ?_⟩⟩
  · obtain ⟨v, lo, hi, one⟩ := g _ (.head _) [] .nil
    replace one : σ ok [] = 1 := one.trans (le_antisymm hi lo ▸ Int.cast_one)
    have unit := of_not_not fun x => zero_ne_one ((if_neg x).symm.trans (bit.symm.trans one))
    have := holds_equal.1 (h.2 _ (.head _) nofun) e he r hr
    simp only [cube_nil, sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, val_leaf, List.map_nil, Int.cast_one, one_mul, add_zero] at this ⊢
    rw [residue_back (inverse_val (hf _ h1)), ← this, unit]; simp
  · cases hl; rw [bit, if_pos rfl]; split
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
theorem livesBy_sound {n ok x fs m coins} (large : largePrime (oddPart (σ n [0]))) : Sound G σ ρ now (livesBy facts n ok x fs m coins) := sound_when fun ⟨h1, h2⟩ h => by
  refine ⟨nofun, List.forall_mem_singleton.2 fun l hl => ⟨1, le_rfl, le_rfl, ?_⟩⟩
  cases hl
  have := Fact.mk large.1
  have unit := coins_unit large (fun c m => h.2 _ (.tail _ (List.mem_map_of_mem m))) h2
  rw [← holds_equal.1 (h.2 _ (.head _) nofun) _ ok_zero _ (.refl _ _), val_leaf] at unit
  refine (inverse_val (hf _ h1)).trans ((if_pos rfl).trans ((if_pos ?_).trans Int.cast_one.symm))
  rw [← pow_succ, show ∀ k, 2 ≤ k → k - 2 + 1 = k - 1 by omega]
  exacts [ZMod.pow_card_sub_one_eq_one unit.ne_zero, large.1.two_le]
omit hf in
theorem gating_sound {back o live flags} : Sound G σ ρ now ((Exact.gate back o live flags).apply facts q) := sound_some fun h => by
  obtain ⟨F, _, half, -, iff⟩ := late_ring σ q
  have all := holds_leaf (h.1 _ (.head _)) ok_zero
  simp only [sumT_cons, sumT_nil, Term.val_flat, prodF, List.map_map, comp_def, val_leaf, List.map_nil, Int.cast_one, one_mul, add_zero] at all
  have times (e r) : cube o.c.pending (sumT (ints σ half) e (o.c.terms.map (Term.times (leaf (8 * live) []) 1))) r = (σ live []).valMinAbs * cube o.c.pending (sumT (ints σ half) e o.c.terms) r := by
    rw [← cube_mul]; congr; funext r; rw [sumT_scaled rfl, val_leaf, ints_int]; rfl
  have lit' : Bounds.Hold σ (flags.map lit) ↔ ∀ f ∈ flags, σ f [] = 1 := List.forall_mem_map.trans <| forall₂_congr fun f _ =>
    ⟨fun g => let ⟨_, lo, hi, e⟩ := g [] .nil; by rw [show σ f [] = _ from e, le_antisymm hi lo]; exact Int.cast_one, fun g l hl => by cases hl; exact ⟨1, le_rfl, le_rfl, g.trans Int.cast_one.symm⟩⟩
  refine ⟨nofun, List.forall_mem_singleton.2 ?_⟩
  cases back <;> refine fun g => (iff _ _).2 fun e he r hr => ?_
  · obtain ⟨a, b⟩ := List.forall_mem_append.1 g
    have := (iff _ _).1 (h.2 _ (.head _) b) e he r hr
    rwa [times, all, List.prod_eq_one (List.forall_mem_map.2 (lit'.1 a)), ← Int.cast_one, least_cast (by omega) (by omega), Int.cast_one, one_mul] at this
  · rw [times]
    by_cases a : ∀ f ∈ flags, σ f [] = 1
    · rw [(iff _ _).1 (h.2 _ (.head _) (List.forall_mem_append.2 ⟨lit'.2 a, g⟩)) e he r hr, mul_zero]
    · push Not at a
      obtain ⟨f, m, ne⟩ := a
      obtain ⟨v, lo, hi, z⟩ := h.2 _ (.tail _ (List.mem_map_of_mem m)) [] .nil
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · rw [all, List.prod_eq_zero (List.mem_map.2 ⟨f, m, z.trans Int.cast_zero⟩)]; simp
      · exact absurd (z.trans Int.cast_one) ne
end KL
