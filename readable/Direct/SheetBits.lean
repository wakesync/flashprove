-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Sheet: whole numbers. -/
import Direct.SheetFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
theorem bits_spell {x : ℕ → F} : ∀ {w}, (∀ b < w, x b ^ 2 - x b = 0) → ∃ n : ℤ, 0 ≤ n ∧ n < 2 ^ w ∧ ∑ b ∈ range w, 2 ^ b * x b = n
  | 0, _ => ⟨0, by simp⟩
  | w + 1, h => by
    obtain ⟨n, a, b, e⟩ := bits_spell (w := w) fun b m => h b (by omega)
    have : x w * (x w - 1) = 0 := by linear_combination h w (by omega)
    rw [sum_range_succ, e, pow_succ]
    rcases mul_eq_zero.1 this with u | u
    exacts [⟨n, a, by omega, by simp [u]⟩, ⟨n + 2 ^ w, by positivity, by omega, by simp [sub_eq_zero.1 u]⟩]
/-- What must vanish at an index: the number against its bits, or that bit b is a bit. -/
def bitGap (μ : Meanings) (z : Bounded.V) (bits : SecretV) (i : List ℕ) : Option ℕ → F
  | none => z.numbers.at μ 1 i + 2 ^ (z.width - 1) - ∑ b ∈ range z.width, 2 ^ b * bits.at μ 1 (i ++ [b])
  | some b => if b < z.width then bits.at μ 1 (i ++ [b]) ^ 2 - bits.at μ 1 (i ++ [b]) else 0
theorem sum_mapIdx_pick (l : List F) {b} (m : b < l.length) : (l.mapIdx fun j x => x * if b = j then 1 else 0).sum = l[b] := by
  induction l generalizing b with
  | nil => cases m
  | cons x l ih => cases b <;> simp [List.mapIdx_cons, List.sum_eq_zero]; simpa using ih _
/-- The claims of the test, after its coins. -/
theorem wp_bitClaims [Judge] {z : Bounded.V} {bits : SecretV} {each : Values → F} {onBit : CoinV} {σ β} {o : σ} {rest : StateT σ V β} {Q} (fine : s.Fine)
    (lin : Lin each) (numbers : z.numbers.Linear) (picks : bits.Picks)
    (under : Under bits.stop fun y => each fun i => ∑ b ∈ range z.width, onBit b * bits.entry y (i ++ [b])) (h : ∀ s', Gains s s' (fun μ => each (bitGap μ z bits · none) +
      ∑ b ∈ range z.width, onBit b * each (bitGap μ z bits · (some b))) → wp rest (o, s') Q) : wp (do
      let powers ← StateT.lift (constants.V ((List.range z.width).map (2 ^ ·)))
      StateT.lift (V.claim z.numbers each 1)
      StateT.lift (V.addKnown (each fun _ => ((2 ^ (z.width - 1) : ℤ) : F)))
      StateT.lift (V.claim bits (fun x => -each fun i => ∑ b ∈ range z.width, (powers.entry [b] + onBit b) * x (i ++ [b])) 1)
      StateT.lift (V.claim bits (fun x => each fun i => ∑ b ∈ range z.width, onBit b * x (i ++ [b])) 2)
      rest) (o, s) Q := by
  unfold constants.V; wp_steps; rename_i P _ hP
  have L : Lin bits.entry := picks.linear
  wp_use wp_claim fine (lin.comp numbers); rintro _ _ ⟨a, -⟩
  wp_use wp_addKnown a.fine; rintro _ _ b
  wp_use wp_claim b.fine (Lin.neg (lin.comp (.pi fun i => .sum fun b _ => .left _ (L.at _)))); rintro _ _ ⟨d, -⟩
  wp_use wp_claim d.fine (lin.comp (.pi fun i => .sum fun b _ => .left _ (L.at _))) fun _ => under; rintro _ _ ⟨e, -⟩
  refine h _ ((((a.trans b).trans d).trans e).congr fun μ => ?_)
  have map (v : Values) : each v = IsLinearMap.mk' each lin v := rfl
  simp only [Pi.add_apply, map, ← map_neg, ← map_add, ← smul_eq_mul (onBit _), ← map_smul, ← map_sum]
  congr 1; funext i
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bitGap, picks.power 2, add_mul, sum_add_distrib]
  have e b (m : b ∈ range z.width) : P [b] = 2 ^ b := by
    exact (hP _ (by simpa using m)).trans ((sum_mapIdx_pick _ (by simpa using m)).trans (by simp))
  simp +contextual only [e, ← mem_range, if_true, mul_sub, sum_sub_distrib]
  push_cast; ring
theorem testBits_spec : Spec testBits.V μ o s 0 0 fun _ μ' o' s' => μ' = μ ∧ s'.pending = s.pending ∧
    o' = { o with sheets := o'.sheets, bounded := o.bounded.filter (·.bits.isNone) } := by
  intro r h; unfold testBits.V
  let I (p : Oracles.V × State) (G : Prop) := p.1 = { o with sheets := p.1.sheets } ∧ p.2.pending = s.pending ∧ o.Later μ s μ p.1 p.2 ∧ p.1.Fine μ p.2 ∧
    (p.2.worth μ + (o.worth μ + r) = 0 → s.worth μ + (o.worth μ + r) = 0 ∧ G)
  wp_use wp_for (fun done p => I p (∀ z ∈ done, z.bits.isSome → Bounded.V.Holds μ z)) ⟨rfl, rfl, later_refl, h, fun e => ⟨e, nofun⟩⟩ ?_
  · rintro done z rest ⟨o', t⟩ e ⟨same, pending, later, fine, on⟩
    obtain ⟨numbers, -, -, -, picks⟩ := h.bounded z (by simp [e])
    cases u : z.bits with
    | none => exact wp_pure ⟨rfl, same, pending, later, fine, fun a => (on a).imp_right fun b => List.forall_mem_append.2 ⟨b, by simp [u]⟩⟩
    | some bits =>
    simp only [Option.toList, List.forIn_cons, List.forIn_nil]
    rcases shape : z.numbers.shape with _ | ⟨n, _ | ⟨left, _ | ⟨k, _ | _⟩⟩⟩ <;> try exact wp_bind (wp_bind (wp_bind (wp_lift wp_fail)))
    wp_use wp_fixed fine.state.1; rintro _ _ ⟨a, -⟩; wp_use wp_fixed a.fine; rintro _ t' ⟨b, -⟩; wp_step
    refine wp_batch (fun _ : Option ℕ × Fin k => 0) (fun j i => bitGap μ z bits [i / left, i % left, j.2] j.1) fun g _ _ _ one => ?_; wp_step
    let G j d := ∑ card ∈ range n, ∑ l ∈ range left, g (left * card + l) * bitGap μ z bits [card, l, d] j
    refine wp_batch (fun j : Option ℕ => j.elim (t.worth μ + (o.worth μ + r)) 0) G fun g' _ _ _ two => ?_; wp_step
    refine wp_batch (fun _ : Unit => t.worth μ + (o.worth μ + r) + ∑ d ∈ range k, g' d * G none d) (fun _ b => ∑ d ∈ range k, g' d * G (some b) d)
      fun onBit _ _ _ three => wp_bitClaims b.fine (by linear) numbers (picks _ u).1 (fun y y' e => ?_) fun s' d => wp_bind (wp_change ?_)
    · refine sum_congr rfl fun _ _ => sum_congr rfl fun _ a => sum_congr rfl fun _ b => congrArg _ (sum_congr rfl fun _ d => congrArg _ ?_)
      exact (picks _ u).2.2 _ _ (by simpa [shape] using ⟨mem_range.1 a, mem_range.1 b, mem_range.1 d⟩) y y' e
    wp_step
    have D := (a.trans b).trans d.at.at.at; obtain ⟨fine', later'⟩ := fine_gains fine D
    refine ⟨rfl, by rw [show o' = _ from same], D.pending.trans pending, later_trans later (later_trans later' (later_modify .refl (fun _ _ => rfl))), fine_held fine' (· - 1), fun e => ?_⟩
    have turn j : ∑ card ∈ range n, ∑ l ∈ range left, ∑ d ∈ range k, g (left * card + l) * g' d * bitGap μ z bits [card, l, d] j =
        ∑ d ∈ range k, g' d * G j d := by
      simp only [G, mul_sum]; rw [sum_comm (s := range k)]
      exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    have three := three (fun _ => by simp only [D.worth, Pi.add_apply, Pi.zero_apply, turn] at e; linear_combination e) ()
    have two := two fun j => by
      cases j with
      | none => exact three.1
      | some b => by_cases m : b < z.width; exacts [(zero_add _).trans (three.2 b m), by simp [G, bitGap, m]]
    have one := one fun j => by
      rw [zero_add, mul_comm, sum_range_mul, ← (two j.1).2 j.2 j.2.2]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun l m => by
        have m := mem_range.1 m; simp [Nat.mul_add_div (show 0 < left by omega), Nat.div_eq_of_lt m, Nat.mod_eq_of_lt m]
    refine (on (two none).1).imp_right fun b => List.forall_mem_append.2 ⟨b, List.forall_mem_singleton.2 fun _ l m => ?_⟩
    rw [shape] at m; obtain _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | _⟩⟩⟩ := m; rename_i card l d
    have zero j : bitGap μ z bits [card, l, d] j = 0 := by
      simpa [Nat.mul_add_div (show 0 < left by omega), Nat.div_eq_of_lt m2, Nat.mod_eq_of_lt m2] using (one (j, ⟨d, m3⟩)).2 (left * card + l) (by nlinarith)
    obtain ⟨x, a, b, e⟩ := bits_spell (x := fun b => bits.at μ 1 ([card, l, d] ++ [b])) fun b m => (if_pos m).symm.trans (zero (some b))
    exact ⟨x - 2 ^ (z.width - 1), by omega, by omega, by have := zero none; rw [bitGap] at this; push_cast; linear_combination this + e⟩
  · rintro _ ⟨o', s'⟩ ⟨same, pending, later, fine, on⟩; wp_step
    dsimp only at same; generalize o'.sheets = sheets at same; subst same
    refine ⟨μ, later_trans later (later_of .refl), { fine with bounded := fun z m => fine.bounded z (List.mem_of_mem_filter m) }, ⟨rfl, pending, rfl⟩,
      fun ⟨e, owes⟩ => ⟨?_, trivial⟩⟩
    obtain ⟨a, b⟩ := on (by rw [← add_assoc, ← add_zero r]; exact e)
    refine ⟨by linear_combination a, owes.1, owes.2, fun z m f => ?_⟩
    cases u : z.bits.isSome; exacts [owes.3 z (List.mem_filter.2 ⟨m, by simpa using u⟩) (later.keeps _ f).1, b z m u]
end Readable.Direct
