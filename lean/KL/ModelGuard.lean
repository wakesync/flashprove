-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelGuard.lean: the rules of the safeguard's one-time program (functions/ends/once.py), where its tensors stand as weights. -/
import KL.ModelTop
import KL.SpecPass
namespace KL.Ends.Model
open Finset Spec
variable (S : Model)
abbrev asking : Var := ⟨S.question - 1, 65⟩
abbrev kept (key : String) : Nm := ⟨.weight, 0, key⟩
/-- The card with the line of numbers. -/
def asker : ℕ := min (S.cards - 1) ((S.body.probes + S.spare) / ((S.body.probes + S.spare + 8) / 8))
/-- There, the question's tokens are in the vocabulary. -/
def inVocabulary (col : Var) (word : Ex) (first : ℕ := 0) : Rules := let ixs : List Ix := [.on [S.card], .on [S.asking]]
  let x := is S.card S.asker * .total ((List.range 5).map fun i => power (16 * i) * .sum col (.tie (var col) ⟨first + (10 * S.many + i), [(5, S.asking)]⟩ * word))
  { zero := [x - limbs "safeguard/word_rows/limbs0" 3 ixs, .num (S.vocabulary - 1) - x - limbs "safeguard/word_rows/limbs1" 3 ixs]
    within := [(cell "safeguard/word_rows/limbs0", .on [limb 3] :: ixs, 0, 127), (cell "safeguard/word_rows/limbs1", .on [limb 3] :: ixs, 0, 127)] }
/-- On the committed rows: on each card one row of words, whose lines lie a pitch apart, and the rows of steps, read end to end. -/
def rawRules (length pitch steps : ℕ) : Rules := let col : Var := ⟨length - 1, 66⟩; let ixs : List Ix := [.on [S.card], .on [col]]
  S.inVocabulary col (.leaf (kept "safeguard/word_rows") ixs) ((S.body.probes + S.spare) % ((S.body.probes + S.spare + 8) / 8) * (S.many * pitch)) ++ { within := (if S.patterns = 0 then [] else [(kept "safeguard/step_rows", [.on [S.card], .on [⟨steps - 1, 66⟩]], -S.sunk, 127)]) ++ [(kept "safeguard/word_rows", ixs, -32896, 32639)] }
def shapeRules : Rules := S.inVocabulary S.channel (.leaf (kept "safeguard/words") [.num (S.body.probes + S.spare), .on [S.channel]]) ++
  { within := (kept "safeguard/words", [.on [S.line], .on [S.which, S.channel]], -32896, 32639) :: if S.patterns = 0 then [] else [(kept "safeguard/steps", [.on [S.word], .on [S.pattern], .on [state]], -S.sunk, 127)] }
theorem shaped (ok : S.ok) {W} (H : S.shapeRules.Hold W) : S.Shaped W.weights := by
  obtain ⟨H, G⟩ := hold_append H
  have a (i) (hi : i < (S.body.probes + S.spare + 8) / 8 * 8) (c) (hc : c < S.channels * S.many) : -32896 ≤ W.weights 0 "safeguard/words" [i, c] ∧ W.weights 0 "safeguard/words" [i, c] ≤ 32639 := by
    have := Nat.mod_lt c (Nat.pos_of_mul_pos_right (hc.trans_le' c.zero_le))
    simpa [World.weights, Ix.val_on, size_eq this, Nat.div_add_mod] using (G _ (((ok_zero.update (v := S.line) (Nat.le_sub_one_of_lt hi)).update (v := S.channel) (Nat.le_sub_one_of_lt this)).update (v := S.which) (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul hc)))).within _ (.head _)
  refine ⟨a, fun v hv p hp k hk => by
    simpa [World.weights] using (G _ (((ok_zero.update (v := S.word) (Nat.le_sub_one_of_lt hv)).update (v := S.pattern) (Nat.le_sub_one_of_lt hp)).update (v := state) (Nat.le_sub_one_of_lt hk))).within (kept "safeguard/steps", [.on [S.word], .on [S.pattern], .on [state]], -S.sunk, 127) (.tail _ (by rw [if_neg (by omega)]; exact .head _)),
    fun k hk => ?_⟩
  have o := (ok_zero.update (v := S.card) (i := S.asker) (min_le_left ..)).update (v := S.asking) (Nat.le_sub_one_of_lt hk)
  have l0 (i) (hi : i ≤ 2) := (H _ (o.update (v := limb 3) hi)).within _ (.head _)
  have l1 (i) (hi : i ≤ 2) := (H _ (o.update (v := limb 3) hi)).within _ (.tail _ (.head _))
  have z0 := (H _ o).zero _ (.head _); have z1 := (H _ o).zero _ (.tail _ (.head _))
  have := (ok.2.2.2.2.2.2 (by omega)).2.2.2.1.2.1.2.2.1; have := ok.2.2.1; have := Nat.le_mul_of_pos_right S.channels (show 0 < S.many from Nat.succ_pos _)
  have c (i) (hi : i ≤ 4) : 10 * S.many + i + 5 * k ≤ S.channels - 1 := by omega
  have b (i) (hi : i ≤ 4) := a (S.body.probes + S.spare) (by omega) (10 * S.many + i + 5 * k) (by omega)
  have c0 : 10 * S.many + 5 * k ≤ S.channels - 1 := c 0 (by omega)
  simp [limbs, List.range_succ, Aff.val, var, num, c, c0, kept, World.weights] at l0 l1 z0 z1 b
  have := l0 0; have := l0 1; have := l0 2; have := l1 0; have := l1 1; have := l1 2; have : _ ≤ W _ [_, 10 * S.many + 5 * k] ∧ W _ [_, 10 * S.many + 5 * k] ≤ _ := b 0 (by omega); have := b 1; have := b 2; have := b 3; have := b 4
  have := near_eq z0; have := near_eq z1
  simp only [number, figure, shelf_ask hk.le, sum_range_succ, range_zero, sum_empty, World.weights, show ∀ i, 5 * (2 * S.many + k) + i = 10 * S.many + i + 5 * k by omega, add_zero]
  omega
theorem raw_fills {n k m w} (h : (S.rawRules n k m).Passes [] w) : Fills (·.kind = .cell) fun W => Based [] W → W.weights = w → (S.rawRules n k m).Hold W :=
  (h.fills (keys := ["safeguard/word_rows/limbs0", "safeguard/word_rows/limbs1"]) (by unfold rawRules; split <;> rfl)).mono (fun _ => And.left) fun _ => id
theorem raw_zero (n) {k m} (v : 0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20) : (S.rawRules n k m).Passes [] 0 := by
  refine ⟨fun m l => if m = cell "safeguard/word_rows/limbs1" then (S.vocabulary - 1) / 128 ^ l.headD 0 % 128 else 0, ⟨fun _ _ => ?_, nofun⟩, by funext _ _ _; simp [World.weights], fun e _ => ⟨?_, nofun, ?_⟩⟩
  · rw [prime_val, Int.abs_eq_natAbs]; split <;> omega
  · exact List.forall_mem_cons.2 ⟨by simp [limbs, List.range_succ], List.forall_mem_singleton.2 ⟨0, by simp [limbs, List.range_succ]; omega⟩⟩
  · have : 0 ≤ S.sunk := by unfold sunk; split <;> omega
    iterate 2 refine List.forall_mem_cons.2 ⟨by simp <;> omega, ?_⟩
    refine List.forall_mem_append.2 ⟨nofun, List.forall_mem_append.2 ⟨by split; exacts [nofun, List.forall_mem_singleton.2 (by simp; omega)], List.forall_mem_singleton.2 (by simp)⟩⟩
end KL.Ends.Model
