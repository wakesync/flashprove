-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The check of a circuit's file against definitions, after KL/TapeCheckOk. -/
import Direct.Wires
import KL.BridgeTape
namespace Readable.Circuit
open Finset KL KL.Tape HashCore.F128
variable (x : Circuit) (file : ByteArray)
def tape : Wires :=
  ⟨file, x.cards, x.cells, x.sixteens, x.twos, x.sixteens + x.twos + x.ones, x.wires, x.gates, x.cells * x.cards⟩
def grid : Grid := let v : Var := ⟨0, 0⟩; ⟨0, x.inputs, [], ⟨x.cards - 1, 0⟩, v, v, v, ⟨x.fed - 1, 1⟩, v, v, v, [], [], x.cells⟩
/-- The gates under the outputs spell the definitions, and no wire reads itself. The hint finds wires. -/
def passes (data : ℕ → Option Tape.Leaf) (needs : List Claim) (thrift : ℕ) (hint : Array (Array ℕ)) : Bool :=
  let t := x.tape file; let S := seated (t, hint) thrift
  (0 < x.cards ∧ 0 < x.fed ∧ 0 < x.handed ∧ x.wires ≤ x.cells) && ranked t (ranks t) &&
  (Tape.outputs S.alg data (fun n _ l => if l.isSome then n + 1 else n) 0 x.grid needs x.outputs x.handed).1.any
    (·.zipIdx.all fun q => t.holds (t.H * (q.2 / x.handed) + q.2 % x.handed) (S.laid q.1))
theorem gates_eq (c) : (x.tape file).gates c = let k := c / x.cells; let j := c % x.cells; let o := 2 * x.gates * k
    if x.cards ≤ k ∨ x.sixteens + x.twos + x.ones ≤ j then (0, 0) else if j < x.sixteens then (o + 16 * j, 16)
    else if j < x.sixteens + x.twos then (o + 14 * x.sixteens + 2 * j, 2) else (o + 15 * x.sixteens + x.twos + j, 1) := rfl
theorem no_gates (c) : ((x.tape file).gates c).2 = 0 ↔ x.cards ≤ c / x.cells ∨ (x.tape file).start ≤ c % x.cells := by
  rw [gates_eq]; dsimp only [tape]; split_ifs <;> simp [*]
variable {x file}
theorem meets_iff {R : Type} [CommRing R] {input wire : ℕ → R} (le : x.wires ≤ x.cells) (pos : 0 < x.cells) :
    x.Meets (x.tape file).at' input wire ↔ (x.tape file).Solves wire ∧
      ∀ k < x.cards, ∀ j < x.fed, wire (x.cells * k + ((x.tape file).start + j)) = input (x.cards * j + k) := by
  have key k (hk : k < x.cards) j (hj : j < (x.tape file).start) : let q := (x.tape file).gates (x.cells * k + j)
      0 < q.2 ∧ x.rule (x.tape file).at' input wire k j = ∑ f ∈ range q.2, (x.tape file).gate wire (q.1 + f) := by
    simp only [tape, wires] at hj le
    simp only [gates_eq, Run.div_add (show j < x.cells by omega), rule, gate, read, Wires.gate, show (x.tape file).G = x.gates from rfl]
    split_ifs <;> (try omega) <;> refine ⟨by simp, ?_⟩ <;> (first | rw [sum_range_one] | refine sum_congr rfl fun _ _ => ?_) <;>
      congr 3 <;> omega
  have fed k j : x.rule (x.tape file).at' input wire k ((x.tape file).start + j) = input (x.cards * j + k) := by
    show x.rule _ _ _ _ (x.sixteens + x.twos + x.ones + j) = _
    unfold rule; split_ifs <;> first | omega | simp
  refine ⟨fun h => ⟨fun c u => ?_, fun k hk j hj => (h k hk _ (Nat.add_lt_add_left hj _)).trans (fed k j)⟩, fun ⟨s, h⟩ k hk j hj => ?_⟩
  · have := (x.no_gates file c).not.1 u.ne'
    rw [← Nat.div_add_mod c x.cells]
    rw [not_or, not_le, not_le] at this
    exact (h _ this.1 _ (this.2.trans_le (Nat.le_add_right ..))).trans (key _ this.1 _ this.2).2
  · obtain lt | ⟨j, rfl⟩ := (lt_or_ge j (x.tape file).start).imp_right Nat.exists_eq_add_of_le
    exacts [(s _ (key k hk j lt).1).trans (key k hk j lt).2.symm, (h k hk j (Nat.lt_of_add_lt_add_left hj)).trans (fed k j).symm]

/-- **A file that passes obeys the law**, wherever the definitions hold. -/
theorem law_of_passes {τ : Leaves (ZMod p128)} {ρ data needs thrift hint} (h : x.passes file data needs thrift hint)
    (hd : ∀ w id, ∀ q ∈ data id, Leaf.Is (Ex.val w) τ id q) (met : ∀ c ∈ needs, Met τ ρ c) :
    x.Law (x.addressIn file) (fun r => (x.inputs.map (τ · [r])).sum) (τ x.outputs) := by
  simp only [passes, ranked, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map,
    Task.spawn, all_iff, List.mem_range] at h
  obtain ⟨⟨⟨a, b, c, le⟩, rank⟩, l, run, h⟩ := h
  have pos : 0 < x.cells := by unfold wires at le; omega
  refine ⟨fun wire meets k hk i hi => ?_, ?_⟩
  · obtain ⟨s, fed⟩ := (meets_iff le pos).1 meets
    obtain ⟨O, e⟩ := Nat.exists_eq_succ_of_ne_zero c.ne'
    rw [e] at run h hi
    obtain ⟨fix, outs⟩ := outputs_ok (φ := Ex.val wire) run met
    simp only [grid, Nat.sub_add_cancel a, Nat.sub_add_cancel b] at fix outs
    have inp r (lt : r < x.cards * x.fed) : wire ((x.tape file).spot r) = (x.inputs.map (τ · [r])).sum := by
      have := fed _ (Nat.mod_lt r a) _ (Nat.div_lt_of_lt_mul lt)
      rwa [Nat.div_add_mod, add_left_comm] at this
    replace fix r u := (inp r (fix r u).1).trans (fix r u).2
    have holds {c y} := Wires.holds_ok s ((fix 0 (by omega)).trans Int.cast_zero) ((fix 1 (by omega)).trans Int.cast_one) (c := c) (x := y)
    obtain ⟨hom, laid⟩ := Seats.hom (w := wire) (S := seated (x.tape file, hint) thrift)
      (fun y => by simp only [seated, Wires.seats]; split; exacts [holds ‹_ ∧ _›.2, rfl]) (fun _ _ => Ex.like_ok) fix
    obtain ⟨y, u, v⟩ := outs hom (hd _) inp k (by omega) i (by omega)
    have := holds (h _ (List.mem_zipIdx_iff_getElem?.2 (show l[(y, _).2]? = some (y, _).1 from u)))
    rwa [laid, v, mul_comm k, (Run.div_add hi).1, (Run.div_add hi).2] at this
  · generalize (fun r => (x.inputs.map (τ · [r])).sum) = input
    have gates := x.no_gates file
    obtain ⟨w, s, base⟩ := (x.tape file).solution (r := ((ranks (x.tape file)).getD · 0)) (fun c => if c % x.cells < x.wires then
        input (x.cards * (c % x.cells - (x.tape file).start) + c / x.cells) else 0) fun c f u => by
      have small : c < (x.tape file).size := by
        have := (gates c).not.1 (by omega)
        exact (mul_comm x.cards _).subst ((Nat.div_lt_iff_lt_mul pos).1 (by omega))
      have := rank (c / ((x.tape file).size / 64 + 1)) (Nat.div_lt_of_lt_mul (by omega)) _ (Nat.mod_lt c (Nat.succ_pos _))
      rw [Nat.div_add_mod] at this; exact this f u
    refine ⟨fun l => w (x.cells * l[0]! + l[1]!), ?_⟩
    rw [show x.byAddress _ = w from funext fun c => ?_]
    · refine (meets_iff le pos).2 ⟨s, fun k hk j hj => ?_⟩
      have lt : (x.tape file).start + j < x.wires := Nat.add_lt_add_left hj _
      have := Run.div_add (q := k) (lt.trans_le le)
      rw [base _ ((gates _).2 (.inr (by omega))), this.1, this.2, if_pos lt, Nat.add_sub_cancel_left]
    · unfold byAddress; split
      · simp [Nat.div_add_mod]
      · rw [base c ((gates c).2 (.inr (le_trans (Nat.le_add_right ..) (not_lt.1 ‹_›)))), if_neg ‹_›]
end Readable.Circuit
