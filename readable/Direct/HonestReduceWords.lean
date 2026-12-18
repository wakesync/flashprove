-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest first step of an opening, for words. -/
import Direct.HonestRuns
import Direct.ReduceWords
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [-instance] Readable.Direct.decoded
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {x : Opening.V}
local notation "c" => cardCount

theorem yields_reduceWords {all : List Words} {lo hi} (known : L.Known x.oracle) (room : Room o x lo hi)
    (started : ∀ h (D : Decoding) μ, L.Allows h D μ → (Started x s ∧ x.oracle.Answered) ∧ ∀ w ∈ all, w.rows = x.oracle.rows ∧ μ w.key = w.value x.oracle ∧
      c * (w.first + w.width * w.run) ≤ x.oracle.code.length ∧ ∀ t ∈ o.words[w.number]!.1, t.onPlace.shape.length ∈ [1, 2]) :
    YieldsStep A o s L (reduceWords.V all x) x.values.key lo hi (fun μ => (all.map fun w => (o.words[w.number]!.1.toList.map (·.worth μ w)).sum).sum) 0
      (fun _ => True) (· = o) := fun sure => by
  have own {h D μ} (a : L.Allows h D μ) := (started h D (L.mind.meanings h) { a with secret := fun _ _ _ => rfl }).2
  obtain ⟨h₀, p₀⟩ := sure.some; have a₀ := L.allows p₀
  have pos : 0 < c := by obtain ⟨_, _, f⟩ := sure.shape; exact f.state.2.1
  let _ := A.judge
  refine (hp_state (M := V)).2 ?_
  rw [reduceWords_eq]
  refine hp_bind (hp_wp (wp_require fun some => hp_bind (hp_ghost (hp_pure ⟨L, _, 0, 0, rfl, sure, after_refl.1, fun _ => id, after_refl.2.1, rfl,
    fun n _ h h' e => funext fun l => ?_, fun o' s' L' on sure' blank k left moved => ?_, fun _ _ _ => trivial,
    fun h D μ a => ⟨fun _ _ _ => sub_self _, fun _ r g => ?_⟩⟩))))
  · unfold wordOperand
    cases u : (wordPairs _ all)[n]? with
    | none => rfl
    | some q =>
      obtain ⟨z, m, v⟩ := List.mem_flatMap.1 (List.mem_of_getElem? u); obtain ⟨t, -, rfl⟩ := List.mem_map.1 v
      have m := (List.of_mem_zip m).1
      refine sum_congr rfl fun j _ => congrArg _ (congrFun (((own (L.allows e.left) _ m).2.1.trans ?_).trans (own (L.allows e.right) _ m).2.1.symm) _)
      exact funext fun _ => congrFun (known.2.2 h h' e) _
  · refine hp_mono (hp_valued sure' ((on.grown sure').keeps known) (room.later on.sheets) blank (fun h D μ a =>
      (started h D μ (on.allows h D μ a).1).1.imp_left fun b => ⟨b.1, b.2, b.3.1, b.3.2.trans_le (Nat.mul_le_mul_left 2 on.count)⟩)
      (weighs_pieces _ fun w m => room_words pos (own a₀ w m).2.2.1)) ?_
    rintro _ ⟨o'', _⟩ L'' ⟨rfl, a, b, d, e, -, f⟩
    refine ⟨a, b, fun _ => id, d, e, fun h D μ u _ r g => (add_zero r).symm ▸ f μ r ?_⟩
    exact owed_opening _ some (fun w m => (own (on.allows h D μ (b.allows h D μ u).1).1 w m).imp_right (·.1)) moved ▸ g
  · refine (congrArg (r + ·) ((sub_zero _).trans ((value_arrays _ fun w m t u => (own a w m).2.2.2 t (Array.mem_def.2 u)).trans
      (congrArg List.sum (List.map_congr_left fun w m => ?_))))).symm ▸ g
    simp only [WordTerm.V.worth, (own a w m).2.1, ((started h D μ a).2 w m).2.1]
end Readable.Direct
