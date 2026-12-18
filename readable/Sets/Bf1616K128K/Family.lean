-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128K.Counts
import Sets.Bf1616K128K.Tied
import Emit.Room
import Sets.Bf1616K128K.Rooms
import Consts.Family
open KL Readable Consts Chain
set_option maxRecDepth 100000
namespace Sets.Bf1616K128K
def at' (i : Fin count) : Room := (rooms.get i).2
theorem at_eq (i) : (at' i).inputs = inputs i ∧ (at' i).text = text i ∧ (at' i).Apart ∧ (inputs i).lineup = lineup i := by
  fin_cases i <;> exact ⟨rfl, rfl, by kern, rfl⟩
theorem ready (i) : (at' i).Ready := by unfold Room.Ready; rw [(at_eq i).1]; exact (long i).ready (M := _)
theorem once (i) : (shape i).once' = (shape 0).once' := by fin_cases i <;> rfl
theorem constants {places} (i files passes K) : let r := at' i; let N := r.labels files K.listing; Readable.key r.inputs passes = .ok K →
    K.tested r.inputs 53 places (i = 0) → (∀ H A, Bridge.tied (K.listing.papers N H A) r.setup) ∧
    K.listing.FarConstant N r.setup (@far (shape i)) (x i) r.text := fun e t => by
  obtain ⟨a, b, c, d⟩ := at_eq i; obtain ⟨n, -, none, -⟩ := of_decide_eq_true t
  have row : (inputs i).rowLength = 956301312 ∧ (inputs i).packed = false := by fin_cases i <;> exact ⟨rfl, rfl⟩
  have room := ties i i.2; have k := (counts i).1; rw [← d, ← b, ← a] at room; rw [← a] at k d row
  refine (ready i).long e ⟨n, List.map_eq_nil_iff.1 (none.trans (if_neg (by simp [row.2])))⟩ c d row
    ⟨rfl, rfl⟩ ?_ k (counts i).2.1 room files
  clear * -; fin_cases i <;> among
/-- **The set**. -/
noncomputable def family : OpenFamily := let _ := shape 0
  { last := 7, few := by decide, room := at', spec := ⟨spec, contents, []⟩, parameters := ⟨parameters⟩, entry i := key i
    most := 53, places g := bif g then (1044480, 46, 46) else (1044480, 101, 101)
    further := none, restricted := (4 ≤ ·), plain := Room.plain plain paired.2, entries, ready
    format := Bfloat.inFormat, shape := inShape, apart := by decide +kernel
    job i K N := (K.farJob N (@far (shape i)), Bridge.pairMeaning (K.slim N).unfed (at' i).setup)
    akin i := ⟨⟨by fin_cases i <;> rfl, by fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩),
      by fin_cases i <;> exact ⟨rfl, rfl⟩, by fin_cases i <;> exact ⟨rfl, rfl, rfl⟩, by fin_cases i <;> rfl,
      by rw [(at_eq i).2.1, (at_eq 0).2.1]; exact texts_alike (wholes i i.2) (wholes 0 (by decide)) (counts i).2.2⟩,
      by rw [(at_eq i).1, (at_eq 0).1]; exact (long i).akin (long 0) (once i) (by fin_cases i <;> exact ⟨rfl, rfl⟩)⟩
    tied i files passes K e t := (constants i files passes K e t).1 }
theorem owes : family.Long shape :=
  ⟨fun i => ⟨⟨_, _, show @Inputs.Long (_) (at' i).inputs _ _ from (at_eq i).1 ▸ long i⟩, once i, by fin_cases i <;> rfl⟩, ⟨rfl, fun _ _ _ => rfl⟩,
    ⟨rfl, rfl⟩, fun i files passes K t k => (constants i files passes K k.key t).2⟩
/-- Each first program has a total one on its terms. -/
theorem totals (i : Fin count) : ∃ j : Fin count, (at' j).inputs.terms = (at' i).inputs.terms ∧ j < 4 :=
  ⟨i % 4, by fin_cases i <;> exact ⟨rfl, by decide⟩⟩
theorem roots (i) : (at' i).root = (at' 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (at' i).inputs.choices a = (at' 0).inputs.choices a := by
  fin_cases i <;> (simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩)
end Sets.Bf1616K128K
