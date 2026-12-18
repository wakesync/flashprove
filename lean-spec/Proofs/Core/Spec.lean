-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalSpecShut
import Proofs.Core.Bridge
import Proofs.Goals.CoreSpec

/-! What specs, protocol parameters and secrets of public parameters satisfy. -/

noncomputable section
open scoped Classical Proofs.Conditions
open Statements Proofs.Front Proofs.Core

open KL.Eval KL.Dsl in
theorem standard [KL.Final.Intake] {s par files} (passes : checkVerifierDescription s par files) {D} (rule : Proofs.Tie.IsRule s.resolvedText D) : IsStandard D := by
  obtain ⟨⟨_, _, _, _, h⟩, known, -⟩ := Proofs.Tie.seat passes
  obtain ⟨-, ⟨-, -, -, one⟩, each, -⟩ := of_decide_eq_true h
  obtain ⟨t, u, n, k⟩ := rule
  have v := (of_decide_eq_true ((of_decide_eq_true (each t u)).1 _ k)).2
  rw [Proofs.Tie.item_written] at v
  have e := one (n, D.written) (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, u, k⟩, rfl⟩)
  obtain ⟨a, b⟩ := of_decide_eq_true known
  simp only [Decoding.levels, e, Option.elim] at a b
  have back {x : Option ℕ} {grid : List ℕ} {m} (z : x.elim (Value.word "any") (.int ·) ∈ (List.range m).map (levelAt grid)) : x ∈ none :: grid.map some := by
    obtain _ | x := x; · exact .head _
    obtain ⟨i, -, z⟩ := List.mem_map.1 z
    unfold levelAt at z; cases g : grid[i]? <;> rw [g] at z
    · cases z
    · exact .tail _ (List.mem_map.2 ⟨_, List.mem_of_getElem? g, congrArg some (by simpa [Value.int] using z)⟩)
  exact ⟨of_decide_eq_true v, fun x m => back (a _ (List.mem_map_of_mem m)), fun x m => back (grid := outlierGrid) (b _ (List.mem_map_of_mem m))⟩

theorem Proved.iopMatchesSpec [KL.Final.Intake] : delta% Statements.Goal.iopMatchesSpec := by
  intro pp
  obtain ⟨V, h, k⟩ := reads pp
  have e : pp.translated = _ := h.interpret pp.separators
  have all {P : ℕ → Prop} (u : ∀ i : Fin (V.last + 1), P i) : ∀ i < pp.shapes.variants, P i := fun i lt => u ⟨i, k.variants ▸ lt⟩
  dsimp only
  rw [e]
  refine ⟨⟨k.variants ▸ Nat.succ_pos _, k.formed⟩, all fun i => ?_,
    ⟨fun p => ⟨k.variants ▸ p.1.2, (placements V).2 p⟩, (placements V).1, ?_, k.lists, all fun i => ?_⟩, ⟨k.model, k.constraints⟩,
    fun W G x => ⟨fun ⟨_, e, v⟩ => Proofs.Tie.encode_inj (Proofs.Tie.reply_kept pp.passes v) e.symm ▸ v, fun v => ⟨x, rfl, v⟩⟩, k.validIff, fun D => standard pp.passes⟩
  · refine and_assoc.1 ⟨?_, ?_⟩
    · rw [k.parameters, shape_eq, k.tokens.1, k.tokens.2]
      exact ⟨(V.full_tokensAgree.tokens i).symm, (V.full_tokensAgree.firstToken i).symm⟩
    obtain ⟨key, m, _, _, _, -, tie⟩ := Proofs.Tie.tied pp.passes h.is i
    refine ⟨_, List.mem_map_of_mem m, fun r x well c => ?_⟩
    obtain ⟨-, rfl⟩ := Proofs.Tie.carries_iff.1 c
    exact ((KL.Final.wellFormed_iff _ _ tie _ _).1 ((V.full_outputsAgree.wellFormed_room i _ _).1 ((k.takes i r).1 well))).2.2.2.2.2.2.2.trans ((Nat.sub_le ..).trans (Nat.sub_le ..))
  · rintro ⟨i, p⟩ ⟨j, q⟩ u
    obtain rfl : i = j := Fin.ext u
    rfl
  · obtain ⟨p, u⟩ := served V i
    exact ⟨⟨i, p⟩, rfl, fun r well => have t := (k.takes i r).1 well; ⟨(V.wellFormed_iff_some ..).2 ⟨i, t⟩, u _ _ t⟩⟩
