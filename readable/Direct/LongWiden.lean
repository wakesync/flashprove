-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Settings with the widths of a plan have the rules of the plan. -/
import KL.Lineup
namespace Readable.Direct
open KL KL.Spec KL.Ten KL.Every
variable (S : Settings) (P : Plan)
@[reducible] def widened : Settings := { S with layers := S.layers.mapIdx (P.layers[·]!.block ·) }
variable {S P} (h : P.layers.size = S.layers.size) {B : Batch} {i : ℕ}
theorem size_widened : (widened S P).layers.size = S.layers.size := Array.size_mapIdx
include h
theorem block_widened (i) : (widened S P).block i = (P.at i).block (S.block i) := by
  by_cases k : i - 1 < S.layers.size <;> simp [Settings.block, Plan.at, h, k]; rfl
local macro "same" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (simp only [Every.laid, Every.last, Settings.outer, Every.run, pieces,
  device, Every.shift, Every.turned, Every.queryTable, Every.keyTable, apply_ite Ten.Norm.less, block_widened ‹_›, Array.size_mapIdx, $xs,*]; rfl))
theorem laid_widened : laid (widened S P) P i = (widened S P).block i := by same []
theorem layer_widened : Every.layer (widened S P) P B = Every.layer S P B := by
  funext i; same [Every.layer, Every.project, Every.attention, Every.output]
theorem tables_widened : Every.tables (widened S P) P B = Every.tables S P B := by funext i; same [Every.tables]
theorem data_widened : Every.data (widened S P) P B = Every.data S P B := by same [Every.data, Every.small, maps, grounds, numbers]
theorem promised_widened : (Ten.honest (widened S P)).promised B = (Ten.honest S).promised B := by same [Ten.honest, promised]
theorem marks_widened {n word} : (limitsOn (widened S P) (byHeads (widened S P) P) n word).marks = (limitsOn S (byHeads S P) n word).marks := by
  have o : byHeads (widened S P) P = byHeads S P := by funext q; same [byHeads]
  have t : tally (widened S P) = tally S := by
    funext o q; simp only [tally, Ten.site, Settings.outer, block_widened h]; split_ifs <;> rfl
  have m : markOn (widened S P) = markOn S := by
    funext i H B k; simp only [markOn, Settings.outer, block_widened h]; split_ifs <;> rfl
  rw [limitsOn, o, t, m, sites, size_widened]; rfl
omit h in
theorem all_widened {p q : Block → Bool} (e : ∀ (x : Widths) L, p (x.block L) = q L) : (widened S P).layers.all p = S.layers.all q := by
  rw [Bool.eq_iff_iff, Array.all_eq_true, Array.all_eq_true]; simp [e]
omit h in
theorem sane_widened (s : S.sane') : (widened S P).sane' := let ⟨⟨a, b, c, d, e⟩, f, g⟩ := of_decide_eq_true s
  decide_eq_true ⟨⟨a, b, c, d, e.trans_eq size_widened.symm⟩, f, (all_widened fun _ _ => rfl).trans g⟩
theorem warmed_widened {n} : (widened S P).warmed n = S.warmed n := by same [Settings.warmed, Settings.even]
omit h in
theorem ok_widened (ok : Every.ok S P B) : Every.ok (widened S P) P B := by
  obtain ⟨⟨s, a, b, c, d, e, h⟩, all⟩ := of_decide_eq_true ok
  obtain ⟨s1, s2, s3, s4, s5, -, s7⟩ := of_decide_eq_true s
  refine decide_eq_true ⟨⟨decide_eq_true ⟨s1, s2, s3, s4, s5, Array.all_eq_true.2 fun i k => ?_, ?_⟩, a, b, c, d, e, h.trans size_widened.symm⟩, ?_⟩
  · have := block_widened h (i + 1); rw [Settings.block, Nat.add_sub_cancel, ← Array.getElem_eq_getD (h := k)] at this
    exact this ▸ (all i (size_widened ▸ k)).1
  · convert s7 using 0; same [shorts, ranges, apply_ite Ten.Norm.cap]
  · convert all using 0; same []
end Readable.Direct
