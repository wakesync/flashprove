-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- With all kinds in all layers, the exact rules read no own array, and the data agree. -/
import Mixed.DoorOff
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bf16 KL.Bf16.Mix Direct
variable {S : Sizes} {Y : Mix.Whole} (e : Y.core = S.core Y.Z)
include e
theorem mixLongs : Longs Y.late Y.more := by
  let f (n : Nm) : List ℕ → ℤ := if n.key = "powers" then (Bf16.powers 0).2.2 else if n.key = "words" then
    (wordData 0 (n.layer / 100 % 100 + if n.layer / 10000 ∈ [153, 161] then 100 else 0) (n.layer % 100)).2.2
    else (((Experts.ones :: stepData).lookup n).map (·.2)).getD 0
  have all : ∀ q ∈ Y.late.longData, q.1.kind = .long ∧ q.2.2 = f q.1 := by
    rw [Mix.Whole.late, e]; show ∀ q ∈ longData Y.Z Y.B ++ ([] ++ (S.experts.longs Y.Z Y.B ++ [])) ++ _, _
    simp only [longData, Experts.longs, Experts.rankWords, Experts.pickWords, Words.data, normWords, queryWords, routeWords, stepData,
      List.map_cons, List.map_nil, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
    repeat' first | exact ⟨rfl, rfl⟩ | exact List.forall_mem_nil _ | constructor | intro _
  exact ⟨(all · · |>.1), fun q m q' m' e => by rw [(all q m).2, (all q' m').2, e], (Blend.exact (T := Y.ends.toTerms) e).aloof,
    (Blend.whole_more (T := Y.ends.toTerms) e).aloof⟩
omit e in
theorem slight_further {B : Spec.Batch} (spans : B.spans ≤ 256) (pool : S.pool ≤ 1024) :
    ∀ q ∈ S.scan.data B ++ (S.experts.data ++ []), q.1.kind = .data ∧ Slight q := by
  have bit {n s p} : Slight (n, s, Scan.truth p) := slight_bit (p := fun l => p (l.getD 0 0) (l.getD 1 0))
  have times {n} : Slight (n, [B.spans - 1], fun l => 32 * (l.headD 0 : ℤ)) := fun | [a], .cons _ .nil => by simp; omega
  simp only [Scan.data, Experts.data, List.map, List.forall_mem_cons, List.cons_append, List.nil_append, bit, true_and]
  exact ⟨slight_head (by simp; omega), times, slight_head (by omega), slight_bit, slight_bit, slight_head (by simp [Sizes.experts]; omega),
    slight_bit, nofun⟩
theorem coherent_mix (ok : Y.ok) (k : S.ok Y.Z Y.B) (L) : Coherent (Y.late.data ++ Y.B.layout L) := by
  let D := @bodyData Y.B Y.B.reach ++ (S.scan.data Y.B ++ (S.experts.data ++ []))
  have body : From (fixedEntries D) D := from_fixed (List.forall_mem_append.2 ⟨by
    have : Slight Bf16.rotation[0] := fun
      | [a, b, c], .cons x (.cons y (.cons z .nil)) => by interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
    simp only [bodyData, Bf16.rotation, tileData, spares_off]
    split_ifs <;> simp only [List.forall_mem_cons, List.cons_append, List.nil_append] <;>
      repeat' first | exact this | exact slight_bit | exact List.forall_mem_nil _ | constructor,
    slight_further (by have := ok.2.2.1.2.2.2.2; omega) (of_decide_eq_true k).1.2.2.1.2.2.2⟩)
  rw [Mix.Whole.late, e]
  refine (From.append (body.append (from_ends (S := Y.ends) (Sized.of_ok (S := Y.ends.alone 1) ok.1))) (from_layout L)).coherent ?_
  simp only [D, bodyData, Bf16.rotation, tileData, spares_off, Batch.layout, Scan.data, Experts.data]
  split_ifs <;> simp only [endEntries, fixedEntries, List.map_append, List.map] <;> decide +kernel
end Readable.Roll
