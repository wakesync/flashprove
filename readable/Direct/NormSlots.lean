-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of tables by token, and of codes. -/
import Direct.Shape
import Protocol.Norm
namespace Readable.Direct
open KL KL.Spec Model
variable [M : Model]
theorem slotsAmong_perm (axes fields back) : ((slotsAmong axes fields back).2 ++ (slotsAmong axes fields back).1).Perm axes := by
  have pick (l : List Axes) (a : Axes) (h : ∀ r ∈ l, r.Sublist axes) (s : a.Sublist axes) :
      (l.foldl (fun a b => if Readable.volume a < Readable.volume b then b else a) a).Sublist axes := by
    induction l generalizing a with
    | nil => exact s
    | cons b l ih => exact ih _ (fun r m => h r (by simp [m])) (by dsimp only; split; exacts [h b (by simp), s])
  have all (l : List Axes) (h : ∀ r ∈ l, r.Sublist axes) := pick l l.head! h (by cases l; exacts [List.nil_sublist _, h _ (by simp)])
  refine List.perm_append_comm.trans (List.subperm_append_diff_self_of_count_le fun _ _ => (all _ fun r m => ?_).count_le _)
  obtain ⟨k, -, m⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1
  exact ((List.mem_tails ..).1 m).sublist.trans (List.take_sublist ..)
theorem Seats.bare (B) [S : Seats B] : Bare tokens := have := S.spans; Names.bare (A := card :: slot :: (Outline.spanAxes ++ [Model.pos]))
theorem Seats.bare_with (B) [Seats B] (A) {l} [x : Names A l] : Bare (tokens ++ A) := List.forall_mem_append.2 ⟨Seats.bare B, x.bare⟩
abbrev parts (K : Ten.Coding) : Axes := channels.take (K.parts.length - 1)
instance {K} : Names (parts K) ["part"] := by
  cases K <;> first | exact Names.of_sub (A := [axis "part" 2]) (List.nil_sublist _) | exact inferInstanceAs (Names [axis "part" 2] _)
instance {K : Ten.Coding} : Stands K.part (parts K) 20 := ⟨rfl, by cases K <;> rfl⟩
instance {K} : Names (features K) ["three", "part", "d0", "d1", "d2", "d3", "d4"] :=
  inferInstanceAs (Names ((features K).take 1 ++ (features K).drop 1) (["three"] ++ _))
theorem parts_append (K) : parts K ++ (features K).drop 1 = channels := List.take_append_drop ..
abbrev onFeatures (K : Ten.Coding) (D : Dict) : Dict := (K.axis, (features K).take 1) :: (K.column, (features K).drop 1) :: D
theorem valid_parts (B) [Seats B] (K : Ten.Coding) : Dict.Valid ((K.part, parts K) :: onFeatures K (Seats.dict B)) := by
  have V := Dict.valid ((K.part, parts K) :: (K.axis, (features K).take 1) :: Seats.dict B)
  have U := Dict.valid (onFeatures K (Seats.dict B)); have T := Dict.valid ((Ten.channel, channels) :: (K.axis, (features K).take 1) :: Seats.dict B)
  have p : (Dict.axes ((K.part, parts K) :: onFeatures K (Seats.dict B))).Perm (Dict.axes ((Ten.channel, channels) :: (K.axis, (features K).take 1) :: Seats.dict B)) := by
    simp only [Dict.axes, List.flatMap_cons, ← parts_append K, List.append_assoc]
    exact (List.perm_append_comm_assoc ..).append_left _
  refine ⟨List.nodup_cons.2 ⟨?_, U.vars⟩, p.nodup_iff.2 T.nodup, fun a m => T.bare a (p.subset m), List.forall_mem_cons.2 ⟨Stands.size, U.size⟩⟩
  have := (List.nodup_cons.1 V.vars).1
  simp only [List.map_cons, List.mem_cons, not_or] at this ⊢
  exact ⟨this.1, fun e => by simpa using congrArg Var.name e, this.2⟩
omit M
theorem code_sum (K : Ten.Coding) (b : ℕ → ℤ) (first) {p a : ℕ} (hp : p ≤ K.part.top) (ha : a ≤ K.axis.top) :
    (K.parts.flatten.zipIdx.map fun q => (if (K.axis.top + 1) * p + a = q.2 then 1 else 0) * (weigh b first q.1.2 + q.1.1)).sum =
      ∑ n ∈ Finset.range K.parts.length, (if p = n then 1 else 0) * ∑ j ∈ Finset.range (K.parts.getD n []).length,
        (if a = j then 1 else 0) * (((K.parts.getD n []).getD j default).1 + weigh b first ((K.parts.getD n []).getD j default).2) := by
  cases K <;> simp only [Ten.Coding.part, Ten.Coding.axis, Ten.Coding.parts, Ten.Coding.features, Ints.codeFine, Ints.codeFinest, List.length] at * <;>
    interval_cases p <;> interval_cases a <;> simp [Finset.sum_range_succ, List.zipIdx] <;> ring
theorem code_length (K : Ten.Coding) : ∀ q ∈ K.parts.flatten, q.2.length ≤ K.bits := by cases K <;> decide
end Readable.Direct
