-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The far rules read own arrays inside their shapes, the exact ones read none, and the data agree. -/
import Floats.DoorInside
import KL.FarTotal
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Far Direct
variable {X : KL.Far.Whole} {T : Ends.Terms} {P : KL.Far.Setting} {Z B i j}
namespace Float.Distant
theorem near_unread {s S} (h : s.table.table.kind ≠ .own) (g : Off T S) : Offs T (unread s S) := have k := near_rules h g
  ⟨k.1, ⟨fun a m => k.2.1 a (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx m))⟩, k.3⟩
theorem near_distance : Near T [] (distance P Z B i j) := by unfold distance; off
theorem near_needs : Nears T [] (needs P Z B i) := by off near_distance
theorem near_layerRules : Offs T (layerRules P Z B i) := by
  have := @words T; have lift : Near T [] (lift Z B i) := by off
  have : Near T [] (-KL.Far.lift Z B i) := Near.num.mul lift
  off near_rules near_streamEx near_normRules near_form near_unread near_needs
theorem near_atRow : Off T (X.atRow i) := by off near_streamEx
theorem exact : Offs T X.exact := by
  have := @words T; off near_rules near_streamEx near_normRules near_layerRules near_atRow near_levels
theorem more : Offs T X.more := by off near_strict near_streamEx near_hashed near_tights
end Float.Distant
theorem far_longs (X : KL.Far.Whole) : Longs X.late X.more := by
  let f (n : Nm) : List ℕ → ℤ := if n.key = "powers" then (Bf16.powers 0).2.2 else if n.key = "words" then
    (Bf16.wordData 0 (n.layer / 100 % 100 + n.layer / 1530000 * 100) (n.layer % 100)).2.2
    else if n.key = "pairs/hi" then (fun l => 2 ^ (167 - l.headD 0)) else if n.key = "pairs/more" then
      (fun l => 2 ^ (7 - l.headD 0))
    else ((Bf16.stepData.lookup n).map (·.2)).getD 0
  have all : ∀ q ∈ X.late.longData, q.1.kind = .long ∧ q.2.2 = f q.1 := by
    simp only [Whole.late, Whole.bodyLong, longData, queryWords]
    split <;> simp only [Bf16.longData, Bf16.Words.data, Bf16.normWords, Bf16.queryWords, Bf16.routeWords, Bf16.stepData,
      List.map,
      List.cons_append, List.nil_append, List.forall_mem_cons] <;>
      repeat' first | exact ⟨rfl, rfl⟩ | exact List.forall_mem_nil _ | constructor
  exact ⟨(all · · |>.1), fun q m q' m' e => by rw [(all q m).2, (all q' m').2, e],
    (Float.Distant.exact (T := X.ends.toTerms)).aloof,
    (Float.Distant.more (T := X.ends.toTerms)).aloof⟩
/-- The sizes of the own arrays. -/
def byRequest (X : KL.Far.Whole) : Ends.Model := { X.ends with cards := 1 }
set_option maxHeartbeats 1600000 in
theorem far_inside {own} (ok : X.ok) (cut : Cut (byRequest X) own) : Nears X.ends.toTerms own X.rules := by
  have verdict : Nears X.ends.toTerms own X.verdictRule := by near
  have rows : X.B.parts * X.S.rows = 32 * X.spans := ok.2.2.2.1.1
  have some : 0 < X.B.parts ∧ 0 < X.S.rows := ⟨ok.2.2.1.2.2.2.2.1, Nat.mul_pos (by decide) ok.2.2.1.2.2.2.1⟩
  have sizes : (byRequest X).lines = X.S.lines ∧ (byRequest X).toBatch = ⟨1, X.requests, X.spans, false⟩ ∧
    (byRequest X).rows = 32 * X.spans :=
    ⟨rfl, rfl, rfl⟩
  unfold Whole.rules; refine .all ?_; (near)
  all_goals
    refine ⟨decide_eq_true fun _ => (cut _ (by unfold Terms.keys; split <;> first | decide +kernel | contradiction)).imp fun q =>
      .imp_right (.imp_right fun e => ?_)⟩
    simp [ownShape, topOf, KL.volume, KL.tops, Nat.sub_add_cancel, Nat.succ_le_iff, *]
theorem coherent_far (ok : X.ok) : Coherent X.late.data := by
  let E : BaseEntries := endEntries X.S ++ ([("pairs/index", fun _ l => l.getD 0 0),
    ("pairs/phi", fun j l => (X.K.push j).phi (l.getD 0 0))] ++
    fixedEntries ((bodyData X.K X.B).take 5 ++ linkData X.K ++ X.layout default))
  suffices h : ∀ q ∈ X.late.data, q.1.kind = .data ∧ (Slight q ∨ ∀ l, 2 * |q.2.2 l| < Spec.prime) ∧ ∃ f, (q.1.key, f) ∈ E ∧
    q.2.2 = f q.1.layer by
    refine ⟨(h · · |>.1), (h · · |>.2.1), fun q m q' m' e => ?_⟩
    obtain ⟨-, -, f, a, b⟩ := h q m; obtain ⟨-, -, f', a', b'⟩ := h q' m'
    rw [b, b', e, show f = f' from congrArg Prod.snd (List.inj_on_of_nodup_map (f := (·.1)) ?_ a a' (by rw [e]))]
    simp only [E, bodyData, Bf16.rotation, linkData, Whole.layout, seatData]
    split_ifs <;> simp only [endEntries, fixedEntries, List.take, List.cons_append, List.nil_append, List.map] <;> decide +kernel
  have fixed : ∀ q ∈ (bodyData X.K X.B).take 5 ++ linkData X.K ++ X.layout default, q.1.kind = .data ∧
    (Slight q ∨ ∀ l, 2 * |q.2.2 l| < Spec.prime) := by
    have turn : Slight Bf16.rotation[0] := fun
      | [a, b, c], .cons x (.cons y (.cons z .nil)) => by interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
    have lo n : Slight (⟨.data, 0, "pairs/lo"⟩, [n, 255], fun l => curve.getD (l.getD 1 0) 0) := fun
      | [a, b], .cons _ (.cons y .nil) => by have := (curve_in b (by omega)).2; simp at this ⊢; omega
    have size : Slight (⟨.data, 0, "link/size"⟩, [127], fun l => 128 + l.headD 0) :=
      fun | [a], .cons y .nil => by simp [abs_le]; omega
    have table n (le : n ≤ 27) : Slight (⟨.data, 0, "link/table"⟩, [n, 127, 127], fun l => if l.headD 0 = n then 0 else
        rounded (l.getD 1 0) (l.getD 2 0) (l.headD 0)) := fun
      | [k, a, b], .cons x (.cons y (.cons z .nil)) => by
        have : (0 : ℤ) ≤ (128 + a) * (128 + b) * 2 ^ (k + 1) := by positivity
        have : ((128 + a) * (128 + b) * 2 ^ (k + 1) : ℤ) ≤ (128 + 127) * (128 + 127) * 2 ^ 28 := by gcongr <;> omega
        simp only [rounded, List.headD, List.getD_cons_succ, List.getD_cons_zero, abs_le]; split <;> omega
    simp only [bodyData, Bf16.rotation, linkData, Whole.layout, seatData, shifted_top, truth]
    split_ifs <;> simp only [List.take, List.forall_mem_cons, List.cons_append, List.nil_append] <;> repeat' first
      | exact List.forall_mem_nil _ | exact trivial | refine ⟨?_, ?_⟩
      | with_reducible exact .inl (by first | exact slight_bit | exact lo _ | exact size | exact table _ (by decide))
      | exact .inr fun l => by split; exacts [by decide, centred_small _] | exact .inl turn
  replace fixed q m := And.intro (fixed q m).1 (And.intro (fixed q m).2 (show ∃ f, (q.1.key, f) ∈ E ∧ q.2.2 = f q.1.layer from
    ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m)), rfl⟩))
  simp only [List.forall_mem_append] at fixed
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 fixed.1,
    List.forall_mem_flatMap.2 fun j m => ?_⟩, fun q m => ?_⟩, by split; exacts [nofun, fixed.2]⟩
  · have s := push_sizes ok.2.1 (List.mem_range.1 m); have p := phiOf_le ok.2.1
    refine List.forall_mem_cons.2 ⟨⟨rfl, .inl fun | [a], .cons y .nil => ?_, _, List.mem_append_right _ (.head _), rfl⟩,
      List.forall_mem_singleton.2 ⟨rfl, .inl fun | [a], .cons y .nil => ?_, _, List.mem_append_right _ (.tail _ (.head _)), rfl⟩⟩
    · simp at y s ⊢; omega
    · have e : phiOf X.K (fun _ => some a) j = (X.K.push j).phi a := if_pos (by omega)
      have u : utmost (j - 1) ≤ 2885 := by unfold utmost; split_ifs <;> omega
      obtain _ | _ | j := j; · simp only [Setting.push]; split <;> simp
      · have := (p fun _ => some a).1; simp only [abs_le, List.getD_cons_zero, zero_add] at *; split at this <;> omega
      · have := (p fun _ => some a).2 (j + 1) (by omega); simp only [abs_le, List.getD_cons_zero, Nat.add_sub_cancel] at *; omega
  · refine And.imp_right (.imp .inl (.imp fun _ => .imp_left (List.mem_append_left _)))
      (From.both (from_ends (S := X.S) (Sized.of_ok (S := X.ends) ok.1)) ?_ q m)
    exact List.forall_mem_map.2 fun n _ => ⟨rfl, slight_bit, _, by repeat first | exact .head _ | apply List.Mem.tail, rfl⟩
end Readable.Roll
