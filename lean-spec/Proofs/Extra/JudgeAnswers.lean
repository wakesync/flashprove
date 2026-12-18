-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.JudgesHear

/-! The call for a judge's bits, as one function of the verdicts on single requests. -/

namespace Proofs.Judges
open KL.Entry KL.Entry.Judge

theorem lookup_placed {α β} (g : α → Option β) : ∀ (l : List α) (k i : ℕ),
    ((l.zipIdx k).filterMap fun x => (g x.1).map (x.2, ·)).lookup i = if k ≤ i then l[i - k]?.bind g else none
  | [], _, _ => by simp
  | a :: l, k, i => by
    have ih := lookup_placed g l (k + 1) i
    rw [List.zipIdx_cons, List.filterMap_cons]
    rcases lt_trichotomy i k with h | rfl | h
    · have n : (i == k) = false := by simpa using h.ne
      rw [if_neg (by omega)] at ih ⊢
      cases g a <;> simp only [Option.map_none, Option.map_some, List.lookup_cons, n, ih]
    · rw [if_neg (by omega)] at ih
      cases e : g a <;> simp [e, ih]
    · have n : (i == k) = false := by simpa using h.ne'
      rw [if_pos (by omega)] at ih ⊢
      rw [show i - k = i - (k + 1) + 1 by omega, List.getElem?_cons_succ]
      cases g a <;> simp only [Option.map_none, Option.map_some, List.lookup_cons, n, ih]

theorem lookup_flat {α β} (f : α → List (ℕ × β)) (i) : ∀ l : List α, (l.flatMap f).lookup i = l.findSome? fun a => (f a).lookup i
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.lookup_append, List.findSome?_cons, lookup_flat f i l]
    cases (f a).lookup i <;> rfl

theorem verify_eq {Z n start} {B} (batches : List B) (f : B → Judge.Batch) (yes : B → KL.Klv.Asked → Bool) (each : ∀ b all, ((f b).1 all []).1 = all.map (yes b)) (own : List Own) :
    verify Z n start (batches.map f) own = own.map fun o => let text := o.prompt ++ o.reply
      if 2 ≤ text.length then if Room Z n start text then (batches.findSome? fun b => ((f b).2.find? (·.number = o.number)).map fun s =>
        if yes b (askedOf Z n start text s) then some (s.bits.testBit 0) else none).join else some true else none := by
  have one (b) : heard Z n start own (f b) = own.zipIdx.filterMap fun x => (((f b).2.find? (·.number = x.1.number)).map fun s =>
      if yes b (askedOf Z n start (x.1.prompt ++ x.1.reply) s) then some (s.bits.testBit 0) else none).map (x.2, ·) := by
    unfold heard
    dsimp only
    rw [each]
    have e (mine : List (ℕ × KL.Klv.Asked)) : (if mine.isEmpty then [] else (mine.zip ((mine.map (·.2)).map (yes b))).map fun x => (x.1.1, if x.2 then some (x.1.2.bits.testBit 0) else none)) =
        mine.map fun x => (x.1, if yes b x.2 then some (x.2.bits.testBit 0) else none) := by
      cases mine with
      | nil => rfl
      | cons a l => rw [if_neg (by simp), List.map_map, ← List.map_id (a :: l), List.map_map, List.zip_map', List.map_map, List.map_map]; rfl
    rw [e, List.map_filterMap]
    exact congrArg (List.filterMap · _) (funext fun x => by simp only [Option.map_map]; rfl)
  refine List.ext_getElem? fun i => ?_
  rw [verify, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map, Option.map_map]
  rcases e : own[i]? with _ | o; · rfl
  simp only [Option.map_some, Function.comp, Nat.zero_add, lookup_flat, List.findSome?_map, one]
  congr 4
  refine congrArg (List.findSome? · _) (funext fun b => ?_)
  rw [Function.comp, one, lookup_placed (fun o : Own => ((f b).2.find? (·.number = o.number)).map fun s =>
      if yes b (askedOf Z n start (o.prompt ++ o.reply) s) then some (s.bits.testBit 0) else none), if_pos (Nat.zero_le _), Nat.sub_zero, e]; rfl

theorem find_lookup {β} (g : ℕ × β → Sent) (num : ∀ x, (g x).number = x.1) (k : ℕ) : ∀ l : List (ℕ × β),
    (l.map g).find? (·.number = k) = (l.lookup k).map fun y => g (k, y)
  | [] => rfl
  | (a, y) :: l => by
    rw [List.map_cons, List.find?_cons, List.lookup_cons, num, find_lookup g num k l]
    by_cases h : a = k
    · subst h; simp
    · simp [h, show (k == a) = false by simpa using Ne.symm h]

end Proofs.Judges
