-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FileTree.lean: a cursor over an array of bytes, and the compiler's trees read with it. -/
import FaceProof.CompilerBase
import QuickProof.RunHash
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L pushS pushZ pushLE pushL hIn room L_length L_append L_pushS L_pushZ L_pushLE L_pushL L_hIn L_room L_toByteArray)

/-! ## Lists by maps -/

def tab {β : Type} (l : List (ℕ × β)) : Std.HashMap ℕ β := l.foldr (fun q m => m.insert q.1 q.2) ∅
theorem tab_get {β : Type} (l : List (ℕ × β)) (i : ℕ) : (tab l)[i]? = l.lookup i := by
  induction l with
  | nil => simp [tab]
  | cons q l ih => rw [tab, List.foldr_cons, Std.HashMap.getElem?_insert, ← tab, ih, List.lookup_cons, BEq.comm]; cases i == q.1 <;> rfl
theorem tab_has {β : Type} (l : List (ℕ × β)) (i : ℕ) : (tab l).contains i = decide (i ∈ l.map (·.1)) := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, tab_get, Bool.eq_iff_iff, List.lookup_isSome_iff]; simp [@eq_comm _ i]
def firsts : List ℕ → Std.HashSet ℕ → Array ℕ → List ℕ
  | [], _, acc => acc.toList
  | i :: l, seen, acc => if seen.contains i then firsts l seen acc else firsts l (seen.insert i) (acc.push i)
theorem firsts_go : ∀ l seen acc, firsts l seen acc = acc.toList ++ (l.filter (!seen.contains ·)).eraseDups
  | [], _, _ => by simp [firsts]
  | i :: l, seen, acc => by
    rw [firsts, firsts_go l, firsts_go l, List.filter_cons]
    cases seen.contains i <;> simp [List.eraseDups_cons, Std.HashSet.contains_insert, BEq.comm (a := i), -Std.HashSet.contains_iff_mem]
theorem firsts_eq (l) : firsts l ∅ #[] = l.eraseDups := by simp [firsts_go]
def lasts (l : List ℕ) : Std.HashSet ℕ × List ℕ := l.foldr (fun i q => if q.1.contains i then q else (q.1.insert i, i :: q.2)) (∅, [])
theorem lasts_eq (l : List ℕ) : (lasts l).2 = l.dedup ∧ ∀ i, (lasts l).1.contains i ↔ i ∈ l := by
  induction l with
  | nil => simp [lasts]
  | cons j l ih =>
    rw [lasts, List.foldr_cons, ← lasts]
    by_cases h : j ∈ l
    · rw [if_pos ((ih.2 j).2 h), List.dedup_cons_of_mem h]; exact ⟨ih.1, fun i => (ih.2 i).trans (by simp; rintro rfl; exact h)⟩
    · rw [if_neg (mt (ih.2 j).1 h), List.dedup_cons_of_notMem h, ih.1]
      exact ⟨rfl, fun i => by simp [Std.HashSet.contains_insert, ih.2, @eq_comm _ j, -Std.HashSet.contains_iff_mem]⟩

/-! ## The cursor -/

abbrev Cur : Type → Type := StateT ℕ Option
def cut (a : @& ByteArray) (o n : ℕ) : ByteArray := pushS (.emptyWithCapacity n) a o n
theorem L_cut (a o n) : L (cut a o n) = ((L a).drop o).take n := L_pushS ..
def take (a : @& ByteArray) (n : ℕ) : Cur ByteArray := fun o => if n ≤ a.size - o then some (cut a o n, o + n) else none
def whole {β : Type} (a : @& ByteArray) (x : Cur β) : Option β := (x 0).bind fun r => if a.size ≤ r.2 then some r.1 else none
def same (x y : ByteArray) : Bool := x.data.toList = y.data.toList

variable (h : Hash) (a : ByteArray) {α β γ δ : Type}
/-- The cursor's walk is the reading. -/
def Sim (f : β → α) (x : Cur β) (y : Reading α) : Prop := ∀ o, Reading.at h y ((L a).drop o) = (x o).map fun r => (f r.1, (L a).drop r.2)
variable {h a} {f : β → α} {g : δ → γ} {x : Cur β} {y : Reading α}
theorem Sim.pure {b c} (e : f b = c) : Sim h a f (pure b) (pure c) := fun _ => e ▸ rfl
theorem Sim.fail : Sim h a f failure failure := fun _ => rfl
theorem Sim.bind {k k'} (s : Sim h a f x y) (t : ∀ b, Sim h a g (k b) (k' (f b))) : Sim h a g (x >>= k) (y >>= k') := fun o => by
  rw [Reading.at_bind, s o]
  show _ = Option.map _ ((x o).bind _)
  cases x o with
  | none => rfl
  | some r => exact t r.1 r.2
theorem Sim.skip {z : Reading γ} {c k} (e : ∀ file, Reading.at h z file = some (c, file)) (t : Sim h a f x (k c)) : Sim h a f x (z >>= k) := fun o => by
  rw [Reading.at_bind, e]; exact t o
theorem Sim.ask {z : DeterministicOracleAlgorithm γ} {k} (t : Sim h a f x (k (z.evaluate h))) : Sim h a f x (liftM z >>= k) := .skip (fun _ => Reading.at_liftM ..) t
theorem Sim.take (n) : Sim h a L (take a n) (read n) := fun o => by
  simp only [Reading.at_read, File.take, List.length_drop, L_length]; split <;> simp [L_cut]
theorem Sim.guard {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) : Sim h a id (guard p) (guard q) := fun o => by
  by_cases c : p <;> simp only [← e, c, _root_.guard] <;> rfl
theorem Sim.mapM {F : δ → Cur β} {G : δ → Reading α} (s : ∀ d, Sim h a f (F d) (G d)) : ∀ l : List δ, Sim h a (List.map f) (l.mapM F) (l.mapM G)
  | [] => .pure rfl
  | d :: l => by rw [List.mapM_cons, List.mapM_cons]; exact (s d).bind fun _ => (Sim.mapM s l).bind fun _ => .pure rfl
theorem Sim.whole (s : Sim h a f x y) : Check.at h (Reading.whole (L a) y) = (whole a x).map f := by
  rw [Reading.at_whole, show Reading.at h y (L a) = _ from s 0, File.whole]
  cases x 0 <;> simp [finished]

/-! ## Trees -/

section
variable (H : ByteArray → ByteArray) (a : ByteArray)
abbrev Known := List (ℕ × ByteArray)
def zero32 : ByteArray := (littleEndian 32 0).toByteArray
@[inline] def node (m : Std.HashMap ℕ ByteArray) (i : ℕ) : ByteArray := m[i]?.getD zero32
def digests (l : List ℕ) : Cur Known := l.mapM fun place => do pure (place, ← take a 32)
def climb : ℕ → ℕ → Known → Cur Known
  | 0, _, known => pure known
  | height + 1, width, known => do
    let m := tab known; let places := known.map (·.1)
    let m := tab (known ++ (← digests a ((places.map (· ^^^ 1)).filter fun place => place < width ∧ ¬ m.contains place)))
    climb height ((width + 1) / 2) ((firsts (places.map (· / 2)) ∅ #[]).map fun i =>
      (i, if 2 * i + 1 < width then H (room 64 ++ node m (2 * i) ++ node m (2 * i + 1)) else node m (2 * i)))
def paths (leaves : ℕ) (root : ByteArray) (known : Known) : Cur Unit := do
  guard (known.all (·.1 < leaves))
  guard ((← climb H a (Nat.clog 2 leaves) leaves known).all (same ·.2 root))
/-- By the low bits of a place, the number of an entry that has them, plus 1. -/
def marks (mask : ℕ) : Known → ℕ → Array ℕ → Array ℕ
  | [], _, t => t
  | q :: l, i, t => marks mask l (i + 1) (t.setIfInBounds (q.1 &&& mask) (i + 1))
@[noinline] def scan (all : @& Array (ℕ × ByteArray)) (p : ℕ) : ℕ := (all.toList.map (·.1)).idxOf p
@[inline] def seek (all : @& Array (ℕ × ByteArray)) (t : @& Array ℕ) (mask p : ℕ) : ℕ := let e := t.getD (p &&& mask) 0
  if e = 0 then all.size else if h : e - 1 < all.size then if all[e - 1].1 = p then e - 1 else scan all p else scan all p
/-- One level in one pass, for places that are apart. -/
@[specialize] def pass (all : @& Array (ℕ × ByteArray)) (t : @& Array ℕ) (mask width : ℕ) : Known → (i o : ℕ) → Known → Option (Known × ℕ)
  | [], _, o, acc => some (acc.reverse, o)
  | (p, d) :: l, i, o, acc => let s := p ^^^ 1; let j := seek all t mask s
    if j < i then pass all t mask width l (i + 1) o acc
    else if h : j < all.size then pass all t mask width l (i + 1) o ((p / 2, H (if p % 2 = 0 then room 64 ++ d ++ all[j].2 else room 64 ++ all[j].2 ++ d)) :: acc)
    else if s < width then
      if 32 ≤ a.size - o then pass all t mask width l (i + 1) (o + 32) ((p / 2, H (if p % 2 = 0 then pushS (room 64 ++ d) a o 32 else pushS (room 64) a o 32 ++ d)) :: acc) else none
    else pass all t mask width l (i + 1) o ((p / 2, d) :: acc)
@[specialize] def rise : ℕ → ℕ → Known → Cur Known
  | 0, _, known, o => some (known, o)
  | height + 1, width, known, o => let all := known.toArray; let mask := 2 ^ min (height + 1) (all.size.log2 + 4) - 1
    (pass H a all (marks mask known 0 (.replicate (mask + 1) 0)) mask width known 0 o []).bind fun r => rise height ((width + 1) / 2) r.1 r.2
theorem marks_ne {mask k} : ∀ (l : Known) i (t : Array ℕ), mask < t.size → (t.getD k 0 ≠ 0 ∨ ∃ q ∈ l, q.1 &&& mask = k) → (marks mask l i t).getD k 0 ≠ 0
  | [], _, _, _, h => by simpa [marks] using h
  | q :: l, i, t, s, h => marks_ne l _ _ (by simpa) <| by
    have : q.1 &&& mask < t.size := Nat.and_le_right.trans_lt s
    by_cases e : q.1 &&& mask = k; · simp [← e, this]
    simpa [e, Array.getElem?_setIfInBounds_ne e] using h
theorem seek_eq {known : Known} (apart : (known.map (·.1)).Nodup) (mask p) : seek known.toArray (marks mask known 0 (.replicate (mask + 1) 0)) mask p = (known.map (·.1)).idxOf p := by
  simp only [seek]; split_ifs with e h g <;> try rfl
  · rw [List.idxOf_eq_length fun m => ?_]; simp
    obtain ⟨q, n, rfl⟩ := List.mem_map.1 m
    exact marks_ne known 0 _ (by simp) (.inr ⟨q, n, rfl⟩) e
  · have := apart.idxOf_getElem _ (h.trans_eq (List.length_map _).symm); rw [List.getElem_map] at this; exact this.symm.trans (congrArg (List.idxOf · _) g)
def parent (width : ℕ) (m : Std.HashMap ℕ ByteArray) (i : ℕ) := (i, if 2 * i + 1 < width then H (room 64 ++ node m (2 * i) ++ node m (2 * i + 1)) else node m (2 * i))
theorem pass_eq {known : Known} (apart : (known.map (·.1)).Nodup) {width} (low : ∀ q ∈ known, q.1 < width) (mask) : ∀ l pre (got : Known) o acc, pre ++ l = known → (∀ q ∈ got, q.1 ^^^ 1 ∈ pre.map (·.1)) →
    pass H a known.toArray (marks mask known 0 (.replicate (mask + 1) 0)) mask width l pre.length o acc =
      (digests a (((l.map (·.1)).map (· ^^^ 1)).filter fun place => place < width ∧ place ∉ known.map (·.1)) o).map fun r =>
        (acc.reverse ++ (((l.map (·.1)).map (· / 2)).filter (· ∉ (pre.map (·.1)).map (· / 2))).eraseDups.map (parent H width (tab (known ++ (got ++ r.1)))), r.2)
  | [], _, _, _, _, _, _ => by simp [pass, digests, pure, StateT.pure]
  | (p, d) :: l, pre, got, o, acc, e, g => by
    have ih := fun got o acc => pass_eq apart low mask l (pre ++ [(p, d)]) got o acc (by simpa using e)
    have g' : ∀ q ∈ got, q.1 ^^^ 1 ∈ (pre ++ [(p, d)]).map (·.1) := fun q m => by rw [List.map_append]; exact List.mem_append_left _ (g q m)
    have x : p % 2 = 0 ∧ p ^^^ 1 = p + 1 ∨ p % 2 = 1 ∧ p ^^^ 1 = p - 1 := (Nat.mod_two_eq_zero_or_one p).imp (fun h => ⟨h, Nat.xor_one_of_even (Nat.even_iff.2 h)⟩) fun h => ⟨h, Nat.xor_one_of_odd (Nat.odd_iff.2 h)⟩
    have new : p ∉ pre.map (·.1) := fun m => by rw [← e, List.map_append] at apart; exact (List.nodup_append.1 apart).2.2 p m p (by simp) rfl
    have half : p / 2 ∈ (pre.map (·.1)).map (· / 2) ↔ p ^^^ 1 ∈ pre.map (·.1) := ⟨fun m => by
      obtain ⟨y, m, k⟩ := List.mem_map.1 m; have : y ≠ p := fun c => new (c ▸ m)
      rwa [show p ^^^ 1 = y by omega], fun m => List.mem_map.2 ⟨_, m, by omega⟩⟩
    have at' {q : ℕ × ByteArray} (m : q ∈ known) (more) : node (tab (known ++ more)) q.1 = q.2 := by
      rw [node, tab_get, List.lookup_append, show known.lookup q.1 = some q.2 from ?_]; rfl
      obtain ⟨u, v, rfl⟩ := List.append_of_mem m
      refine List.lookup_eq_some_iff.2 ⟨u, v, rfl, fun y k => bne_iff_ne.2 fun c => ?_⟩
      rw [List.map_append] at apart; exact (List.nodup_append.1 apart).2.2 _ (List.mem_map_of_mem k) q.1 (by simp) c.symm
    have me := at' (q := (p, d)) (by simp [← e]); have lt := low (p, d) (by simp [← e])
    have early : (known.map (·.1)).idxOf (p ^^^ 1) < pre.length ↔ p ^^^ 1 ∈ pre.map (·.1) := by
      rw [← e, List.map_append, List.idxOf_append]; split <;> rename_i m
      · simpa [m, -List.mem_map] using List.idxOf_lt_length_of_mem m
      · simp [m, -List.mem_map]
    have some' : (known.map (·.1)).idxOf (p ^^^ 1) < known.toArray.size ↔ p ^^^ 1 ∈ known.map (·.1) := by rw [← List.idxOf_lt_length_iff]; simp
    have emit (no : p ^^^ 1 ∉ pre.map (·.1)) (m y) (k : parent H width m (p / 2) = y) : (y :: acc).reverse ++ (((l.map (·.1)).map (· / 2)).filter (· ∉ ((pre ++ [(p, d)]).map (·.1)).map (· / 2))).eraseDups.map (parent H width m) =
        acc.reverse ++ ((p / 2 :: (l.map (·.1)).map (· / 2)).filter (· ∉ (pre.map (·.1)).map (· / 2))).eraseDups.map (parent H width m) := by
      rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq, half]), List.eraseDups_cons, List.filter_filter, List.map_cons, k]; simp [and_comm, -List.mem_map, -List.map_map, beq_eq_decide]
    simp only [List.length_append, List.length_singleton] at ih
    simp only [pass, seek_eq apart, early, List.map_cons]
    split <;> rename_i c
    · rw [ih got _ _ g', List.filter_cons_of_neg (a := p ^^^ 1) (by simp [← e, c, -List.mem_map]), List.filter_cons_of_neg (by simpa only [decide_eq_true_eq, half, not_not])]
      rw [List.filter_congr (q := fun y => decide (y ∉ (pre.map (·.1)).map (· / 2))) (p := fun y => decide (y ∉ ((pre ++ [(p, d)]).map (·.1)).map (· / 2))) fun y _ => decide_eq_decide.2 (by
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or, and_iff_left_iff_imp]; exact fun n k => n (k ▸ half.2 c))]
    split <;> rename_i k
    · rw [ih got _ _ g', List.filter_cons_of_neg (a := p ^^^ 1) (by simp [some'.1 k, -List.mem_map])]
      refine congrArg (Option.map · _) (funext fun r => Prod.ext (emit c _ _ ?_) rfl)
      have u : known.toArray[(known.map (·.1)).idxOf (p ^^^ 1)].1 = p ^^^ 1 := (List.getElem_map ..).symm.trans (List.getElem_idxOf (xs := known.map (·.1)) (k.trans_eq (List.length_map _).symm))
      have v := at' (q := known.toArray[(known.map (·.1)).idxOf (p ^^^ 1)]) (by simp) (got ++ r.1); have w := low known.toArray[(known.map (·.1)).idxOf (p ^^^ 1)] (by simp)
      rw [u] at v w
      rw [parent, if_pos (by omega), ← v, ← show _ = d from me (got ++ r.1)]
      split <;> congr <;> omega
    rw [some'] at k
    split <;> rename_i w
    · rw [List.filter_cons_of_pos (a := p ^^^ 1) (by simp [w, k, -List.mem_map]), digests, List.mapM_cons, ← digests]
      simp only [bind, StateT.bind, take, pure, StateT.pure]
      split; swap; rfl
      rw [ih (got ++ [(p ^^^ 1, cut a o 32)]) _ _ (List.forall_mem_append.2 ⟨g', by simp⟩), Option.bind_some, Option.bind_some]
      cases digests a _ (o + 32); rfl
      rename_i r
      refine congrArg some (Prod.ext ((emit c _ _ ?_).trans (by simp)) rfl)
      have v : node (tab (known ++ (got ++ [(p ^^^ 1, cut a o 32)] ++ r.1))) (p ^^^ 1) = cut a o 32 := by
        rw [node, tab_get, List.lookup_append, List.lookup_append, List.lookup_append, List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun c : p ^^^ 1 = _ => k (c ▸ List.mem_map_of_mem m),
          List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun c : p ^^^ 1 = _ => new (by simpa [← c] using g y m)]; simp
      have z (b) : pushS b a o 32 = b ++ cut a o 32 := Quick.Run.L_inj (by rw [L_pushS, L_append, L_cut])
      rw [parent, if_pos (by omega), z, z]
      generalize got ++ _ ++ r.1 = more at v
      rw [← v, ← show _ = d from me more]
      split <;> congr <;> omega
    · rw [ih got _ _ g', List.filter_cons_of_neg (a := p ^^^ 1) (by simp [w])]
      refine congrArg (Option.map · _) (funext fun r => Prod.ext (emit c _ _ ?_) rfl)
      rw [parent, if_neg (by omega), show 2 * (p / 2) = p by omega, me]
theorem once_each : ∀ l : List ℕ, l.eraseDups.Nodup
  | [] => .nil
  | i :: l => by have := List.length_filter_le (! · == i) l; rw [List.eraseDups_cons]; exact List.nodup_cons.2 ⟨by simp, once_each _⟩
termination_by l => l.length
theorem rise_eq : ∀ height width (known : Known), (known.map (·.1)).Nodup → (∀ q ∈ known, q.1 < width) → rise H a height width known = climb H a height width known
  | 0, _, _, _, _ => rfl
  | height + 1, width, known, apart, low => funext fun o => by
    have := fun mask => pass_eq H a apart low mask known [] [] o [] rfl nofun
    simp only [List.length_nil, List.map_nil, List.not_mem_nil, not_false_eq_true, decide_true, List.filter_true, List.reverse_nil, List.nil_append] at this
    simp only [rise, this, climb, tab_has, firsts_eq, decide_eq_true_eq, bind, StateT.bind, Option.bind_map]
    refine congrArg _ (funext fun r => congrFun (rise_eq _ _ _ (by simpa [parent, Function.comp_def] using once_each _) ?_) _)
    simp only [List.forall_mem_map, List.mem_eraseDups, parent]
    exact fun q m => by have := low q m; omega
@[specialize] def quickPaths (leaves : ℕ) (root : ByteArray) (known : Known) : Cur Unit := do
  guard (known.all (·.1 < leaves))
  guard ((← (if (lasts (known.map (·.1))).2 = known.map (·.1) then rise else climb) H a (Nat.clog 2 leaves) leaves known).all (same ·.2 root))
@[csimp] theorem paths_quick : @paths = @quickPaths := by
  funext H a leaves root known
  by_cases h : known.all (·.1 < leaves) <;> simp only [paths, quickPaths, h, (lasts_eq _).1, List.dedup_eq_self]; swap; rfl
  split; swap; rfl
  rw [rise_eq H a _ _ _ ‹_› (by simpa using h)]
def fours (known : Known) : Cur Known := do
  let m := tab known; let above := firsts ((known.map (·.1)).map (· / 4)) ∅ #[]
  let m := tab (known ++ (← digests a (above.flatMap fun i => [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3].filter (¬ m.contains ·))))
  pure (above.map fun i => (i, H (room 128 ++ node m (4 * i) ++ node m (4 * i + 1) ++ node m (4 * i + 2) ++ node m (4 * i + 3))))
def leaf (rule : LeafRule) (place : ℕ) (salt content : ByteArray) : ByteArray := let n := content.size
  match rule with
  | .salted tree padded => H (hIn 1 (pushLE (pushLE (pushZ (room (n + 104) ++ content) (if padded then (64 - n % 64) % 64 else 0) ++ salt) 4 place) 2 (leafMark tree place)))
  | .whole => H content
  | .parts count =>
    let all := ((List.range count).map fun i => let part := pushS (room (n / count)) content (n / count * i) (n / count)
      H (if part.size = 128 then part else hIn 16 part)).foldl (· ++ ·) (room (32 * count))
    H (if count = 8 then all else hIn 18 all)
def opening (shape : TreeShape) (root : ByteArray) (places : List ℕ) : Cur (List ByteArray) := do
  let leaves ← places.mapM fun place => do
    let salt ← take a shape.rule.saltLength
    let content ← take a shape.leafLength
    pure (content, place, leaf H shape.rule place salt content)
  (if shape.InFours then do paths H a (shape.leaves / 4) root (← fours H a (leaves.map (·.2))) else paths H a shape.leaves root (leaves.map (·.2)))
  pure (leaves.map (·.1))
end

variable {H : ByteArray → ByteArray} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
def up (l : Known) : List (ℕ × Bytes) := l.map fun q => (q.1, L q.2)
theorem up_places (l) : (up l).map (·.1) = l.map (·.1) := by simp [up]
theorem L_node (l l' i) : L (node (tab (l ++ l')) i) = ((up l ++ up l').lookup i).getD (littleEndian 32 0) := by
  rw [node, tab_get, up, up, ← List.map_append]
  induction l ++ l' with
  | nil => exact L_toByteArray _
  | cons q l ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons]; cases i == q.1; exacts [ih, rfl]
theorem digests_sim (l) : Sim h a up (digests a l) (l.mapM fun place => do pure (place, ← read 32)) :=
  Sim.mapM (f := fun q : ℕ × ByteArray => (q.1, L q.2)) (fun _ => by exact (Sim.take _).bind fun _ => .pure rfl) l
include hH
theorem climb_sim : ∀ height width known, Sim h a up (climb H a height width known) (Compiler.climb height width (up known))
  | 0, _, _ => .pure rfl
  | height + 1, width, known => by
    simp only [climb, Compiler.climb, up_places, tab_has, firsts_eq, decide_eq_true_eq]
    refine (digests_sim _).bind fun near => .skip (fun _ => Reading.at_mapM_of _ _ _ _ (fun i file => ?_) _) (by have := climb_sim height; simp only [up] at this; rw [← List.map_map]; exact this _ _)
    simp only [comp_def]
    split <;> simp only [Reading.at_bind, Reading.at_liftM, Reading.at_pure, Option.bind_some, hH, L_append, L_node, L_room, List.nil_append]
theorem paths_sim (leaves root known) : Sim h a id (paths H a leaves root known) (checkPaths leaves (L root) (up known)) :=
  (Sim.guard (by simp only [up, List.forall_mem_map, List.all_eq_true, decide_eq_true_eq])).bind fun _ => (climb_sim hH _ _ _).bind fun _ =>
    .guard (by simp only [up, same, List.forall_mem_map, List.all_eq_true, decide_eq_true_eq])
theorem fours_sim (known) : Sim h a up (fours H a known) (climbFours (up known)) := by
  simp only [fours, climbFours, besideInFours, foursAbove, up_places, tab_has, firsts_eq, decide_eq_true_eq]
  refine (digests_sim _).bind fun near o => (Reading.at_mapM_of _ _ _ _ (fun i file => ?_) _).trans (congrArg (fun l => some (l, _)) List.map_map.symm)
  simp only [comp_def, Reading.at_bind, Reading.at_liftM, Reading.at_pure, Option.bind_some, hH, L_append, L_node, L_room, List.nil_append]
theorem L_leaf (rule place salt content) : L (leaf H rule place salt content) = (rule.hash place (L salt) (L content)).evaluate h := by
  have join (l : List ByteArray) (b) : L (l.foldl (· ++ ·) b) = L b ++ (l.map L).flatten := by
    induction l generalizing b <;> simp only [List.foldl, List.map, List.flatten, L_append, List.append_nil, List.append_eq, List.append_assoc, *]
  cases rule with
  | whole => exact hH _
  | salted tree padded =>
    simp only [leaf, LeafRule.hash, hH, L_hIn, L_pushLE, L_append]
    rw [L_pushZ _ _ (by split <;> omega), L_append, L_length]; cases padded <;> rfl
  | parts count =>
    simp only [leaf, LeafRule.hash, hH, evaluate_bind, evaluate_mapM, apply_ite L, L_hIn, join, List.map_map, comp_def, ← L_length, L_pushS, L_room, List.nil_append]; rfl
theorem opening_sim (shape root places) : Sim h a (List.map L) (opening H a shape root places) (shape.opening (L root) places) := by
  refine Sim.bind (Sim.mapM (f := fun q => (L q.1, q.2.1, L q.2.2)) (fun _ => ?_) _) fun l => Sim.bind (f := id) ?_ fun _ => .pure (by simp)
  · exact Sim.bind (.take _) fun _ => Sim.bind (.take _) fun _ => .ask (.pure (by rw [L_leaf hH]))
  rw [TreeShape.checkLeaves, show List.map _ (l.map _) = up (l.map (·.2)) by simp [up]]
  split
  exacts [(fours_sim hH _).bind fun _ => paths_sim hH _ _ _, paths_sim hH _ _ _]
end KL.File
