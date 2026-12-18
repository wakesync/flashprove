-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL's climb and fours as one step for nodes of k children: list the children of the known nodes' parents, and read the unknown ones in turn. -/
import KL.FileTree
open KL.File FlashProve.Compiler Quick.Run
namespace FV.TreeMath

variable (H : ByteArray → ByteArray) (a : ByteArray)

def parents (k : ℕ) (places : List ℕ) : List ℕ := (places.map (· / k)).eraseDups
/-- The places of the children of these nodes. -/
def slots (k : ℕ) (above : List ℕ) : List ℕ := above.flatMap fun i => (List.range k).map (k * i + ·)
def lacks (width : ℕ) (places : List ℕ) (p : ℕ) : Bool := p < width ∧ p ∉ places
def missing (k width : ℕ) (places : List ℕ) : List ℕ := (slots k (parents k places)).filter (lacks width places)
/-- The digests that stand in the file from o on, for these places. -/
def fetch : List ℕ → ℕ → Known
  | [], _ => []
  | p :: l, o => (p, cut a o 32) :: fetch l (o + 32)
/-- The node at a place: known, read from the file, or zeros. -/
def child (k width : ℕ) (known : Known) (o : ℕ) : ℕ → ByteArray :=
  node (tab (known ++ fetch a (missing k width (known.map (·.1))) o))

theorem take_eq {n o : ℕ} (h : o + n ≤ a.size) : KL.File.take a n o = some (cut a o n, o + n) := if_pos (by omega)

theorem digests_eq : ∀ l o, o + 32 * l.length ≤ a.size → digests a l o = some (fetch a l o, o + 32 * l.length)
  | [], _, _ => rfl
  | p :: l, o, h => by
    rw [List.length_cons] at h
    rw [digests, List.mapM_cons, ← digests]
    simp only [bind, StateT.bind, pure, StateT.pure, take_eq a (show o + 32 ≤ a.size by omega), Option.bind_some,
      digests_eq l (o + 32) (by omega), fetch, List.length_cons]
    congr 2; omega

theorem fetch_none {p} : ∀ {l}, p ∉ l → ∀ o, (fetch a l o).lookup p = none
  | [], _, _ => rfl
  | q :: l, h, o => by
    rw [List.mem_cons, not_or] at h
    rw [fetch, List.lookup_cons, beq_false_of_ne h.1]; exact fetch_none h.2 _

theorem fetch_some {p m} : ∀ {l}, p ∉ l → ∀ o, (fetch a (l ++ p :: m) o).lookup p = some (cut a (o + 32 * l.length) 32)
  | [], _, _ => by simp [fetch]
  | q :: l, h, o => by
    rw [List.mem_cons, not_or] at h
    rw [List.cons_append, fetch, List.lookup_cons, beq_false_of_ne h.1]
    exact (fetch_some h.2 _).trans (by rw [List.length_cons]; congr 2; omega)

theorem slots_length (k l) : (slots k l).length = k * l.length := by simp [slots, mul_comm]

theorem slots_get {k c : ℕ} (hc : c < k) : ∀ {l : List ℕ} {r i}, l[r]? = some i → (slots k l)[k * r + c]? = some (k * i + c)
  | x :: l, 0, i, h => by cases h; simp [slots, List.getElem?_append_left, hc]
  | x :: l, r + 1, i, h => by
    rw [slots, List.flatMap_cons, List.getElem?_append_right (by simp [mul_add]; omega), ← slots_get hc (l := l) h, slots]
    congr 1; simp [mul_add]; omega

theorem mem_slots {k l p} (h : p ∈ slots k l) : p / k ∈ l := by
  simp only [slots, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨i, m, c, lt, rfl⟩ := h
  rwa [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]

theorem slots_nodup (k) : ∀ {l : List ℕ}, l.Nodup → (slots k l).Nodup
  | [], _ => .nil
  | i :: l, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_append.2 ⟨List.nodup_range.map fun _ _ => Nat.add_left_cancel, slots_nodup k h.2, ?_⟩
    rintro p m _ m' rfl
    exact h.1 (List.mem_singleton.1 (mem_slots (l := [i]) (List.mem_append_left _ m)) ▸ mem_slots m')

variable {k width o p : ℕ} {known : Known}

theorem lookup_apart {d} (apart : (known.map (·.1)).Nodup) (m : (p, d) ∈ known) : known.lookup p = some d := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem m
  refine List.lookup_eq_some_iff.2 ⟨u, v, rfl, fun y n => bne_iff_ne.2 fun c => ?_⟩
  rw [List.map_append] at apart; exact (List.nodup_append.1 apart).2.2 _ (List.mem_map_of_mem n) p (by simp) c.symm

theorem child_known (apart : (known.map (·.1)).Nodup) {d} (m : (p, d) ∈ known) : child a k width known o p = d := by
  rw [child, node, tab_get, List.lookup_append, lookup_apart apart m]; rfl

theorem child_unknown (h : p ∉ known.map (·.1)) :
    child a k width known o p = ((fetch a (missing k width (known.map (·.1))) o).lookup p).getD zero32 := by
  rw [child, node, tab_get, List.lookup_append,
    List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun c : p = _ => h (c ▸ List.mem_map_of_mem m)]; rfl

theorem child_beyond (h : p ∉ known.map (·.1)) (w : ¬ p < width) : child a k width known o p = zero32 := by
  rw [child_unknown a h, fetch_none a (by simp [missing, lacks, w])]; rfl

theorem child_read (h : p ∉ known.map (·.1)) (w : p < width) {s} (e : (slots k (parents k (known.map (·.1))))[s]? = some p) :
    child a k width known o p =
      cut a (o + 32 * (((slots k (parents k (known.map (·.1)))).take s).filter (lacks width (known.map (·.1)))).length) 32 := by
  have apart : (slots k (parents k (known.map (·.1)))).Nodup := slots_nodup k (once_each _)
  rw [child_unknown a h, missing]
  generalize slots k _ = S at *
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  have cut : S = S.take s ++ p :: S.drop (s + 1) := by rw [← e]; simp
  generalize S.take s = u, S.drop (s + 1) = v at cut
  subst cut
  rw [List.filter_append, List.filter_cons_of_pos (p := lacks _ _) (decide_eq_true ⟨w, h⟩),
    fetch_some a fun m => (List.nodup_append.1 apart).2.2 p (List.mem_of_mem_filter m) p (by simp) rfl]; rfl

/-- The neighbours that are lacking come in the order of their parents. -/
theorem neighbours (q : ℕ → Bool) (l : List ℕ) (apart : l.Nodup) (no : ∀ p ∈ l, q p = false) :
    (l.map (· ^^^ 1)).filter q = (slots 2 (parents 2 l)).filter q := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    obtain ⟨n, -, new⟩ := List.nodup_append.1 apart
    have x : p % 2 = 0 ∧ p ^^^ 1 = p + 1 ∨ p % 2 = 1 ∧ p ^^^ 1 = p - 1 := (Nat.mod_two_eq_zero_or_one p).imp
      (fun h => ⟨h, Nat.xor_one_of_even (Nat.even_iff.2 h)⟩) fun h => ⟨h, Nat.xor_one_of_odd (Nat.odd_iff.2 h)⟩
    simp only [parents, slots, List.map_append, List.eraseDups_append, List.flatMap_append, List.filter_append] at ih ⊢
    rw [ih n fun p m => no p (by simp [m])]
    congr 1
    by_cases h : p / 2 ∈ l.map (· / 2)
    · obtain ⟨y, m, e⟩ := List.mem_map.1 h
      have := new y m p (by simp)
      simp [List.removeAll, h, -List.mem_map, show p ^^^ 1 = y by omega, no y (by simp [m])]
    · have own := no p (by simp)
      rcases x with x | x
      · simp [List.removeAll, h, -List.mem_map, List.eraseDups_cons, List.range_succ, x.2, show 2 * (p / 2) = p by omega, own]
      · simp [List.removeAll, h, -List.mem_map, List.eraseDups_cons, List.range_succ, show p ^^^ 1 = 2 * (p / 2) by omega,
          show 2 * (p / 2) + 1 = p by omega, own, List.filter_cons]

theorem room_append (n x) : room n ++ x = x := L_inj (by rw [L_append]; rfl)

theorem climb_succ (height) (apart : (known.map (·.1)).Nodup) (fits : o + 32 * (missing 2 width (known.map (·.1))).length ≤ a.size) :
    KL.File.climb H a (height + 1) width known o = KL.File.climb H a height ((width + 1) / 2)
      ((parents 2 (known.map (·.1))).map fun i => (i, if 2 * i + 1 < width
        then H (child a 2 width known o (2 * i) ++ child a 2 width known o (2 * i + 1)) else child a 2 width known o (2 * i)))
      (o + 32 * (missing 2 width (known.map (·.1))).length) := by
  have := neighbours (lacks width (known.map (·.1))) _ apart fun p m => decide_eq_false fun h => h.2 m
  unfold lacks at this
  simp only [KL.File.climb, tab_has, firsts_eq, decide_eq_true_eq, this, bind, StateT.bind, room_append]
  erw [digests_eq a _ _ fits]; rfl

theorem fours_eq (low : ∀ p ∈ known.map (·.1), p < width) (four : 4 ∣ width)
    (fits : o + 32 * (missing 4 width (known.map (·.1))).length ≤ a.size) :
    fours H a known o = some ((parents 4 (known.map (·.1))).map fun i => (i, H (child a 4 width known o (4 * i) ++
        child a 4 width known o (4 * i + 1) ++ child a 4 width known o (4 * i + 2) ++ child a 4 width known o (4 * i + 3))),
      o + 32 * (missing 4 width (known.map (·.1))).length) := by
  have : (((known.map (·.1)).map (· / 4)).eraseDups.flatMap fun i => [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3].filter (· ∉ known.map (·.1))) =
      missing 4 width (known.map (·.1)) := by
    rw [missing, slots, List.filter_flatMap]
    refine List.flatMap_congr fun i m => List.filter_congr fun p n => decide_eq_decide.2 (and_iff_right ?_).symm
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 m)
    have := low y my
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n; omega
  simp only [fours, tab_has, firsts_eq, decide_eq_true_eq, this, bind, StateT.bind, room_append, digests_eq a _ _ fits]; rfl

/-- The leaves that stand in the file from o on, each a salt and a content. -/
theorem leaves_eq (shape : TreeShape) (o : ℕ) : let size := shape.rule.saltLength + shape.leafLength
    ∀ (places : List ℕ) (n : ℕ), o + size * (n + places.length) ≤ a.size →
    (places.mapM (m := Cur) fun place => do
      let salt ← KL.File.take a shape.rule.saltLength
      let content ← KL.File.take a shape.leafLength
      pure (content, place, leaf H shape.rule place salt content)) (o + size * n) =
    some ((places.zipIdx n).map fun q => (cut a (o + size * q.2 + shape.rule.saltLength) shape.leafLength, q.1,
      leaf H shape.rule q.1 (cut a (o + size * q.2) shape.rule.saltLength) (cut a (o + size * q.2 + shape.rule.saltLength) shape.leafLength)),
      o + size * (n + places.length)) := by
  intro size places
  induction places with
  | nil => intros; rfl
  | cons p l ih =>
    intro n h
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h ⊢
    have ih := ih (n + 1) h
    have e : o + size * n + shape.rule.saltLength + shape.leafLength = o + size * (n + 1) := by rw [Nat.mul_succ]; omega
    rw [Nat.mul_add] at h
    rw [List.mapM_cons]
    simp only [bind, StateT.bind, pure, StateT.pure] at ih ⊢
    rw [take_eq a (by omega), Option.bind_some]; dsimp only
    rw [take_eq a (by omega)]; simp only [Option.bind_some, e, ih]; rfl

end FV.TreeMath
