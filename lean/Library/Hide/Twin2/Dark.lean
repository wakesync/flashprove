-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Dark.lean: which labels of a tree its root, its openings and its shown entries read (Seen), and that a shut entry made of labels begins with two labels that aren't read.
About definitions, not programs.
-/
import Hide.Twin2.TreeLab
import Hide.Twin2.Tags
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

/-- Where the value at height h, place j comes from. -/
def src (w : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, j => (0, j)
  | h + 1, j => if 2 * j + 1 < width w h then (h + 1, j) else src w h (2 * j)

theorem src_below (w : ℕ) : ∀ h j, (src w h j).1 ≤ h ∧ (src w h j).2 / 2 ^ (h - (src w h j).1) = j ∧
    ∀ m, (src w h j).1 ≤ m → m < h → ¬ 2 * ((src w h j).2 / 2 ^ (m + 1 - (src w h j).1)) + 1 < width w m
  | 0, j => by simp [src]
  | h + 1, j => by
    unfold src
    split_ifs with r
    · exact ⟨le_rfl, by simp, fun m a b => by omega⟩
    · obtain ⟨a, b, c⟩ := src_below w h (2 * j)
      have e : (src w h (2 * j)).2 / 2 ^ (h + 1 - (src w h (2 * j)).1) = j := by
        rw [Nat.succ_sub a, pow_succ, ← Nat.div_div_eq_div_mul, b]; omega
      refine ⟨by omega, e, fun m x y => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 y with y | rfl
      exacts [c m x y, by rw [e]; exact r]

/-- A value that feeds the node (h + 1, i / 2) stands nowhere but under it. -/
theorem src_under {w h i h' j' : ℕ} (real : 2 * (i / 2) + 1 < width w h) (e : src w h' j' = src w h i) : h' ≤ h ∧ j' / 2 ^ (h - h') = i := by
  obtain ⟨a, b, -⟩ := src_below w h i
  obtain ⟨a', b', c'⟩ := src_below w h' j'
  rw [e] at a' b' c'
  have le : h' ≤ h := Nat.le_of_not_lt fun g => c' h a g (by rwa [Nat.succ_sub a, pow_succ, ← Nat.div_div_eq_div_mul, b])
  exact ⟨le, by rw [← b', Nat.div_div_eq_div_mul, ← pow_add, show h' - (src w h i).1 + (h - h') = h - (src w h i).1 by omega, b]⟩

/-- The address of a source. -/
def locOf (shape : TreeShape) : ℕ × ℕ → Loc
  | (0, j) => if shape.InFours then .four j else .leaf j
  | (h + 1, j) => .node (h + 1) j

def TL.at (t : TL) : Loc → Digest
  | .leaf p => t.leaf p
  | .part p k => t.part p k
  | .four j => t.four j
  | .node h j => t.node h j

theorem TL.at_of {A : Type} (ω : A → Digest) (i : Ad → A) (tree : ℕ) (l : Loc) : (TL.of ω i tree).at l = ω (i (l.ad tree)) := by cases l <;> rfl

theorem locOf_inj (shape : TreeShape) : Function.Injective (locOf shape)
  | (0, _), (0, _), e => by unfold locOf at e; split_ifs at e <;> cases e <;> rfl
  | (0, _), (_ + 1, _), e | (_ + 1, _), (0, _), e => by unfold locOf at e; split_ifs at e
  | (_ + 1, _), (_ + 1, _), e => by cases e; rfl

theorem TL.valAt_eq (t : TL) (shape : TreeShape) (w : ℕ) : ∀ h j, valAt (t.low shape) t.node w h j = digestBytes (t.at (locOf shape (src w h j)))
  | 0, j => by simp only [valAt, src, locOf, TL.low]; split_ifs <;> rfl
  | h + 1, j => by unfold valAt src; split_ifs; exacts [rfl, t.valAt_eq shape w h _]

/-- The value at (h, j) is read: it is the root, or its parent lies over an opened leaf. -/
def Lit (shape : TreeShape) (P : Finset ℕ) (h j : ℕ) : Prop := h = Nat.clog 2 (lowWidth shape) ∨ ∃ p ∈ P, lowPlace shape p / 2 ^ (h + 1) = j / 2

/-- The labels that the root, the openings at P and the shown entries read. -/
def Seen (shape : TreeShape) (P : Finset ℕ) (l : Loc) : Prop :=
  (∃ h j, Lit shape P h j ∧ l = locOf shape (src (lowWidth shape) h j)) ∨ (∃ p ∈ P, ∃ k, l = .part p k) ∨ shape.InFours ∧ ∃ p ∈ P, ∃ q, q / 4 = p / 4 ∧ l = .leaf q

theorem Seen.mono {shape : TreeShape} {P Q : Finset ℕ} (h : P ⊆ Q) {l : Loc} : Seen shape P l → Seen shape Q l :=
  .imp (fun ⟨a, b, c, d⟩ => ⟨a, b, c.imp_right fun ⟨p, x, y⟩ => ⟨p, h x, y⟩, d⟩) (.imp (fun ⟨p, x, y⟩ => ⟨p, h x, y⟩) fun ⟨f, p, x, y⟩ => ⟨f, p, h x, y⟩)

variable {t t' : TL} {shape : TreeShape} {P : Finset ℕ} (same : ∀ l, Seen shape P l → t.at l = t'.at l)
include same

theorem val_congr {h j : ℕ} (lit : Lit shape P h j) : valAt (t.low shape) t.node (lowWidth shape) h j = valAt (t'.low shape) t'.node (lowWidth shape) h j := by
  rw [TL.valAt_eq, TL.valAt_eq, same _ (.inl ⟨h, j, lit, rfl⟩)]

theorem leaf_congr {p : ℕ} (hp : p ∈ P) : t.leaf p = t'.leaf p := same (.leaf p) (by
  by_cases f : shape.InFours
  · exact .inr (.inr ⟨f, p, hp, p, rfl, rfl⟩)
  · exact .inl ⟨0, p, .inr ⟨p, hp, by simp [lowPlace, f]⟩, by simp [src, locOf, f]⟩)

theorem TL.root_seen : t.root shape = t'.root shape := by
  simp only [TL.root, TL.levels, top, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLastD_concat, levelAt]
  rw [List.map_congr_left fun j _ => val_congr same (.inl rfl)]

theorem neighbours_seen (n : ℕ) : ∀ (h : ℕ) (places : List ℕ), (∀ x ∈ places, ∃ p ∈ P, lowPlace shape p / 2 ^ h = x) →
    neighbours ((List.range' h n).map (levelAt (t.low shape) t.node (lowWidth shape))) places =
      neighbours ((List.range' h n).map (levelAt (t'.low shape) t'.node (lowWidth shape))) places := by
  induction n with
  | zero => exact fun _ _ _ => by simp only [List.range'_zero, List.map_nil]
  | succ n ih =>
    intro h places on
    obtain _ | n := n
    · simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, neighbours]
    have ih := ih (h + 1) (places.map (· / 2)).eraseDups fun x m => by
      obtain ⟨y, a, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 m)
      obtain ⟨p, b, rfl⟩ := on y a
      exact ⟨p, b, by rw [pow_succ, Nat.div_div_eq_div_mul]⟩
    simp only [List.range'_succ, List.map_cons, neighbours] at ih ⊢
    rw [ih]
    simp only [levelAt, List.length_map, List.length_range]
    refine congrArg (· ++ _) (List.flatMap_congr fun x m => ?_)
    obtain ⟨m, lt⟩ := List.mem_filter.1 m
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 m
    obtain ⟨p, b, rfl⟩ := on y a
    have lt := (of_decide_eq_true lt).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]
    exact val_congr same (.inr ⟨p, b, by rw [Nat.xor_div_two, pow_succ, Nat.div_div_eq_div_mul]; simp⟩)

theorem TL.beside_seen {places : List ℕ} (on : ∀ p ∈ places, p ∈ P) : t.beside shape places = t'.beside shape places := by
  unfold TL.beside TL.levels
  rw [List.range_eq_range']
  split_ifs with f
  · rw [neighbours_seen same _ 0 _ fun x m => by
      obtain ⟨y, a, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 m)
      exact ⟨y, on y a, by simp [lowPlace, f]⟩]
    refine congrArg (· ++ _) (List.flatMap_congr fun x m => ?_)
    obtain ⟨j, a, b⟩ := List.mem_flatMap.1 m
    obtain ⟨y, c, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 a)
    have q : x / 4 = y / 4 := by have := (List.mem_filter.1 b).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    have e : t.leaf x = t'.leaf x := same (.leaf x) (.inr (.inr ⟨f, y, on y c, x, q, rfl⟩))
    simp only [TL.digests, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases l : x < shape.leaves <;> simp [l, e]
  · exact neighbours_seen same _ 0 _ fun x m => ⟨x, on x m, by simp [lowPlace, f]⟩

omit same in
theorem filter_map_congr {β γ : Type} {l : List β} {f g : β → γ} {q : γ → Bool} (h : ∀ b ∈ l, q (f b) = q (g b) ∧ (q (f b) = true → f b = g b)) :
    (l.map f).filter q = (l.map g).filter q := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨x, y⟩ := h b List.mem_cons_self
    simp only [List.map_cons, List.filter_cons, ← x, ih fun c m => h c (List.mem_cons_of_mem _ m)]
    split_ifs with z
    exacts [by rw [y z], rfl]

theorem TL.now_seen (leaf : Leaves) : t.now shape leaf P = t'.now shape leaf P := by
  simp only [TL.now, TL.log, List.filter_append, List.filter_flatMap]
  refine congrArg₂ _ ?_ ?_
  · refine congrArg₂ _ ?_ ?_
    · refine List.flatMap_congr fun p _ => ?_
      rw [filter_leaf, filter_leaf]
      split_ifs with hp
      · have a : t.part p = t'.part p := funext fun k => same (.part p k) (.inr (.inl ⟨p, hp, k, rfl⟩))
        unfold TL.leafEntries
        rw [a, leaf_congr same hp]
      · rfl
    · split_ifs with f
      · refine filter_map_congr fun j _ => ⟨rfl, fun z => ?_⟩
        obtain ⟨p, hp, e⟩ : ∃ p ∈ P, p / 4 = j := @of_decide_eq_true _ (Classical.propDecidable _) z
        have a : ∀ q, q / 4 = j → t.leaf q = t'.leaf q := fun q c => same (.leaf q) (.inr (.inr ⟨f, p, hp, q, c.trans e.symm, rfl⟩))
        have b : t.four j = t'.four j := same (.four j) (.inl ⟨0, j, .inr ⟨p, hp, by simp [lowPlace, f, e]⟩, by simp [src, locOf, f]⟩)
        rw [a _ (by omega), a (4 * j + 1) (by omega), a (4 * j + 2) (by omega), a (4 * j + 3) (by omega), b]
      · rfl
  · refine List.flatMap_congr fun h _ => filter_map_congr fun j m => ⟨rfl, fun z => ?_⟩
    obtain ⟨p, hp, e⟩ : ∃ p ∈ P, lowPlace shape p / 2 ^ (h + 1) = j := @of_decide_eq_true _ (Classical.propDecidable _) z
    have b : t.node (h + 1) j = t'.node (h + 1) j := same (.node (h + 1) j)
      (.inl ⟨h + 1, j, .inr ⟨p, hp, by rw [pow_succ, ← Nat.div_div_eq_div_mul, e]⟩, by simp [src, locOf, of_decide_eq_true (List.mem_filter.1 m).2]⟩)
    rw [val_congr same (.inr ⟨p, hp, by omega⟩), val_congr (j := 2 * j + 1) same (.inr ⟨p, hp, by omega⟩), b]

omit same

/-- The labels of a tree from a function of its addresses; TL.of ω i k is tl fun l => ω (i (l.ad k)). -/
def tl (f : Loc → Digest) : TL := ⟨fun p => f (.leaf p), fun p k => f (.part p k), fun j => f (.four j), fun h j => f (.node h j)⟩
theorem tl_at (f : Loc → Digest) (l : Loc) : (tl f).at l = f l := by cases l <;> rfl

/-- The addresses of a tree's log. -/
def addrs (s : TreeShape) : List Loc := ((tl default).log s default).map (·.1)

theorem log_addrs (t : TL) (s : TreeShape) (leaf : Leaves) : (t.log s leaf).map (·.1) = addrs s := by
  have : ∀ (t : TL) p a b, (t.leafEntries s.rule p a b).map (·.1) = ((tl default).leafEntries s.rule p [] []).map (·.1) := fun t p a b => by
    unfold TL.leafEntries; cases s.rule <;> simp [Function.comp_def]
  simp only [addrs, TL.log, List.map_append, List.map_flatMap, this, nodesAt, List.map_map, Function.comp_def, apply_ite (List.map _), TL.fourEntries]

theorem leaf_mem {p : ℕ} (lt : p < shape.leaves) : .leaf p ∈ addrs shape := by
  simp only [addrs, TL.log, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap, List.mem_range]
  exact .inl (.inl ⟨p, lt, by unfold TL.leafEntries; cases shape.rule <;> simp⟩)

theorem part_mem {p k count : ℕ} (lt : p < shape.leaves) (r : shape.rule = .parts count) (hk : k < count) : .part p k ∈ addrs shape := by
  simp only [addrs, TL.log, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap, List.mem_range]
  exact .inl (.inl ⟨p, lt, by simp [TL.leafEntries, r, hk]⟩)

theorem src_mem : ∀ h j, h ≤ Nat.clog 2 (lowWidth shape) → j < width (lowWidth shape) h → locOf shape (src (lowWidth shape) h j) ∈ addrs shape
  | 0, j, _, lt => by
    simp only [src, locOf]
    split_ifs with f
    · simp only [addrs, TL.log, List.map_append, List.mem_append, if_pos f, TL.fourEntries, List.map_map, List.mem_map, List.mem_range]
      exact .inl (.inr ⟨j, by simpa [width, lowWidth, f] using lt, rfl⟩)
    · exact leaf_mem (by simpa [width, lowWidth, f] using lt)
  | h + 1, j, le, lt => by
    unfold src
    split_ifs with r
    · simp only [addrs, TL.log, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap, List.mem_range, nodesAt, List.map_map, List.mem_map, List.mem_filter]
      exact .inr ⟨h, le, j, ⟨lt, decide_eq_true r⟩, rfl⟩
    · exact src_mem h _ (by omega) (by rw [width] at lt; omega)

/-- The two addresses whose labels begin the input at an address. -/
def firstTwo (shape : TreeShape) : Loc → Loc × Loc
  | .leaf p | .part p _ => (.part p 0, .part p 1)
  | .four j => (.leaf (4 * j), .leaf (4 * j + 1))
  | .node h j => (locOf shape (src (lowWidth shape) (h - 1) (2 * j)), locOf shape (src (lowWidth shape) (h - 1) (2 * j + 1)))

/-- The entry is made of labels: its input begins with those at firstTwo, which differ and which nothing shown reads. -/
structure DarkAt (t : TL) (shape : TreeShape) (P : Finset ℕ) (e : Entry Loc) : Prop where
  ne : (firstTwo shape e.1).1 ≠ (firstTwo shape e.1).2
  fst : ¬ Seen shape P (firstTwo shape e.1).1
  snd : ¬ Seen shape P (firstTwo shape e.1).2
  mem : (firstTwo shape e.1).1 ∈ addrs shape ∧ (firstTwo shape e.1).2 ∈ addrs shape
  starts : ∃ rest, e.2.1 = bits (digestBytes (t.at (firstTwo shape e.1).1) ++ digestBytes (t.at (firstTwo shape e.1).2) ++ rest)

theorem dark_node {h j : ℕ} (lt : h < Nat.clog 2 (lowWidth shape)) (real : 2 * j + 1 < width (lowWidth shape) h) (shut : ¬ (Loc.node (h + 1) j).Shown shape P)
    {i : ℕ} (hi : i / 2 = j) : ¬ Seen shape P (locOf shape (src (lowWidth shape) h i)) := by
  rintro (⟨h', j', lit, e⟩ | ⟨p, -, k, e⟩ | ⟨f, p, -, q, -, e⟩)
  · obtain ⟨le, d⟩ := src_under (hi ▸ real) (locOf_inj shape e).symm
    obtain rfl | ⟨p, hp, c⟩ := lit
    · omega
    · refine shut ⟨p, hp, ?_⟩
      rw [← hi, ← d, Nat.div_div_eq_div_mul, ← pow_succ, show h + 1 = h' + 1 + (h - h') by omega, pow_add, ← Nat.div_div_eq_div_mul, c, Nat.div_div_eq_div_mul, ← pow_succ']
  all_goals
    generalize src _ h i = s at e
    obtain ⟨_ | _, _⟩ := s <;> simp [locOf, *] at e
    try split_ifs at e

/-- **A shut entry** is a shut leaf's salted input, its content or a part of it, or made of labels that nothing shown reads. -/
theorem TL.shut_cases (t : TL) {leaf : Leaves} (parts : ∀ count, shape.rule = .parts count → 2 ≤ count) {e : Entry Loc} (he : e ∈ t.shut shape leaf P) :
    DarkAt t shape P e ∨ ∃ p < shape.leaves, p ∉ P ∧
      ((∃ tree padded, shape.rule = .salted tree padded ∧ e.2.1 = bits (saltedInput tree padded p (leaf p).1 (leaf p).2)) ∨ (shape.rule = .whole ∧ e.2.1 = bits (leaf p).2) ∨
        ∃ count, ∃ k < count, shape.rule = .parts count ∧ let part := ((leaf p).2.drop ((leaf p).2.length / count * k)).take ((leaf p).2.length / count)
          e.2.1 = bits (if part.length = 128 then part else tagged 16 part)) := by
  have loc : ∀ s p k, locOf shape s ≠ .part p k := fun s p k e => by obtain ⟨_ | _, _⟩ := s <;> simp only [locOf] at e <;> first | cases e | split_ifs at e
  rcases t.mem_shut shape leaf P he with ⟨p, lt, hp, m⟩ | ⟨f, m, shut⟩ | ⟨h, lt, m, shut⟩
  · cases r : shape.rule with
    | salted tree padded => rw [r] at m; exact .inr ⟨p, lt, hp, .inl ⟨tree, padded, rfl, by rw [List.mem_singleton.1 m]; rfl⟩⟩
    | whole => rw [r] at m; exact .inr ⟨p, lt, hp, .inr (.inl ⟨rfl, by rw [List.mem_singleton.1 m]⟩)⟩
    | parts count =>
      rw [r] at m
      rcases List.mem_append.1 m with m | m
      · obtain ⟨k, a, rfl⟩ := List.mem_map.1 m
        exact .inr ⟨p, lt, hp, .inr (.inr ⟨count, k, List.mem_range.1 a, rfl, rfl⟩)⟩
      · have no : ∀ k, ¬ Seen shape P (.part p k) := by
          rintro k (⟨_, _, -, e⟩ | ⟨_, a, _, e⟩ | ⟨-, _, -, _, -, e⟩)
          exacts [loc _ _ _ e.symm, by cases e; exact hp a, by cases e]
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (parts count r)
        rw [List.mem_singleton.1 m]
        refine .inl ⟨by simp [firstTwo], no 0, no 1, ⟨part_mem lt r (by omega), part_mem lt r (by omega)⟩, ?_⟩
        simp only [List.range_succ_eq_map, List.map_cons, List.flatten_cons, firstTwo, TL.at, tagged]
        split_ifs <;> exact ⟨_, by simp only [List.append_assoc]; rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    have hj := List.mem_range.1 hj
    have no : ∀ q, q / 4 = j → ¬ Seen shape P (.leaf q) := by
      rintro q c (⟨_, _, -, e⟩ | ⟨_, -, _, e⟩ | ⟨-, p, a, _, b, e⟩)
      · generalize src _ _ _ = s at e; obtain ⟨_ | _, _⟩ := s <;> simp [locOf, f] at e
      · cases e
      · cases e; exact shut ⟨p, a, b.symm.trans c⟩
    exact .inl ⟨by simp [firstTwo], no _ (by omega), no _ (by omega), ⟨leaf_mem (by omega), leaf_mem (by omega)⟩, _, by simp only [List.append_assoc]; rfl⟩
  · obtain ⟨j, a, rfl⟩ := List.mem_map.1 m
    have real := of_decide_eq_true (List.mem_filter.1 a).2
    refine .inl ⟨fun e => ?_, dark_node lt real shut (by omega), dark_node lt real shut (by omega), ⟨src_mem h _ lt.le (by omega), src_mem h _ lt.le real⟩, [], by simp only [TL.valAt_eq, List.append_nil]; rfl⟩
    have := (src_under (i := 2 * j + 1) (by rwa [show (2 * j + 1) / 2 = j by omega]) (locOf_inj shape e)).2
    simp at this

end HashCore.Hide.Twin2
