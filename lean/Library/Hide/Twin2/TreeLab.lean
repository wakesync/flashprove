-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/TreeLab.lean: one tree at given labels. labRun of the compiler's build is explicit: result (root, what an opening appends) and log, as
functions of the shape, the leaves and the tree's labels. Entries are marked shown (a leaf that is opened, its parts, the nodes above an
opened leaf) or shut; the shown ones read the leaves at the opened places alone.
-/
import Hide.Twin2.RunAddr

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

variable {A Name α β γ : Type}

/-! ## labRun of programs -/

theorem labRun_bind (ω : A → Digest) (k : α → Addr A β) : ∀ p : Addr A α,
    labRun ω (p >>= k) = ((labRun ω (k (labRun ω p).1)).1, (labRun ω p).2 ++ (labRun ω (k (labRun ω p).1)).2)
  | .done r => rfl
  | .query a x next => by
    have h := labRun_bind ω k (next (ω a))
    simp only [Addr.bind_eq] at h
    simp only [Addr.bind_eq, Addr.bind, labRun, cons, h, List.cons_append]

theorem labRun_pure (ω : A → Digest) (r : α) : labRun ω (pure r : Addr A α) = (r, []) := rfl

theorem labRun_ask (ω : A → Digest) (a : A) (x : Bytes) : labRun ω (ask a x) = (digestBytes (ω a), [(a, bits x, ω a)]) := rfl

theorem labRun_mapM (ω : A → Digest) (f : β → Addr A α) : ∀ l : List β,
    labRun ω (l.mapM f) = (l.map fun b => (labRun ω (f b)).1, l.flatMap fun b => (labRun ω (f b)).2)
  | [] => rfl
  | b :: l => by
    simp only [List.mapM_cons, labRun_bind, labRun_pure, labRun_mapM ω f l, List.map_cons, List.flatMap_cons, List.append_nil]

/-! ## The labels of one tree -/

structure TL where
  leaf : ℕ → Digest
  part : ℕ → ℕ → Digest
  four : ℕ → Digest
  node : ℕ → ℕ → Digest

def TL.of (ω : A → Digest) (i : Ad → A) (tree : ℕ) : TL :=
  ⟨fun p => ω (i (.leaf tree p)), fun p k => ω (i (.part tree p k)), fun j => ω (i (.four tree j)), fun h j => ω (i (.node tree h j))⟩

/-- An entry without its tree: a local address, an input, an answer. -/
inductive Loc
  | leaf (place : ℕ) | part (place index : ℕ) | four (index : ℕ) | node (height index : ℕ)
  deriving DecidableEq

def Loc.ad (tree : ℕ) : Loc → Ad
  | .leaf p => .leaf tree p
  | .part p k => .part tree p k
  | .four j => .four tree j
  | .node h j => .node tree h j

/-- Nodes of a level, from w at the lowest. -/
def width (w : ℕ) : ℕ → ℕ
  | 0 => w
  | h + 1 => (width w h + 1) / 2

/-- The value at height h, place j: a node's label, or what moved up. -/
def valAt (low : ℕ → Bytes) (node : ℕ → ℕ → Digest) (w : ℕ) : ℕ → ℕ → Bytes
  | 0, j => low j
  | h + 1, j => if 2 * j + 1 < width w h then digestBytes (node (h + 1) j) else valAt low node w h (2 * j)

def levelAt (low : ℕ → Bytes) (node : ℕ → ℕ → Digest) (w h : ℕ) : List Bytes := (List.range (width w h)).map (valAt low node w h)

/-- The entries of height h + 1. -/
def nodesAt (low : ℕ → Bytes) (node : ℕ → ℕ → Digest) (w h : ℕ) : List (Entry Loc) :=
  ((List.range (width w (h + 1))).filter fun j => 2 * j + 1 < width w h).map fun j =>
    (.node (h + 1) j, bits (valAt low node w h (2 * j) ++ valAt low node w h (2 * j + 1)), node (h + 1) j)

def lift (i : Ad → A) (tree : ℕ) (l : List (Entry Loc)) : List (Entry A) := l.map fun e => (i (e.1.ad tree), e.2)

theorem labRun_levelA (ω : A → Digest) (i : Ad → A) (tree height : ℕ) (v : ℕ → Bytes) : ∀ (n k : ℕ),
    labRun ω (levelA i tree height k ((List.range' (2 * k) n).map v)) =
      ((List.range' k ((n + 1) / 2)).map fun j => if 2 * j + 1 < 2 * k + n then digestBytes (ω (i (.node tree height j))) else v (2 * j),
        ((List.range' k ((n + 1) / 2)).filter fun j => 2 * j + 1 < 2 * k + n).map fun j =>
          (i (.node tree height j), bits (v (2 * j) ++ v (2 * j + 1)), ω (i (.node tree height j))))
  | 0, k => by simp [levelA, labRun_pure]
  | 1, k => by simp [levelA, labRun_pure, List.range'_succ]
  | n + 2, k => by
    have e : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    have ih := labRun_levelA ω i tree height v n (k + 1)
    have s : 2 * (k + 1) + n = 2 * k + (n + 2) := by omega
    have r2 : List.range' (2 * k) (n + 2) = 2 * k :: (2 * k + 1) :: List.range' (2 * (k + 1)) n := by
      rw [List.range'_succ, List.range'_succ]; rfl
    have h0 : 2 * k + 1 < 2 * k + (n + 2) := by omega
    rw [r2, e, List.range'_succ]
    simp only [List.map_cons, levelA, labRun_bind, labRun_ask, labRun_pure, ih, s, List.filter_cons, h0, decide_true, if_true,
      List.append_nil, List.singleton_append]

/-- **One level.** -/
theorem labRun_level (ω : A → Digest) (i : Ad → A) (tree : ℕ) (low : ℕ → Bytes) (w h : ℕ) :
    labRun ω (levelA i tree (h + 1) 0 (levelAt low (TL.of ω i tree).node w h)) =
      (levelAt low (TL.of ω i tree).node w (h + 1), lift i tree (nodesAt low (TL.of ω i tree).node w h)) := by
  have := labRun_levelA ω i tree (h + 1) (valAt low (TL.of ω i tree).node w h) (width w h) 0
  rw [Nat.mul_zero] at this
  rw [levelAt, List.range_eq_range', this]
  simp only [Nat.zero_add, levelAt, nodesAt, lift, List.range_eq_range', width, List.map_map]
  refine Prod.ext ?_ ?_
  · exact List.map_congr_left fun j _ => by simp only [valAt]; rfl
  · exact List.map_congr_left fun j _ => rfl

/-- **All levels.** -/
theorem labRun_levels (ω : A → Digest) (i : Ad → A) (tree : ℕ) (low : ℕ → Bytes) (w : ℕ) : ∀ H h : ℕ,
    labRun ω (levelsA i tree (h + 1) H (levelAt low (TL.of ω i tree).node w h)) =
      ((List.range' h (H + 1)).map (levelAt low (TL.of ω i tree).node w),
        (List.range' h H).flatMap fun k => lift i tree (nodesAt low (TL.of ω i tree).node w k))
  | 0, h => by simp [levelsA, labRun_pure]
  | H + 1, h => by
    simp only [levelsA, labRun_bind, labRun_level, labRun_pure, labRun_levels ω i tree low w H (h + 1), List.append_nil]
    simp [List.range'_succ]

/-! ## The build -/

def TL.digests (t : TL) (shape : TreeShape) : List Bytes := (List.range shape.leaves).map fun p => digestBytes (t.leaf p)
def TL.low (t : TL) (shape : TreeShape) (j : ℕ) : Bytes := digestBytes (if shape.InFours then t.four j else t.leaf j)
def lowWidth (shape : TreeShape) : ℕ := if shape.InFours then shape.leaves / 4 else shape.leaves
def TL.levels (t : TL) (shape : TreeShape) : List (List Bytes) :=
  (List.range (Nat.clog 2 (lowWidth shape) + 1)).map (levelAt (t.low shape) t.node (lowWidth shape))
def TL.root (t : TL) (shape : TreeShape) : Bytes := top (t.levels shape)
/-- What an opening appends to the contents. -/
def TL.beside (t : TL) (shape : TreeShape) (places : List ℕ) : Bytes :=
  if shape.InFours then (besideInFours places).flatMap ((t.digests shape).getD · (littleEndian 32 0)) ++ neighbours (t.levels shape) (foursAbove places)
  else neighbours (t.levels shape) places
def contents (shape : TreeShape) (leaf : Leaves) (places : List ℕ) : Bytes :=
  places.flatMap fun place => (leaf place).1.take shape.rule.saltLength ++ (leaf place).2

/-- The entries of one leaf. -/
def TL.leafEntries (t : TL) (rule : LeafRule) (place : ℕ) (salt content : Bytes) : List (Entry Loc) :=
  match rule with
  | .salted number padded =>
    let padding := if padded then List.replicate ((64 - content.length % 64) % 64) 0 else []
    [(.leaf place, bits (tagged 1 (content ++ padding ++ salt ++ littleEndian 4 place ++ littleEndian 2 (leafMark number place))), t.leaf place)]
  | .whole => [(.leaf place, bits content, t.leaf place)]
  | .parts count =>
    let length := content.length / count
    let digests := (List.range count).map fun k => digestBytes (t.part place k)
    ((List.range count).map fun k =>
      let part := (content.drop (length * k)).take length
      (.part place k, bits (if part.length = 128 then part else tagged 16 part), t.part place k)) ++
    [(.leaf place, bits (if count = 8 then digests.flatten else tagged 18 digests.flatten), t.leaf place)]

theorem labRun_leafA (ω : A → Digest) (i : Ad → A) (tree place : ℕ) (rule : LeafRule) (salt content : Bytes) :
    labRun ω (leafA i tree place rule salt content) =
      (digestBytes ((TL.of ω i tree).leaf place), lift i tree ((TL.of ω i tree).leafEntries rule place salt content)) := by
  cases rule with
  | salted number padded => rfl
  | whole => rfl
  | parts count =>
    simp only [leafA, labRun_bind, labRun_ask, labRun_mapM, TL.leafEntries, lift, List.map_append, List.map_map, List.map_cons, List.map_nil]
    refine Prod.ext rfl ?_
    simp only [List.flatMap_singleton', ← List.map_eq_flatMap]
    rfl

def TL.fourEntries (t : TL) (n : ℕ) : List (Entry Loc) :=
  (List.range n).map fun j => (.four j,
    bits (digestBytes (t.leaf (4 * j)) ++ digestBytes (t.leaf (4 * j + 1)) ++ digestBytes (t.leaf (4 * j + 2)) ++ digestBytes (t.leaf (4 * j + 3))), t.four j)

/-- The log of a build. -/
def TL.log (t : TL) (shape : TreeShape) (leaf : Leaves) : List (Entry Loc) :=
  ((List.range shape.leaves).flatMap fun p => t.leafEntries shape.rule p (leaf p).1 (leaf p).2) ++
    (if shape.InFours then t.fourEntries (shape.leaves / 4) else []) ++
    (List.range (Nat.clog 2 (lowWidth shape))).flatMap fun h => nodesAt (t.low shape) t.node (lowWidth shape) h

theorem labRun_foursA (ω : A → Digest) (i : Ad → A) (tree : ℕ) (v : ℕ → Bytes) : ∀ n k : ℕ,
    labRun ω (foursA i tree k ((List.range' (4 * k) (4 * n)).map v)) =
      ((List.range' k n).map fun j => digestBytes (ω (i (.four tree j))),
        (List.range' k n).map fun j => (i (.four tree j), bits (v (4 * j) ++ v (4 * j + 1) ++ v (4 * j + 2) ++ v (4 * j + 3)), ω (i (.four tree j))))
  | 0, k => by simp [foursA, labRun_pure]
  | n + 1, k => by
    have r4 : List.range' (4 * k) (4 * (n + 1)) = 4 * k :: (4 * k + 1) :: (4 * k + 2) :: (4 * k + 3) :: List.range' (4 * (k + 1)) (4 * n) := by
      rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega, List.range'_succ, List.range'_succ, List.range'_succ, List.range'_succ]; rfl
    rw [r4, List.range'_succ]
    simp only [List.map_cons, foursA, labRun_bind, labRun_ask, labRun_pure, labRun_foursA ω i tree v n (k + 1), List.append_nil,
      List.singleton_append]

/-- **The build at given labels.** -/
theorem labRun_build (ω : A → Digest) (i : Ad → A) (tree : ℕ) (shape : TreeShape) (leaf : Leaves) :
    labRun ω (buildA i tree shape leaf) =
      (⟨(TL.of ω i tree).root shape, fun places => contents shape leaf places ++ (TL.of ω i tree).beside shape places⟩,
        lift i tree ((TL.of ω i tree).log shape leaf)) := by
  have hd : ∀ (f : ℕ → ℕ), (List.range shape.leaves).map (fun p => (labRun ω (leafA i tree p shape.rule (leaf p).1 (leaf p).2)).1) =
      (TL.of ω i tree).digests shape := fun _ => List.map_congr_left fun p _ => by rw [labRun_leafA]
  have hl : (List.range shape.leaves).flatMap (fun p => (labRun ω (leafA i tree p shape.rule (leaf p).1 (leaf p).2)).2) =
      lift i tree ((List.range shape.leaves).flatMap fun p => (TL.of ω i tree).leafEntries shape.rule p (leaf p).1 (leaf p).2) := by
    simp only [labRun_leafA, lift, List.map_flatMap]
  have hn : ∀ l : List (List (Entry Loc)), lift i tree (l.flatMap id) = l.flatMap fun e => lift i tree e := fun l => by
    simp only [lift, List.map_flatMap, id]
  simp only [buildA, labRun_bind, labRun_mapM, hd id, hl]
  by_cases hf : shape.InFours
  · obtain ⟨-, ⟨n, hn4⟩, hpos⟩ := id hf
    have h4 : shape.leaves / 4 = n := by omega
    have hw : lowWidth shape = n := by rw [lowWidth, if_pos hf, h4]
    have low : ∀ j, (TL.of ω i tree).low shape j = digestBytes ((TL.of ω i tree).four j) := fun j => by rw [TL.low, if_pos hf]
    have f := labRun_foursA ω i tree (fun p => digestBytes ((TL.of ω i tree).leaf p)) n 0
    rw [Nat.mul_zero, ← List.range_eq_range', ← List.range_eq_range'] at f
    have f0 : (TL.of ω i tree).digests shape = (List.range (4 * n)).map fun p => digestBytes ((TL.of ω i tree).leaf p) := by
      rw [TL.digests, hn4]
    have lv : (List.range n).map (fun j => digestBytes (ω (i (.four tree j)))) = levelAt ((TL.of ω i tree).low shape) (TL.of ω i tree).node n 0 :=
      List.map_congr_left fun j _ => (low j).symm
    have L := labRun_levels ω i tree ((TL.of ω i tree).low shape) n (Nat.clog 2 n) 0
    simp only [if_pos hf, labRun_bind, labRun_pure, f0, f, lv]
    rw [show (levelAt ((TL.of ω i tree).low shape) (TL.of ω i tree).node n 0).length = n by simp [levelAt, width], L]
    simp only [← List.range_eq_range', List.append_nil]
    refine Prod.ext ?_ ?_
    · simp only [TL.root, TL.levels, TL.beside, if_pos hf, hw, contents, f0]
    · simp only [TL.log, if_pos hf, h4, hw, lift, List.map_append, List.map_flatMap, TL.fourEntries, List.map_map, List.append_assoc]
      rfl
  · have hw : lowWidth shape = shape.leaves := by rw [lowWidth, if_neg hf]
    have lv : (TL.of ω i tree).digests shape = levelAt ((TL.of ω i tree).low shape) (TL.of ω i tree).node shape.leaves 0 :=
      List.map_congr_left fun j _ => by simp only [valAt, TL.low, if_neg hf]
    have L := labRun_levels ω i tree ((TL.of ω i tree).low shape) shape.leaves (Nat.clog 2 shape.leaves) 0
    simp only [if_neg hf, labRun_bind, labRun_pure, lv]
    rw [show (levelAt ((TL.of ω i tree).low shape) (TL.of ω i tree).node shape.leaves 0).length = shape.leaves by simp [levelAt, width], L]
    simp only [← List.range_eq_range', List.append_nil]
    refine Prod.ext ?_ ?_
    · simp only [TL.root, TL.levels, TL.beside, if_neg hf, hw, contents]
    · simp only [TL.log, if_neg hf, hw, lift, List.map_append, List.map_flatMap, List.append_nil]

/-! ## Shown and shut -/

/-- The place at height 0 over a leaf. -/
def lowPlace (shape : TreeShape) (p : ℕ) : ℕ := if shape.InFours then p / 4 else p

/-- Shown with the leaves at P: these leaves, their parts, and the nodes above them. -/
def Loc.Shown (shape : TreeShape) (P : Finset ℕ) : Loc → Prop
  | .leaf p => p ∈ P
  | .part p _ => p ∈ P
  | .four j => ∃ p ∈ P, p / 4 = j
  | .node h j => ∃ p ∈ P, lowPlace shape p / 2 ^ h = j

def TL.now (t : TL) (shape : TreeShape) (leaf : Leaves) (P : Finset ℕ) : List (Entry Loc) :=
  (t.log shape leaf).filter fun e => e.1.Shown shape P
def TL.shut (t : TL) (shape : TreeShape) (leaf : Leaves) (P : Finset ℕ) : List (Entry Loc) :=
  (t.log shape leaf).filter fun e => ¬ e.1.Shown shape P

/-- A leaf's entries are at the leaf. -/
theorem TL.leafEntries_place (t : TL) (rule : LeafRule) (p : ℕ) (salt content : Bytes) :
    ∀ e ∈ t.leafEntries rule p salt content, e.1 = .leaf p ∨ ∃ k, e.1 = .part p k := by
  intro e he
  cases rule with
  | salted number padded => exact .inl (by rw [List.mem_singleton.1 he])
  | whole => exact .inl (by rw [List.mem_singleton.1 he])
  | parts count =>
    rcases List.mem_append.1 he with he | he
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
      exact .inr ⟨k, rfl⟩
    · exact .inl (by rw [List.mem_singleton.1 he])

theorem filter_leaf (shape : TreeShape) (P : Finset ℕ) (t : TL) (p : ℕ) (salt content : Bytes) :
    (t.leafEntries shape.rule p salt content).filter (fun e => e.1.Shown shape P) =
      if p ∈ P then t.leafEntries shape.rule p salt content else [] := by
  have h := t.leafEntries_place shape.rule p salt content
  split_ifs with hp
  · refine List.filter_eq_self.2 fun e he => ?_
    rcases h e he with q | ⟨k, q⟩ <;> rw [q] <;> exact decide_eq_true hp
  · refine List.filter_eq_nil_iff.2 fun e he => ?_
    rcases h e he with q | ⟨k, q⟩ <;> rw [q] <;> simpa [Loc.Shown] using hp

/-- **The shown entries read the leaves at the opened places alone.** -/
theorem TL.now_congr (t : TL) (shape : TreeShape) {leaf leaf' : Leaves} {P : Finset ℕ} (h : ∀ p ∈ P, leaf p = leaf' p) :
    t.now shape leaf P = t.now shape leaf' P := by
  simp only [TL.now, TL.log, List.filter_append, List.filter_flatMap]
  congr 2
  refine List.flatMap_congr fun p _ => ?_
  rw [filter_leaf, filter_leaf]
  split_ifs with hp
  · rw [h p hp]
  · rfl

/-- What an opening shows reads the leaves at its places alone. -/
theorem contents_congr (shape : TreeShape) {leaf leaf' : Leaves} {places : List ℕ} (h : ∀ p ∈ places, leaf p = leaf' p) :
    contents shape leaf places = contents shape leaf' places :=
  List.flatMap_congr fun p hp => by rw [h p hp]

/-- An entry of the shut side that isn't a node of labels is a shut leaf's. -/
theorem TL.mem_shut (t : TL) (shape : TreeShape) (leaf : Leaves) (P : Finset ℕ) {e : Entry Loc} (he : e ∈ t.shut shape leaf P) :
    (∃ p < shape.leaves, p ∉ P ∧ e ∈ t.leafEntries shape.rule p (leaf p).1 (leaf p).2) ∨
      (shape.InFours ∧ e ∈ t.fourEntries (shape.leaves / 4) ∧ ¬ e.1.Shown shape P) ∨
      ∃ h < Nat.clog 2 (lowWidth shape), e ∈ nodesAt (t.low shape) t.node (lowWidth shape) h ∧ ¬ e.1.Shown shape P := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  have h2 : ¬ e.1.Shown shape P := by simpa using h2
  rcases List.mem_append.1 h1 with h1 | h1
  · rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 h1
      refine .inl ⟨p, List.mem_range.1 hp, fun hP => h2 ?_, hm⟩
      rcases t.leafEntries_place shape.rule p _ _ e hm with q | ⟨k, q⟩ <;> rw [q] <;> exact hP
    · by_cases hf : shape.InFours
      · rw [if_pos hf] at h1; exact .inr (.inl ⟨hf, h1, h2⟩)
      · rw [if_neg hf] at h1; cases h1
  · obtain ⟨h, hh, hm⟩ := List.mem_flatMap.1 h1
    exact .inr (.inr ⟨h, List.mem_range.1 hh, hm, h2⟩)

end HashCore.Hide.Twin2
