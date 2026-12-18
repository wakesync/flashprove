-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Joints.lean: the inputs of one tree, split in two: fixed ones (salted leaves, whole leaves, parts), functions of the leaves, and joints
(the digests of a leaf's parts, a node over four leaves, a node), which hold two labels of the tree at least.
- tree_split: the log of a build is its fixed entries and its joints, in some order.
- first_two: equal joint inputs hold equal first two labels.
- src_disjoint: different joints of one tree take their first two labels at different addresses.
No probability.
-/
import Hide.Twin2.TreeLab
import Hide.Twin2.Sources
import Hide.Twin2.Tags

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

variable {A : Type}

theorem digest_inj {d d' : Digest} (e : digestBytes d = digestBytes d') : d = d' := by
  have := HashCore.le_inj (k := 32) (by simpa using Nat.ofBits_lt_two_pow d) (by simpa using Nat.ofBits_lt_two_pow d') e
  funext j; rw [← Nat.testBit_ofBits_lt d j j.2, this, Nat.testBit_ofBits_lt d' j j.2]

/-! ## Where a level's value stands -/

def TL.get (t : TL) : Loc → Digest
  | .leaf p => t.leaf p
  | .part p k => t.part p k
  | .four j => t.four j
  | .node h j => t.node h j

def lowLoc (shape : TreeShape) (j : ℕ) : Loc := if shape.InFours then .four j else .leaf j

/-- The address of the value at height h, place j: a node's, or that of what moved up. -/
def below (low : ℕ → Loc) (w : ℕ) : ℕ → ℕ → Loc
  | 0, j => low j
  | h + 1, j => if 2 * j + 1 < width w h then .node (h + 1) j else below low w h (2 * j)

theorem val_below (t : TL) (shape : TreeShape) (w : ℕ) : ∀ h j, valAt (t.low shape) t.node w h j = digestBytes (t.get (below (lowLoc shape) w h j))
  | 0, j => by simp only [valAt, below, TL.low, lowLoc]; split_ifs <;> rfl
  | h + 1, j => by
    simp only [valAt, below]
    split_ifs
    · rfl
    · exact val_below t shape w h (2 * j)

/-- What moved up from height a stood alone at each height between. -/
theorem below_spec (low : ℕ → Loc) (w : ℕ) : ∀ h j, ∃ a ≤ h, below low w h j = (if a = 0 then low (j * 2 ^ (h - a)) else .node a (j * 2 ^ (h - a))) ∧
    ∀ m, a ≤ m → m < h → width w m ≤ j * 2 ^ (h - m) + 1
  | 0, j => ⟨0, le_rfl, by simp [below], fun m _ h => absurd h (Nat.not_lt_zero _)⟩
  | h + 1, j => by
    by_cases c : 2 * j + 1 < width w h
    · exact ⟨h + 1, le_rfl, by simp [below, c], fun m k l => by omega⟩
    · obtain ⟨a, le, e, f⟩ := below_spec low w h (2 * j)
      have p : ∀ m ≤ h, 2 * j * 2 ^ (h - m) = j * 2 ^ (h + 1 - m) := fun m hm => by
        rw [show h + 1 - m = h - m + 1 by omega, pow_succ]; ring
      refine ⟨a, by omega, by rw [below, if_neg c, e, p a le], fun m k l => ?_⟩
      rcases Nat.lt_or_ge m h with l' | l'
      · rw [← p m l'.le]; exact f m k l'
      · obtain rfl : m = h := by omega
        rw [show m + 1 - m = 1 by omega, pow_one]; omega

/-- The value at height h, place j has a neighbour, so it enters a node. -/
def Paired (w h j : ℕ) : Prop := 2 * (j / 2) + 1 < width w h

/-- **Each label enters one node, at one side.** -/
theorem below_inj {low : ℕ → Loc} (inj : Function.Injective low) (off : ∀ j h k, low j ≠ .node h k) {w h j h' j' : ℕ} (p : Paired w h j) (p' : Paired w h' j')
    (e : below low w h j = below low w h' j') : h = h' ∧ j = j' := by
  obtain ⟨a, le, ea, f⟩ := below_spec low w h j
  obtain ⟨a', le', ea', f'⟩ := below_spec low w h' j'
  have key : a = a' ∧ j * 2 ^ (h - a) = j' * 2 ^ (h' - a') := by
    rw [ea, ea'] at e
    by_cases z : a = 0 <;> by_cases z' : a' = 0
    · rw [if_pos z, if_pos z'] at e; exact ⟨z.trans z'.symm, inj e⟩
    · rw [if_pos z, if_neg z'] at e; exact absurd e (off _ _ _)
    · rw [if_neg z, if_pos z'] at e; exact absurd e.symm (off _ _ _)
    · rw [if_neg z, if_neg z'] at e; exact ⟨(Loc.node.inj e).1, (Loc.node.inj e).2⟩
  obtain ⟨rfl, k⟩ := key
  have up : ∀ {h j h' j' : ℕ}, a ≤ h → h < h' → j * 2 ^ (h - a) = j' * 2 ^ (h' - a) → Paired w h j → (∀ m, a ≤ m → m < h' → width w m ≤ j' * 2 ^ (h' - m) + 1) → False := by
    intro h j h' j' la lt k p f
    have e : j = j' * 2 ^ (h' - h) := by
      have : 2 ^ (h' - a) = 2 ^ (h' - h) * 2 ^ (h - a) := by rw [← pow_add]; congr 1; omega
      rw [this, ← mul_assoc] at k
      exact Nat.eq_of_mul_eq_mul_right (by positivity) k
    have ev : j = 2 * (j' * 2 ^ (h' - h - 1)) := by
      rw [e]
      obtain ⟨d, hd⟩ : ∃ d, h' - h = d + 1 := ⟨h' - h - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel, pow_succ]; ring
    have q := f h la lt
    rw [← e] at q
    unfold Paired at p
    omega
  rcases Nat.lt_trichotomy h h' with l | l | l
  · exact (up le l k p f').elim
  · subst l
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) k⟩
  · exact (up le' l k.symm p' f).elim

/-! ## Joints -/

inductive Joint
  | digests (place : ℕ) | four (index : ℕ) | node (height index : ℕ)
  deriving DecidableEq

variable (shape : TreeShape)

def Joint.loc : Joint → Loc
  | .digests p => .leaf p
  | .four j => .four j
  | .node h j => .node (h + 1) j

/-- The first two labels of a joint. -/
def Joint.src : Joint → Loc × Loc
  | .digests p => (.part p 0, .part p 1)
  | .four j => (.leaf (4 * j), .leaf (4 * j + 1))
  | .node h j => (below (lowLoc shape) (lowWidth shape) h (2 * j), below (lowLoc shape) (lowWidth shape) h (2 * j + 1))

/-- What a joint holds, and whether it stands behind a tag. -/
def Joint.labels (t : TL) : Joint → List Bytes
  | .digests p => (List.range (match shape.rule with | .parts count => count | _ => 0)).map fun k => digestBytes (t.part p k)
  | .four j => [digestBytes (t.leaf (4 * j)), digestBytes (t.leaf (4 * j + 1)), digestBytes (t.leaf (4 * j + 2)), digestBytes (t.leaf (4 * j + 3))]
  | .node h j => [digestBytes (t.get (below (lowLoc shape) (lowWidth shape) h (2 * j))), digestBytes (t.get (below (lowLoc shape) (lowWidth shape) h (2 * j + 1)))]

def Joint.tag : Joint → Prop
  | .digests _ => ∀ count, shape.rule = .parts count → count ≠ 8
  | _ => False

def Joint.input (t : TL) (x : Joint) : BitString :=
  bits (if x.tag shape then tagged 18 (x.labels shape t).flatten else (x.labels shape t).flatten)

def joints : List Joint :=
  (match shape.rule with | .parts _ => (List.range shape.leaves).map .digests | _ => []) ++
  (if shape.InFours then (List.range (shape.leaves / 4)).map .four else []) ++
  (List.range (Nat.clog 2 (lowWidth shape))).flatMap fun h =>
    ((List.range (width (lowWidth shape) (h + 1))).filter fun j => 2 * j + 1 < width (lowWidth shape) h).map (.node h)

/-- The inputs that are functions of the leaves. -/
def fixedAt (leaf : Leaves) (p : ℕ) : List (Loc × BitString) :=
  match shape.rule with
  | .salted number padded => [(.leaf p, bits (saltedInput number padded p (leaf p).1 (leaf p).2))]
  | .whole => [(.leaf p, bits (leaf p).2)]
  | .parts count => (List.range count).map fun k =>
      let part := ((leaf p).2.drop ((leaf p).2.length / count * k)).take ((leaf p).2.length / count)
      (.part p k, bits (if part.length = 128 then part else tagged 16 part))

def fixed (leaf : Leaves) : List (Loc × BitString) := (List.range shape.leaves).flatMap (fixedAt shape leaf)

theorem flatMap_append_perm' {β γ : Type} (f g : β → List γ) : ∀ l : List β, (l.flatMap fun b => f b ++ g b).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | b :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine ((flatMap_append_perm' f g l).append_left _ |>.append_left _).trans ((List.Perm.append_left _ ?_))
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **The log is the fixed entries and the joints.** -/
theorem tree_split (t : TL) (leaf : Leaves) : (t.log shape leaf).Perm
    ((fixed shape leaf).map (fun e => (e.1, e.2, t.get e.1)) ++ (joints shape).map fun x => (x.loc, x.input shape t, t.get x.loc)) := by
  have nodes : ((List.range (Nat.clog 2 (lowWidth shape))).flatMap fun h => nodesAt (t.low shape) t.node (lowWidth shape) h) =
      ((List.range (Nat.clog 2 (lowWidth shape))).flatMap fun h =>
        ((List.range (width (lowWidth shape) (h + 1))).filter fun j => 2 * j + 1 < width (lowWidth shape) h).map (Joint.node h)).map
        fun x => (x.loc, x.input shape t, t.get x.loc) := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun h _ => ?_
    rw [nodesAt, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [Joint.loc, Joint.input, Joint.tag, Joint.labels, val_below, TL.get]
  have fours : (if shape.InFours then t.fourEntries (shape.leaves / 4) else []) =
      (if shape.InFours then (List.range (shape.leaves / 4)).map Joint.four else []).map fun x => (x.loc, x.input shape t, t.get x.loc) := by
    split_ifs
    · rw [TL.fourEntries, List.map_map]
      exact List.map_congr_left fun j _ => by simp [Joint.loc, Joint.input, Joint.tag, Joint.labels, TL.get]
    · rfl
  rw [TL.log, nodes, fours, joints, List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc]
  refine (List.Perm.append_right _ (List.Perm.append_right _ ?_))
  rw [fixed, List.map_flatMap]
  cases h : shape.rule with
  | salted number padded => simp [TL.leafEntries, fixedAt, h, TL.get, saltedInput]
  | whole => simp [TL.leafEntries, fixedAt, h, TL.get]
  | parts count =>
    simp only [TL.leafEntries, fixedAt, h]
    refine (flatMap_append_perm' _ _ _).trans (List.Perm.of_eq ?_)
    congr 1
    · exact List.flatMap_congr fun p _ => by rw [List.map_map]; rfl
    · rw [List.map_map, ← List.map_eq_flatMap]
      refine List.map_congr_left fun p _ => ?_
      by_cases c : count = 8 <;> simp [Joint.loc, Joint.input, Joint.tag, Joint.labels, TL.get, h, c]

theorem labels_src (t : TL) {x : Joint} (hx : 2 ≤ (x.labels shape t).length) :
    ∃ rest, x.labels shape t = digestBytes (t.get (x.src shape).1) :: digestBytes (t.get (x.src shape).2) :: rest := by
  cases x with
  | digests p =>
    simp only [Joint.labels, List.length_map, List.length_range] at hx ⊢
    generalize (match shape.rule with | .parts count => count | _ => 0) = n at hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact ⟨_, by rw [List.range_succ_eq_map, List.range_succ_eq_map]; rfl⟩
  | four j => exact ⟨_, rfl⟩
  | node h j => exact ⟨_, rfl⟩

theorem labels_long (t : TL) (x : Joint) : ∀ d ∈ x.labels shape t, d.length = 32 := by
  have l : ∀ d : Digest, (digestBytes d).length = 32 := fun d => length_littleEndian _ _
  cases x <;> simp [Joint.labels, l]

theorem even_flatten {l : List Bytes} (h : ∀ d ∈ l, d.length = 32) : Even l.flatten.length := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons d ds ih =>
    rw [List.flatten_cons, List.length_append, h d List.mem_cons_self]
    exact (show Even 32 from ⟨16, rfl⟩).add (ih fun x m => h x (List.mem_cons_of_mem _ m))

/-- A joint's input has even length or use 18. -/
theorem Joint.input_form (t : TL) (x : Joint) : ∃ b, Even b.length ∧ (x.input shape t = bits b ∨ x.input shape t = bits (tagged 18 b)) := by
  refine ⟨_, even_flatten (labels_long shape t x), ?_⟩
  unfold Joint.input
  split_ifs
  exacts [.inr rfl, .inl rfl]

/-- **Equal joint inputs hold equal first two labels**, also of different trees. -/
theorem first_two {shape shape' : TreeShape} {t t' : TL} {x x' : Joint} (hx : 2 ≤ (x.labels shape t).length) (hx' : 2 ≤ (x'.labels shape' t').length)
    (e : x.input shape t = x'.input shape' t') :
    t.get (x.src shape).1 = t'.get (x'.src shape').1 ∧ t.get (x.src shape).2 = t'.get (x'.src shape').2 := by
  have l := labels_long shape t x
  have l' := labels_long shape' t' x'
  have f : (x.labels shape t).flatten = (x'.labels shape' t').flatten := by
    have b := bits_inj e
    split_ifs at b
    · exact (tagged_use (by norm_num) (by norm_num) b).2
    · exact absurd b (tagged_even (even_flatten l'))
    · exact absurd b.symm (tagged_even (even_flatten l))
    · exact b
  have g := flatten_inj l l' f
  obtain ⟨r, h⟩ := labels_src shape t hx
  obtain ⟨r', h'⟩ := labels_src shape' t' hx'
  rw [h, h'] at g
  exact ⟨digest_inj (List.cons.inj g).1, digest_inj (List.cons.inj (List.cons.inj g).2).1⟩

theorem mem_joints {x : Joint} : x ∈ joints shape ↔ match x with
    | .digests p => (∃ count, shape.rule = .parts count) ∧ p < shape.leaves
    | .four j => shape.InFours ∧ j < shape.leaves / 4
    | .node h j => h < Nat.clog 2 (lowWidth shape) ∧ j < width (lowWidth shape) (h + 1) ∧ 2 * j + 1 < width (lowWidth shape) h := by
  unfold joints
  cases x <;> cases shape.rule <;> by_cases f : shape.InFours <;> simp [f]

theorem lowLoc_inj : Function.Injective (lowLoc shape) := fun a b e => by
  unfold lowLoc at e; split_ifs at e <;> injection e

theorem lowLoc_off (j h k : ℕ) : lowLoc shape j ≠ .node h k := by unfold lowLoc; split_ifs <;> nofun

theorem below_cases (w : ℕ) (h j : ℕ) : (∃ k, below (lowLoc shape) w h j = lowLoc shape k) ∨ ∃ a k, below (lowLoc shape) w h j = .node a k := by
  obtain ⟨a, -, e, -⟩ := below_spec (lowLoc shape) w h j
  split_ifs at e
  exacts [.inl ⟨_, e⟩, .inr ⟨_, _, e⟩]

theorem below_part (w h j p k : ℕ) : below (lowLoc shape) w h j ≠ .part p k := fun e => by
  rcases below_cases shape w h j with ⟨_, q⟩ | ⟨_, _, q⟩ <;> rw [q] at e
  · unfold lowLoc at e; split_ifs at e
  · cases e

theorem below_leaf (f : shape.InFours) (w h j p : ℕ) : below (lowLoc shape) w h j ≠ .leaf p := fun e => by
  rcases below_cases shape w h j with ⟨_, q⟩ | ⟨_, _, q⟩ <;> rw [q] at e
  · rw [lowLoc, if_pos f] at e; cases e
  · cases e

/-- The addresses of a joint's first two labels. -/
def Joint.two (x : Joint) : List Loc := [(x.src shape).1, (x.src shape).2]

/-- **Different joints of one tree take their first two labels at different addresses.** -/
theorem src_disjoint {x x' : Joint} (m : x ∈ joints shape) (m' : x' ∈ joints shape) (ne : x ≠ x') : ∀ a ∈ x.two shape, a ∉ x'.two shape := by
  rw [mem_joints] at m m'
  intro a ha hb
  simp only [Joint.two, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  have nodes : ∀ {h j h' j' u u' : ℕ}, 2 * j + 1 < width (lowWidth shape) h → 2 * j' + 1 < width (lowWidth shape) h' → u / 2 = j → u' / 2 = j' →
      below (lowLoc shape) (lowWidth shape) h u = below (lowLoc shape) (lowWidth shape) h' u' → h = h' ∧ j = j' := fun a b c d e => by
    obtain ⟨x, y⟩ := below_inj (lowLoc_inj shape) (lowLoc_off shape) (by rw [Paired, c]; exact a) (by rw [Paired, d]; exact b) e
    exact ⟨x, by rw [← c, ← d, y]⟩
  cases x with
  | digests p =>
    cases x' with
    | digests p' => rcases ha with rfl | rfl <;> rcases hb with e | e <;> simp only [Joint.src, Loc.part.injEq] at e <;> exact ne (by rw [e.1])
    | four j => rcases ha with rfl | rfl <;> rcases hb with e | e <;> cases e
    | node h j => rcases ha with rfl | rfl <;> rcases hb with e | e <;> exact below_part shape _ _ _ _ _ e.symm
  | four j =>
    cases x' with
    | digests p' => rcases ha with rfl | rfl <;> rcases hb with e | e <;> cases e
    | four j' => rcases ha with rfl | rfl <;> rcases hb with e | e <;> simp only [Joint.src, Loc.leaf.injEq] at e <;> exact ne (by rw [show j = j' by omega])
    | node h j' => rcases ha with rfl | rfl <;> rcases hb with e | e <;> exact below_leaf shape m.1 _ _ _ _ e.symm
  | node h j =>
    cases x' with
    | digests p' => rcases ha with rfl | rfl <;> rcases hb with e | e <;> exact below_part shape _ _ _ _ _ e
    | four j' => rcases ha with rfl | rfl <;> rcases hb with e | e <;> exact below_leaf shape m'.1 _ _ _ _ e
    | node h' j' =>
      rcases ha with rfl | rfl <;> rcases hb with e | e <;>
        · obtain ⟨rfl, rfl⟩ := nodes m.2.2 m'.2.2 (by omega) (by omega) e
          exact ne rfl

theorem src_ne {x : Joint} (m : x ∈ joints shape) : (x.src shape).1 ≠ (x.src shape).2 := by
  rw [mem_joints] at m
  cases x with
  | digests p => simp [Joint.src]
  | four j => simp [Joint.src]
  | node h j =>
    intro e
    have := (below_inj (lowLoc_inj shape) (lowLoc_off shape) (show Paired _ h (2 * j) by unfold Paired; have := m.2.2; rw [show 2 * j / 2 = j by omega]; exact this)
      (show Paired _ h (2 * j + 1) by unfold Paired; have := m.2.2; rw [show (2 * j + 1) / 2 = j by omega]; exact this) e).2
    omega

/-- A value that enters a node isn't that of a greater height. -/
theorem below_up {low : ℕ → Loc} (inj : Function.Injective low) (off : ∀ j h k, low j ≠ .node h k) {w h j h' j' : ℕ} (p : Paired w h j) (lt : h < h') :
    below low w h j ≠ below low w h' j' := fun e => by
  obtain ⟨a, le, ea, -⟩ := below_spec low w h j
  obtain ⟨a', le', ea', f'⟩ := below_spec low w h' j'
  have key : a = a' ∧ j * 2 ^ (h - a) = j' * 2 ^ (h' - a') := by
    rw [ea, ea'] at e
    by_cases z : a = 0 <;> by_cases z' : a' = 0
    · rw [if_pos z, if_pos z'] at e; exact ⟨z.trans z'.symm, inj e⟩
    · rw [if_pos z, if_neg z'] at e; exact absurd e (off _ _ _)
    · rw [if_neg z, if_pos z'] at e; exact absurd e.symm (off _ _ _)
    · rw [if_neg z, if_neg z'] at e; exact ⟨(Loc.node.inj e).1, (Loc.node.inj e).2⟩
  obtain ⟨rfl, k⟩ := key
  have e : j = j' * 2 ^ (h' - h) := by
    have : 2 ^ (h' - a) = 2 ^ (h' - h) * 2 ^ (h - a) := by rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc] at k
    exact Nat.eq_of_mul_eq_mul_right (by positivity) k
  have ev : j = 2 * (j' * 2 ^ (h' - h - 1)) := by
    rw [e]
    obtain ⟨d, hd⟩ : ∃ d, h' - h = d + 1 := ⟨h' - h - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel, pow_succ]; ring
  have q := f' h le lt
  rw [← e] at q
  unfold Paired at p
  omega

/-- **The root's address is no joint's source.** -/
theorem root_off : ∀ x ∈ joints shape, below (lowLoc shape) (lowWidth shape) (Nat.clog 2 (lowWidth shape)) 0 ∉ x.two shape := by
  intro x m h
  rw [mem_joints] at m
  simp only [Joint.two, List.mem_cons, List.not_mem_nil, or_false] at h
  cases x with
  | digests p => rcases h with e | e <;> exact below_part shape _ _ _ _ _ e
  | four j => rcases h with e | e <;> exact below_leaf shape m.1 _ _ _ _ e
  | node k j =>
    have c := m.2.2
    rcases h with e | e
    · exact below_up (lowLoc_inj shape) (lowLoc_off shape) (show Paired _ k (2 * j) by unfold Paired; rw [show 2 * j / 2 = j by omega]; exact c) m.1 e.symm
    · exact below_up (lowLoc_inj shape) (lowLoc_off shape) (show Paired _ k (2 * j + 1) by unfold Paired; rw [show (2 * j + 1) / 2 = j by omega]; exact c) m.1 e.symm

theorem labels_two (t : TL) (parts : ∀ count, shape.rule = .parts count → 2 ≤ count) {x : Joint} (m : x ∈ joints shape) : 2 ≤ (x.labels shape t).length := by
  rw [mem_joints] at m
  cases x with
  | digests p => obtain ⟨⟨count, h⟩, -⟩ := m; simpa [Joint.labels, h] using parts count h
  | four j => simp [Joint.labels]
  | node h j => simp [Joint.labels]

theorem joints_nodup : (joints shape).Nodup := by
  unfold joints
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · cases shape.rule <;> simp [List.nodup_map_iff_inj_on, List.nodup_range]
  · split_ifs <;> simp [List.nodup_map_iff_inj_on, List.nodup_range]
  · cases shape.rule <;> split_ifs <;> simp
  · refine List.nodup_flatMap.2 ⟨fun h _ => (List.nodup_range.filter _).map fun a b e => by injection e, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun h _ h' _ ne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨j, -, rfl⟩ ⟨j', -, e⟩
    injection e with a
    exact ne a.symm
  · cases shape.rule <;> split_ifs <;> simp <;> aesop

end HashCore.Hide.Twin2
