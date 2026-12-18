-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartOthers.lean: the inputs of the start that belong to no tree and to no state of a transcript: the hashes of the copies' roots, the first state of the
point, the commitment, the first state of the one-time proof. Each holds one label at a known place, so a given string is one of them, and two of them meet, with
2^-256 each.
-/
import Hide.Twin2.NewFile
import Hide.Twin2.StartClean

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin2 Addr FlashProve.Compiler.Twin

variable {A G : Type} {μ : PMF G} {S : Finset A}

/-! ## 1. Inputs that hold one label -/

/-- The function doesn't read the label at the address. -/
def Ignores (a : A) (f : G × (A → Digest) → BitString) : Prop := ∀ g ω ω', (∀ b, b ≠ a → ω' b = ω b) → f (g, ω') = f (g, ω)

/-- An input, with the address of a label that can be read off it. -/
structure Item (G A : Type) where
  own : A
  input : G × (A → Digest) → BitString

def Item.Pinned (x : Item G A) (S : Finset A) : Prop := x.own ∈ S ∧ ∃ read : BitString → Option Bytes, ∀ z, read (x.input z) = some (digestBytes (z.2 x.own))

/-- **An input that holds a label meets a string that doesn't read the label** with 2^-256. -/
theorem pinned_le {x : Item G A} (pinned : x.Pinned S) {f : G × (A → Digest) → BitString} (blind : Ignores x.own f) :
    eventProbability (both μ (labLaw S)) {z | x.input z = f z} ≤ 1 / 2 ^ 256 := by
  obtain ⟨inS, read, reads⟩ := pinned
  have := labels_new (μ := μ) (S := S) (C := {b | b ≠ x.own}) (fun _ _ _ => x.own) 1 (fun g c => read (f (g, withCoins _ c))) (E := {z | x.input z = f z}) fun z e _ =>
    ⟨0, Nat.one_pos, inS, fun h => h rfl, by
      have same : f (z.1, withCoins {b | b ≠ x.own} (coinsIn {b | b ≠ x.own} z.2)) = f z := blind z.1 z.2 _ fun b ne => dif_pos ne
      rw [same, ← (show x.input z = f z from e), reads]⟩
  simpa using this

/-- Two inputs never meet, or one doesn't read the other's label. -/
def Item.Apart (x y : Item G A) : Prop := (∀ z, x.input z ≠ y.input z) ∨ Ignores x.own y.input ∨ Ignores y.own x.input

theorem items_new {items : List (Item G A)} (pinned : ∀ x ∈ items, x.Pinned S) (x : BitString) :
    eventProbability (both μ (labLaw S)) {z | x ∈ items.map (·.input z)} ≤ items.length / 2 ^ 256 := by
  refine (event_finset _ items.toFinset (fun y => {z | y.input z = x}) (fun z m _ => ?_) (δ := 1 / 2 ^ 256) fun y m => ?_).trans ?_
  · obtain ⟨y, my, e⟩ := List.mem_map.1 m
    exact ⟨y, List.mem_toFinset.2 my, e⟩
  · exact pinned_le (pinned y (List.mem_toFinset.1 m)) (f := fun _ => x) fun _ _ _ _ => rfl
  · rw [mul_one_div]
    exact ENNReal.div_le_div_right (by exact_mod_cast List.toFinset_card_le _) _

theorem items_apart {items : List (Item G A)} (pinned : ∀ x ∈ items, x.Pinned S) (apart : items.Pairwise Item.Apart) :
    eventProbability (both μ (labLaw S)) {z | ¬ (items.map (·.input z)).Nodup} ≤ items.length * items.length / 2 ^ 256 := by
  refine (event_finset _ (items.toFinset ×ˢ items.toFinset) (fun y => {z | y.1.Apart y.2 ∧ y.1.input z = y.2.input z}) (fun z m _ => ?_) (δ := 1 / 2 ^ 256) fun y m => ?_).trans ?_
  · obtain ⟨a, ma, b, mb, r, e⟩ := pair_of_dup apart m
    exact ⟨(a, b), Finset.mem_product.2 ⟨List.mem_toFinset.2 ma, List.mem_toFinset.2 mb⟩, r, e⟩
  · obtain ⟨ma, mb⟩ := Finset.mem_product.1 m
    by_cases r : y.1.Apart y.2
    · rcases r with never | blind | blind
      · exact (event_support _ (F := ∅) fun z _ h => (never z h.2).elim).trans (by simp [eventProbability])
      · exact (event_support _ fun z _ h => h.2).trans (pinned_le (pinned _ (List.mem_toFinset.1 ma)) blind)
      · exact (event_support _ fun z _ h => h.2.symm).trans (pinned_le (pinned _ (List.mem_toFinset.1 mb)) blind)
    · exact (event_support _ (F := ∅) fun z _ h => (r h.1).elim).trans (by simp [eventProbability])
  · rw [mul_one_div, Finset.card_product]
    refine ENNReal.div_le_div_right ?_ _
    exact_mod_cast Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)

/-! ## 2. The others of the start -/

variable {Name Secret Weights Safeguard Verdict : Type}

/-- The input of a first state. -/
def firstIn (label : String) (data : Bytes) : BitString :=
  let label := label.toList.map fun letter => letter.toNat.toUInt8
  bits (tagged 2 (littleEndian 32 0 ++ littleEndian 4 label.length ++ label ++ data))

/-- **The others of one commitment**: the hashes of the copies' roots, the point's first state, the commitment, the proof's first state. -/
def othersAt (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (hashes options : Bytes) : List BitString :=
  ((List.range part.copies).map fun j => bits (tagged 21 (copyRootAt ω secret part (j + 1)))) ++
  [firstIn part.sampleLabel (rootAt ω secret part ++ part.sampleFrame), bits (tagged 7 (part.frame ++ hashes ++ sealAt ω secret part)),
    firstIn part.label (part.configuration ++ hashes ++ options ++ sealAt ω secret part ++ top (upperAt ω secret part).1)]

/-- **The others of the start.** -/
def startOthers (ω : At → Digest) (protocol : Protocol Weights Safeguard Verdict) (hashes : Bytes × Bytes) (options : ℕ → Bytes) : List BitString :=
  othersAt ω 0 protocol.model hashes.1 (options 0) ++ protocol.safeguard.elim [] fun part => othersAt ω 1 part hashes.2 (options 1)

theorem firstIn_other (label : String) (data : Bytes) : Other (firstIn label data) := by
  refine ⟨2, _, by omega, by simp, rfl, fun s hs => ?_⟩
  simp only [firstIn, List.append_assoc] at hs
  rw [owner_of (by simp [stateUses]) (length_littleEndian _ _)] at hs
  exact (Option.some.inj hs).symm

theorem othersAt_other (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (hashes options : Bytes) : ∀ x ∈ othersAt ω secret part hashes options, Other x := by
  intro x m
  have plain : ∀ u b, u < 128 → u ∉ [1, 16, 18] → u ∉ stateUses → Other (bits (tagged u b)) := fun u b lt off none =>
    ⟨u, b, lt, off, rfl, fun s hs => by rw [owner_other lt none] at hs; cases hs⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    exact plain _ _ (by omega) (by simp) (by simp [stateUses])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [firstIn_other _ _, plain _ _ (by omega) (by simp) (by simp [stateUses]), firstIn_other _ _]

theorem startOthers_other (ω : At → Digest) (protocol : Protocol Weights Safeguard Verdict) (hashes : Bytes × Bytes) (options : ℕ → Bytes) :
    ∀ x ∈ startOthers ω protocol hashes options, Other x := by
  intro x m
  rcases List.mem_append.1 m with m | m
  · exact othersAt_other _ _ _ _ _ x m
  · cases h : protocol.safeguard with
    | none => rw [h] at m; cases m
    | some part => rw [h] at m; exact othersAt_other _ _ _ _ _ x m

/-! ## 3. Roots are labels -/

/-- The address of a tree's root. -/
def rootLoc (shape : TreeShape) : Loc := below (lowLoc shape) (lowWidth shape) (Nat.clog 2 (lowWidth shape)) 0

theorem width_pos {w : ℕ} (pos : 0 < w) : ∀ h, 0 < width w h
  | 0 => pos
  | h + 1 => by have := width_pos pos h; simp only [width]; omega

theorem lowWidth_pos {shape : TreeShape} (pos : 0 < shape.leaves) : 0 < lowWidth shape := by
  unfold lowWidth
  split_ifs with f
  · obtain ⟨-, ⟨k, e⟩, -⟩ := f
    omega
  · exact pos

theorem root_label (t : TL) {shape : TreeShape} (pos : 0 < shape.leaves) : t.root shape = digestBytes (t.get (rootLoc shape)) := by
  rw [TL.root, TL.levels, top, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, levelAt]
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (width_pos (lowWidth_pos pos) (Nat.clog 2 (lowWidth shape))).ne'
  rw [e, List.range_succ_eq_map]
  exact val_below t shape _ _ _

theorem get_of (ω : A → Digest) (i : Ad → A) (k : ℕ) (l : Loc) : (TL.of ω i k).get l = ω (i (l.ad k)) := by cases l <;> rfl

theorem rootLoc_below (shape : TreeShape) : LocBelow (shape.leaves + 1) (rootLoc shape) := by
  obtain ⟨a, le, e, -⟩ := below_spec (lowLoc shape) (lowWidth shape) (Nat.clog 2 (lowWidth shape)) 0
  have lw := lowWidth_le shape
  have clog : Nat.clog 2 (lowWidth shape) ≤ lowWidth shape := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  rw [rootLoc, e]
  split_ifs
  · simp only [Nat.zero_mul, lowLoc]
    split_ifs <;> exact Nat.succ_pos _
  · exact ⟨by omega, by simp⟩

theorem of_same {ω ω' : A → Digest} {i : Ad → A} (k : ℕ) (h : ∀ x, ω' (i x) = ω (i x)) : TL.of ω' i k = TL.of ω i k := by simp only [TL.of, h]

/-- The labels of the tree over the copies' roots. -/
def upperTL (ω : At → Digest) (secret : ℕ) : TL := tl fun l => ω (upperLoc secret l)

theorem upper_levels (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) : (upperAt ω secret part).1 = (upperTL ω secret).levels (upperShape part) := by
  have low : lowWidth (upperShape part) = part.copies := by simp [lowWidth, upperShape, TreeShape.InFours]
  have fours : ¬ (upperShape part).InFours := by simp [upperShape, TreeShape.InFours]
  have hashed : ∀ roots : List Bytes, roots.length = part.copies → (roots.zipIdx.map fun root => (labRun ω (ask (At.root secret (root.2 + 1)) (tagged 21 root.1))).1) =
      levelAt (fun j => digestBytes (ω (At.root secret (j + 1)))) (TL.of ω (At.roots secret) 0).node part.copies 0 := fun roots len => by
    simp only [labRun_ask, levelAt, width, valAt]
    rw [zipIdx_map_snd' roots fun k => digestBytes (ω (At.root secret (k + 1))), len]
  have len : ((List.range part.copies).map fun j => copyRootAt ω secret part (j + 1)).length = part.copies := by simp
  rw [upperAt, upperA, labRun_bind, labRun_mapM]
  simp only [hashed _ len]
  have width0 : (levelAt (fun j => digestBytes (ω (At.root secret (j + 1)))) (TL.of ω (At.roots secret) 0).node part.copies 0).length = part.copies := by simp [levelAt, width]
  have lowEq : (upperTL ω secret).low (upperShape part) = fun j => digestBytes (ω (At.root secret (j + 1))) := funext fun j => by rw [TL.low, if_neg fours]; rfl
  rw [width0, labRun_levels, TL.levels, low, lowEq, List.range_eq_range']
  rfl

theorem top_upper_length (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) : (top (upperAt ω secret part).1).length = 32 := by
  rw [upper_levels]; exact root_length _ _

theorem drop_last (a : Bytes) {b : Bytes} {n : ℕ} (l : b.length = n) : (a ++ b).drop ((a ++ b).length - n) = b := by
  rw [List.length_append, l, Nat.add_sub_cancel, List.drop_left]

/-! ## 4. The others as items -/

section items

variable (secret : ℕ) (part : Committed Name Secret) (hashes : Bytes) (options : G × (At → Digest) → Bytes)

def rootItem (j : ℕ) : Item G At := ⟨.copy secret (j + 1) ((rootLoc part.copy.2).ad 0), fun z => bits (tagged 21 (copyRootAt z.2 secret part (j + 1)))⟩
def pointItem : Item G At := ⟨.anchor secret ((rootLoc part.anchor.2).ad 0), fun z => firstIn part.sampleLabel (rootAt z.2 secret part ++ part.sampleFrame)⟩
def commitmentItem : Item G At := ⟨.seal secret ((rootLoc part.sealShape).ad 0), fun z => bits (tagged 7 (part.frame ++ hashes ++ sealAt z.2 secret part))⟩
def proofItem : Item G At := ⟨.seal secret ((rootLoc part.sealShape).ad 0),
  fun z => firstIn part.label (part.configuration ++ hashes ++ options z ++ sealAt z.2 secret part ++ top (upperAt z.2 secret part).1)⟩

def itemsAt : List (Item G At) :=
  (List.range part.copies).map (rootItem secret part) ++ [pointItem secret part, commitmentItem secret part hashes, proofItem secret part hashes options]

theorem itemsAt_inputs (z : G × (At → Digest)) : (itemsAt secret part hashes options).map (·.input z) = othersAt z.2 secret part hashes (options z) := by
  simp only [itemsAt, othersAt, List.map_append, List.map_map]
  rfl

theorem itemsAt_length : (itemsAt secret part hashes options).length = part.copies + 3 := by simp [itemsAt]

variable {secret part} {N : ℕ}

theorem itemsAt_pinned (lt : secret < N) (copies : part.copies < N) (anchor : 0 < part.anchor.2.leaves ∧ part.anchor.2.leaves < N)
    (copy : 0 < part.copies → 0 < part.copy.2.leaves ∧ part.copy.2.leaves < N) (two : 1 < N) : ∀ x ∈ itemsAt secret part hashes options, x.Pinned (box N) := by
  have sealIn : (At.seal secret ((rootLoc part.sealShape).ad 0)) ∈ box N := mem_box ⟨lt, ((rootLoc_below part.sealShape).mono (show 1 + 1 ≤ N by omega)).ad (by omega)⟩
  have sealed : ∀ ω : At → Digest, sealAt ω secret part = digestBytes (ω (At.seal secret ((rootLoc part.sealShape).ad 0))) := fun ω => by
    rw [sealAt, root_label _ (show 0 < part.sealShape.leaves from Nat.one_pos), get_of]
  have long : ∀ ω : At → Digest, (sealAt ω secret part).length = 32 := fun ω => root_length _ _
  intro x m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    have hj := List.mem_range.1 hj
    obtain ⟨pos, small⟩ := copy (by omega)
    refine ⟨mem_box ⟨lt, by omega, ((rootLoc_below part.copy.2).mono (by omega)).ad (by omega)⟩, fun x => (parse x).map (·.2), fun z => ?_⟩
    simp only [rootItem, parse_tagged (show 21 < 128 by omega), Option.map_some, copyRootAt, Nat.add_sub_cancel, if_pos hj, root_label _ pos, get_of]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · refine ⟨mem_box ⟨lt, ((rootLoc_below part.anchor.2).mono (by omega)).ad (by omega)⟩,
        fun x => (parse x).map fun p => (p.2.drop (36 + (part.sampleLabel.toList.map fun letter => letter.toNat.toUInt8).length)).take 32, fun z => ?_⟩
      simp only [pointItem, firstIn, parse_tagged (show 2 < 128 by omega), Option.map_some]
      rw [List.drop_left' (by simp [length_littleEndian]; omega), rootAt, List.take_left' (root_length _ _), root_label _ anchor.1, get_of]
    · refine ⟨sealIn, fun x => (parse x).map fun p => p.2.drop (p.2.length - 32), fun z => ?_⟩
      simp only [commitmentItem, parse_tagged (show 7 < 128 by omega), Option.map_some]
      rw [drop_last _ (long _), sealed]
    · refine ⟨sealIn, fun x => (parse x).map fun p => (p.2.drop (p.2.length - 64)).take 32, fun z => ?_⟩
      simp only [proofItem, firstIn, parse_tagged (show 2 < 128 by omega), Option.map_some]
      have shape : ∀ a b c d e f g h : Bytes, a ++ b ++ c ++ (d ++ e ++ f ++ g ++ h) = (a ++ b ++ c ++ d ++ e ++ f) ++ (g ++ h) := fun _ _ _ _ _ _ _ _ => by simp only [List.append_assoc]
      rw [shape, drop_last _ (by rw [List.length_append, long, top_upper_length]), List.take_left' (long _), sealed]

variable {hashes options} {a : At}

theorem root_ignores {j : ℕ} (off : ∀ y, a ≠ .copy secret (j + 1) y) : Ignores a (rootItem (G := G) secret part j).input := fun g ω ω' same => by
  simp only [rootItem, copyRootAt, Nat.add_sub_cancel, of_same (ω := ω) (ω' := ω') 0 fun y => same _ (off y).symm]

theorem point_ignores (off : ∀ y, a ≠ .anchor secret y) : Ignores a (pointItem (G := G) secret part).input := fun g ω ω' same => by
  simp only [pointItem, rootAt, of_same (ω := ω) (ω' := ω') 0 fun y => same _ (off y).symm]

theorem commitment_ignores (off : ∀ y, a ≠ .seal secret y) : Ignores a (commitmentItem (G := G) secret part hashes).input := fun g ω ω' same => by
  simp only [commitmentItem, sealAt, of_same (ω := ω) (ω' := ω') 0 fun y => same _ (off y).symm]

theorem proof_ignores (off : ∀ y, a ≠ .seal secret y) (upper : ∀ l, a ≠ upperLoc secret l)
    (blind : ∀ g ω ω', (∀ b, b ≠ a → ω' b = ω b) → options (g, ω') = options (g, ω)) : Ignores a (proofItem secret part hashes options).input := fun g ω ω' same => by
  have up : upperTL ω' secret = upperTL ω secret := congrArg tl (funext fun l => same _ (upper l).symm)
  simp only [proofItem, sealAt, of_same (ω := ω) (ω' := ω') 0 fun y => same _ (off y).symm, upper_levels, up, blind g ω ω' same]

theorem uses_differ {u v : ℕ} (hu : u < 128) (hv : v < 128) (ne : u ≠ v) (x y : Bytes) : bits (tagged u x) ≠ bits (tagged v y) := fun e => ne (tagged_use hu hv (bits_inj e)).1

theorem itemsAt_apart : (itemsAt secret part hashes options).Pairwise Item.Apart := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.nodup_range.imp fun {i j} ne => ?_), ?_, fun x mx y my => ?_⟩
  · exact .inr (.inl (root_ignores fun y e => ne (by injection e with _ e _; omega)))
  · refine List.pairwise_cons.2 ⟨fun y my => ?_, List.pairwise_cons.2 ⟨fun y my => ?_, List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      · exact .inl fun _ => uses_differ (by omega) (by omega) (by omega) _ _
      · exact .inr (.inr (point_ignores fun _ e => by cases e))
    · obtain rfl := List.mem_singleton.1 my
      exact .inl fun _ => uses_differ (by omega) (by omega) (by omega) _ _
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 mx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl | rfl <;> exact .inl fun _ => uses_differ (by omega) (by omega) (by omega) _ _

/-- Items of the first secret against those of the second. -/
theorem itemsAt_across {Secret' : Type} {part' : Committed Name Secret'} {hashes' : Bytes} {options' : G × (At → Digest) → Bytes}
    (blind : ∀ y g ω ω', (∀ b, b ≠ At.seal 1 y → ω' b = ω b) → options (g, ω') = options (g, ω)) :
    ∀ x ∈ itemsAt 0 part hashes options, ∀ y ∈ itemsAt 1 part' hashes' options', x.Apart y := by
  intro x mx y my
  have own : secretOf y.own = 1 := by
    rcases List.mem_append.1 my with m | m
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> rfl
  have off : ∀ b, secretOf b = 0 → y.own ≠ b := fun b h e => by rw [e, h] at own; cases own
  rcases List.mem_append.1 mx with m | m
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    exact .inr (.inr (root_ignores fun _ => off _ rfl))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .inr (.inr (point_ignores fun _ => off _ rfl))
    · exact .inr (.inr (commitment_ignores fun _ => off _ rfl))
    · rcases List.mem_append.1 my with m | m
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
        exact .inl fun _ => uses_differ (by omega) (by omega) (by omega) _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl
        · exact .inr (.inl (point_ignores fun _ e => by cases e))
        · exact .inl fun _ => uses_differ (by omega) (by omega) (by omega) _ _
        · exact .inr (.inr (proof_ignores (fun _ e => by cases e) (fun l e => by cases l <;> cases e) (blind _)))

end items

/-! ## 5. The bounds -/

/-- Anchor and copies have leaves, and their numbers lie below N. -/
structure Roomy (N c : ℕ) (part : Committed Name Secret) : Prop where
  copies : part.copies ≤ c
  anchor : 0 < part.anchor.2.leaves ∧ part.anchor.2.leaves < N
  copy : 0 < part.copies → 0 < part.copy.2.leaves ∧ part.copy.2.leaves < N

section bounds

variable (protocol : Protocol Weights Safeguard Verdict) (hashes : Bytes × Bytes) (options : ℕ → G × (At → Digest) → Bytes) {N c : ℕ}

def startItems : List (Item G At) :=
  itemsAt 0 protocol.model hashes.1 (options 0) ++ protocol.safeguard.elim [] fun part => itemsAt 1 part hashes.2 (options 1)

theorem startItems_inputs (z : G × (At → Digest)) : (startItems protocol hashes options).map (·.input z) = startOthers z.2 protocol hashes (options · z) := by
  rw [startItems, startOthers, List.map_append, itemsAt_inputs]
  cases protocol.safeguard with
  | none => rfl
  | some part => exact congrArg _ (itemsAt_inputs ..)

variable {protocol} (room : c < N) (two : 1 < N) (model : Roomy N c protocol.model) (safeguard : ∀ part ∈ protocol.safeguard, Roomy N c part)

include model safeguard in
theorem startItems_length : (startItems protocol hashes options).length ≤ 2 * (c + 3) := by
  have a := model.copies
  rw [startItems, List.length_append, itemsAt_length]
  cases h : protocol.safeguard with
  | none => simp only [Option.elim_none, List.length_nil]; omega
  | some part => have := (safeguard part h).copies; simp only [Option.elim_some, itemsAt_length]; omega

include room two model safeguard in
theorem startItems_pinned : ∀ x ∈ startItems protocol hashes options, x.Pinned (box N) := by
  intro x m
  rcases List.mem_append.1 m with m | m
  · exact itemsAt_pinned _ _ (by omega) (model.copies.trans_lt room) model.anchor model.copy two x m
  · cases h : protocol.safeguard with
    | none => rw [h] at m; cases m
    | some part =>
      rw [h] at m
      exact itemsAt_pinned _ _ two ((safeguard part h).copies.trans_lt room) (safeguard part h).anchor (safeguard part h).copy two x m

include room two model safeguard in
/-- **A given string is rarely one of the start's others.** -/
theorem startOthers_new (x : BitString) :
    eventProbability (both μ (labLaw (box N))) {z | x ∈ startOthers z.2 protocol hashes (options · z)} ≤ (2 * (c + 3) : ℕ) / 2 ^ 256 := by
  simp only [← startItems_inputs]
  exact (items_new (startItems_pinned hashes options room two model safeguard) x).trans
    (ENNReal.div_le_div_right (by exact_mod_cast startItems_length hashes options model safeguard) _)

include room two model safeguard in
/-- **Two of the start's others rarely meet**, if the first secret's options don't read the second seal's labels. -/
theorem startOthers_apart (blind : ∀ y g ω ω', (∀ b, b ≠ At.seal 1 y → ω' b = ω b) → options 0 (g, ω') = options 0 (g, ω)) :
    eventProbability (both μ (labLaw (box N))) {z | ¬ (startOthers z.2 protocol hashes (options · z)).Nodup} ≤ (2 * (c + 3) * (2 * (c + 3)) : ℕ) / 2 ^ 256 := by
  simp only [← startItems_inputs]
  refine (items_apart (startItems_pinned hashes options room two model safeguard) ?_).trans (ENNReal.div_le_div_right ?_ _)
  · refine List.pairwise_append.2 ⟨itemsAt_apart, ?_, fun x mx y my => ?_⟩
    · cases protocol.safeguard with
      | none => exact List.Pairwise.nil
      | some part => exact itemsAt_apart
    · cases h : protocol.safeguard with
      | none => rw [h] at my; cases my
      | some part => rw [h] at my; exact itemsAt_across blind x mx y my
  · have := startItems_length hashes options model safeguard
    exact_mod_cast Nat.mul_le_mul this this

end bounds

end HashCore.Hide.Twin2
