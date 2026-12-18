-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Tags.lean: what an input of the compiler's hash function shows of itself: its use, the state at its front, the salt and the
place of a salted leaf at its end, the labels of a node. Each reading is a function of the input alone, so a question meets at most one state,
and one place a salted tree. Bytes only: no probability, no program.
-/
import Hide.Twin2.Base
import Hide.Twin2.RunAddr

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler

theorem bits_inj {a b : Bytes} (e : bits a = bits b) : a = b := HashCore.bitsOfBytes_injective e

/-- The bytes of an input. -/
def raw (x : BitString) : Option Bytes := if h : ∃ b, bits b = x then some h.choose else none

@[simp] theorem raw_bits (b : Bytes) : raw (bits b) = some b := by
  have h : ∃ c, bits c = bits b := ⟨b, rfl⟩
  rw [raw, dif_pos h]
  exact congrArg some (bits_inj h.choose_spec)

/-! ## Uses -/

theorem tagged_use {u v : ℕ} {x y : Bytes} (hu : u < 128) (hv : v < 128) (e : tagged u x = tagged v y) : u = v ∧ x = y := by
  have l : u = v := by rw [← use_tagged hu x, e, use_tagged hv]
  subst l
  exact ⟨rfl, by rw [← unH_tagged hu x, e, unH_tagged hu]⟩

theorem tagged_odd (u : ℕ) (x : Bytes) : (tagged u x).length % 2 = 1 := by
  unfold tagged; split <;> simp <;> omega

theorem tagged_even {u : ℕ} {x b : Bytes} (h : Even b.length) : tagged u x ≠ b := fun e => by
  have := tagged_odd u x
  rw [e] at this
  rcases h with ⟨n, h⟩
  omega

/-- The use of an input and what stands before its tag; none for an input of even length. -/
def parse (x : BitString) : Option (ℕ × Bytes) := (raw x).bind fun b => if b.length % 2 = 1 then some (HashCore.Game.use b, HashCore.Game.unH b) else none

theorem parse_tagged {u : ℕ} (hu : u < 128) (x : Bytes) : parse (bits (tagged u x)) = some (u, x) := by
  simp [parse, tagged_odd, use_tagged hu, unH_tagged hu]

theorem parse_even {b : Bytes} (h : Even b.length) : parse (bits b) = none := by
  rcases h with ⟨n, h⟩
  simp [parse, show b.length % 2 = 0 by omega]

/-! ## States -/

/-- The uses whose input begins with a state. -/
def stateUses : List ℕ := [2, 3, 8, 12, 44]

/-- The state at the front of an input. -/
def owner (x : BitString) : Option Bytes := (parse x).bind fun p => if p.1 ∈ stateUses then some (p.2.take 32) else none

theorem owner_of {u : ℕ} (hu : u ∈ stateUses) {s : Bytes} (l : s.length = 32) (rest : Bytes) : owner (bits (tagged u (s ++ rest))) = some s := by
  have h : u < 128 := by simp only [stateUses, List.mem_cons, List.not_mem_nil, or_false] at hu; omega
  simp [owner, parse_tagged h, hu, ← l]

theorem owner_other {u : ℕ} (h : u < 128) (hu : u ∉ stateUses) (x : Bytes) : owner (bits (tagged u x)) = none := by
  simp [owner, parse_tagged h, hu]

theorem owner_even {b : Bytes} (h : Even b.length) : owner (bits b) = none := by simp [owner, parse_even h]

/-- What is asked at a state: the next state, 32 random bytes, a try of a proof of work. -/
inductive StateAsk
  | next (label data : Bytes)
  | cell (cell : Cell)
  | try (nonce : ℕ)

def StateAsk.input (state : Bytes) : StateAsk → Bytes
  | .next label data => tagged 2 (state ++ littleEndian 4 label.length ++ label ++ data)
  | .cell (.coin index) => tagged 3 (state ++ littleEndian 8 index)
  | .cell (.place index) => tagged 8 (state ++ littleEndian 8 index)
  | .cell (.bits stream index) => tagged 12 (state ++ littleEndian 4 stream ++ littleEndian 8 index)
  | .try nonce => tagged 44 (state ++ littleEndian 8 nonce)

/-- The numbers fit their fields. -/
def StateAsk.Fits : StateAsk → Prop
  | .next _ _ => True
  | .cell c => c.Fresh 0
  | .try nonce => nonce < 2 ^ 64

def StateAsk.IsNext : StateAsk → Prop
  | .next _ _ => True
  | _ => False

theorem StateAsk.owner_input {s : Bytes} (l : s.length = 32) (q : StateAsk) : owner (bits (q.input s)) = some s := by
  rcases q with ⟨a, b⟩ | c | n
  · simp only [StateAsk.input, List.append_assoc]; exact owner_of (by simp [stateUses]) l _
  · cases c <;> simp only [StateAsk.input, List.append_assoc] <;> exact owner_of (by simp [stateUses]) l _
  · exact owner_of (by simp [stateUses]) l _

/-- **Inputs at states**: equal inputs have one state, and name one cell, one try, or both name the next state. -/
theorem StateAsk.input_inj {s s' : Bytes} {q q' : StateAsk} (l : s.length = 32) (l' : s'.length = 32) (f : q.Fits) (f' : q'.Fits)
    (e : q.input s = q'.input s') : s = s' ∧ (q = q' ∨ q.IsNext ∧ q'.IsNext) := by
  have hs : s = s' := Option.some.inj (by rw [← q.owner_input l, e, q'.owner_input l'])
  subst hs
  refine ⟨rfl, ?_⟩
  have e8 : ∀ {m n : ℕ}, m < 2 ^ 64 → n < 2 ^ 64 → littleEndian 8 m = littleEndian 8 n → m = n := fun hm hn h =>
    HashCore.le_inj (k := 8) (by omega) (by omega) h
  rcases q with ⟨a, b⟩ | c | n <;> rcases q' with ⟨a', b'⟩ | c' | n'
  · exact .inr ⟨trivial, trivial⟩
  · cases c' <;> exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
  · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
  · cases c <;> exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
  · refine .inl (congrArg _ ?_)
    rcases c with m | m | ⟨t, m⟩ <;> rcases c' with m' | m' | ⟨t', m'⟩
    · rw [e8 f.2 f'.2 (List.append_cancel_left (tagged_use (by norm_num) (by norm_num) e).2)]
    · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
    · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
    · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
    · rw [e8 f f' (List.append_cancel_left (tagged_use (by norm_num) (by norm_num) e).2)]
    · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
    · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
    · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
    · have h := (tagged_use (by norm_num) (by norm_num) e).2
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := List.append_inj (List.append_cancel_left h) (by rw [length_littleEndian, length_littleEndian])
      rw [HashCore.le_inj (k := 4) (by have := f.1; omega) (by have := f'.1; omega) h1, e8 f.2 f'.2 h2]
  · cases c <;> exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
  · exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
  · cases c' <;> exact absurd (tagged_use (by norm_num) (by norm_num) e).1 (by norm_num)
  · have h := (List.append_cancel_left (tagged_use (by norm_num) (by norm_num) e).2)
    exact .inl (congrArg _ (e8 f f' h))

/-! ## Salted leaves -/

/-- The input of a salted leaf. -/
def saltedInput (tree : ℕ) (padded : Bool) (place : ℕ) (salt content : Bytes) : Bytes :=
  tagged 1 (content ++ (if padded then List.replicate ((64 - content.length % 64) % 64) 0 else []) ++ salt ++ littleEndian 4 place ++ littleEndian 2 (leafMark tree place))

/-- The salt, the place and the number of the tree at the end of an input of use 1. -/
def salted (x : BitString) : Option (Bytes × Bytes × Bytes) :=
  (parse x).bind fun p => if p.1 = 1 then
    let b := p.2.drop (p.2.length - 38)
    some (b.take 32, (b.drop 32).take 4, b.drop 36)
  else none

theorem salted_input (tree : ℕ) (padded : Bool) (place : ℕ) {salt : Bytes} (l : salt.length = 32) (content : Bytes) :
    salted (bits (saltedInput tree padded place salt content)) = some (salt, littleEndian 4 place, littleEndian 2 (leafMark tree place)) := by
  have e : ∀ (pre s a b : Bytes), s.length = 32 → a.length = 4 → b.length = 2 →
      (let q := (pre ++ s ++ a ++ b).drop ((pre ++ s ++ a ++ b).length - 38); (q.take 32, (q.drop 32).take 4, q.drop 36)) = (s, a, b) := by
    intro pre s a b hs ha hb
    have h : (pre ++ s ++ a ++ b).drop ((pre ++ s ++ a ++ b).length - 38) = s ++ (a ++ b) := by
      rw [show (pre ++ s ++ a ++ b).length - 38 = pre.length by simp; omega]
      simp
    simp only [h]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact List.take_left' hs
    · show ((s ++ (a ++ b)).drop 32).take 4 = a
      rw [List.drop_left' hs]; exact List.take_left' ha
    · show (s ++ (a ++ b)).drop 36 = b
      rw [← List.append_assoc]; exact List.drop_left' (by simp; omega)
  unfold salted saltedInput
  rw [parse_tagged (by norm_num)]
  simp only [Option.bind_some, if_true]
  exact congrArg some (e _ _ _ _ l (length_littleEndian _ _) (length_littleEndian _ _))

theorem salted_other {u : ℕ} (h : u < 128) (hu : u ≠ 1) (x : Bytes) : salted (bits (tagged u x)) = none := by
  simp [salted, parse_tagged h, hu]

theorem salted_even {b : Bytes} (h : Even b.length) : salted (bits b) = none := by simp [salted, parse_even h]

/-- The place is read back from a leaf's six last bytes. -/
theorem place_back (tree : ℕ) {place : ℕ} (lt : place < 2 ^ 40) :
    number (littleEndian 4 place) + 2 ^ 32 * (number (littleEndian 2 (leafMark tree place)) / 256) = place := by
  rw [number_eq, littleEndian_eq, HashCore.ofLE_le, HashCore.ofLE_le, leafMark]
  omega

/-- Two salted leaves with one input have one salt and one place. -/
theorem salted_inj {tree tree' : ℕ} {padded padded' : Bool} {place place' : ℕ} {salt salt' content content' : Bytes} (l : salt.length = 32)
    (l' : salt'.length = 32) (p : place < 2 ^ 40) (p' : place' < 2 ^ 40)
    (e : saltedInput tree padded place salt content = saltedInput tree' padded' place' salt' content') : salt = salt' ∧ place = place' := by
  have h := salted_input tree padded place l content
  rw [e, salted_input tree' padded' place' l' content', Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, (place_back tree p).symm.trans (by rw [← h.2.1, ← h.2.2]; exact place_back tree' p')⟩

/-! ## Labels side by side -/

/-- So many labels side by side. -/
def labelsIn (count : ℕ) (b : Bytes) : List Bytes := (List.range count).map fun i => (b.drop (32 * i)).take 32

theorem labelsIn_flatten : ∀ (labels : List Bytes), (∀ d ∈ labels, d.length = 32) → labelsIn labels.length labels.flatten = labels := by
  intro labels
  induction labels with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro h
    have hd := h d List.mem_cons_self
    rw [labelsIn, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · simp only [List.flatten_cons, Nat.mul_zero, List.drop_zero]; exact List.take_left' hd
    · refine Eq.trans ?_ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine List.map_congr_left fun i _ => ?_
      show ((d ++ ds.flatten).drop (32 * (i + 1))).take 32 = _
      rw [show 32 * (i + 1) = 32 + 32 * i by ring, ← List.drop_drop, List.drop_left' hd]

/-- Labels of 32 bytes side by side are read back. -/
theorem flatten_inj {a b : List Bytes} (ha : ∀ d ∈ a, d.length = 32) (hb : ∀ d ∈ b, d.length = 32) (e : a.flatten = b.flatten) : a = b := by
  have len : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → l.flatten.length = 32 * l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro h
      rw [List.flatten_cons, List.length_append, h d List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx), List.length_cons]
      ring
  have l : a.length = b.length := by
    have := congrArg List.length e
    rw [len a ha, len b hb] at this
    omega
  rw [← labelsIn_flatten a ha, ← labelsIn_flatten b hb, e, l]

end HashCore.Hide.Twin2
