-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sums behind the link's second part. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Chain.Reading
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
def boxOf : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | n :: ns => (range n ×ˢ boxOf ns).map ⟨fun q => q.1 :: q.2, fun _ _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩
theorem overAll_box : ∀ ns (f : Values), overAll ns f = ∑ i ∈ boxOf ns, f i
  | [], _ => by simp [boxOf]
  | _ :: ns, _ => by simp [boxOf, sum_product, overAll_box ns]; rfl
theorem length_box : ∀ {ns i}, i ∈ boxOf ns → i.length = ns.length
  | [], _, h => by simpa [boxOf] using h
  | _ :: _, _, h => by obtain ⟨q, m, rfl⟩ := mem_map.1 h; exact congrArg (· + 1) (length_box (mem_product.1 m).2)
theorem overAll_both : ∀ (ns ms) (f : Values), overAll (ns ++ ms) f = overAll ns fun i => overAll ms fun j => f (i ++ j)
  | [], _, _ => rfl
  | _ :: ns, ms, _ => sum_congr rfl fun _ _ => overAll_both ns ms _
/-- Brings sums over these sets into this order. -/
syntax "sort_sums " term,* : tactic
macro_rules
  | `(tactic| sort_sums $_) => `(tactic| skip)
  | `(tactic| sort_sums $a, $l,*) => do
    let rules ← l.getElems.mapM fun b => `(Lean.Parser.Tactic.simpLemma| sum_comm (s := $b) (t := $a))
    `(tactic| ((try simp only [$rules,*]); refine sum_congr rfl fun _ _ => ?_; sort_sums $l,*))
variable [Setting] [M : Far]
local notation "len" => stripLength
local notation "N" => volume tokens
def codeSet (o : Bool) : Finset (ℕ × ℕ × ℕ × ℕ) := range (ranks o).head! ×ˢ range downs ×ˢ range 8 ×ˢ range 16
omit [Setting] in
theorem overCodes_set (o f) : overCodes o f = ∑ z ∈ codeSet o, f z.1 z.2.1 z.2.2.1 z.2.2.2 := by simp [overCodes, codeSet, sum_product]
abbrev Strip := ℕ × ℕ × ℕ
def stripSet : Finset Strip := range M.cards ×ˢ range M.slots ×ˢ range strips
def Strip.number (z : Strip) : ℕ := stripAt.V z.1 z.2.1 z.2.2
def Strip.sees (z : Strip) (key : ℕ) : Pair := ⟨0, 0, len * z.number, key⟩
def stripOf (t : ℕ) : Strip := (cardOf t, t / positions % M.slots, t % positions / len)
abbrev coordSet := boxOf (sizes coordinates)
omit [Setting] in
theorem overAll_strips (u : Values) : overAll (M.cards :: M.slots :: strips :: sizes (source :: coordinates)) u =
    ∑ z ∈ stripSet, ∑ s ∈ range M.frame.sources, ∑ c ∈ coordSet, u (z.1 :: z.2.1 :: z.2.2 :: s :: c) := by
  simp only [stripSet, sum_product, ← overAll_box]; rfl
omit [Setting] M in
theorem coord_four {c} (h : c ∈ coordSet) : ∃ a b d e, c = [a, b, d, e] := by
  have : c.length = 4 := length_box h
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := c <;> simp at this ⊢
variable (f : Framed) {z : Strip} {j : ℕ}
include f
theorem strip_number : positions = 8192 ∧ (strips = 1 ∧ len = 8192 ∨ strips = 4 ∧ len = 2048) ∧ ∀ z : Strip, z.number = strips * (2 * z.1 + z.2.1) + z.2.2 := by
  have := (framed_volumes f).2.1
  refine ⟨this, ?_, fun z => by simp [Strip.number, stripAt.V, digits.V, f.slots]⟩
  unfold stripLength strips; split <;> simp [this]
theorem sum_strips (u : ℕ → 𝔽) : ∑ t ∈ range N, u t = ∑ z ∈ stripSet, ∑ j ∈ range len, u (len * z.number + j) := by
  have v := framed_volumes f
  rw [show N = M.cards * 2 * strips * len by rw [mul_assoc, v.1, v.2.2.2.2.1, f.cards]; rfl]
  simp only [sum_digits, stripSet, sum_product, (strip_number f).2.2, f.slots]
theorem sum_coords (u : ℕ → 𝔽) : ∑ c ∈ range 128, u c = ∑ c ∈ coordSet, u (flat.V coordinates c) := by
  have n : coordinates.Nodup := (List.nodup_append.1 (framed_proper f).1).2.1.of_cons
  rw [← overAll_box, overAll_sizes (η := 0) n, sumOn_flat n, (framed_volumes f).2.2.2.1]
theorem row_at (m : z ∈ stripSet) (h : j ∈ range len) : let t := len * z.number + j
    t / len = z.number ∧ t % len = j ∧ stripOf t = z ∧ t / positions = 2 * z.1 + z.2.1 := by
  obtain ⟨p, s, e⟩ := strip_number f
  simp only [stripSet, mem_product, mem_range, f.cards, f.slots] at m h
  simp only [stripOf, cardOf, e, p, f.slots, Prod.ext_iff]
  rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b] at * <;> omega
theorem row_lt (m : z ∈ stripSet) (h : j ∈ range len) : len * z.number + j < N := by
  obtain ⟨p, s, e⟩ := strip_number f
  simp only [stripSet, mem_product, mem_range, f.cards, f.slots, (framed_volumes f).1, e] at *
  rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b] at * <;> omega
theorem sees_at (m : z ∈ stripSet) (h : j ∈ range len) (B : Bits) (a b key) : B.sees ⟨a, b, len * z.number + j, key⟩ = B.sees (z.sees key) := by
  have := row_at f m h; have := row_at f m (mem_range.2 (Nat.zero_lt_of_lt (mem_range.1 h)))
  unfold Bits.sees Pair.Near Pair.Earlier Strip.sees; simp_all
variable (w : OnPairs.V) (B : Bits) (layer : ℕ)
omit f in
theorem overAll_rows (u : Values) (v : Strip → _ → _ → _) (e : ∀ (z : Strip) s, ∀ c ∈ coordSet, ∀ i, InBox i (ranks false ++ [8, 16]) → u (z.1 :: z.2.1 :: z.2.2 :: s :: c ++ i) = atCode (v z s c) i) :
    overAll (M.cards :: M.slots :: strips :: sizes (source :: coordinates) ++ ranks false ++ [8, 16]) u =
      ∑ z ∈ stripSet, ∑ s ∈ range M.frame.sources, ∑ c ∈ coordSet, overCodes false (v z s c) := by
  rw [List.append_assoc, overAll_both, overAll_strips]
  exact sum_congr rfl fun z _ => sum_congr rfl fun s _ => sum_congr rfl fun c m => overAll_atCode _ _ _ (e z s c m)
def queriesAt (z : Strip) (s : ℕ) (c : List ℕ) (a d h l : ℕ) : 𝔽 := ∑ head ∈ range M.frame.heads, ∑ j ∈ range len,
  let x := B.q head (len * z.number + j) (flat.V coordinates c); w.onStrip [z.number] * w.onHead layer head * B.on z.1 head s * (w.onRank j x a d * mantissaAt x h l)
def stripKeys (z : Strip) (s : ℕ) (c : List ℕ) (a d h l : ℕ) : 𝔽 :=
  ∑ key ∈ range N, w.keyWeight key * B.sees (z.sees key) (cardOf key) * lookedAt (B.k s key (flat.V coordinates c)) a d h l
omit f in
theorem byStrip_at {s c} (m : c ∈ coordSet) (i) : w.byStrip B layer 0 (z.1 :: z.2.1 :: z.2.2 :: s :: c ++ i) = atCode (queriesAt w B layer z s c) i ∧
    w.byStrip B layer 1 (z.1 :: z.2.1 :: z.2.2 :: s :: c ++ i) = atCode (stripKeys w B z s c) i := by
  obtain ⟨a, b, d, e, rfl⟩ := coord_four m
  have : flat.V coordinates (a :: b :: d :: e :: i) = flat.V coordinates [a, b, d, e] := by
    simp [flat.V, show sizes coordinates = [2, 2, 16, 2] by decide +kernel]
  unfold OnPairs.V.byStrip queriesAt stripKeys; simp [this, Strip.number, Strip.sees]
omit [Setting] f in
theorem atCode_mul (u v i) : atCode u i * atCode v i = atCode (fun a d h l => u a d h l * v a d h l) i := by unfold atCode; split <;> rfl
omit [Setting] f in
theorem atCode_smul (c u i) : c * atCode u i = atCode (fun a d h l => c * u a d h l) i := by unfold atCode; split <;> rfl
/-- The scores are X x Y. -/
theorem scores_eq : w.scores B layer = ∑ z ∈ stripSet, ∑ s ∈ range M.frame.sources, ∑ c ∈ coordSet, overCodes false fun a d h l =>
    queriesAt w B layer z s c a d h l * stripKeys w B z s c a d h l := by
  unfold OnPairs.V.scores OnPairs.V.allPairs; rw [sum_comm, sum_strips f]
  refine sum_congr rfl fun z m => (sum_congr rfl fun j h => by
    have := row_at f m h; simp only [Bits.score, sees_at f m h, sum_coords f, this.1, this.2.1, show cardOf _ = z.1 from congrArg (·.1) this.2.2.1]; rfl).trans ?_
  simp only [queriesAt, stripKeys, overCodes_set false, mul_sum, sum_mul]
  generalize range len = J, range N = K, range M.frame.heads = H, range M.frame.sources = S
  sort_sums S, coordSet, codeSet false, K, H, J
  exact sum_congr rfl fun _ _ => by ring
variable (s : Reduced.V)
def onRowsAt (z : Strip) : 𝔽 := Reduced.eq.V s 0 z.1 * Reduced.eq.V s 1 z.2.1 * Reduced.eq.V s 2 z.2.2
def onCoords (c : List ℕ) : 𝔽 := (c.mapIdx fun n i => Reduced.eq.V s (4 + n) i).prod
def seenAt (p : Pair → Prop) (key : ℕ) : 𝔽 := ∑ z ∈ stripSet, if p (z.sees key) then onRowsAt s z else 0
/-- The keys' weights by rank and mantissa. -/
def keyCodes (key b e h l : ℕ) : 𝔽 := ∑ x ∈ range M.frame.sources, ∑ c ∈ coordSet, Reduced.eq.V s 3 x * onCoords s c *
  (keyAt (B.k x key (flat.V coordinates c)) b e * mantissaAt (B.k x key (flat.V coordinates c)) h l)
theorem over_byCard (p) (u : Values) (y : ℕ → 𝔽) (v) (e : ∀ c < M.cards, ∀ i, InBox i (ranks true ++ [8, 16]) → u (c :: i) = y c * atCode v i) :
    overAll (M.cards :: (ranks true ++ [8, 16])) (fun i => u i * w.byCard B s p i) = ∑ key ∈ range N, y (cardOf key) * w.keyWeight key * seenAt s p key *
      overCodes true fun b e h l => v b e h l * keyCodes B s key b e h l := by
  rw [overAll_cons, sum_congr rfl fun c m => overAll_atCode _ _ _ fun i b => by
    rw [e c (mem_range.1 m) i b, OnPairs.V.byCard, List.tail_cons, List.getElem!_cons_zero, mul_assoc, atCode_mul]; exact atCode_smul ..]
  simp only [overCodes_set, mul_sum]
  generalize hK : range N = K
  sort_sums K, codeSet true, range M.cards
  rename_i key m _ _
  have lt : cardOf key ∈ range M.cards := by
    have := mem_range.1 (hK ▸ m :); simp only [(framed_volumes f).1, (framed_volumes f).2.1, cardOf, f.cards, f.slots, mem_range] at *; omega
  simp only [mul_ite, mul_zero, sum_ite_eq, lt, if_true, overAll_strips, seenAt, keyCodes, mul_sum, sum_mul]
  sort_sums stripSet, range M.frame.sources, coordSet
  refine sum_congr rfl fun c m => ?_
  obtain ⟨_, _, _, _, rfl⟩ := coord_four m
  change _ * (_ * (ite (p (Strip.sees ..)) _ _ * _)) = _; split <;> simp [onRowsAt, onCoords]; ring
omit f in
/-- X or Y at the point. -/
theorem over_byStrip {eq} (h : CodeShaped eq false) (same : ∀ i, InBox i (ranks false ++ [8, 16]) → i.mapIdx (Reduced.eq.V s <| 8 + ·) = eq.zipWith (· [·]) i) (n) :
    overAll (M.cards :: M.slots :: strips :: sizes (source :: coordinates) ++ ranks false ++ [8, 16]) (fun i => (i.mapIdx (Reduced.eq.V s)).prod *
      w.byStrip B layer (Bool.toNat n) i) = ∑ z ∈ stripSet, ∑ x ∈ range M.frame.sources, ∑ c ∈ coordSet, overCodes false fun a d h l =>
      onRowsAt s z * Reduced.eq.V s 3 x * onCoords s c * (eqCode eq a d h l * (bif n then stripKeys w B else queriesAt w B layer) z x c a d h l) :=
  overAll_rows _ _ fun z x c m i b => by
    rw [← atCode_smul, ← atCode_mul, ← eqCode_eq h b, ← same i b, show w.byStrip B layer n.toNat _ = atCode ((bif n then stripKeys w B else queriesAt w B layer) z x c) i by
      cases n; exacts [(byStrip_at w B layer m i).1, (byStrip_at w B layer m i).2]]
    obtain ⟨_, _, _, _, rfl⟩ := coord_four m
    simp only [onRowsAt, onCoords, List.cons_append, List.mapIdx_cons, List.prod_cons, List.nil_append, List.mapIdx_nil, List.prod_nil, add_comm 8]; ring
omit f in
/-- Y at the point is table x K. -/
theorem keys_eq (eq c₁) : let T b e u v := c₁ * overCodes false fun a d h l => eqCode eq a d h l * linkAt (downs * a + d + (downs * b + e)) (16 * h + l) (16 * u + v)
    let K y p := ∑ key ∈ range N, y (cardOf key) * w.keyWeight key * seenAt s p key * overCodes true fun b e h l => T b e h l * keyCodes B s key b e h l
    c₁ * (∑ z ∈ stripSet, ∑ x ∈ range M.frame.sources, ∑ c ∈ coordSet, overCodes false fun a d h l =>
      onRowsAt s z * Reduced.eq.V s 3 x * onCoords s c * (eqCode eq a d h l * stripKeys w B z x c a d h l)) = K 1 Pair.Near + K B.far Pair.Earlier := by
  simp only [← sum_add_distrib, ← add_mul, seenAt, mul_sum stripSet]
  simp only [stripKeys, lookedAt, keyCodes, overCodes_set, mul_sum, sum_mul, Bits.sees]
  sort_sums range N, stripSet, range M.frame.sources, coordSet, codeSet false, codeSet true
  exact sum_congr rfl fun _ _ => by split <;> split <;> simp only [Pi.one_apply] <;> ring
end Readable.Chain
