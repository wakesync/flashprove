-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Gates and distances as polynomials in the held tables' bits (KL.Far.defined). -/
import Chain.Pairs
import Protocol.Chain.Reading
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Model KL.Far
local notation "𝔽" => Direct.F
/-- A layer's planes: codes on (head or source, token, coordinate), rows on (head, token), and the copies on a card. -/
structure Bits where
  (q k : (head token coordinate plane : ℕ) → 𝔽) (rows : (head token plane : ℕ) → 𝔽) (on : (card head source : ℕ) → 𝔽) (far : ℕ → 𝔽)
deriving Inhabited
/-- Whether the one-hot on n planes from first on is in state a. -/
def stateOf (x : ℕ → 𝔽) (first n a : ℕ) : 𝔽 := if a = 0 then 1 - ∑ k ∈ range n, x (first + k) else if a ≤ n then x (first + a - 1) else 0
def numberOn (x : ℕ → 𝔽) (first n : ℕ) : 𝔽 := ∑ k ∈ range n, 2 ^ k * x (first + k)
variable [M : Far]
section
variable (x : ℕ → 𝔽)
def mantissaAt (h l : ℕ) : 𝔽 := let z := code.highs - 15
  (stateOf x 0 code.highs (z + h) - stateOf x 0 code.highs (z + 8 + h)) * stateOf x code.low 15 l
def rankOf : ℕ → 𝔽 := stateOf x code.rank code.ranks
def belowAt (d : ℕ) : 𝔽 := ∑ s ∈ range 13, if d = s % 4 then stateOf x code.power code.powers s else 0
/-- Weights on the link's rank (a, d). -/
def coarseAt (rung a d : ℕ) : 𝔽 := if isTotal then rankOf x (rung + a) * belowAt x d else rankOf x (8 + a)
def fineAt (a d : ℕ) : 𝔽 := if !isTotal then rankOf x (1 + a) else
  (if 1 ≤ a ∧ d = 3 then rankOf x (a - 1) * belowAt x 0 else 0) + if 2 ≤ a then rankOf x (a - 2) * belowAt x (1 + d) else 0
def keyAt (a d : ℕ) : 𝔽 := if isTotal then rankOf x a * belowAt x d else rankOf x (1 + a)
end
def downs : ℕ := if isTotal then 4 else 1
/-- The sum over ranks and mantissas. -/
def overCodes (ofKey : Bool) (f : (a d h l : ℕ) → 𝔽) : 𝔽 :=
  ∑ a ∈ range (ranks ofKey).head!, ∑ d ∈ range downs, ∑ h ∈ range 8, ∑ l ∈ range 16, f a d h l
/-- The table's entry for the sum k of the ranks and the mantissas u and v. -/
def linkAt (k u v : ℕ) : 𝔽 := let first := if isTotal then 261 else 26
  (if first ≤ k ∧ k < first + (if isTotal then 16 else 27) then rounded u v (k - first) else 0) +
    if isTotal ∧ 277 ≤ k then 2 ^ (k - 277) * (128 + u) * (128 + v) else 0
def lookedAt (x : ℕ → 𝔽) (a d h l : ℕ) : 𝔽 := overCodes true fun b e i j =>
  linkAt (downs * a + d + (downs * b + e)) (16 * h + l) (16 * i + j) * (keyAt x b e * mantissaAt x i j)
def cardOf (token : ℕ) : ℕ := token / (M.slots * positions)
/-- The key is in the row's slot, in its strip or an earlier one; or in an earlier chunk of its request. -/
def Pair.Near (x : Pair) : Prop := x.row / positions = x.key / positions ∧ x.key / stripLength ≤ x.row / stripLength
def Pair.Earlier (x : Pair) : Prop := let a := seated[x.row / positions]!; let b := seated[x.key / positions]!; a / parts = b / parts ∧ b < a
namespace Bits
variable (B : Bits) (x : Pair)
def live (card head : ℕ) : 𝔽 := ∑ s ∈ range M.frame.sources, B.on card head s
def score (ρ : (ℕ → 𝔽) → ℕ → ℕ → 𝔽) : 𝔽 := ∑ s ∈ range M.frame.sources, ∑ c ∈ range 128, B.on (cardOf x.row) x.head s *
  overCodes false fun a d h l => ρ (B.q x.head x.row c) a d * mantissaAt (B.q x.head x.row c) h l * lookedAt (B.k s x.key c) a d h l
def coarse (rung : ℕ) : 𝔽 := B.score x (coarseAt · rung)
/-- The parts of a distance with scores, and without. -/
def scored : ℕ → 𝔽
  | 0 => (if isTotal then 16 * B.coarse x 1 else 0) - B.coarse x 0
  | 1 => B.score x fineAt - 128 * B.coarse x 0
  | l + 1 => (if l < 64 then 16 * B.coarse x (l + 1) else 0) - B.coarse x l
def base : ℕ → 𝔽 := let r := B.rows x.head x.row; fun
  | 0 => (if isTotal then (16 * utmost 1 : 𝔽) else 2048 * (numberOn r 0 7 - numberOn r 7 7)) + (M.setting.mid / 128 : ℕ)
  | 1 => M.setting.mid
  | l + 1 => (if l < 2 then 0 else if l = 2 then 8 * r 0 else if l < 64 then numberOn r (4 * l - 11) 4 else numberOn r 245 13 - 4096) +
    centre l + if l < 64 then 16 * utmost (l + 1) else 0
/-- With the bit far of this card. -/
def sees (card : ℕ) : 𝔽 := (if x.Near then 1 else 0) + if x.Earlier then B.far card else 0
def gate : 𝔽 := B.sees x (cardOf x.row) * B.live (cardOf x.row) x.head
end Bits
def apartAt (x : Pair) (i : ℕ) : 𝔽 := if i = 0 ∧ x.Later then M.setting.apart else 0
/-- **The pairs** of all layers. -/
def pairsOf (B : ℕ → Bits) : Pairs where
  gate x := (B x.layer).gate x
  d x i := (B x.layer).base x i + (B x.layer).scored x i + apartAt x i
  gated x i := let B := B x.layer; B.gate x * B.base x i + B.sees x (cardOf x.key) * B.scored x i + B.live 0 x.head * apartAt x i
  late x := (B x.layer).live 0 x.head
/-- What the constraints on copies give. -/
def Bits.Alike (B : Bits) : Prop := ∀ card < M.cards, B.far card = B.far 0 ∧ ∀ head < M.frame.heads, ∀ s < M.frame.sources,
  B.on card head s = B.on 0 head s ∧ B.on card head s * B.live card head = B.on card head s
/-- The sizes that the schedule requires. -/
structure Framed : Prop where
  (cards : M.cards = 8) (slots : M.slots = 2) (spans : M.spans = 256) (g : g = 256 ∨ g = 512)
  (heads : 8 ∣ M.frame.heads ∧ 0 < M.frame.heads) (sources : 0 < M.frame.sources) (seated : seated.Nodup)
omit M in
theorem repeated_at {n : ℕ} (p : 0 < n) : ∀ (l : List ℕ) a, (l.flatMap (List.replicate n))[a]! = l[a / n]!
  | [], _ => rfl
  | x :: l, a => by
    obtain lt | le := lt_or_ge a n; · simp [List.getElem?_append_left, lt, Nat.div_eq_of_lt]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
    simpa [List.getElem?_append_right, Nat.add_div_left _ p] using repeated_at p l b
theorem Framed.sizes (f : Framed) : volume tokens = 2 ^ 17 ∧ positions = 8192 := by
  simp [volume, tokens, positions, position, Model.card, slot, pos, cardAxis, axis, Outline.cards, Outline.slots, Outline.spanAxes, f.1, f.2, f.3]
theorem strip_sizes (f : Framed) : stripLength = 8192 ∧ strips = 1 ∨ stripLength = 2048 ∧ strips = 4 := by
  unfold stripLength strips; rw [f.sizes.2]; split <;> simp
theorem band_sizes (f : Framed) : g = 256 ∧ bands = 512 ∧ perPage = 1024 ∨ g = 512 ∧ bands = 256 ∧ perPage = 512 :=
  f.g.imp (by simp +contextual [bands, perPage, page, f.sizes]) (by simp +contextual [bands, perPage, page, f.sizes])
theorem tile_lt {q} (m : q ∈ tileGroups.flatten) : q.1 < bands ∧ q.2 < bands := by
  obtain ⟨a, b⟩ := q; simp [tileGroups] at m; tauto
theorem tiled_iff (f : Framed) {x : Pair} (i : x.Inside) : x.Tiled ↔ x.Near ∧ x.key / g ≤ x.row / g ∧ ¬x.Earlier ∨ x.Earlier ∧ ¬x.Near := by
  have s := strip_sizes f; have b := band_sizes f; obtain ⟨-, -, r, k⟩ := i
  have e t : t / g / (8192 / g) = t / 8192 := by rcases f.g with e | e <;> rw [e] <;> omega
  have lt {t} (h : t < bands * g) : t / g < bands ∧ t / 8192 < seated.length := ⟨Nat.div_lt_of_lt_mul (mul_comm bands g ▸ h), by
    rcases b with b | b <;> simp [seated, f.1, f.2, b] at h ⊢ <;> omega⟩
  have inj : seated[x.row / 8192]! = seated[x.key / 8192]! ↔ x.row / 8192 = x.key / 8192 := by simp [lt r, lt k, f.seated.getElem_inj_iff]
  have up : x.key / g ≤ x.row / g → x.key / stripLength ≤ x.row / stripLength := by rcases s with s | s <;> rcases b with b | b <;> simp only [s, b] <;> omega
  simp only [Pair.Tiled, tileGroups, Pair.Near, Pair.Earlier, f.sizes, List.getElem!_toArray, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_filter, List.mem_product, List.mem_range, lt r, lt k, decide_eq_true_eq, true_and, e,
    repeated_at (show 0 < 8192 / g by rcases f.g with e | e <;> simp [e])]
  omega
theorem even_pairs (f : Framed) {B : ℕ → Bits} (h : ∀ i < layers, (B i).Alike) : (pairsOf B).Even := fun x i t => by
  have lt {t} (h : t < bands * g) : cardOf t < M.cards := by
    rcases band_sizes f with b | b <;> simp [cardOf, f.1, f.2, f.sizes, b] at h ⊢ <;> omega
  replace h := h _ i.1; simp only [pairsOf]; generalize B x.layer = B at h
  have r := h _ (lt i.2.2.1); have on := r.2 _ i.2.1
  have late (l : x.Later) : B.live 0 x.head = B.gate x := by
    have n : x.Near := by
      have := l.1; unfold Pair.Near
      rcases strip_sizes f with s | s <;> rcases f.g with b | b <;> simp only [s, b, f.sizes] at this ⊢ <;> omega
    rw [Bits.gate, Bits.sees, if_pos n, if_neg (((tiled_iff f i).1 t).resolve_right (·.2 n)).2.2, add_zero, one_mul]
    exact sum_congr rfl fun s m => (on s (mem_range.1 m)).1.symm
  have score ρ : B.live (cardOf x.row) x.head * B.score x ρ = B.score x ρ := by
    simp only [Bits.score, mul_sum]
    exact sum_congr rfl fun s m => sum_congr rfl fun _ _ => by rw [← mul_assoc, mul_comm (B.live ..), (on s (mem_range.1 m)).2]
  refine ⟨fun j _ => ?_, late⟩
  have : B.live (cardOf x.row) x.head * B.scored x j = B.scored x j := by
    unfold Bits.scored Bits.coarse; split <;> simp only [mul_sub, mul_ite, mul_left_comm (B.live ..), score, mul_zero]
  rw [mul_add, mul_add, Bits.sees, (h _ (lt i.2.2.2)).1, ← r.1, ← Bits.sees, Bits.gate, mul_assoc _ _ (B.scored ..), this, apartAt]
  split; exacts [by rw [late (And.right ‹_›), Bits.gate], by simp]
def Tiling.Fine (T : Tiling) : Prop := ∀ q, some q ∈ T.tiles → q ∈ tileGroups.flatten
theorem linked_eq (f : Framed) {P : Pairs} (h : P.Even) {T : Tiling} (fine : T.Fine) {card unit k page place t} (c : card < M.cards)
    (u : unit < units) : P.linked T card unit k page place t = P.e T card unit k page place t := sum_congr rfl fun m hm => by
  unfold Tiling.pair; cases e : Option.join _; · rfl
  rename_i q; have m' := fine q (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)); have lt := tile_lt m'
  rw [mem_range] at hm; have p := Nat.mod_lt place (Nat.zero_lt_of_lt hm)
  have cut {a b} (k : b < g) : (g * a + b) / g = a := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt k]; rfl
  have := Nat.div_lt_of_lt_mul (u.trans_eq (mul_comm ..)); have := Nat.mul_div_le M.frame.heads M.cards
  obtain ⟨a, b⟩ := h ⟨unit % layers, M.cards * (unit / layers) + card, g * q.1 + m, g * q.2 + place % g⟩
    ⟨Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u)), by unfold seats at *; nlinarith, by nlinarith, by nlinarith⟩
    (by simpa only [Pair.Tiled, cut hm, cut p])
  simp only [Option.map, Option.elim, Pairs.weighed, mul_add, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun i l => by rw [a i (mem_range.1 l)]; ring) ?_
  split; exacts [by rw [b ‹_›], by simp]
end Readable.Chain
