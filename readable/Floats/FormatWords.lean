-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Committed bf16 numbers, as the format reads them. -/
import Floats.FormatTells
import Direct.Limbs
import Direct.Shape
import KL.Bf16Ends
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL KL.Spec KL.Nemotron Model
local notation "𝔽" => Direct.F
variable [M : Bfloat] (X : Bf16.Whole)
abbrev framed : Bf16.Whole := { X with Z := M.frame }
/-- The text takes the frame. -/
structure Suits : Prop where
  (lines : X.ends.lines = M.terms.vocabulary) (ok : Bfloat.supported)
def owned (key : String) : Bool := key ∈ ["routed_gate", "routed_up", "routed_down", "embedding/lines"]
def dict (own : Bool) : Dict := let Z := M.frame
  [(Z.menu, [axis "menu" (Z.menu.top + 1)]), (Z.group, [axis "group" (roundUp Bfloat.source.size 8)]), (Z.head, Bfloat.heads),
    (Z.source, [Bfloat.source]), (Z.d, channels), (Z.neuron, Bfloat.neurons), (Z.turn, Bfloat.angles.take 2), (Bf16.pair, Bfloat.pairs),
    (Bf16.side, [Bfloat.side]), (Bf16.trig, [Bfloat.trig]), (Bf16.half, [Bfloat.half]), (Bf16.number, [Bfloat.quantity]),
    (Bf16.piece, [Bfloat.piece]), (Bf16.warmth, [Bfloat.heat]), (Bf16.portion, [Bfloat.heatPiece]),
    (Z.expert, bif own then [owner, Bfloat.expert] else Bfloat.experts), (X.ends.word, bif own then ownedLines else embeddingLines)]
variable {X}
theorem Suits.valid (h : Suits X) (own) : (dict X own).Valid := by
  have ok := of_decide_eq_true h.ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, -, -, b, c, d, e, -⟩ := ok
  have l : volume embeddingLines = 2 ^ 18 := by simp only [embeddingLines, c, d]; decide +kernel
  have w : X.ends.word.top + 1 = 2 ^ 18 := by rw [show X.ends.word.top = X.ends.lines - 1 from rfl, h.lines, c]; rfl
  refine ⟨.of_map Var.name (show List.Nodup [70, 71, 7, 13, 6, 14, 22, 8, 9, 11, 12, 15, 18, 82, 92, 16, X.ends.word.name] by simp), ?_, ?_, ?_⟩
  · refine .of_map (·.name) ?_
    cases own <;> simp only [dict, Dict.axes, Bfloat.heads, Bfloat.neurons, Bfloat.angles, Bfloat.pairs, Bfloat.experts, ownedLines, channels, embeddingLines, splitAxis, cutLines,
      Bfloat.source, Bfloat.expert, owner, cardAxis, axis, cond, List.mapIdx_cons, List.mapIdx_nil, List.foldr, List.map, List.take, List.tail,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] <;> decide +kernel
  · cases own <;> simp only [dict, Dict.axes, Bfloat.heads, Bfloat.neurons, Bfloat.angles, Bfloat.pairs, Bfloat.experts, ownedLines, channels, embeddingLines, splitAxis, cutLines,
      cond, List.mapIdx_cons, List.mapIdx_nil, List.foldr, List.take, List.tail, Bare,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons] <;> repeat' first | constructor | exact nofun
  · have o : volume ownedLines = 2 ^ 18 := l
    have x : M.cards * (M.frame.experts / M.cards) = M.frame.experts := Nat.mul_div_cancel' a
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at e
    cases own <;> simp only [dict, List.forall_mem_cons, cond, l, o, w] <;>
      simp [Bfloat.heads, Bfloat.neurons, Bfloat.angles, Bfloat.pairs, Bfloat.experts, channels, volume_splitAxis, Bfloat.source, Bfloat.expert,
        owner, cardAxis, axis, Outline.cards, x, b, roundUp, ceilDiv, Model.pos, Bfloat.side, Bfloat.trig, Bfloat.half, Bfloat.quantity,
        Bfloat.piece, Bfloat.heat, Bfloat.heatPiece] <;> omega

variable [Setting] {given : Atom.V → Prop} {L L' : Beside} {D : Dict} {w : Atom.V} {i : ℕ} {key : String} {ixs : List Spec.Ix}
/-- w holds the limbs of these weights. -/
structure Weighs (given : Atom.V → Prop) (L : Beside) (D : Dict) (w : Atom.V) (i : ℕ) (key : String) (ixs : List Spec.Ix) : Prop where
  (given : given w) (weight : ∃ o, w.Weight o)
  limbs : ∀ θ W, L θ W → ∀ η e, Match D η e → ∀ l < 4, w.limb θ (index w.axes η) l = W ⟨.weight, i, key⟩ (vals e ixs ++ [l])
  units : ∀ θ W, L θ W → ∀ u n, θ (w.reads.headD 0) [2 ^ 32 * (u + 1) + w.part, n] = inUnitsOf u (w.limb θ n)
  small : ∀ θ W, L θ W → ∀ n l, 2 * |W n l| < Spec.prime
/-- The tensor reads no advice. -/
def Fixed (given : Atom.V → Prop) (a : Tensor.V) : Prop :=
  ∃ f : _ → Place → 𝔽, (∀ θ, Has a θ (f θ)) ∧ ∀ x : V, x.Fine given → ∀ θ θ', x.Same θ θ' → f θ' = f θ
omit M [Setting] in
theorem listed_iff {q : Among} {x : ℕ → 𝔽} {y : ℕ → ℤ} (e : ∀ l < 4, x l = y l) (s : ∀ l, 2 * |y l| < Spec.prime) :
    Values.Has ⟨q.least, q.most, some q.unit⟩ x ↔ ∃ word < 2 ^ 16, q.has word ∧ ∀ l < 4, y l = limbOf word l := by
  have a word : limbsOf word = (List.range 4).map (limbOf word) := rfl
  have b word : (limbsOf word).foldr (· + 2 ^ 64 * ·) 0 = Spec.limbed (limbOf word) := by
    simp only [a, Spec.limbed, sum_range_succ, List.range_succ]; simp; ring
  simp only [Values.Has, Values.listed, List.mem_filter, List.mem_map, List.mem_range, ← exists_and_right, and_assoc]
  rw [exists_comm]
  refine exists_congr fun word => ?_
  simp only [exists_and_left, exists_eq_left', b, Among.has, Int.dvd_iff_emod_eq_zero]
  refine and_congr_right fun lt => and_congr_right' ?_
  simp only [a, List.map_map, List.map_inj_left, List.mem_range]
  exact forall₂_congr fun l m => e l m ▸
    ⟨fun k => eq_of_small (Once.cast_eq.1 k) (s l) ((abs_limbOf lt l).le.trans (by norm_num)), congrArg _⟩
omit M [Setting] in
theorem cast_worth (n : ℕ) : ((2 ^ n * ((Spec.prime + 1) / 2) ^ 133 % Spec.prime : ℤ) : 𝔽) = (fraction (2 ^ n) (2 ^ 133) : ℤ) := by
  have : (((Spec.prime + 1) / 2 * 2 : ℤ) : 𝔽) = (1 : ℤ) := Once.cast_eq.2 (by decide +kernel)
  rw [show ((_ % Spec.prime : ℤ) : 𝔽) = _ from Once.cast_eq.2 Int.dvd_emod_sub_self, fraction_eq (by decide +kernel)]
  push_cast at this ⊢; rw [eq_inv_of_mul_eq_one_left this, inv_pow, div_eq_mul_inv]; norm_num
namespace Weighs
variable {weight : String → Atom.V} {group name : String} {layer : ℕ} {set : ℤ × ℤ × ℕ}
theorem mono (h : Weighs given L D w i key ixs) (s : ∀ θ W, L' θ W → L θ W) : Weighs given L' D w i key ixs :=
  ⟨h.1, h.2, fun θ W l => h.3 θ W (s θ W l), fun θ W l => h.4 θ W (s θ W l), fun θ W l => h.5 θ W (s θ W l)⟩
variable (h : Weighs given L D (weight s!"{group}/{name}") i key ixs)
include h
theorem same {x : V} (p : x.Fine given) {θ θ'} (e : x.Same θ θ') : let o := (weight s!"{group}/{name}").reads.headD 0; θ' o = θ o :=
  let ⟨_, n, k⟩ := p.apart _ h.given; funext fun _ => e _ _ (by simp [k.reads, n])
theorem counted : Tells given L (counted.V weight group name layer set)
    (fun a => Sees L D a (Bf16.Whole.counted i key ixs set.2.2) ∧ Fixed given a) [] fun _ => True := by
  obtain ⟨o, G⟩ := h.weight; obtain ⟨rows, line, k, -⟩ := G.kind
  have has θ := has_weight (θ := θ) (x := { weight s!"{group}/{name}" with kind := .weight o (2 ^ 32 * (set.2.2 + 1) + (weight s!"{group}/{name}").part) rows line })
    G.axes rfl (by simp [G.reads]) G.tag G.plain
  have r : (weight s!"{group}/{name}").reads.headD 0 = o := by rw [G.reads]; rfl
  unfold Format.counted.V; dsimp only; rw [k]
  refine .pure ⟨.of has fun θ W l η e m => ?_, _, has, fun x p θ θ' e => by rw [← r, h.same p e]⟩
  rw [← r, h.units θ W l, Bf16.Whole.counted, Ex.val_upTo, Int.cast_sum]
  exact sum_congr rfl fun j x => by rw [h.limbs θ W l η e m j (mem_range.1 x), ← cast_worth]; simp
theorem state (U : D.Valid) : Tells given L (state.V weight group name layer set)
    (fun a => Sees L D a (Bf16.Whole.counted i key ixs set.2.2) ∧ Fixed given a) [] fun W => Among.Holds ⟨i, key, ixs, set.1, set.2.1, set.2.2⟩ W.weights := by
  obtain ⟨o, G⟩ := h.weight
  have z θ W (l : L θ W) := (all_index (P := (weight s!"{group}/{name}").Among ⟨set.1, set.2.1, set.2.2⟩ θ) G.axes.1 G.axes.volume_pos).symm.trans
    (U.forall_iff fun η e m => listed_iff (q := ⟨i, key, ixs, _, _, _⟩) (h.limbs θ W l η e m) fun _ => h.small θ W l _ _)
  exact ((Tells.of (N := []) (Adds.among (t := id) h.given fun _ => rfl) (fun x p θ θ' e => by delta Atom.V.Among Atom.V.limb Atom.V.entry; rw [h.same p e])
    fun θ => ⟨fun c => .none fun W l => (z θ W l).1 c, fun W l => (z θ W l).2⟩).bind fun _ _ => h.counted).congr fun _ => and_iff_left trivial
end Weighs
end Readable.Format
