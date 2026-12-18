-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberClass.lean: a family's tensors beside the class's common words, with the other families at 0. -/
import KL.AllowClassMasks
import KL.CondHidden
import KL.MenuLine
namespace KL.Menu
open Finset Spec Allow.ClassFormat
inductive Owner | all | ints | super | wide
deriving DecidableEq
def starred (l : List String) : List String := l ++ l.map (· ++ "*")
def allKeys : List String := starred ["mask/d0", "mask/head_byte"] ++ [skips, "model/wide", "model/half_root", "model/turn", "model/head_cap", "model/gain", "embedding/lines", "head/lines", "head/unused"]
def begins (p k : String) : Prop := p.toList <+: k.toList
instance (p k) : Decidable (begins p k) := inferInstanceAs (Decidable (_ <+: _))
theorem begins_append (p k) : begins p (p ++ k) := by simp [begins]
def superMasks : List String := starred (["group", "member0", "query0", "key_head", "pick", "expert", "m0", "s0", "bytes"].map ("mask/" ++ ·))
/-- Whose key it is, in a layer under 256. On a given key: by decide +kernel. -/
def ownerOf (k : String) : Owner := if begins "wide/" k ∨ begins "mask/wide" k then .wide else if begins "mask/super/" k ∨ begins "model/super/" k ∨ k ∈ superMasks then .super
  else if k ∈ allKeys then .all else .ints
def owner (i : ℕ) (k : String) : Owner := if 256 ≤ i then .super else ownerOf k
theorem owner_low {i} (h : i < 256) (k) : owner i k = ownerOf k := if_neg h.not_ge
theorem owner_high (i k) : owner (256 + i) k = .super := if_pos (Nat.le_add_right ..)
theorem ownerOf_wide (k) : ownerOf ("wide/" ++ k) = .wide ∧ ownerOf ("mask/wide" ++ k) = .wide := ⟨if_pos (.inl (begins_append ..)), if_pos (.inr (begins_append ..))⟩
/-- w has the tensors of v under this owner's keys. -/
def Has (w : Tensors) (who : Owner) (v : Tensors) : Prop := ∀ i k, owner i k = who → w i k = v i k
/-- Depth, width, the bytes that the head reads, the model's words and the two ends. -/
structure Outer where
  (depth width bytes : ℕ) (wide halfRoot turn headCap gain : ℤ)
  embedding : (token channel : ℕ) → ℤ
  head : (token byte channel : ℕ) → ℤ
  unused : ℕ → Bool
def lone' (x : ℤ) : List ℕ → ℤ | [0] => x | _ => 0
variable [Depth] (O : Outer)
def Outer.tensors : Tensors := fun i k =>
  if i ≠ 0 then if k = skips ∧ O.depth < i ∧ i ≤ layers then lone' 1 else 0
  else if k = "mask/d0*" then leading O.width else if k = "mask/d0" then leading (O.width / 512) else if k = "mask/head_byte*" ∨ k = "mask/head_byte" then leading O.bytes
  else if k = "model/wide" then lone' O.wide else if k = "model/half_root" then lone' O.halfRoot else if k = "model/turn" then lone' O.turn else if k = "model/head_cap" then lone' O.headCap else if k = "model/gain" then lone' O.gain
  else if k = "embedding/lines" then fun | [v, c] => if v < tokens ∧ c < O.width then O.embedding v c else 0 | _ => 0
  else if k = "head/lines" then fun | [v, c] => if v < tokens ∧ c / 8192 < O.bytes ∧ c % 8192 < O.width then O.head v (c / 8192) (c % 8192) else 0 | _ => 0
  else if k = "head/unused" then fun | [v] => if v < tokens ∧ O.unused v then 1 else 0 | _ => 0 else 0
/-- The ranges of words and ends; squares is 4096 times the bound on the head's input squared. -/
structure Outer.Fits (squares : ℤ) : Prop where
  depth : 0 < O.depth ∧ O.depth ≤ layers
  width : 0 < O.width ∧ O.width ≤ 8192 ∧ 512 ∣ O.width
  words : ∀ x ∈ [(O.wide, 8), (O.halfRoot, 7), (O.turn, 14), (O.headCap, 44), (O.gain, 7)], 0 ≤ x.1 ∧ x.1 < 2 ^ x.2
  roots : O.width ≤ O.wide ^ 2 ∧ O.width < 4 * (O.halfRoot + 1) ^ 2
  embedding : ∀ v < tokens, ∀ c < O.width, -4227200 ≤ O.embedding v c ∧ O.embedding v c ≤ 4226943
  head : ∀ v < tokens, (∀ j < O.bytes, ∀ c < O.width, -2 ^ 14 ≤ O.head v j c ∧ O.head v j c < 2 ^ 14) ∧ ∑ j ∈ range O.bytes, ∑ c ∈ range O.width, O.head v j c ^ 2 ≤ if O.unused v then 0 else O.headCap
  first : O.unused 0 = false
  logit : O.gain ^ 2 * O.headCap * squares ≤ 4096 * 2078277632 ^ 2
/-- **All tensors of a member.** -/
def join (who : Owner) (own : Tensors) : Tensors := fun i k => let o := owner i k; if o = .all then O.tensors i k else if o = who then own i k else 0
abbrev Tiny (w : Tensors) : Prop := ∀ i k l, 2 * |w i k l| < prime
attribute [local instance] Depth.reach
/-- **What the member's family owes**, of any tensors that have the common words and its own. -/
structure Owed (F : Family) (who : Owner) (own : Tensors) : Prop where
  small : Tiny own
  bytes : O.bytes = F.head.length
  lit : ∀ w, Has w .all O.tensors → Has w who own → Lit F w True O.depth
  format : ∀ w, Tiny w → Has w .all O.tensors → Has w who own → F.Tidy w → F.Format w
  fits : ∀ w, Has w .all O.tensors → O.Fits (F.squares.val (ofWeights w) fun _ => 0)
  turns : Depth.fixed → Conditions.HasRegularPositions (who = .ints) (who = .wide) (who = .wide) layers own (32 * Reach.spans) Depth.least
/-- **What a family owes where it is off.** -/
def Off (F : Family) (who : Owner) : Prop := ∀ w, Tiny w → Has w who 0 → F.Tidy w → F.Format w
variable {O} {w : Tensors} (h : Has w .all O.tensors)
include h
theorem Has.word {k x} (m : (k, x) ∈ [("wide", O.wide), ("half_root", O.halfRoot), ("turn", O.turn), ("head_cap", O.headCap), ("gain", O.gain)]) : w 0 ("model/" ++ k) [0] = x := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h _ _ (by decide +kernel)] <;> simp [Outer.tensors, lone']
theorem Has.wide (k : O.width ≤ 8192 ∧ 512 ∣ O.width) : Gives w Menu.wide O.width :=
  gives_run (by decide) k.1 k.2 ((h 0 "mask/d0*" (by decide +kernel)).trans (by simp [Outer.tensors])) ((h 0 "mask/d0" (by decide +kernel)).trans (by simp [Outer.tensors, Menu.wide]))
theorem Has.width (k : O.width ≤ 8192 ∧ 512 ∣ O.width) : Menu.width w = O.width := (h.wide k).live
theorem Has.skip {i} (hi : i < layers) : w (i + 1) skips [0] = if i < O.depth then 0 else 1 := by
  have := layers_le; rw [h _ _ ((owner_low (by omega) _).trans (by decide +kernel))]
  by_cases c : i < O.depth <;> simp [Outer.tensors, c, lone', Nat.succ_le_of_lt hi, not_le.2, not_lt.1]
theorem Has.depth (k : O.depth ≤ layers) : Menu.depth w = O.depth := card_run k fun j hj => by rw [h.skip hj]; simp
theorem Has.ends {v} (hv : v < tokens) : (∀ c, w 0 "embedding/lines" [v, c] = if c < O.width then O.embedding v c else 0) ∧ (∀ j, ∀ c < 8192, w 0 "head/lines" [v, 8192 * j + c] = if j < O.bytes ∧ c < O.width then O.head v j c else 0) ∧
    w 0 "head/unused" [v] = if O.unused v then 1 else 0 := by
  refine ⟨fun c => ?_, fun j c hc => ?_, ?_⟩ <;> rw [h _ _ (by decide +kernel)] <;> simp [Outer.tensors, hv]
  simp [Nat.mul_add_div, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
omit h
theorem has_join {who own} (n : who ≠ .all) : Has (join O who own) .all O.tensors ∧ Has (join O who own) who own ∧ ∀ o, o ≠ .all → o ≠ who → Has (join O who own) o 0 :=
  ⟨fun _ _ e => if_pos e, fun _ _ e => (if_neg (e ▸ n)).trans (if_pos e), fun _ a b _ _ e => (if_neg (e ▸ a)).trans (if_neg (e ▸ b))⟩
theorem squares_eq (D) : (ints D).squares = 4096 * (word 0 "model/wide" + 27649) * (word 0 "model/wide" + 27649) ∧ Menu.super.squares = .num (2270 ^ 2) * .sum channel wide.on ∧
    broad.squares = 4096 * ((word 0 "model/wide" + .num (2 * Broad.aimed.aim.far + 1)) * (word 0 "model/wide" + .num (2 * Broad.aimed.aim.far + 1)) + .num (2 ^ 25)) := by
  refine ⟨by with_unfolding_all rfl, ?_, by with_unfolding_all rfl⟩
  unfold Menu.super pickParts; by_cases p : Depth.picks.2 - 1 = 31
  · rw [p]; with_unfolding_all rfl
  · rw [List.erase_cons_tail (by simpa using p), List.erase_nil]; with_unfolding_all rfl
/-- The three families' bounds on the head's input. -/
theorem squares_are (D) (g : Menu.wide.Runs w) : let r := w 0 "model/wide" [0]; let f (F : Family) := F.squares.val (ofWeights w) fun _ => 0
    f (ints D) = 4096 * (r + 27649) ^ 2 ∧ f Menu.super = 2270 ^ 2 * Menu.width w ∧ f broad = 4096 * ((r + (2 * Broad.aimed.aim.far + 1)) ^ 2 + 2 ^ 25) := by
  obtain ⟨a, b, c⟩ := squares_eq D
  refine ⟨by simp [a, word, ofWeights]; ring, ?_, by simp [c, word, ofWeights]; ring⟩
  simp only [b, Ex.val_mul, Ex.val_num, Ex.val_sum]
  rw [sum_congr rfl (g := fun j => if j < Menu.width w then 1 else 0) fun j hj => by simpa [Mask.on, Mask.name, ofWeights, Menu.wide] using! g.2 j (Nat.le_of_lt_succ (mem_range.1 hj)), sum_boole, card_run (n := channel.top + 1) (width_le w) fun _ _ => .rfl]
end KL.Menu
