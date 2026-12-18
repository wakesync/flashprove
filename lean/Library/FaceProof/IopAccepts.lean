-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopAccepts.lean: tools for the acceptance of one proof, between the interactive oracle proof and its layout.
-/
import FaceProof.IopStrip
import FaceProof.UnsaltedAccepts

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop.Proof
open Compiler

variable {Name α β : Type}

def bareTree (oracle : TreeShape × Leaves) : Size × (ℕ → Bytes) := (oracle.1.size, fun place => (oracle.2 place).2)

theorem always_mono {p q : β → Prop} (h : ∀ b, p b → q b) : ∀ s : Strategy Name β, s.Always p → s.Always q
  | .done _, x => h _ x
  | .message _ next, x | .oracle _ _ _ next, x | .answer _ _ _ next, x => always_mono h next x
  | .coins _ next, x | .draw _ next, x => fun c g => always_mono h (next c) (x c g)
  | .work _ next, x => fun f => always_mono h (next f) (x f)

theorem coins_range {count : ℕ} {cell : ℕ → Cell} {coins} : Coins ((List.range count).map cell).length coins ↔ Coins count coins := by
  rw [List.length_map, List.length_range]

theorem always_dropped (layout : Layout) (prover : Prover Name β) : ∀ i j k found, (found = false ∨ prover.Drops) →
    (prover.dress layout i j k found).Always fun result => ¬result.2 := by
  induction prover with
  | done result kept => rintro _ _ _ found (rfl | h) <;> simp_all [Prover.dress, Strategy.Always, Prover.Drops]
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ ih => exact fun i j k found h => ih _ _ _ found h
  | toss count next ih =>
    intro i j k found h
    have toss (now) : (tossOf layout count next i j k (found && now)).Always fun result => ¬result.2 := by
      unfold tossOf
      cases layout.cells j
      · exact fun c g => ih c _ _ _ _ (h.imp (by rintro rfl; rfl) (· c g))
      · exact fun c g => ih c _ _ _ _ (h.imp (by rintro rfl; rfl) (· c (coins_range.1 g)))
    rw [dress_toss]; split
    exacts [by simpa using toss true, toss]

variable [DecidableEq Name]

/-- Each word stands in a tree with salts of the right length. -/
def Carried (words : Words Name) (oracles : Oracles Name) : Prop := ∀ name, ∀ word ∈ words.lookup name, ∃ oracle ∈ oracles.lookup name,
  bareTree oracle = word ∧ ∀ place < oracle.1.leaves, oracle.1.rule.saltLength = 0 ∨ (oracle.2 place).1.length = 32

theorem Carried.cons {words : Words Name} {oracles name} (h : Carried words oracles) (size : Size) (rule) (symbols : ℕ → Bytes) {salts : ℕ → Bytes}
    (long : ∀ place, (salts place).length = 32) :
    Carried ((name, size, symbols) :: words) ((name, size.tree rule, (size.tree rule).salted (fun place => ([], symbols place)) salts) :: oracles) := by
  intro other word m
  rw [List.lookup_cons] at m ⊢
  revert m
  cases other == name
  · exact h other word
  · rintro ⟨rfl⟩
    refine ⟨_, rfl, rfl, fun place inside => ?_⟩
    by_cases z : (size.tree rule).rule.saltLength = 0
    exacts [.inl z, .inr (by simp only [TreeShape.salted]; exact long _)]

theorem Carried.opened {words : Words Name} {oracles} (h : Carried words oracles) : ∀ (names : List Name) (opened : List (Size × (ℕ → Bytes))),
    names.map (words.lookup ·) = opened.map some → ∃ trees : List (TreeShape × Leaves), names.map (oracles.lookup ·) = trees.map some ∧
      trees.map bareTree = opened ∧ ∀ oracle ∈ trees, ∀ place < oracle.1.leaves, oracle.1.rule.saltLength = 0 ∨ (oracle.2 place).1.length = 32
  | [], [], _ => ⟨[], rfl, rfl, nofun⟩
  | name :: names, one :: rest, e => by
    obtain ⟨head, tail⟩ := List.cons.inj e
    obtain ⟨trees, found, same, long⟩ := h.opened names rest tail
    obtain ⟨tree, found', same', long'⟩ := h name one head
    exact ⟨tree :: trees, congrArg₂ List.cons found' found, congrArg₂ List.cons same' same, List.forall_mem_cons.2 ⟨long', long⟩⟩

theorem accepts_dress {layout : Layout} {mayDrop : Prop} {agree : β → α → Prop} {agree' : β × Bool → α → Prop} (more : ∀ b a, agree b.1 a → agree' b a)
    (work : ∀ j, layout.work j ≤ 55 ∧ (layout.work j ≠ 0 → mayDrop)) (prover : Prover Name β) :
    ∀ {verifier : Verifier Name α} {words oracles} {salts : ℕ × ℕ → Bytes} (i j k), (∀ index, (salts index).length = 32) → Carried words oracles →
      verifier.Accepts mayDrop agree prover words →
      (verifier.dress layout i j k).Accepts (fun result => mayDrop ∧ ¬result.2) agree' ((prover.dress layout i j k true).salted salts) oracles := by
  have drop (p : Prover Name β) (i j k found salts) (m : mayDrop) (h : found = false ∨ p.Drops) :
      ((p.dress layout i j k found).salted salts).Always fun result => mayDrop ∧ ¬result.2 :=
    (Strategy.always_salted _ _).2 (always_mono (fun _ x => ⟨m, x⟩) _ (always_dropped layout p i j k found h))
  induction prover <;> intro verifier words oracles salts i j k long carried h <;> unfold Verifier.Accepts at h <;>
    (obtain h | h := h; · unfold Rounds.Accepts; exact .inl (drop _ _ _ _ _ _ h.1 (.inr h.2)))
  case done => obtain ⟨outcome, rfl, h⟩ := h; unfold Rounds.Accepts; exact .inr ⟨outcome, rfl, more _ _ h⟩
  case message ih => obtain ⟨rest, rfl, h⟩ := h; unfold Rounds.Accepts; exact .inr ⟨_, rfl, ih i j k long carried h⟩
  case oracle ih =>
    obtain ⟨rest, rfl, h⟩ := h; unfold Rounds.Accepts
    exact .inr ⟨_, rfl, ih (i + 1) j k (fun _ => long _) (carried.cons _ _ _ fun _ => long _) h⟩
  case answer names places next ih =>
    obtain ⟨rest, opened, rfl, found, fits, h⟩ := h
    obtain ⟨trees, found', rfl, salted⟩ := carried.opened names opened found
    unfold Rounds.Accepts
    refine .inr ⟨_, trees, rfl, found', fun tree m place inside => ?_, ?_⟩
    · have := fits _ (List.mem_map_of_mem m) place inside
      exact ⟨this.1, this.2, salted tree m place this.1⟩
    · rw [List.map_map] at h
      exact ih i j (k + 1) long carried h
  case toss count next ih =>
    obtain ⟨rest, rfl, h⟩ := h
    have toss : Rounds.Accepts (fun result : β × Bool => mayDrop ∧ ¬result.2) agree'
        ((layout.cells j).elim (.coins count fun coins => (rest coins).dress layout i (j + 1) k)
          fun cell => .draw ((List.range count).map cell) fun coins => (rest coins).dress layout i (j + 1) k)
        ((tossOf layout count next i j k true).salted salts) oracles := by
      unfold tossOf
      cases layout.cells j <;> unfold Rounds.Accepts
      · exact .inr ⟨_, rfl, fun c g => ih c i (j + 1) k long carried (h c g)⟩
      · exact .inr ⟨_, rfl, fun c g => ih c i (j + 1) k long carried (h c (coins_range.1 g))⟩
    rw [dress_toss, Verifier.dress]
    split
    · exact toss
    · next z =>
      unfold Rounds.Accepts
      refine .inr ⟨_, rfl, (work j).1, toss, ?_⟩
      have := drop (.toss count next) i j k false salts ((work j).2 z) (.inl rfl)
      rw [dress_toss, if_neg z] at this
      exact this false

end FlashProve.Iop.Proof
