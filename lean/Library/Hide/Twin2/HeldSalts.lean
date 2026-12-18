-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HeldSalts.lean: all salts of a commitment drawn afresh.
- HeldKey, HeldKey.replace: the ways of Held.Resalts, by key. saltHeld l σ held: the Held with the salts σ at the keys of l, written out (putAll_held).
- held_stable: a law of lists of Held (with anything beside) that each resalting of entry i keeps is kept by drawing all salts of entry i at once.
- What resalting keeps: names, shapes, contents, options, moves, result, so Held.offline.
-/
import Hide.Twin2.Salts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {Name B : Type} [DecidableEq Name]

inductive HeldKey
  | anchor (place : ℕ) | sealed | copy (copy place : ℕ) | proof (oracle place : ℕ)

def HeldKey.replace : HeldKey → Bytes → Held Name → Held Name
  | .anchor place, salt, held => { held with anchor := (held.anchor.1, held.anchor.2.1, held.anchor.2.1.withSalt held.anchor.2.2 place salt) }
  | .sealed, salt, held => { held with sealed := (held.sealed.1, held.sealed.2.1, fun place => (salt, (held.sealed.2.2 place).2)) }
  | .copy number place, salt, held =>
    let (name, shape, leaves) := held.copy number
    if 1 ≤ number ∧ number ≤ held.copies then { held with copy := Function.update held.copy number (name, shape, shape.withSalt leaves place salt) } else held
  | .proof oracle place, salt, held => { held with attempts := held.attempts.withSalt oracle place salt }

omit [DecidableEq Name] in
theorem HeldKey.resalts : ∀ key : HeldKey, Held.Resalts (Name := Name) key.replace
  | .anchor place => .anchor place
  | .sealed => .sealed
  | .copy number place => .copy number place
  | .proof oracle place => .proof oracle place

/-- An oracle with the salts σ at the chosen places. -/
def saltedAt (chosen : ℕ → Prop) (σ : ℕ → Bytes) (o : Name × TreeShape × Leaves) : Name × TreeShape × Leaves :=
  (o.1, o.2.1, fun place => if chosen place ∧ o.2.1.rule.saltLength ≠ 0 ∧ place < o.2.1.leaves then (σ place, (o.2.2 place).2) else o.2.2 place)

def proofKeys (l : List HeldKey) : List (ℕ × ℕ) := l.filterMap fun | .proof oracle place => some (oracle, place) | _ => none

/-- The Held with the salts σ at the keys of the list. -/
def saltHeld (l : List HeldKey) (σ : HeldKey → Bytes) (held : Held Name) : Held Name where
  anchor := saltedAt (.anchor · ∈ l) (fun place => σ (.anchor place)) held.anchor
  sealed := (held.sealed.1, held.sealed.2.1, fun place => if .sealed ∈ l then (σ .sealed, (held.sealed.2.2 place).2) else held.sealed.2.2 place)
  copy number := saltedAt (fun place => .copy number place ∈ l ∧ 1 ≤ number ∧ number ≤ held.copies) (fun place => σ (.copy number place)) (held.copy number)
  copies := held.copies
  attempts second := if second then held.attempts true else ((held.attempts false).1, saltAll (proofKeys l) (fun κ => σ (.proof κ.1 κ.2)) (held.attempts false).2)

omit [DecidableEq Name] in
theorem saltedAt_step {chosen chosen' : ℕ → Prop} {σ : ℕ → Bytes} (o : Name × TreeShape × Leaves) (place : ℕ) (h : ∀ p, chosen' p ↔ p = place ∨ chosen p) :
    ((saltedAt chosen σ o).1, (saltedAt chosen σ o).2.1, (saltedAt chosen σ o).2.1.withSalt (saltedAt chosen σ o).2.2 place (σ place)) = saltedAt chosen' σ o := by
  simp only [saltedAt, TreeShape.withSalt, h]
  refine congrArg _ (congrArg _ (funext fun p => ?_))
  by_cases e : p = place
  · subst e
    split_ifs <;> simp_all
  · split_ifs <;> simp_all

omit [DecidableEq Name] in
theorem putAll_held (σ : HeldKey → Bytes) (held : Held Name) : ∀ l : List HeldKey, putAll HeldKey.replace l σ held = saltHeld l σ held
  | [] => by
    cases held
    simp only [putAll, List.foldr_nil, saltHeld, saltedAt, List.not_mem_nil, false_and, if_false, proofKeys, List.filterMap_nil, saltAll, Held.mk.injEq, true_and]
    funext second; cases second <;> rfl
  | key :: l => by
    show key.replace (σ key) (putAll HeldKey.replace l σ held) = _
    rw [putAll_held σ held l]
    cases key with
    | anchor place =>
      simp only [HeldKey.replace]
      rw [show (saltHeld l σ held).anchor = saltedAt _ _ _ from rfl, saltedAt_step (chosen' := (HeldKey.anchor · ∈ HeldKey.anchor place :: l)) _ place (by simp)]
      simp [saltHeld, proofKeys]
    | sealed => simp [HeldKey.replace, saltHeld, proofKeys]; funext p; split_ifs <;> rfl
    | copy number place =>
      simp only [HeldKey.replace]
      split_ifs with inside
      · have step := saltedAt_step (σ := fun place => σ (.copy number place)) (chosen := fun p => HeldKey.copy number p ∈ l ∧ 1 ≤ number ∧ number ≤ held.copies)
          (chosen' := fun p => HeldKey.copy number p ∈ HeldKey.copy number place :: l ∧ 1 ≤ number ∧ number ≤ held.copies) (held.copy number) place
          (by have : 1 ≤ number ∧ number ≤ held.copies := inside; simp [this])
        simp only [saltHeld, proofKeys, List.mem_cons, reduceCtorEq, false_or, List.filterMap_cons, Held.mk.injEq, true_and, and_true] at step ⊢
        funext n
        by_cases e : n = number
        · subst e; rw [Function.update_self]; exact step
        · simp [e]
      · simp only [saltHeld, proofKeys, List.mem_cons, reduceCtorEq, false_or, List.filterMap_cons, Held.mk.injEq, true_and, and_true] at inside ⊢
        funext n
        by_cases e : n = number
        · subst e; simp [inside]
        · simp [e]
    | proof oracle place =>
      simp only [HeldKey.replace, saltHeld, proofKeys, List.mem_cons, reduceCtorEq, false_or, List.filterMap_cons, Held.mk.injEq, true_and, Attempts.withSalt]
      funext second; cases second <;> rfl

omit [DecidableEq Name] in
/-- **All salts of entry i at once.** -/
theorem held_stable {p : PMF (List (Held Name) × B)} (i : ℕ) {l : List HeldKey} (nodup : l.Nodup)
    (each : ∀ replace, Held.Resalts replace → Stable p (resalt 32 fun salt both => (both.1.modify i (replace salt), both.2))) :
    Stable p fun both => (draws (lawOf (drawBytes 32)) l).map fun σ => (both.1.modify i (saltHeld l σ), both.2) := by
  have put : ∀ (σ : HeldKey → Bytes) (both : List (Held Name) × B) (l : List HeldKey),
      putAll (fun key salt (both : List (Held Name) × B) => (both.1.modify i (HeldKey.replace key salt), both.2)) l σ both = (both.1.modify i (putAll HeldKey.replace l σ), both.2) := fun σ both l => by
    induction l with
    | nil => exact Prod.ext (List.modify_id ..).symm rfl
    | cons key l ih =>
      refine (congrArg (fun b : List (Held Name) × B => (b.1.modify i (HeldKey.replace key (σ key)), b.2)) ih).trans ?_
      simp only [List.modify_modify_eq]; rfl
  have := Stable.all (q := lawOf (drawBytes 32)) nodup fun key _ => each _ key.resalts
  have e : ∀ σ, putAll (HeldKey.replace (Name := Name)) l σ = saltHeld l σ := fun σ => funext (putAll_held σ · l)
  simpa only [put, e] using this

/-! ## What resalting keeps -/

omit [DecidableEq Name] in
theorem bare_saltedAt (chosen σ) (o : Name × TreeShape × Leaves) : bare (saltedAt chosen σ o) = bare o := by
  simp only [bare, saltedAt]
  refine congrArg _ (congrArg _ (funext fun p => ?_))
  split_ifs <;> rfl

variable (l : List HeldKey) (σ : HeldKey → Bytes) (held : Held Name) (τ : Tosses)

theorem play_saltHeld : (saltHeld l σ held).play τ = { held.play τ with sent := sentAll (proofKeys l) (fun κ => σ (.proof κ.1 κ.2)) (held.play τ).sent } := by
  have given : [held.anchor, held.sealed].map bare = [(saltHeld l σ held).anchor, (saltHeld l σ held).sealed].map bare := by
    simp only [List.map_cons, saltHeld, bare_saltedAt, List.map_nil, List.cons.injEq, true_and, and_true]
    refine congrArg (Prod.mk _) (congrArg (Prod.mk _) (funext fun p => ?_))
    dsimp only
    split_ifs <;> rfl
  obtain ⟨more, e, h⟩ := play_congr τ given (saltAll (proofKeys l) (fun κ => σ (.proof κ.1 κ.2)) (held.attempts false).2) [] [] [] rfl
  refine h.trans ?_
  rw [← e, play_saltAll]; rfl

end FlashProve.Compiler.Twin
