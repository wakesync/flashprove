-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EntrySides.lean: each commitment's one-time proof is checked and held alone, so one check of the model serves later keys. -/
import KL.EntrySplit
namespace KL.Klv
open KL.Hash FlashProve FlashProve.Compiler VerifiableInference
variable (k : Kept) (guard log : Bool)
abbrev Kept.halfOf : Half := bif guard then k.papers.guard else k.papers.model
abbrev Kept.stepsOf : (Ahead × Ahead) × Ahead × Ahead := bif guard then (k.guard, k.guardLink) else (k.model, k.link)
abbrev Kept.indexOf : Index := bif guard then k.papers.index else {}
/-- This side's programs read neither kinds nor index. -/
def Kept.lone : Bool := (∀ A ∈ [(k.stepsOf guard).1, (k.stepsOf guard).2], ∀ b, (pick A b).ops.plain) ∧ ∀ i ∈ (k.halfOf guard).part.book.base, i ∉ (k.indexOf guard).made.map (·.1)
/-- All that the check of one side reads, in the model's places. -/
def Kept.side : Kept := let h := k.halfOf guard; let no : Ahead := ⟨.reject, [], [], 0, 0⟩; let lone := k.lone guard
  ⟨⟨h, h.sizes, guard.toNat, 0, 0, 0, [], ⟨[], [], [], [], [], none, .shut⟩, [], ([], none), [], [], if lone then [] else k.papers.kinds, [], ⟨{ question := 0 }, 0, 0, 0⟩, 1, [], #[], if lone then {} else k.indexOf guard, [], [], 0, 0⟩,
    (k.stepsOf guard).1, (k.stepsOf guard).2, (no, no), (no, no), (no, no)⟩
/-- The check of a side: the one-time proof, a link if there is one, and the names. -/
def Kept.head (c : Commitment) (w : ByteArray) (l : Option ByteArray) (n : ByteArray) : Option (Link ℕ) := let T := k.papers; let h := T.model
  File.linked (blake true) (Hash.drawn true) (h.committed guard) (bif guard then "link2" else "link") (once T log T.index h k.model) (tied T log T.index h true k.link) c w l n h.roots
theorem Kept.side_tied (l) : ∀ A ∈ [(k.stepsOf guard).1, (k.stepsOf guard).2], tied (k.side guard).papers log (k.side guard).papers.index (k.halfOf guard) l A = tied k.papers log (k.indexOf guard) (k.halfOf guard) l A := fun A m => by
  by_cases y : k.lone guard
  · obtain ⟨a, b⟩ := of_decide_eq_true y
    rw [show (k.side guard).papers.index = {} from if_pos y]; exact (tied_apart (a A m) b ..).symm
  · rw [show (k.side guard).papers.index = _ from if_neg y]; unfold tied; rw [show (k.side guard).papers.kinds = _ from if_neg y]
/-- **Two sides give the heads.** -/
theorem Kept.heads_ofSides {c c' : Commitment} {f : Shared} {later : Option ByteArray × Option ByteArray} {x y} (a : (k.side false).head false log c f.weights later.1 f.names = some x) (b : (k.side true).head true log c' f.guardWeights later.2 f.guardNames = some y) :
    k.heads log c c' f later (k.papers.lists.isEmpty ∧ later = (none, none)) = some (x, y) := by
  have s g := k.side_tied g log
  have t g c w l n : (k.side g).head g log c w l n = File.linked (blake true) (Hash.drawn true) ((k.halfOf g).committed g) (bif g then "link2" else "link") (once k.papers log (k.indexOf g) (k.halfOf g) (k.stepsOf g).1)
      (tied k.papers log (k.indexOf g) (k.halfOf g) true (k.stepsOf g).2) c w l n (k.halfOf g).roots := by rw [← once_of (s g _ _ (.head _)), ← s g _ _ (.tail _ (.head _))]; rfl
  rw [t] at a b
  simp only [Kept.heads, told_eq]
  split
  · rename_i p; obtain rfl := (of_decide_eq_true p).2
    have u := (Option.ite_none_right_eq_some.1 a).2; have v := (Option.ite_none_right_eq_some.1 b).2
    exact Option.bind_eq_some_iff.2 ⟨_, u, congrArg (Option.map _) v⟩
  · exact Option.bind_eq_some_iff.2 ⟨_, a, congrArg (Option.map _) b⟩
end KL.Klv
namespace KL.Entry
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
def sideNote (program : String) (guard : Bool) : String := s!"build {program}, side {bif guard then "safeguard" else "model"}, {label none}, for join alone"
/-- The ID, with the digest of what the check of this side reads. -/
def sideIds (k : Kept) (guard : Bool) (c : Commitment) : Option (Bytes × Bytes) := let w := writeKept (k.side guard); if readKept w = some (k.side guard) then some (digestBytes c ++ L (blake false w), []) else none
variable (guard : Bool) (text : Option String) (log : Bool) (c c' : Commitment) (build program : String) (digest a : ByteArray)
/-- **klv commit with hold=**, on a kept file or a base. -/
def holdSide (w : ByteArray) (l : Option ByteArray) (n : ByteArray) : Option ByteArray :=
  (if fits text build (noteOf a) ∧ L (blake false a) = L digest then readKept a else none).bind fun k => (sideIds k guard c).bind fun ids => (told "one-time proof" ((k.side guard).head guard log c w l n)).bind fun x =>
    let t := { (k.side guard).thin c c (x, x) with ids }; let b := writeThin t ++ (sideNote program guard).toUTF8
    if readThin b = some t ∧ noteOf b 3 = sideNote program guard then some b else none
def headIn (k : Kept) (digest held : ByteArray) : Option (Link ℕ) :=
  ((if L (blake false held) = L digest ∧ noteOf held 3 = sideNote program guard then readThin held else none).filter (sideIds k guard c = some ·.ids)).map (·.heads.1)
/-- **klv join of two sides**, on a kept file or a base. -/
def joinSides (digest₁ model digest₂ safeguard : ByteArray) : Option ByteArray := let note := noteOf a
  (hold c c' (writeThin · ++ note.toUTF8) readThin ((if fits text build note ∧ L (blake false a) = L digest then readKept a else none).map fun k =>
    (k, (headIn false c program k digest₁ model).bind fun x => (headIn true c' program k digest₂ safeguard).map (x, ·)))).filter (noteOf · 3 = note)
/-- The digests of this side in the two files don't collide. -/
def SidesApart (a a' : ByteArray) : Prop := ∀ k ∈ readKept a, ∀ k' ∈ readKept a', let w := writeKept (k.side guard); let w' := writeKept (k'.side guard); L (blake false w) = L (blake false w') → w = w'
variable {guard text log c c' build program a}
attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits sideNote Kept.head Kept.side
theorem headIn_eq {w l n held k x a' d} (once : holdSide guard text log c build program d a' w l n = some held) (read : readKept a = some k) (found : headIn guard c program k (blake false held) held = some x) (apart : SidesApart guard a a') :
    (k.side guard).head guard log c w l n = some x := by
  simp only [holdSide, sideIds, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at once
  obtain ⟨k', ⟨-, r⟩, _, ⟨u, rfl⟩, y, h, ⟨p, -⟩, e⟩ := once; rw [e] at p
  simp only [headIn, sideIds, p, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq] at found
  obtain ⟨_, ⟨⟨-, rfl⟩, v, same⟩, rfl⟩ := found
  rw [apart k read k' r (List.append_cancel_left (congrArg Prod.fst same)), u] at v
  exact Option.some.inj v ▸ h
/-- **It is the file that hold gives on this file**, with the model's files from the first call and the safeguard's from the second. -/
theorem joinSides_eq {f : Shared} {later : Option ByteArray × Option ByteArray} {text₁ text₂ build₁ build₂ d₁ d₂ a₁ a₂ model safeguard held} (one : holdSide false text₁ log c build₁ program d₁ a₁ f.weights later.1 f.names = some model)
    (two : holdSide true text₂ log c' build₂ program d₂ a₂ f.guardWeights later.2 f.guardNames = some safeguard) (joined : joinSides text c c' build program (blake false a) a (blake false model) model (blake false safeguard) safeguard = some held)
    (apart : SidesApart false a a₁ ∧ SidesApart true a a₂) : holding text log c c' f later build (blake false a) a = some held := by
  unfold holding opening Klv.opened; unfold joinSides at joined
  obtain ⟨j, note⟩ := Option.filter_eq_some_iff.1 joined; obtain ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 j; obtain ⟨k, r, rfl⟩ := Option.map_eq_some_iff.1 u
  obtain ⟨⟨fit, -⟩, r⟩ := Option.ite_none_right_eq_some.1 r
  obtain ⟨_, u, v⟩ := Option.bind_eq_some_iff.1 v; obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨y, s, rfl⟩ := Option.map_eq_some_iff.1 q
  simp only [fit, r, if_true, Option.map_some]
  erw [k.heads_ofSides log (headIn_eq one r p apart.1) (headIn_eq two r s apart.2)]
  exact Option.filter_eq_some_iff.2 ⟨v, note⟩
/-- **A side alone is no held file.** -/
theorem side_unheld {w l n d b} (once : holdSide guard text log c build program d a w l n = some b) (text' id id' build') : held text' id id' build' (blake false b) b = none := by
  simp only [holdSide, sideIds, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at once
  obtain ⟨k', -, _, ⟨-, rfl⟩, y, -, ⟨p, -⟩, e⟩ := once; rw [e] at p
  unfold held; split; swap; rfl
  unfold unheld; rw [if_pos rfl, p]; exact if_neg fun y => by simpa using congrArg (·.2.length) (of_decide_eq_true y)
end KL.Entry
