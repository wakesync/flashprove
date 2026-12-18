-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundSealed.lean: the seal of an anchor in a log: what the extractor reads under it, that this stays as it is, and what an accepted opening shows.
-/
import FaceProof.RoundTrees

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name Secret : Type} {X : Bytes → List Dig} {h : Hash} {L H : Log} (part : Committed Name Secret)

/-- The hash input of the seal's leaf. -/
def Committed.sealInput (salt content : Bytes) : Bytes :=
  tagged 1 (content ++ (salt ++ (littleEndian 4 0 ++ littleEndian 2 (leafMark part.sealTree 0))))

/-- The anchor with its sample under the root of a seal. -/
def Committed.openAt (L : Log) (r : Dig) : Oracle :=
  sampled ((((pre r L).getD []).drop 32).take (32 + part.answerLength)) (oracleAt L part.anchor.2 (digAt ((pre r L).getD []) 0))

theorem seal_regular : part.sealShape.Regular := trivial

theorem seal_notFours : ¬ part.sealShape.InFours := fun q => nomatch q.1

theorem seal_hash (salt content : Bytes) : part.sealShape.rule.hash 0 salt content = hash (part.sealInput salt content) := by
  simp [Committed.sealShape, LeafRule.hash, Committed.sealInput]

theorem use_sealInput (salt content : Bytes) : use (part.sealInput salt content) = 1 := use_tagged (by omega) _

theorem sealInput_eq (salt content : Bytes) : ∃ t, part.sealInput salt content = content ++ t := by
  obtain ⟨t, e, -⟩ := hInput_eq 1 (content ++ (salt ++ (littleEndian 4 0 ++ littleEndian 2 (leafMark part.sealTree 0))))
  exact ⟨_, by rw [Committed.sealInput, tagged_eq, e, List.append_assoc]⟩

theorem seal_root (leaf : ℕ → Bytes × Bytes) :
    part.sealShape.root leaf = hash (part.sealInput (leaf 0).1 (leaf 0).2) := by
  rw [← seal_hash]
  simp only [TreeShape.root, if_neg (seal_notFours part)]
  show (do let digests ← (List.range 1).mapM fun place => part.sealShape.rule.hash place (leaf place).1 (leaf place).2
           rootAbove (Nat.clog 2 1) digests) = _
  simp [List.range_one, rootAbove]

theorem point_length (root : Bytes) : ((part.point root).evaluate h).length = 32 := by
  simp [Committed.point, Cell.value, Dig.length_bytes]

variable {part}

theorem anchorRoot_seen {r : Dig} (L : Log) : digAt ((pre r L).getD []) 0 ∈ seen X L := by
  cases e : pre r L with
  | none => exact zero_seen L
  | some y => exact seen_place (pre_some e) (name_mem y)

theorem openAt_stable {r : Dig} (good : Good X H) (s : L <:+ H) (m : r ∈ seen X L) (ok : part.anchor.2.Regular) :
    part.openAt H r = part.openAt L r := by
  rw [Committed.openAt, Committed.openAt, good.pre_stable s m, oracleAt_stable good s (anchorRoot_seen L) ok]

theorem seal_parts {salt root sample : Bytes} (lr : root.length = 32) (ls : sample.length = 32 + part.answerLength) :
    digAt (part.sealInput salt (root ++ sample)) 0 = Dig.ofBytes root ∧
      ((part.sealInput salt (root ++ sample)).drop 32).take (32 + part.answerLength) = sample := by
  obtain ⟨t, e⟩ := sealInput_eq part salt (root ++ sample)
  rw [e, digAt, List.drop_zero, List.append_assoc, List.take_left' lr, List.drop_left' lr, List.take_left' ls]
  exact ⟨rfl, rfl⟩

theorem openAt_seal {salt root sample : Bytes} {d : Dig} (good : Good X H) (m : (part.sealInput salt (root ++ sample), d) ∈ H)
    (lr : root.length = 32) (ls : sample.length = 32 + part.answerLength) :
    part.openAt H d = sampled sample (oracleAt H part.anchor.2 (Dig.ofBytes root)) := by
  rw [Committed.openAt, good.pre m, Option.getD_some, (seal_parts lr ls).1, (seal_parts lr ls).2]

theorem oracleAt_seal {salt content : Bytes} {d : Dig} (good : Good X H) (m : (part.sealInput salt content, d) ∈ H)
    (l : content.length = 64 + part.answerLength) : oracleAt H part.sealShape d = [content] := by
  obtain ⟨t, e⟩ := sealInput_eq part salt content
  have : preAt H d.toNat = some (content ++ t) := by rw [preAt_toNat, good.pre m, e]
  simp only [oracleAt, TreeShape.oracle, TreeShape.leafBelow, if_neg (seal_notFours part)]
  simp only [Committed.sealShape, List.range_one, List.map_cons, List.map_nil, Nat.clog_one_right, nodeBelow,
    Option.bind_some, this, Option.getD_some, ← l, takeD_left]

theorem Reading.does_get {file rest a : Bytes} {qs : List Bytes} :
    Reading.Does h (get : _root_.FlashProve.Compiler.Reading Bytes) file a rest qs ↔ a = file ∧ rest = file ∧ qs = [] := by
  show Check.Does h (pure (file, file)) _ _ ↔ _
  rw [Check.does_pure, Prod.mk.injEq, and_assoc]

theorem Reading.does_set {file rest b : Bytes} {u : PUnit} {qs : List Bytes} :
    Reading.Does h (set b : _root_.FlashProve.Compiler.Reading PUnit) file u rest qs ↔ rest = b ∧ qs = [] := by
  show Check.Does h (pure (PUnit.unit, b)) _ _ ↔ _
  rw [Check.does_pure, Prod.mk.injEq]; simp

/-- The opening of a seal, both ways. -/
theorem does_openSeal {sealRoot file rest : Bytes} {found : List Bytes} {qs : List Bytes} :
    Reading.Does h (part.sealShape.opening sealRoot [0]) file found rest qs ↔ ∃ salt content, salt.length = 32 ∧
      content.length = 64 + part.answerLength ∧ file = salt ++ (content ++ rest) ∧ found = [content] ∧
      sealRoot = (fn h (part.sealInput salt content)).bytes ∧ qs = [part.sealInput salt content] := by
  simp only [TreeShape.opening, List.mapM_cons, List.mapM_nil, seal_hash, bind_assoc, pure_bind, List.map_cons, List.map_nil,
    TreeShape.checkLeaves, if_neg (seal_notFours part), checkPaths]
  simp only [Committed.sealShape, LeafRule.saltLength, Nat.clog_one_right, climb, pure_bind, Reading.does_bind, Reading.does_read,
    Reading.does_liftM, Reading.does_lift, Reading.does_guard, Reading.does_pure, evaluate_hash', asks_hash]
  constructor
  · rintro ⟨salt, _, _, _, ⟨a, rfl, rfl⟩, ⟨c, _, _, _, ⟨b, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨-, rfl, rfl⟩,
      ⟨_, _, _, _, ⟨e, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨salt, c, a, b, rfl, rfl, (e _ List.mem_cons_self).symm, rfl⟩
  · rintro ⟨salt, c, a, b, rfl, rfl, rfl, rfl⟩
    exact ⟨salt, _, _, _, ⟨a, rfl, rfl⟩, ⟨c, _, _, _, ⟨b, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨(), _, _, _, ⟨by simp, rfl, rfl⟩,
      ⟨(), _, _, _, ⟨by simp, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The test of a seal, both ways. -/
theorem does_unseal {sealRoot file rest root : Bytes} {qs : List Bytes} :
    Reading.Does h (part.unseal sealRoot) file root rest qs ↔ ∃ salt answer tail, salt.length = 32 ∧ root.length = 32 ∧
      answer.length = part.answerLength ∧ file = salt ++ ((root ++ ((part.point root).evaluate h ++ answer)) ++ tail) ∧ rest = file ∧
      sealRoot = (fn h (part.sealInput salt (root ++ ((part.point root).evaluate h ++ answer)))).bytes ∧
      qs = part.sealInput salt (root ++ ((part.point root).evaluate h ++ answer)) :: asks h (part.point root) := by
  simp only [Committed.unseal, Reading.does_bind, Reading.does_get, does_openSeal, Reading.does_liftM, Reading.does_lift, Reading.does_guard,
    Reading.does_set, Reading.does_pure]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨salt, c, a, b, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩,
      ⟨_, _, _, _, ⟨e, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rename_i _ tail _
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at e ⊢
    have split : c.take 32 ++ ((part.point (c.take 32)).evaluate h ++ c.drop 64) = c := by
      rw [e, show c.drop 64 = (c.drop 32).drop 32 by simp, List.take_append_drop, List.take_append_drop]
    exact ⟨salt, c.drop 64, tail, a, by simp; omega, by simp; omega, by rw [split], trivial, by rw [split], by rw [split]; simp⟩
  · rintro ⟨salt, answer, tail, a, lr, la, rfl, rfl, rfl, rfl⟩
    have lp := point_length (h := h) part root
    have t : (root ++ ((part.point root).evaluate h ++ answer)).take 32 = root := List.take_left' lr
    refine ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, tail, _, _, ⟨salt, _, a, by simp [*]; omega, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩,
      ⟨(), _, _, _, ⟨?_, rfl, rfl⟩, ⟨⟨⟩, _, _, _, ⟨rfl, rfl⟩, ⟨?_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩ <;>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, t]
    · rw [List.drop_left' lr, List.take_left' lp]
    · simp

end FlashProve.Compiler
