-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundFamily.lean: what the first step of a one-time proof and of a batch fix in a log, and that it stays as it is.
-/
import FaceProof.RoundRun
import FaceProof.RoundGame
import FaceProof.RoundSealed

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name Secret : Type} {X : Bytes → List Dig} {L H : Log}

def labelBytes (label : String) : Bytes := label.toList.map fun letter => letter.toNat.toUInt8

/-- The input carries the label. -/
def Starts (label : String) (x : Bytes) : Prop :=
  (x.drop 32).take (4 + (labelBytes label).length) = littleEndian 4 (labelBytes label).length ++ labelBytes label

theorem length_littleEndian (k n : ℕ) : (littleEndian k n).length = k := by simp [littleEndian]

theorem firstInput_eq (label : String) (st : Bytes) : ∃ t, firstInput label st =
    littleEndian 32 0 ++ (littleEndian 4 (labelBytes label).length ++ (labelBytes label ++ (st ++ t))) := by
  obtain ⟨t, e, -⟩ := hInput_eq 2 (littleEndian 32 0 ++ littleEndian 4 (labelBytes label).length ++ labelBytes label ++ st)
  exact ⟨t, by rw [firstInput, tagged_eq]; exact e.trans (by simp)⟩

theorem use_firstInput (label : String) (st : Bytes) : use (firstInput label st) = 2 := by
  rw [firstInput, tagged_eq]; exact use_hInput (by omega) _

theorem starts_first (label : String) (st : Bytes) : Starts label (firstInput label st) := by
  obtain ⟨t, e⟩ := firstInput_eq label st
  rw [Starts, e, List.drop_left' (length_littleEndian _ _), ← List.append_assoc,
    List.take_left' (by rw [List.length_append, length_littleEndian])]

def ShortLabel (label : String) : Prop := label.length < 2 ^ 32 ∧ ∀ letter ∈ label.toList, letter.toNat < 256

theorem eq_of_starts {a b : String} {st : Bytes} (ha : ShortLabel a) (hb : ShortLabel b) (s : Starts a (firstInput b st)) : a = b := by
  obtain ⟨t, e⟩ := firstInput_eq b st
  rw [Starts, e, List.drop_left' (length_littleEndian _ _)] at s
  have la : (labelBytes a).length < 256 ^ 4 := by rw [labelBytes, List.length_map, String.length_toList]; exact ha.1
  have lb : (labelBytes b).length < 256 ^ 4 := by rw [labelBytes, List.length_map, String.length_toList]; exact hb.1
  have e4 := congrArg (List.take 4) s
  rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' (length_littleEndian _ _),
    List.take_left' (length_littleEndian _ _), littleEndian_eq] at e4
  have el := le_inj lb la e4
  rw [← el, ← List.append_assoc, List.take_left' (by rw [List.length_append, length_littleEndian]),
    List.append_cancel_left_eq] at s
  apply String.toList_inj.1
  refine List.ext_getElem (by simpa [labelBytes] using el.symm) fun i h1 h2 => ?_
  have := congrArg (fun l : Bytes => (l[i]?).map UInt8.toNat) s
  simp only [labelBytes, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
    Option.some.injEq, Nat.toUInt8_eq, UInt8.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (hb.2 _ (List.getElem_mem _)), Nat.mod_eq_of_lt (ha.2 _ (List.getElem_mem _))] at this
  exact Char.toNat_inj.1 this.symm

/-- Bytes inside the statement of a first step. -/
theorem first_take (label : String) (a b c : Bytes) {n k : ℕ} (e : 36 + (labelBytes label).length + a.length = n)
    (l : b.length = k) : ((firstInput label (a ++ (b ++ c))).drop n).take k = b := by
  obtain ⟨t, q⟩ := firstInput_eq label (a ++ (b ++ c))
  have : firstInput label (a ++ (b ++ c)) =
      (littleEndian 32 0 ++ littleEndian 4 (labelBytes label).length ++ labelBytes label ++ a) ++ (b ++ (c ++ t)) := by
    rw [q]; simp
  rw [this, List.drop_left' (by simp only [List.length_append, length_littleEndian]; omega), List.take_left' l]

theorem first_digAt (label : String) (a b c : Bytes) {n : ℕ} (e : 36 + (labelBytes label).length + a.length = n)
    (l : b.length = 32) : digAt (firstInput label (a ++ (b ++ c))) n = Dig.ofBytes b :=
  congrArg Dig.ofBytes (first_take label a b c e l)

theorem tagged_digAt (u : ℕ) (a b c : Bytes) {n : ℕ} (e : a.length = n) (l : b.length = 32) :
    digAt (tagged u (a ++ (b ++ c))) n = Dig.ofBytes b := by
  have := digAt_hInput u a c (Dig.ofBytes b) e
  rwa [bytes_ofBytes l, ← tagged_eq] at this

/-! ## One committed secret -/

variable (part : Committed Name Secret)

/-- Where the options stand in the first step of the one-time proof. -/
def Committed.at : ℕ := 36 + (labelBytes part.label).length + (part.configuration.length + 32 * part.publicFiles.length)

def Committed.rootAt : ℕ := part.frame.length + 32 * part.publicFiles.length

def Committed.copyAt (L : Log) (root : Dig) (copy : ℕ) : Oracle :=
  oracleAt L part.copy.2 (digAt (((down L root (Nat.clog 2 part.copies) part.copies (copy - 1)).bind (pre · L)).getD []) 0)

def Committed.spot (string : List Bytes) (errors : Bytes → List ℝ≥0∞) (tied : Oracle → Bytes × Bytes → Oracle → Prop) (L : Log)
    (x : Bytes) : Spot Name :=
  ⟨Bytes, fun index => index.length = part.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ part.copies →
      part.linked index copy values → tied (part.openAt L (digAt x (part.at + 2))) (index, values)
        (part.copyAt L (digAt x (part.at + 34)) copy),
    part.rounds string ((x.drop part.at).take 2), [(part.anchor.1, (part.openAt L (digAt x (part.at + 2))).tail),
      (part.sealName, oracleAt L part.sealShape (digAt x (part.at + 2)))],
    errors ((x.drop part.at).take 2)⟩

/-- Where the anchor's root stands in the step from which the point is drawn. -/
def Committed.pointAt : ℕ := 36 + (labelBytes part.sampleLabel).length

/-- The draw of the point as rounds. -/
def sampling (Name : Type) : Rounds Name Bytes := .coins 1 fun coins => .accept coins.flatten

def Committed.sampleSpot (string : List Bytes) (sampleError : ℝ≥0∞) (errors : Bytes → List ℝ≥0∞)
    (tied : Oracle → Bytes × Bytes → Oracle → Prop) [DecidableEq Name] (L : Log) (x : Bytes) : Spot Name :=
  ⟨Bytes, part.TiesAt string errors tied (oracleAt L part.anchor.2 (digAt x part.pointAt)), sampling Name, [], [sampleError]⟩

/-- The index and the values under the hashes of a head and of a names file. -/
def dataAt (L : Log) (head names : Dig) : Bytes × Bytes :=
  ((unH ((pre head L).getD [])).drop 66, (unH ((pre names L).getD [])).drop 36)

def Committed.namedAt (L : Log) (names : Dig) : Oracle :=
  oracleAt L part.copy.2 (if use ((pre names L).getD []) = 9 then digAt ((pre names L).getD []) 4 else 0)

variable {part}

theorem copyAt_stable {r : Dig} (good : Good X H) (s : L <:+ H) (m : r ∈ seen X L) (ok : part.copy.2.Regular) :
    part.copyAt H r = part.copyAt L r := by
  funext a
  rw [Committed.copyAt, Committed.copyAt, good.down_stable s m]
  cases e : down L r (Nat.clog 2 part.copies) part.copies (a - 1) with
  | none => exact oracleAt_stable good s (zero_seen L) ok
  | some v =>
    rw [Option.bind_some, Option.bind_some, good.pre_stable s (down_seen m e)]
    cases e' : pre v L with
    | none => exact oracleAt_stable good s (zero_seen L) ok
    | some y => exact oracleAt_stable good s (seen_place (pre_some e') (name_mem y)) ok

theorem spot_stable {string errors tied} {x : Bytes} (good : Good X H) (s : L <:+ H) (ok : part.anchor.2.Regular)
    (ok' : part.copy.2.Regular) (m : digAt x (part.at + 2) ∈ seen X L) (m' : digAt x (part.at + 34) ∈ seen X L) :
    part.spot string errors tied L x = part.spot string errors tied H x := by
  rw [Committed.spot, Committed.spot, openAt_stable good s m ok, oracleAt_stable good s m (seal_regular part), copyAt_stable good s m' ok']

theorem does_sampling [DecidableEq Name] {h : Hash} (root file : Bytes) :
    Reading.Does h ((sampling Name).start part.sampleLabel (root ++ part.sampleFrame) []) file ((part.point root).evaluate h) file
      (asks h (part.point root)) := by
  simp only [Rounds.start, sampling, Rounds.run, Reading.does_bind, Reading.does_lift, Reading.does_liftM, does_mapM_lift, Reading.does_pure]
  refine ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨?_, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩ <;>
    simp [Committed.point, Transcript.flush, evaluate_chain, List.range_one, map_eq_pure_bind, -bind_pure_comp]

theorem dataAt_stable {a b : Dig} (good : Good X H) (s : L <:+ H) (m : a ∈ seen X L) (m' : b ∈ seen X L) :
    dataAt H a b = dataAt L a b := by
  rw [dataAt, dataAt, good.pre_stable s m, good.pre_stable s m']

theorem namedAt_stable {b : Dig} (good : Good X H) (s : L <:+ H) (m : b ∈ seen X L) (ok : part.copy.2.Regular)
    (nine : ∀ y, use y = 9 → digAt y 4 ∈ X y) : part.namedAt H b = part.namedAt L b := by
  rw [Committed.namedAt, Committed.namedAt, good.pre_stable s m]
  refine oracleAt_stable good s ?_ ok
  split
  · next u =>
    cases e : pre b L with
    | none => rw [e] at u; exact absurd u (by decide)
    | some y => rw [e] at u; exact seen_place (pre_some e) (extra_mem (nine y u))
  · exact zero_seen L

end FlashProve.Compiler
