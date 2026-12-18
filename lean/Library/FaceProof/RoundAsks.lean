-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundAsks.lean: the inputs that the compiler's programs hash under a given hash function, and logs as preimage functions.
-/
import Face.TreeExtractor
import FaceProof.CompilerBase

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {α β : Type} (h : Hash)

/-- The byte strings that a program hashes, in order. -/
def asks : DeterministicOracleAlgorithm α → List Bytes
  | .done _ => []
  | .query x k => (if bitsOfBytes (bytesOfBits x) = x then [bytesOfBits x] else []) ++ asks (k (h x))

@[simp] theorem asks_pure (a : α) : asks h (pure a : DeterministicOracleAlgorithm α) = [] := rfl

@[simp] theorem asks_bind (x : DeterministicOracleAlgorithm α) (f : α → DeterministicOracleAlgorithm β) :
    asks h (x >>= f) = asks h x ++ asks h (f (x.evaluate h)) := by
  show asks h (x.bind f) = _
  induction x with
  | done a => rfl
  | query i k ih => simp only [DeterministicOracleAlgorithm.bind, asks, ih, List.append_assoc]; rfl

@[simp] theorem asks_digestOf (x : Bytes) : asks h (digestOf x) = [x] := by
  rw [digestOf_eq]; simp [asks, bytesOfBits_bitsOfBytes]

@[simp] theorem asks_hash (x : Bytes) : asks h (hash x) = [x] := by
  rw [_root_.FlashProve.Compiler.hash_eq]; simp [asks, bytesOfBits_bitsOfBytes]

@[simp] theorem asks_mapM (f : α → DeterministicOracleAlgorithm β) (l : List α) :
    asks h (l.mapM f) = l.flatMap fun a => asks h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, asks_bind, ih, asks_pure, List.append_nil, List.flatMap_cons]

/-- The check accepts with this result and hashes these inputs. -/
def Check.Does (c : Check α) (a : α) (qs : List Bytes) : Prop := Check.at h c = some a ∧ asks h (OptionT.run c) = qs

/-- The reading accepts with this result, leaves this rest and hashes these inputs. -/
def Reading.Does (r : _root_.FlashProve.Compiler.Reading α) (file : Bytes) (a : α) (rest : Bytes) (qs : List Bytes) : Prop :=
  Check.Does h (StateT.run r file) (a, rest) qs

variable {h} {file rest : Bytes} {qs : List Bytes} {a a' : α} {b : β}

theorem Check.does_pure : Check.Does h (pure a) a' qs ↔ a' = a ∧ qs = [] :=
  ⟨fun ⟨x, y⟩ => ⟨(Option.some.inj x).symm, y.symm⟩, fun ⟨x, y⟩ => by subst x y; exact ⟨rfl, rfl⟩⟩

theorem Check.does_failure : Check.Does h (failure : Check α) a qs ↔ False := ⟨fun ⟨x, _⟩ => (nomatch x), False.elim⟩

theorem Check.does_bind {x : Check α} {f : α → Check β} :
    Check.Does h (x >>= f) b qs ↔ ∃ a q q', Check.Does h x a q ∧ Check.Does h (f a) b q' ∧ qs = q ++ q' := by
  have e : asks h (OptionT.run (x >>= f)) = asks h (OptionT.run x) ++
      asks h (match Check.at h x with | some a => OptionT.run (f a) | none => pure none) := by
    refine (asks_bind h (OptionT.run x) _).trans (congrArg _ ?_)
    unfold Check.at
    cases DeterministicOracleAlgorithm.evaluate h (OptionT.run x) <;> rfl
  unfold Check.Does
  rw [Check.at_bind, e]
  cases Check.at h x with
  | none => simp
  | some a => simp [eq_comm]

theorem Check.does_lift {x : DeterministicOracleAlgorithm α} :
    Check.Does h (monadLift x) a qs ↔ a = x.evaluate h ∧ qs = asks h x := by
  have e : asks h (OptionT.run (monadLift x : Check α)) = asks h x := (asks_bind h x _).trans (List.append_nil _)
  unfold Check.Does
  rw [Check.at_monadLift, e]
  simp [eq_comm]

theorem Check.does_liftM {x : DeterministicOracleAlgorithm α} :
    Check.Does h (liftM x) a qs ↔ a = x.evaluate h ∧ qs = asks h x := Check.does_lift

theorem Check.does_guard {p : Prop} [Decidable p] {u : Unit} : Check.Does h (guard p) u qs ↔ p ∧ qs = [] := by
  unfold guard; split
  · simp [Check.does_pure, *]
  · simp [Check.does_failure, *]

theorem Reading.does_pure : Reading.Does h (pure a) file a' rest qs ↔ a' = a ∧ rest = file ∧ qs = [] :=
  (Check.does_pure (a := (a, file))).trans (by simp [and_assoc])

theorem Reading.does_failure : Reading.Does h (failure : _root_.FlashProve.Compiler.Reading α) file a rest qs ↔ False := Check.does_failure

theorem Reading.does_bind {x : _root_.FlashProve.Compiler.Reading α} {f : α → _root_.FlashProve.Compiler.Reading β} : Reading.Does h (x >>= f) file b rest qs ↔
    ∃ a mid q q', Reading.Does h x file a mid q ∧ Reading.Does h (f a) mid b rest q' ∧ qs = q ++ q' :=
  (Check.does_bind (x := StateT.run x file) (f := fun r => StateT.run (f r.1) r.2)).trans Prod.exists

theorem Reading.does_lift {x : DeterministicOracleAlgorithm α} :
    Reading.Does h (monadLift x) file a rest qs ↔ a = x.evaluate h ∧ rest = file ∧ qs = asks h x :=
  (Check.does_bind (x := (monadLift x : Check α)) (f := fun r => pure (r, file))).trans (by
    simp [Check.does_lift, Check.does_pure, and_assoc])

theorem Reading.does_liftM {x : DeterministicOracleAlgorithm α} :
    Reading.Does h (liftM x) file a rest qs ↔ a = x.evaluate h ∧ rest = file ∧ qs = asks h x := Reading.does_lift

theorem Reading.does_guard {p : Prop} [Decidable p] {u : Unit} :
    Reading.Does h (guard p) file u rest qs ↔ p ∧ rest = file ∧ qs = [] := by
  unfold guard; split
  · simp [Reading.does_pure, *]
  · simp [Reading.does_failure, *]

theorem Reading.does_read {n : ℕ} {m : Bytes} :
    Reading.Does h (read n) file m rest qs ↔ m.length = n ∧ file = m ++ rest ∧ qs = [] := by
  show Check.Does h (if n ≤ file.length then pure (file.take n, file.drop n) else failure) _ _ ↔ _
  split
  · rw [Check.does_pure, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; simp [*]
    · rintro ⟨rfl, rfl, rfl⟩; simp
  · next z =>
    rw [Check.does_failure]
    refine ⟨False.elim, ?_⟩
    rintro ⟨rfl, rfl, -⟩; simp at z

theorem Reading.does_whole {r : _root_.FlashProve.Compiler.Reading α} : Check.Does h (Reading.whole file r) a qs ↔ Reading.Does h r file a [] qs := by
  unfold Reading.whole
  simp only [Check.does_bind, Check.does_guard, Check.does_pure, Prod.exists]
  constructor
  · rintro ⟨_, _, q, _, x, ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rw [List.append_nil, List.append_nil]; exact x
  · exact fun x => ⟨a, [], qs, [], x, ⟨(), [], [], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, by simp⟩

/-- The log holds the inputs with their answers. -/
def Logged (h : Hash) (H : Log) (qs : List Bytes) : Prop := ∀ y ∈ qs, (y, fn h y) ∈ H

/-- No input is a step of a transcript or the test of a work. -/
def Silent (qs : List Bytes) : Prop := ∀ y ∈ qs, use y ≠ 2 ∧ use y ≠ 44

@[simp] theorem logged_nil {H : Log} : Logged h H [] := fun _ m => nomatch m
@[simp] theorem logged_cons {H : Log} {y : Bytes} : Logged h H (y :: qs) ↔ (y, fn h y) ∈ H ∧ Logged h H qs := List.forall_mem_cons
@[simp] theorem logged_append {H : Log} {q : List Bytes} : Logged h H (q ++ qs) ↔ Logged h H q ∧ Logged h H qs :=
  List.forall_mem_append
@[simp] theorem silent_nil : Silent [] := fun _ m => nomatch m
@[simp] theorem silent_cons {y : Bytes} : Silent (y :: qs) ↔ (use y ≠ 2 ∧ use y ≠ 44) ∧ Silent qs := List.forall_mem_cons
@[simp] theorem silent_append {q : List Bytes} : Silent (q ++ qs) ↔ Silent q ∧ Silent qs := List.forall_mem_append

/-- A log as a preimage function on numbers. -/
def preAt (L : Log) (n : ℕ) : Option Bytes := if n < 2 ^ 256 then pre (BitVec.ofNat 256 n) L else none

@[simp] theorem preAt_toNat (L : Log) (d : Dig) : preAt L d.toNat = pre d L := by
  rw [preAt, if_pos d.isLt]; simp

theorem digestAt_eq (x : Bytes) (o : ℕ) : digestAt x o = (digAt x o).toNat := by
  have := ofLE_lt ((x.drop o).take 32)
  have : (256 : ℕ) ^ ((x.drop o).take 32).length ≤ 256 ^ 32 := Nat.pow_le_pow_right (by omega) (List.length_take_le _ _)
  rw [digestAt, digAt, number_eq, Dig.ofBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The oracle under a root in a log. -/
def oracleAt (L : Log) (shape : TreeShape) (root : Dig) : Oracle := shape.oracle (preAt L) root.toNat

/-- In the mean over the answers in U, F is at most G, whatever the other answers are. -/
def Fair (U : Set Bytes) (F G : _root_.HashCore.Game.Fn → ℝ≥0∞) : Prop :=
  ∀ g, avg (fun a : Game.Sh → Dig => F (mix U (ext a) g)) ≤ avg fun a : Game.Sh → Dig => G (mix U (ext a) g)

/-- g with the answer d at x, if x is short. -/
def putAt (g : _root_.HashCore.Game.Fn) (x : Bytes) (d : Dig) : _root_.HashCore.Game.Fn := if x.length ≤ 64 then Function.update g x d else g

/-- Φ is at most Ψ in the mean over the answers not yet given and the newest answer. -/
def FairMean (Φ Ψ : _root_.HashCore.Game.Fn → Log → ℝ≥0∞) : Prop := ∀ x L, ∃ R : Dig → _root_.HashCore.Game.Fn → ℝ≥0∞,
  (∀ d, Fair {y | ¬ Asked ((x, d) :: L) y} (Φ · ((x, d) :: L)) (R d)) ∧
    ∀ g, avg (fun d => R d (putAt g x d)) ≤ avg fun d => Ψ (putAt g x d) ((x, d) :: L)

end FlashProve.Compiler
