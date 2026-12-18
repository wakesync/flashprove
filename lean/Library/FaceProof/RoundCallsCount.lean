-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundCallsCount.lean: counting the compiler's queries that bear a round, for the wider sort of the uses 2, 44 and 100. Trees, seals, coins, draws and the random string make none if the trees are regular;
a step of the transcript makes one, a test of a work one.
-/
import FaceProof.RoundCallsKit
import FaceProof.FixedStringApart2

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

local notation "Alg" => DeterministicOracleAlgorithm
local notation "Rd" => _root_.FlashProve.Compiler.Reading

/-- At most n queries at the uses 2, 44 (they bear a round) and 100 (the readers of tying files; the compiler has none) on every path, and Q of every result. -/
def RcAlg {α : Type} : Alg α → ℕ → (α → Prop) → Prop
  | .done a, _, Q => Q a
  | .query input next, n, Q => ∃ m ≤ n, (EndsInUse [2, 44, 100] input → m < n) ∧ ∀ d, RcAlg (next d) m Q

theorem RcAlg.mono {α : Type} {P Q : α → Prop} (imp : ∀ a, P a → Q a) : ∀ {x : Alg α} {a n : ℕ}, RcAlg x a P → a ≤ n → RcAlg x n Q
  | .done _, _, _, h, _ => imp _ h
  | .query _ _, _, _, ⟨m, le, c, h⟩, le' => ⟨m, le.trans le', fun b => (c b).trans_le le', fun d => RcAlg.mono imp (h d) le_rfl⟩

theorem RcAlg.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → Alg β} {b : ℕ} :
    ∀ {x : Alg α} {a n : ℕ}, RcAlg x a P → (∀ v, P v → RcAlg (f v) b Q) → a + b ≤ n → RcAlg (x.bind f) n Q
  | .done _, _, _, h, k, _ => RcAlg.mono (fun _ => id) (k _ h) (by omega)
  | .query _ _, _, _, ⟨m, le, c, h⟩, k, _ => ⟨m + b, by omega, fun x => by have := c x; omega, fun d => RcAlg.bind (h d) k le_rfl⟩

class Calling (m : Type → Type) [Monad m] where
  Rc : {α : Type} → m α → ℕ → (α → Prop) → Prop
  ret : ∀ {α : Type} {a : α} {n : ℕ} {Q : α → Prop}, Q a → Rc (pure a) n Q
  seqN : ∀ {α β : Type} {x : m α} {f : α → m β} {a b n : ℕ} {P : α → Prop} {Q : β → Prop},
    Rc x a P → (∀ v, P v → Rc (f v) b Q) → a + b ≤ n → Rc (x >>= f) n Q
  widen : ∀ {α : Type} {x : m α} {a n : ℕ} {P Q : α → Prop}, Rc x a P → (∀ v, P v → Q v) → a ≤ n → Rc x n Q

export Calling (Rc)
open Calling

instance : Calling Alg := ⟨RcAlg, id, RcAlg.bind, fun h imp le => RcAlg.mono imp h le⟩

instance : Calling Check where
  Rc x n Q := RcAlg x.run n fun o => ∀ a, o = some a → Q a
  ret h := fun _ e => Option.some.inj e ▸ h
  seqN h k le := RcAlg.bind h (fun o ho => by
    cases o with
    | none => exact fun _ e => nomatch e
    | some v => exact k v (ho v rfl)) le
  widen h imp le := RcAlg.mono (fun _ ho a e => imp a (ho a e)) h le

instance : Calling Rd where
  Rc x n Q := ∀ file, Rc (x.run file) n fun r => Q r.1
  ret h := fun _ => ret (m := Check) h
  seqN h k le := fun file => seqN (m := Check) (h file) (fun v hv => k v.1 hv v.2) le
  widen h imp le := fun file => widen (h file) (fun _ => imp _) le

variable {α β : Type} {Q : α → Prop} {n : ℕ}

/-- No query that bears a round. -/
abbrev Quiet {m : Type → Type} [Monad m] [Calling m] (x : m α) (Q : α → Prop) : Prop := Rc x 0 Q

theorem seq0 {m : Type → Type} [Monad m] [Calling m] {x : m α} {f : α → m β} {P : α → Prop} {R : β → Prop}
    (h : Quiet x P) (k : ∀ v, P v → Rc (f v) n R) : Rc (x >>= f) n R := seqN h k (Nat.zero_add n).le

theorem quiet_any {m : Type → Type} [Monad m] [Calling m] {x : m α} (h : Rc x n Q) : Rc x n Any := widen h (fun _ _ => trivial) le_rfl

theorem quiet_mapM {m : Type → Type} [Monad m] [LawfulMonad m] [Calling m] {f : α → m β} {P : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Quiet (f a) P) → Quiet (l.mapM f) fun r => ∀ b ∈ r, P b
  | [], _ => by rw [List.mapM_nil]; exact ret fun _ hb => nomatch hb
  | a :: l, h => by
    rw [List.mapM_cons]
    exact seq0 (h a List.mem_cons_self) fun _ hv => seq0 (quiet_mapM fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun r hr => ret (List.forall_mem_cons.2 ⟨hv, hr⟩)

theorem rcLiftC {x : Alg α} (h : Rc x n Q) : Rc (monadLift x : Check α) n Q :=
  RcAlg.bind (b := 0) h (fun _ hv _ e => Option.some.inj e ▸ hv) le_rfl
theorem rcLiftR {x : Alg α} (h : Rc x n Q) : Rc (monadLift x : Rd α) n Q :=
  fun _ => seqN (m := Check) (b := 0) (rcLiftC h) (fun _ hv => ret hv) le_rfl
theorem rcFailC : Rc (failure : Check α) n Q := fun _ e => nomatch e
theorem rcFailR : Rc (failure : Rd α) n Q := fun _ => rcFailC
theorem rcGuardC (p : Prop) [Decidable p] : Rc (guard p : Check Unit) n Any := by
  unfold guard; split
  · exact ret trivial
  · exact rcFailC
theorem rcGuardR (p : Prop) [Decidable p] : Rc (guard p : Rd Unit) n Any := by
  unfold guard; split
  · exact ret trivial
  · exact rcFailR
theorem quiet_read (k : ℕ) : Quiet (read k) (·.length = k) := fun file => by
  show Rc (read k file) _ _
  unfold read; split
  · exact ret (List.length_take_of_le ‹_›)
  · exact rcFailC
theorem rc_whole {file : Bytes} {r : Rd α} (h : Rc r n Q) : Rc (Reading.whole file r) n Q :=
  seqN (b := 0) (h file) (fun _ hv => seq0 (rcGuardC _) fun _ _ => ret hv) le_rfl

/-! ## Inputs -/

/-- The bytes bear no round. -/
def Still (x : Bytes) : Prop := use x ≠ 2 ∧ use x ≠ 44 ∧ use x ≠ 100

theorem Still.not {x : Bytes} (still : Still x) : ¬ EndsInUse [2, 44, 100] (bitsOfBytes x) := fun b => by
  have := (endsInUse_bytes (by decide) x).1 b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  unfold Still at still; omega

theorem still_even {x : Bytes} (even : x.length % 2 = 0) : Still x := by
  unfold Still; rw [use_even (Nat.dvd_of_mod_eq_zero even)]; omega

theorem still_tagged {u : ℕ} (small : u < 128) (other : u ≠ 2 ∧ u ≠ 44 ∧ u ≠ 100) (x : Bytes) : Still (tagged u x) := by
  unfold Still; rw [use_tagged small]; exact other

theorem quiet_digest {x : Bytes} (still : Still x) : Quiet (digestOf x) Any :=
  ⟨0, le_rfl, fun b => absurd b still.not, fun _ => trivial⟩

theorem quiet_hash {x : Bytes} (still : Still x) : Quiet (hash x) (·.length = 32) :=
  ⟨0, le_rfl, fun b => absurd b still.not, fun d => digestBytes_has32 d⟩

/-! ## Trees -/

theorem quiet_leaf {shape : TreeShape} (regular : shape.Regular) (place : ℕ) (salt : Bytes) {content : Bytes}
    (length : content.length = shape.leafLength) : Quiet (shape.rule.hash place salt content) (·.length = 32) := by
  unfold TreeShape.Regular at regular
  unfold LeafRule.hash
  split
  · exact quiet_hash (still_tagged (by omega) (by omega) _)
  · rename_i e
    rw [e] at regular
    exact quiet_hash (still_even (by rw [length]; exact Nat.even_iff.1 regular))
  · refine seq0 (quiet_mapM (P := (·.length = 32)) fun _ _ => quiet_hash ?_) fun digests h => quiet_hash ?_
    · split
      · exact still_even (by omega)
      · exact still_tagged (by omega) (by omega) _
    · split
      · exact still_even (even_flatten h)
      · exact still_tagged (by omega) (by omega) _

theorem quiet_climb : ∀ (height width : ℕ) (known : List (ℕ × Bytes)), (∀ n ∈ known, n.2.length = 32) →
    Quiet (climb height width known) Any
  | 0, _, _, _ => ret trivial
  | height + 1, width, known, h => by
    unfold climb
    refine seq0 (quiet_mapM (P := (·.2.length = 32)) fun _ _ => seq0 (quiet_read _) fun _ hv => ret hv) fun neighbours hn => ?_
    have all : ∀ n ∈ known ++ neighbours, n.2.length = 32 := fun n m => (List.mem_append.1 m).elim (h n) (hn n)
    refine seq0 (quiet_mapM (P := (·.2.length = 32)) fun _ _ => ?_) fun above ha => quiet_climb height _ above ha
    split
    · refine seq0 (rcLiftR (quiet_hash (still_even ?_))) fun _ hv => ret hv
      rw [List.length_append, length_node all, length_node all]
    · exact ret (length_node all _)

theorem quiet_paths (leaves : ℕ) (root : Bytes) {known : List (ℕ × Bytes)} (h : ∀ n ∈ known, n.2.length = 32) :
    Quiet (checkPaths leaves root known) Any :=
  seq0 (rcGuardR _) fun _ _ => seq0 (quiet_climb _ _ _ h) fun _ _ => rcGuardR _

theorem quiet_checkLeaves (shape : TreeShape) (root : Bytes) {known : List (ℕ × Bytes)} (h : ∀ n ∈ known, n.2.length = 32) :
    Quiet (shape.checkLeaves root known) Any := by
  unfold TreeShape.checkLeaves
  split
  · refine seq0 (P := fun r : List (ℕ × Bytes) => ∀ n ∈ r, n.2.length = 32) ?_ fun _ ha => quiet_paths _ _ ha
    unfold climbFours
    refine seq0 (quiet_mapM (P := (·.2.length = 32)) fun _ _ => seq0 (quiet_read _) fun _ hv => ret hv) fun neighbours hn => ?_
    have all : ∀ n ∈ known ++ neighbours, n.2.length = 32 := fun n m => (List.mem_append.1 m).elim (h n) (hn n)
    refine quiet_mapM (P := fun p : ℕ × Bytes => p.2.length = 32) fun _ _ => seq0 (rcLiftR (quiet_hash (still_even ?_))) fun _ hv => ret hv
    simp only [List.length_append, length_node all]
  · exact quiet_paths _ _ h

theorem quiet_opening {shape : TreeShape} (regular : shape.Regular) (root : Bytes) (places : List ℕ) :
    Quiet (shape.opening root places) Any := by
  refine seq0 (quiet_mapM (P := (·.2.2.length = 32)) fun _ _ => seq0 (quiet_read _) fun _ _ => seq0 (quiet_read _) fun _ length =>
    seq0 (rcLiftR (quiet_leaf regular _ _ length)) fun _ hv => ret hv) fun leaves h => seq0 (quiet_checkLeaves _ _ ?_) fun _ _ => ret trivial
  intro n m
  obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
  exact h l ml

theorem quiet_cell (state : Bytes) (cell : Cell) : Quiet (cell.value state) Any := by
  cases cell <;> exact quiet_any (quiet_hash (still_tagged (by omega) (by omega) _))

/-! ## Rounds -/

variable {Name : Type}

/-! ## A protocol -/

variable {Secret Weights Safeguard Verdict : Type}

theorem quiet_string (pieces : List Bytes) : Quiet (drawString pieces) Any :=
  quiet_any (quiet_mapM fun _ _ => quiet_hash (still_tagged (by omega) (by omega) _))

theorem quiet_set (file : Bytes) : Rc (set file : Rd PUnit) n Any := fun _ => ret (m := Check) trivial

section part
variable (part : Committed Name Secret)

theorem quiet_fileHashes : Quiet part.fileHashes Any :=
  seq0 (quiet_mapM fun _ _ => quiet_hash (still_tagged (by omega) (by omega) _)) fun _ _ => ret trivial

theorem quiet_commitment (root : Bytes) : Quiet (part.commitment root) Any :=
  seq0 (quiet_fileHashes part) fun _ _ => quiet_digest (still_tagged (by omega) (by omega) _)

end part

end FlashProve.Compiler
