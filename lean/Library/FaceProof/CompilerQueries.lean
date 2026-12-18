-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompilerQueries.lean: counting the queries of the compiler's programs: trees, transcripts and scripts as rounds.
-/
import FaceProof.CompilerBase

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore

local notation "Alg" => DeterministicOracleAlgorithm

/-- At most n queries on every path, and Q of every result. -/
def FewAlg {α : Type} : Alg α → ℕ → (α → Prop) → Prop
  | .done a, _, Q => Q a
  | .query _ next, n, Q => 0 < n ∧ ∀ d, FewAlg (next d) (n - 1) Q

theorem FewAlg.mono {α : Type} {P Q : α → Prop} (imp : ∀ a, P a → Q a) :
    ∀ {x : Alg α} {a n : ℕ}, FewAlg x a P → a ≤ n → FewAlg x n Q
  | .done _, _, _, h, _ => imp _ h
  | .query _ _, _, _, h, le => ⟨by have := h.1; omega, fun d => FewAlg.mono imp (h.2 d) (by omega)⟩

theorem FewAlg.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → Alg β} :
    ∀ {x : Alg α} {a n : ℕ}, FewAlg x a P → (∀ v, P v → FewAlg (f v) (n - a) Q) → a ≤ n → FewAlg (x.bind f) n Q
  | .done _, _, _, h, k, _ => FewAlg.mono (fun _ => id) (k _ h) (by omega)
  | .query _ _, _, _, h, k, le => ⟨by have := h.1; omega, fun d => FewAlg.bind (h.2 d)
      (fun v hv => FewAlg.mono (fun _ => id) (k v hv) (by have := h.1; omega)) (by omega)⟩

theorem FewAlg.queryBound {α : Type} {Q : α → Prop} : ∀ {x : Alg α} {n : ℕ}, FewAlg x n Q → x.asExperimentStep.QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, h => absurd h.1 (by omega)
  | .query _ _, _ + 1, h => fun d => FewAlg.queryBound (h.2 d)

class Counted (m : Type → Type) [Monad m] where
  Few : {α : Type} → m α → ℕ → (α → Prop) → Prop
  done : ∀ {α : Type} {a : α} {n : ℕ} {Q : α → Prop}, Q a → Few (pure a) n Q
  step : ∀ {α β : Type} {x : m α} {f : α → m β} {a n : ℕ} {P : α → Prop} {Q : β → Prop},
    Few x a P → (∀ v, P v → Few (f v) (n - a) Q) → a ≤ n → Few (x >>= f) n Q
  mono : ∀ {α : Type} {x : m α} {a n : ℕ} {P Q : α → Prop}, Few x a P → (∀ v, P v → Q v) → a ≤ n → Few x n Q

export Counted (Few)
open Counted

instance : Counted Alg := ⟨FewAlg, id, FewAlg.bind, fun h imp le => FewAlg.mono imp h le⟩

instance : Counted Check where
  Few x n Q := FewAlg x.run n fun o => ∀ a, o = some a → Q a
  done h := fun _ e => Option.some.inj e ▸ h
  step h k le := FewAlg.bind h (fun o ho => by
    cases o with
    | none => exact fun _ e => nomatch e
    | some v => exact k v (ho v rfl)) le
  mono h imp le := FewAlg.mono (fun _ ho a e => imp a (ho a e)) h le

instance : Counted _root_.FlashProve.Compiler.Reading where
  Few x n Q := ∀ file, Few (x.run file) n fun r => Q r.1
  done h := fun _ => done (m := Check) h
  step h k le := fun file => step (m := Check) (h file) (fun v hv => k v.1 hv v.2) le
  mono h imp le := fun file => mono (h file) (fun _ => imp _) le

abbrev Any {α : Type} (_ : α) : Prop := True

variable {α β : Type} {n : ℕ} {Q : α → Prop}

theorem few_le {m : Type → Type} [Monad m] [Counted m] {x : m α} {a : ℕ} (h : Few x a Q) (le : a ≤ n) : Few x n Q :=
  mono h (fun _ => id) le

theorem few_mapM {m : Type → Type} [Monad m] [LawfulMonad m] [Counted m] {f : α → m β} {c : ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, Few (f a) c Any) → Few (l.mapM f) (l.length * c) fun r => r.length = l.length
  | [], _ => by rw [List.mapM_nil]; exact done rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul]
    exact step (h a List.mem_cons_self) (fun _ _ => step (few_mapM fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun r hr => done (by rw [List.length_cons, hr])) (by omega)) (by omega)

theorem liftC {x : Alg α} (h : Few x n Q) : Few (monadLift x : Check α) n Q :=
  FewAlg.bind h (fun _ hv _ e => Option.some.inj e ▸ hv) le_rfl
theorem liftR {x : Alg α} (h : Few x n Q) : Few (monadLift x : _root_.FlashProve.Compiler.Reading α) n Q :=
  fun _ => step (m := Check) (liftC h) (fun _ hv => done hv) le_rfl
theorem failC : Few (failure : Check α) n Q := fun _ e => nomatch e
theorem failR : Few (failure : _root_.FlashProve.Compiler.Reading α) n Q := fun _ => failC
theorem guardC (p : Prop) [Decidable p] : Few (guard p : Check Unit) 0 Any := by
  unfold guard; split
  · exact done trivial
  · exact failC
theorem guardR (p : Prop) [Decidable p] : Few (guard p : _root_.FlashProve.Compiler.Reading Unit) 0 Any := by
  unfold guard; split
  · exact done trivial
  · exact failR
theorem few_read (k : ℕ) : Few (read k) 0 Any := fun file => by
  show Few (read k file) _ _
  unfold read; split
  · exact done trivial
  · exact failC
theorem few_whole {file : Bytes} {r : _root_.FlashProve.Compiler.Reading α} (h : Few r n Q) : Few (Reading.whole file r) n Q :=
  step (h file) (fun _ hv => step (guardC _) (fun _ _ => done hv) (Nat.zero_le _)) le_rfl
theorem few_digest (x : Bytes) : Few (digestOf x) 1 Any := ⟨one_pos, fun _ => trivial⟩
theorem few_hash (x : Bytes) : Few (hash x) 1 Any := ⟨one_pos, fun _ => trivial⟩

/-! ## Trees -/

theorem few_climb : ∀ (height width : ℕ) (known : List (ℕ × Bytes)), Few (climb height width known) (known.length * height) Any
  | 0, _, _ => done trivial
  | height + 1, width, known => by
    unfold climb
    refine step (few_mapM (c := 0) fun _ _ => step (few_read _) (fun _ _ => done trivial) le_rfl) (fun _ _ => ?_) (by omega)
    have le : ((known.map (·.1)).map (· / 2)).eraseDups.length ≤ known.length := (length_eraseDups_le2 _).trans (by simp)
    refine step (few_mapM (c := 1) fun _ _ => ?_) (fun above e => few_le (few_climb height _ above) ?_) ?_
    · split
      · exact step (liftR (few_hash _)) (fun _ _ => done trivial) le_rfl
      · exact done trivial
    · have : above.length * height ≤ known.length * height := Nat.mul_le_mul_right _ (e ▸ le)
      rw [Nat.mul_succ known.length]; omega
    · rw [Nat.mul_succ known.length]; omega

theorem few_paths (leaves : ℕ) (root : Bytes) (known : List (ℕ × Bytes)) :
    Few (checkPaths leaves root known) (known.length * Nat.clog 2 leaves) Any :=
  step (guardR _) (fun _ _ => step (few_climb _ _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) le_rfl) (Nat.zero_le _)

theorem clog_fours {shape : TreeShape} (h : shape.InFours) : Nat.clog 2 (shape.leaves / 4) + 1 ≤ Nat.clog 2 shape.leaves := by
  obtain ⟨-, ⟨k, e⟩, p⟩ := h
  have a := Nat.clog_of_two_le one_lt_two (show 2 ≤ shape.leaves by omega)
  have b := Nat.clog_mono_right 2 (show shape.leaves / 4 ≤ (shape.leaves + 2 - 1) / 2 by omega)
  omega

theorem few_checkLeaves (shape : TreeShape) (root : Bytes) (known : List (ℕ × Bytes)) :
    Few (shape.checkLeaves root known) (known.length * Nat.clog 2 shape.leaves) Any := by
  unfold TreeShape.checkLeaves
  split
  · next h =>
    have le : (foursAbove (known.map (·.1))).length ≤ known.length := (length_eraseDups_le2 _).trans (by simp)
    have m := Nat.mul_le_mul_left known.length (clog_fours h)
    rw [Nat.mul_succ] at m
    have c : Few (climbFours known) known.length fun r => r.length ≤ known.length := by
      unfold climbFours
      refine step (few_mapM (c := 0) fun _ _ => step (few_read _) (fun _ _ => done trivial) le_rfl) (fun _ _ => ?_) (by omega)
      exact mono (few_mapM (c := 1) fun _ _ => step (liftR (few_hash _)) (fun _ _ => done trivial) le_rfl) (fun _ e => e ▸ le) (by omega)
    refine step c (fun above e => few_le (few_paths _ _ above) ?_) (by omega)
    have := Nat.mul_le_mul_right (Nat.clog 2 (shape.leaves / 4)) e
    omega
  · exact few_paths _ _ _

/-- A tree of height at most M whose leaves have at most eight parts. -/
def Small (M : ℕ) (shape : TreeShape) : Prop := Nat.clog 2 shape.leaves ≤ M ∧ ∀ c, shape.rule = .parts c → c ≤ 8

theorem few_leaf (rule : LeafRule) (few : ∀ c, rule = .parts c → c ≤ 8) (place : ℕ) (salt content : Bytes) :
    Few (rule.hash place salt content) 9 Any := by
  cases rule with
  | salted _ _ => exact few_le (few_hash _) (by omega)
  | whole => exact few_le (few_hash _) (by omega)
  | parts c =>
    have := few c rfl
    exact step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => few_le (few_hash _) (by rw [List.length_range]; omega))
      (by rw [List.length_range]; omega)

theorem few_opening {M : ℕ} {shape : TreeShape} (small : Small M shape) (root : Bytes) (places : List ℕ) :
    Few (shape.opening root places) (places.length * (M + 11)) Any := by
  have : places.length * Nat.clog 2 shape.leaves ≤ places.length * M := Nat.mul_le_mul_left _ small.1
  rw [Nat.mul_add]
  refine step (few_mapM (c := 9) fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ =>
    step (liftR (few_leaf _ small.2 _ _ _)) (fun _ _ => done trivial) le_rfl) (by omega)) (by omega))
    (fun leaves e => step (few_checkLeaves _ _ _) (fun _ _ => done trivial) ?_) (by omega)
  rw [List.length_map, e]; omega

/-! ## Transcripts and scripts -/

theorem few_chain (state : Bytes) (label : String) (data : Bytes) : Few (chain state label data) 1 (·.pending = []) :=
  step (few_hash _) (fun _ _ => done rfl) le_rfl

theorem few_flush (t : Transcript) : Few t.flush 1 (·.pending = []) := by
  unfold Transcript.flush; split
  · exact done ‹_›
  · exact few_chain _ _ _

theorem few_absorb (t : Transcript) (label : String) (data : Bytes) : Few (t.absorb label data) 2 (·.pending = []) :=
  step (few_flush t) (fun _ _ => few_chain _ _ _) (by omega)

theorem few_absorb_flushed (t : Transcript) (e : t.pending = []) (label : String) (data : Bytes) :
    Few (t.absorb label data) 1 (·.pending = []) := by
  unfold Transcript.absorb Transcript.flush
  rw [if_pos e]
  exact few_chain _ _ _

theorem few_cell (c : Cell) (state : Bytes) : Few (c.value state) 1 Any := by cases c <;> exact few_hash _

end FlashProve.Compiler
