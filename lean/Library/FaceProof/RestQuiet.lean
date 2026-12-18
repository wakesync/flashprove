-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RestQuiet.lean: the client's check after the batch asks few questions, and none of them is a step of a transcript
or the test of a work, on every run, failing runs too.
-/
import FaceProof.RoundSound
import FaceProof.CompilerQueries

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game Counted

local notation "Alg" => DeterministicOracleAlgorithm

variable {α β : Type}

/-! ## Silent questions on every run -/

/-- Under every hash function the program asks only silent questions, and its result satisfies Q. -/
def HushA (x : Alg α) (Q : α → Prop) : Prop := ∀ h : Hash, Silent (asks h x) ∧ Q (x.evaluate h)

/-- The same for a check: Q holds of every result it accepts. -/
def HushC (c : Check α) (Q : α → Prop) : Prop := HushA (OptionT.run c) fun o => ∀ a, o = some a → Q a

/-- The same for a reading, from every file. -/
def HushR (r : Reading α) (Q : α → Prop) : Prop := ∀ file, HushC (StateT.run r file) fun p => Q p.1

private theorem ev_bind (h : Hash) (f : α → Alg β) : ∀ x : Alg α, (x >>= f).evaluate h = (f (x.evaluate h)).evaluate h
  | .done _ => rfl
  | .query i k => ev_bind h f (k (h i))

theorem quiet_tagged {u : ℕ} (hu : u < 128) (two : u ≠ 2) (four : u ≠ 44) (x : Bytes) :
    use (tagged u x) ≠ 2 ∧ use (tagged u x) ≠ 44 := by
  rw [use_tagged hu]; exact ⟨two, four⟩

theorem quiet_even {x : Bytes} (e : x.length % 2 = 0) : use x ≠ 2 ∧ use x ≠ 44 := by
  rw [use_even (by omega)]; omega

theorem HushA.pure' {a : α} {Q : α → Prop} (q : Q a) : HushA (pure a) Q := fun _ => ⟨silent_nil, q⟩

theorem HushA.bind' {x : Alg α} {f : α → Alg β} {P : α → Prop} {Q : β → Prop} (hx : HushA x P)
    (hf : ∀ a, P a → HushA (f a) Q) : HushA (x >>= f) Q := fun h => by
  obtain ⟨s, p⟩ := hx h
  obtain ⟨s', q⟩ := hf _ p h
  rw [asks_bind, ev_bind]
  exact ⟨silent_append.2 ⟨s, s'⟩, q⟩

theorem HushA.hash' {x : Bytes} (quiet : use x ≠ 2 ∧ use x ≠ 44) : HushA (hash x) fun d => d.length = 32 := fun h => by
  refine ⟨by rw [asks_hash]; exact silent_cons.2 ⟨quiet, silent_nil⟩, ?_⟩
  unfold hash
  rw [ev_bind]
  show (digestBytes _).length = 32
  simp [digestBytes, littleEndian]

theorem HushC.pure' {a : α} {Q : α → Prop} (q : Q a) : HushC (pure a : Check α) Q :=
  HushA.pure' fun _ e => Option.some.inj e ▸ q

theorem HushC.failure' {Q : α → Prop} : HushC (failure : Check α) Q := HushA.pure' fun _ e => nomatch e

theorem HushC.bind' {x : Check α} {f : α → Check β} {P : α → Prop} {Q : β → Prop} (hx : HushC x P)
    (hf : ∀ a, P a → HushC (f a) Q) : HushC (x >>= f) Q := by
  unfold HushC
  rw [OptionT.run_bind, Option.elimM]
  refine HushA.bind' hx fun o ho => ?_
  cases o with
  | none => exact HushA.pure' fun _ e => nomatch e
  | some a => exact hf a (ho a rfl)

theorem HushC.lift' {x : Alg α} {Q : α → Prop} (hx : HushA x Q) : HushC (monadLift x : Check α) Q :=
  HushA.bind' hx fun _ q => HushA.pure' fun _ e => Option.some.inj e ▸ q

theorem HushC.guard' (p : Prop) [Decidable p] : HushC (guard p : Check Unit) Any := by
  unfold guard; split
  · exact HushC.pure' trivial
  · exact HushC.failure'

theorem HushR.pure' {a : α} {Q : α → Prop} (q : Q a) : HushR (pure a : Reading α) Q := fun _ => HushC.pure' q

theorem HushR.failure' {Q : α → Prop} : HushR (failure : Reading α) Q := fun _ => HushC.failure'

theorem HushR.bind' {x : Reading α} {f : α → Reading β} {P : α → Prop} {Q : β → Prop} (hx : HushR x P)
    (hf : ∀ a, P a → HushR (f a) Q) : HushR (x >>= f) Q :=
  fun file => HushC.bind' (hx file) fun v hv => hf v.1 hv v.2

theorem HushR.lift' {x : Alg α} {Q : α → Prop} (hx : HushA x Q) : HushR (monadLift x : Reading α) Q :=
  fun _ => HushC.bind' (HushC.lift' hx) fun _ q => HushC.pure' q

theorem HushR.guard' (p : Prop) [Decidable p] : HushR (guard p : Reading Unit) Any := by
  unfold guard; split
  · exact HushR.pure' trivial
  · exact HushR.failure'

theorem HushR.read' (k : ℕ) : HushR (read k) fun m => m.length = k := fun file => by
  show HushC (read k file) _
  unfold read; split
  · next le => exact HushC.pure' (by simp only [List.length_take]; omega)
  · exact HushC.failure'

theorem HushC.whole' {file : Bytes} {r : Reading α} {Q : α → Prop} (hr : HushR r Q) : HushC (Reading.whole file r) Q :=
  HushC.bind' (hr file) fun _ hv => HushC.bind' (HushC.guard' _) fun _ _ => HushC.pure' hv

theorem HushR.mapM' {f : α → Reading β} {R : β → Prop} (hf : ∀ a, HushR (f a) R) :
    ∀ l : List α, HushR (l.mapM f) fun r => ∀ b ∈ r, R b
  | [] => by rw [List.mapM_nil]; exact HushR.pure' fun _ m => nomatch m
  | a :: l => by
    rw [List.mapM_cons]
    exact HushR.bind' (hf a) fun b hb => HushR.bind' (HushR.mapM' hf l) fun r hr => HushR.pure' fun c m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact hb
      · exact hr c m

theorem rest_lookup_length (p : ℕ) : ∀ {l : List (ℕ × Bytes)}, (∀ d ∈ l, d.2.length = 32) →
    ((l.lookup p).getD (littleEndian 32 0)).length = 32
  | [], _ => by simp [littleEndian]
  | (k, v) :: l, long => by
    simp only [List.lookup]
    split
    · exact long _ List.mem_cons_self
    · exact rest_lookup_length p fun e m => long e (List.mem_cons_of_mem _ m)

/-- A climb from nodes of 32 bytes hashes only pairs of 32 bytes, and its nodes have 32 bytes. -/
theorem HushR.climb' : ∀ (height width : ℕ) (known : List (ℕ × Bytes)), (∀ d ∈ known, d.2.length = 32) →
    HushR (climb height width known) fun top => ∀ d ∈ top, d.2.length = 32
  | 0, _, _, long => HushR.pure' long
  | height + 1, width, known, long => by
    unfold climb
    refine HushR.bind' (HushR.mapM' (R := fun p => p.2.length = 32)
      (fun _ => HushR.bind' (HushR.read' 32) fun _ hm => HushR.pure' hm) _) fun neighbours hn => ?_
    have node : ∀ place, (((known ++ neighbours).lookup place).getD (littleEndian 32 0)).length = 32 :=
      fun place => rest_lookup_length place (List.forall_mem_append.2 ⟨long, hn⟩)
    refine HushR.bind' (HushR.mapM' (R := fun p => p.2.length = 32) (fun place => ?_) _)
      fun above ha => HushR.climb' height _ above ha
    split
    · refine HushR.bind' (HushR.lift' (HushA.hash' (quiet_even ?_))) fun _ hd => HushR.pure' hd
      rw [List.length_append, node, node]
    · exact HushR.pure' (node _)

theorem HushR.paths' {leaves : ℕ} {root : Bytes} {digests : List (ℕ × Bytes)} (long : ∀ d ∈ digests, d.2.length = 32) :
    HushR (checkPaths leaves root digests) Any :=
  HushR.bind' (HushR.guard' _) fun _ _ => HushR.bind' (HushR.climb' _ _ _ long) fun _ _ => HushR.guard' _

theorem HushR.leaves' {shape : TreeShape} {root : Bytes} {digests : List (ℕ × Bytes)} (long : ∀ d ∈ digests, d.2.length = 32) :
    HushR (shape.checkLeaves root digests) Any := by
  unfold TreeShape.checkLeaves
  split
  · refine HushR.bind' (P := fun r : List (ℕ × Bytes) => ∀ d ∈ r, d.2.length = 32) ?_ fun _ ha => HushR.paths' ha
    unfold climbFours
    refine HushR.bind' (HushR.mapM' (R := fun p => p.2.length = 32)
      (fun _ => HushR.bind' (HushR.read' 32) fun _ hm => HushR.pure' hm) _) fun neighbours hn => ?_
    have node := fun place => rest_lookup_length place (List.forall_mem_append.2 ⟨long, hn⟩)
    refine HushR.mapM' (R := fun p : ℕ × Bytes => p.2.length = 32) (fun place =>
      HushR.bind' (HushR.lift' (HushA.hash' (quiet_even ?_))) fun _ hd => HushR.pure' hd) _
    simp only [List.length_append, node]
  · exact HushR.paths' long

/-! ## The rest of the client's check -/

variable {Weights Safeguard Verdict : Type}

/-- The rest asks at most three hashes and one path of the slots' tree. -/
theorem few_rest (p : Protocol Weights Safeguard Verdict) (textOnly : Bool) (prompt output : List Token) (files : ProofFiles)
    (batch : Bytes × p.Outcome) : Few (p.clientRest textOnly prompt output files batch) (3 + Nat.clog 2 p.slots) Any := by
  unfold Protocol.clientRest
  refine few_whole ?_
  iterate 5 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  refine step (a := 1) (P := Any) ?_ (fun ⟨_, _⟩ _ => ?_) (by omega)
  · split
    · iterate 2 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
      exact step (liftR (few_hash _)) (fun _ _ => done trivial) (by omega)
    · exact step (guardR _) (fun _ _ => step (few_read _) (fun _ _ => done trivial) (Nat.zero_le _)) (Nat.zero_le _)
  · iterate 2 refine step (liftR (few_hash _)) (fun _ _ => ?_) (by omega)
    exact step (few_paths _ _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) (by rw [List.length_singleton]; omega)

/-- Every question of the rest is silent, under every hash function. -/
theorem hush_rest (p : Protocol Weights Safeguard Verdict) (textOnly : Bool) (prompt output : List Token) (files : ProofFiles)
    (batch : Bytes × p.Outcome) : HushC (p.clientRest textOnly prompt output files batch) Any := by
  unfold Protocol.clientRest
  refine HushC.whole' ?_
  iterate 5 refine HushR.bind' (HushR.read' _) fun _ _ => ?_
  refine HushR.bind' (P := Any) ?_ fun ⟨_, _⟩ _ => ?_
  · split
    · iterate 2 refine HushR.bind' (HushR.read' _) fun _ _ => ?_
      exact HushR.bind' (HushR.lift' (HushA.hash' (quiet_tagged (by omega) (by omega) (by omega) _))) fun _ _ =>
        HushR.pure' trivial
    · exact HushR.bind' (HushR.guard' _) fun _ _ => HushR.bind' (HushR.read' _) fun _ _ => HushR.pure' trivial
  · refine HushR.bind' (HushR.lift' (HushA.hash' (quiet_tagged (by omega) (by omega) (by omega) _))) fun _ _ => ?_
    refine HushR.bind' (HushR.lift' (HushA.hash' (quiet_tagged (by omega) (by omega) (by omega) _))) fun _ hd => ?_
    refine HushR.bind' (HushR.paths' ?_) fun _ _ => HushR.guard' _
    intro e m
    rw [List.mem_singleton.1 m]
    exact hd

/-- The rest asks only silent questions on every run, failing runs too. -/
theorem rest_silent (p : Protocol Weights Safeguard Verdict) (textOnly : Bool) (prompt output : List Token) (files : ProofFiles)
    (batch : Bytes × p.Outcome) (h : Hash) : Silent (asks h (p.clientRest textOnly prompt output files batch).run) :=
  (hush_rest p textOnly prompt output files batch h).1

end FlashProve.Compiler
