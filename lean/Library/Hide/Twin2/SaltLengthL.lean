-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SaltLengthL.lean: salts don't change how long a log is. About definitions, not programs.
-/
import Hide.Twin2.CountsAt
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin Addr

variable {A Name α : Type} (ω : A → Digest) (i : Ad → A)

theorem build_length (k : ℕ) (shape : TreeShape) (leaf : Leaves) : (labRun ω (buildA i k shape leaf)).2.length = (addrs shape).length := by
  rw [labRun_build, lift, List.length_map, ← log_addrs (TL.of ω i k) shape leaf, List.length_map]

theorem build_root (k : ℕ) (shape : TreeShape) (leaf : Leaves) : (labRun ω (buildA i k shape leaf)).1.root = (TL.of ω i k).root shape := by rw [labRun_build]

variable [DecidableEq Name]

theorem run_withSalt (place : ℕ) (salt : Bytes) : ∀ (s : Strategy Name α) (which : ℕ) (t : Transcript) (trees : List (Name × Tree)) (file : Bytes) (c : Ctr),
    (labRun ω (runA i (s.withSalt place salt which) t trees file c)).1.2 = (labRun ω (runA i s t trees file c)).1.2 ∧
      (labRun ω (runA i (s.withSalt place salt which) t trees file c)).2.length = (labRun ω (runA i s t trees file c)).2.length := by
  intro s
  induction s with
  | done _ => exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
  | message _ _ ih => exact fun _ _ _ _ _ => ih ..
  | answer _ _ _ _ ih => intros; simp only [Strategy.withSalt, runA, marked_bind, labRun_bind, List.length_append]; exact ⟨(ih ..).1, congrArg _ (ih ..).2⟩
  | coins _ _ ih => intros; simp only [Strategy.withSalt, runA, labRun_bind, List.length_append]; exact ⟨(ih ..).1, congrArg _ (congrArg _ (ih ..).2)⟩
  | draw _ _ ih | work _ _ ih => intros; simp only [Strategy.withSalt, runA, labRun_bind, List.length_append]; exact ⟨(ih ..).1, congrArg _ (congrArg _ (congrArg _ (ih ..).2))⟩
  | oracle name shape leaves next ih =>
    intro which t trees file c
    cases which with
    | zero =>
      simp only [Strategy.withSalt, runA, labRun_bind, List.length_append, build_length, build_root]
      exact ⟨(run_blind ω i ..).1, congrArg _ (congrArg _ (congrArg _ (run_blind ω i ..).2))⟩
    | succ which => simp only [Strategy.withSalt, runA, labRun_bind, List.length_append]; exact ⟨(ih ..).1, congrArg _ (congrArg _ (ih ..).2)⟩

theorem run_saltAll (σ : ℕ × ℕ → Bytes) (s : Strategy Name α) (t trees file c) : ∀ l : List (ℕ × ℕ),
    (labRun ω (runA i (saltAll l σ s) t trees file c)).1.2 = (labRun ω (runA i s t trees file c)).1.2 ∧
      (labRun ω (runA i (saltAll l σ s) t trees file c)).2.length = (labRun ω (runA i s t trees file c)).2.length
  | [] => ⟨rfl, rfl⟩
  | κ :: l => by
    have a := run_withSalt ω i κ.2 (σ κ) (saltAll l σ s) κ.1 t trees file c
    have b := run_saltAll σ s t trees file c l
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

omit i in
theorem write_salted (i : Bool → Ad → A) (l σ) (held : Held Name) (label statement trees trees') :
    (labRun ω (writeA i (saltHeld l σ held).attempts true label statement trees)).2.length = (labRun ω (writeA i held.attempts true label statement trees')).2.length := by
  rw [← (write_blind ω i held.attempts true label statement trees trees').2.2]
  have r := fun t => run_saltAll ω (i false) (fun κ => σ (.proof κ.1 κ.2)) (held.attempts false).2 t trees [] ⟨0, 1, 0, 0⟩ (proofKeys l)
  simp only [writeA, saltHeld, labRun_bind, labRun_pure, List.length_append, Bool.false_eq_true, if_false, if_true, (r _).1, (r _).2]
  split_ifs <;> rfl

omit i in
theorem held_salted (ω : At → Digest) {Secret : Type} (secret : ℕ) (part : Committed Name Secret) (hashes : Bytes) (l σ) (held : Held Name) :
    (labRun ω (heldA secret part hashes (saltHeld l σ held))).2.length = (labRun ω (heldA secret part hashes held)).2.length := by
  have roots : ∀ h : Held Name, ((List.range part.copies).map fun k => (labRun ω (buildA (At.copy secret (k + 1)) 0 part.copy.2 (h.copy (k + 1)).2.2)).1).zipIdx.map
      (fun b => (labRun ω (ask (At.root secret (b.2 + 1)) (tagged 21 b.1.root))).1) = (List.range part.copies).map fun k => digestBytes (ω (At.root secret (k + 1))) := fun h => by
    refine List.ext_getElem (by simp) fun n _ _ => by simp [labRun_ask]
  simp only [heldA, labRun_bind, labRun_mapM, labRun_pure, List.length_append, List.length_flatMap, build_length, build_root, roots, List.length_nil]
  rw [write_salted]
  · simp [labRun_ask, Function.comp_def]
    rfl

omit i [DecidableEq Name] in
/-- **Both releases.** -/
theorem both_salted {Weights Safeguard Verdict : Type} (protocol : Protocol Weights Safeguard Verdict) (ω : At → Digest) (hashes : Bytes × Bytes) (l) (σ : Salts2)
    (helds : List (Held protocol.Name)) :
    (labRun ω (bothHeld protocol ((helds.modify 0 (saltHeld l σ.1)).modify 1 (saltHeld l σ.2)) hashes)).2.length = (labRun ω (bothHeld protocol helds hashes)).2.length := by
  simp only [bothHeld, labRun_bind, labRun_pure, List.length_append]
  cases protocol.safeguard <;> rcases helds with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [held_salted]

end FlashProve.Compiler.Twin2
