-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedKeys.lean: the salt that an input of one of the four seals holds (its first 32 bytes), read off the input alone; the seals' inputs hold their
salts; the questions of the tree of slots and of the statements' heads hold none. Bytes and programs' questions only: no probability.
-/
import Hide.Twin2.SealedBatch
import Hide.Twin2.Tags
import Hide.Twin2.Fresh

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

/-- The salt that an input of one of the four seals holds: its first 32 bytes. -/
def sealKey (input : BitString) : Option Salt :=
  if h : ∃ salt : Salt, ∃ use ∈ [6, 23, 24, 26], ∃ rest, input = bits (tagged use (littleEndian 32 salt.val ++ rest)) then some h.choose else none

theorem use_small {use : ℕ} (mem : use ∈ [6, 23, 24, 26]) : use < 128 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  omega

theorem littleEndian_length (n v : ℕ) : (littleEndian n v).length = n := by simp [littleEndian]

theorem sealKey_eq (salt : Salt) {use : ℕ} (mem : use ∈ [6, 23, 24, 26]) (rest : Bytes) :
    sealKey (bits (tagged use (littleEndian 32 salt.val ++ rest))) = some salt := by
  have ex : ∃ salt' : Salt, ∃ use' ∈ [6, 23, 24, 26], ∃ rest', bits (tagged use (littleEndian 32 salt.val ++ rest)) =
      bits (tagged use' (littleEndian 32 salt'.val ++ rest')) := ⟨salt, use, mem, rest, rfl⟩
  unfold sealKey
  rw [dif_pos ex]
  obtain ⟨use', mem', rest', e⟩ := ex.choose_spec
  have e2 := (HashCore.Hide.Twin2.tagged_use (use_small mem) (use_small mem') (HashCore.bitsOfBytes_injective e)).2
  have e3 := (List.append_inj e2 (by rw [littleEndian_length, littleEndian_length])).1
  have lt : ∀ s : Salt, s.val < 256 ^ 32 := fun s => by have := s.isLt; omega
  exact congrArg some (Fin.ext (littleEndian_inj (lt _) (lt _) e3)).symm

theorem sealKey_none {input : BitString} (other : ¬ HasUse [6, 23, 24, 26] input) : sealKey input = none := by
  unfold sealKey
  exact dif_neg fun ⟨_, use, mem, _, e⟩ => other ⟨use, mem, _, e⟩

theorem sealKey_other {use : ℕ} (small : use < 128) (other : use ∉ [6, 23, 24, 26]) (x : Bytes) : sealKey (bits (tagged use x)) = none :=
  sealKey_none fun ⟨_, mem, _, e⟩ => other ((HashCore.Hide.Twin2.tagged_use small (use_small mem) (HashCore.bitsOfBytes_injective e)).1 ▸ mem)

theorem sealKey_even {b : Bytes} (even : Even b.length) : sealKey (bits b) = none :=
  sealKey_none fun ⟨_, _, _, e⟩ => HashCore.Hide.Twin2.tagged_even even (HashCore.bitsOfBytes_injective e).symm

variable {Weights Safeguard Verdict : Type}

/-- **Each seal's input holds its salt.** -/
theorem sealKey_input (protocol : Protocol Weights Safeguard Verdict) (seat : Seat) (reply : Digest) (kind : Fin 4) (salt : Salt) :
    sealKey (sealInput protocol seat reply kind salt) = some salt := by
  fin_cases kind
  · simp only [sealInput, resalted, salt32, List.append_assoc]; exact sealKey_eq salt (by simp) _
  · exact sealKey_eq salt (by simp) _
  · exact sealKey_eq salt (by simp) _
  · simp only [sealInput, resalted, salt32, List.append_assoc]; exact sealKey_eq salt (by simp) _

/-! ## Programs whose questions hold no salt -/

variable {α β : Type}

/-- Every question has the property P, every result the property Q. -/
def Calm (P : BitString → Prop) : Alg α → (α → Prop) → Prop
  | .done a, Q => Q a
  | .query x next, Q => P x ∧ ∀ d, Calm P (next d) Q

variable {P : BitString → Prop}

theorem Calm.bind {Q : α → Prop} {R : β → Prop} {f : α → Alg β} : ∀ {x : Alg α}, Calm P x Q → (∀ a, Q a → Calm P (f a) R) → Calm P (x >>= f) R
  | .done _, h, k => k _ h
  | .query _ _, h, k => ⟨h.1, fun d => Calm.bind (h.2 d) k⟩

theorem Calm.pure {Q : α → Prop} {a : α} (h : Q a) : Calm P (pure a : Alg α) Q := h

theorem Calm.imp {Q R : α → Prop} (k : ∀ a, Q a → R a) : ∀ {x : Alg α}, Calm P x Q → Calm P x R
  | .done _, h => k _ h
  | .query _ _, h => ⟨h.1, fun d => Calm.imp k (h.2 d)⟩

theorem Calm.asksOnly {Q : α → Prop} : ∀ {x : Alg α}, Calm P x Q → x.asExperimentStep.AsksOnly P
  | .done _, _ => trivial
  | .query _ _, h => ⟨h.1, fun d => Calm.asksOnly (h.2 d)⟩

theorem Calm.always {Q : α → Prop} : ∀ {x : Alg α}, Calm P x Q → x.asExperimentStep.Always Q
  | .done _, h => h
  | .query _ _, h => fun d => Calm.always (h.2 d)

theorem Calm.hash {b : Bytes} (h : P (bits b)) : Calm P (hash b) fun d => d.length = 32 :=
  ⟨h, fun d => by show (digestBytes d).length = 32; simp [digestBytes, littleEndian]⟩

theorem Calm.mapM {Q : β → Prop} {f : α → Alg β} : ∀ {l : List α}, (∀ a ∈ l, Calm P (f a) Q) → Calm P (l.mapM f) fun r => ∀ b ∈ r, Q b
  | [], _ => by rw [List.mapM_nil]; exact Calm.pure nofun
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a List.mem_cons_self).bind fun b hb => (Calm.mapM fun a m => h a (List.mem_cons_of_mem _ m)).bind fun bs hbs =>
      Calm.pure (List.forall_mem_cons.2 ⟨hb, hbs⟩)

abbrev NoSalt (x : BitString) : Prop := sealKey x = none

theorem calm_levelAbove : ∀ level : List Bytes, (∀ b ∈ level, b.length = 32) → Calm NoSalt (levelAbove level) fun r => ∀ b ∈ r, b.length = 32
  | [], h => h
  | [_], h => h
  | left :: right :: rest, h => by
    unfold levelAbove
    have hl := h left List.mem_cons_self
    have hr := h right (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (Calm.hash (sealKey_even (by rw [List.length_append, hl, hr]; decide))).bind fun _ hv =>
      (calm_levelAbove rest fun b hb => h b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).bind fun _ hs =>
        Calm.pure (List.forall_mem_cons.2 ⟨hv, hs⟩)

theorem calm_levelsAbove : ∀ (height : ℕ) (level : List Bytes), (∀ b ∈ level, b.length = 32) → Calm NoSalt (levelsAbove height level) fun _ => True
  | 0, _, _ => trivial
  | height + 1, level, h => by
    unfold levelsAbove
    exact (calm_levelAbove level h).bind fun above ha => (calm_levelsAbove height above ha).bind fun _ _ => Calm.pure trivial

/-- The tree of slots asks at uses 22 and at nodes of 64 bytes. -/
theorem calm_slotsOf (seals : List Bytes) : Calm NoSalt (slotsOf seals) fun _ => True :=
  (Calm.mapM (Q := fun d => d.length = 32) fun sealed _ => Calm.hash (sealKey_other (by decide) (by decide) sealed)).bind fun digests h =>
    calm_levelsAbove _ digests h

/-! ## What is kept of the release asks at use 9 -/

theorem calm_any : ∀ x : Alg α, Calm (fun _ => True) x fun _ => True
  | .done _ => trivial
  | .query _ next => ⟨trivial, fun d => calm_any (next d)⟩

/-- Whatever comes first. -/
theorem Calm.after {R : β → Prop} (x : Alg α) {f : α → Alg β} (k : ∀ a, Calm (fun _ => True) (f a) R) : Calm (fun _ => True) (x >>= f) R :=
  (calm_any x).bind fun a _ => k a

variable {Name Secret : Type}

def QuietRelease (release : Release Name) : Prop := ∀ copy, Calm NoSalt (release.statement copy) fun _ => True

theorem quiet_release [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) :
    Calm (fun _ => True) (part.release string prover) QuietRelease := by
  unfold Committed.release
  refine Calm.after _ fun anchor => Calm.after _ fun copies => Calm.after _ fun hashes => Calm.after _ fun levels => Calm.after _ fun point =>
    Calm.after _ fun sealed => Calm.after _ fun commitment => Calm.after _ fun files => Calm.after _ fun written => ?_
  obtain ⟨options, proof, ⟨index, values⟩, _⟩ := written
  refine Calm.pure fun copy => ?_
  exact (Calm.hash (sealKey_other (by decide) (by decide) _)).bind fun _ _ => (Calm.hash (sealKey_other (by decide) (by decide) _)).bind fun _ _ => Calm.pure trivial

theorem quiet_pelim [DecidableEq Name] (string : List Bytes) : ∀ (o : Option (Committed Name Secret)) (f : ∀ part, o = some part → part.Prover),
    Calm (fun _ => True) (o.pelim (pure {}) fun part mem => part.release string (f part mem)) QuietRelease
  | none, _ => Calm.pure fun _ => Calm.pure trivial
  | some part, f => quiet_release part string (f part rfl)

/-- The statements' heads of what is kept hold no salt. -/
def QuietKept (kept : Kept) : Prop := ∀ copy, Calm NoSalt (statementsOf kept copy) fun _ => True

theorem quiet_keep (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) : Calm (fun _ => True) (keep protocol committers) QuietKept := by
  unfold keep Protocol.release
  simp only [bind_assoc, pure_bind]
  refine Calm.after _ fun string => (quiet_release _ _ _).bind fun model quiet => ?_
  refine (quiet_pelim string _ _).bind fun safeguard quiet' => Calm.after _ fun _ => Calm.after _ fun _ => Calm.pure fun copy => ?_
  exact (quiet copy).bind fun _ _ => (quiet' copy).bind fun _ _ => Calm.pure trivial

end FlashProve.Compiler.Twin2.Seals
