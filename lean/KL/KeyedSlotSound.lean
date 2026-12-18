-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSlotSound.lean: statement 3 if only some slots are opened, at the same errors. The game follows Library/FaceProof/ChargedOnce/Verdicts.lean, whose proof doesn't use that all slots are opened. -/
import KL.KeyedSlot
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
variable {Mode Weights Safeguard Verdict : Type}
namespace OwnSlot
def padded (slots : ℕ) (evidence : List Bytes) : List Bytes := evidence ++ List.replicate (slots - evidence.length) []
theorem take_mapM {α β : Type} {f : α → Option β} : ∀ (k : ℕ) (l : List α) r, l.mapM f = some r → (l.take k).mapM f = some (r.take k)
  | 0, _, _, _ => by simp
  | _ + 1, [], _, e => by cases e; simp
  | k + 1, a :: l, r, e => by
    simp only [List.mapM_cons, List.take_succ_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨b, x, t, y, rfl⟩ := e
    exact ⟨b, x, _, take_mapM k l t y, rfl⟩
section
variable {protocol : Protocol Weights Safeguard Verdict} {check : Check (Bytes × protocol.Outcome)} {textOnly : Bool} {ps : List (List Token)} {o : List Token} {files : ProofFiles} {evidence : List Bytes}
theorem padded_read (h : Hash) (slot : ℕ) : ((Check.at h check).bind fun batch => Check.at h (protocol.readSome evidence batch)).bind (·.lookup slot) =
    ((((protocol.thenAll check textOnly ps o files (padded protocol.slots evidence)).evaluate h).2.take evidence.length).mapM id : Option _).bind (·.lookup slot) := by
  rw [thenAll_evaluate]
  rcases Check.at h check with _ | batch
  · simp
  rw [Option.bind_some, Protocol.readSome, Check.at_bind, Check.at_guard, Option.elim_some]
  dsimp only
  by_cases z : evidence.length ≤ protocol.slots
  · rw [if_pos z, if_pos (by simp [padded]; omega), Option.bind_some, at_mapM, ← List.map_take, option_mapM_id, padded, List.take_left' rfl]
  · rw [if_neg z, if_neg (by simp [padded]; omega)]; simp
/-- What the whole bit check reads, the first files read alone. -/
theorem bitCheck_first {h : Hash} {c files kept verdicts} (e : Check.at h (protocol.bitCheck c files evidence kept) = some verdicts) (k : ℕ) :
    Check.at h (protocol.bitCheckSome c files (evidence.take k) kept) = some (verdicts.take k) := by
  simp only [bitCheck_split, Protocol.bitCheckSome, Protocol.readSome, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff, at_mapM] at e ⊢
  obtain ⟨batch, e1, vs, e2, _, e3, e4⟩ := e
  cases e4
  split at e3; swap; · cases e3
  rename_i p
  have := p.length_eq
  rw [List.length_map, List.length_range, (mem_of_mapM e2).1] at this
  exact ⟨batch, e1, (), if_pos (by simp; omega), take_mapM k _ _ e2⟩
/-- And any one file alone. -/
theorem bitCheck_one {h : Hash} {c files kept verdicts} (e : Check.at h (protocol.bitCheck c files evidence kept) = some verdicts) {i : ℕ} {file} (m : evidence[i]? = some file) :
    ∃ verdict ∈ verdicts[i]?, Check.at h (protocol.bitCheckSome c files [file] kept) = some [verdict] := by
  have one {α β : Type} {f : α → Option β} (l : List α) : ∀ r (i : ℕ) a, l.mapM f = some r → l[i]? = some a → ∃ b ∈ r[i]?, f a = some b := by
    induction l with
    | nil => nofun
    | cons a l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      rintro _ (_ | i) _ ⟨b, x, t, y, rfl⟩ m
      exacts [⟨b, rfl, Option.some.inj m ▸ x⟩, ih t i _ y m]
  simp only [bitCheck_split, Protocol.bitCheckSome, Protocol.readSome, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff, at_mapM] at e ⊢
  obtain ⟨batch, e1, vs, e2, _, e3, e4⟩ := e
  cases e4
  split at e3; swap; · cases e3
  rename_i p
  have := p.length_eq
  rw [List.length_map, List.length_range, (mem_of_mapM e2).1] at this
  obtain ⟨v, a, b⟩ := one _ _ i _ e2 m
  exact ⟨v, a, batch, e1, (), if_pos (by have := (List.getElem?_eq_some_iff.1 m).1; simp; omega), by simp [b]⟩
theorem bitCheckLinked_one {h : Hash} {links c files linkFiles kept keptLinks verdicts} (e : Check.at h (protocol.bitCheckLinked links c files linkFiles evidence kept keptLinks) = some verdicts) {i : ℕ} {file} (m : evidence[i]? = some file) :
    ∃ verdict ∈ verdicts[i]?, Check.at h (protocol.bitCheckSomeLinked links c files linkFiles [file] kept keptLinks) = some [verdict] := by
  simp only [Protocol.bitCheckLinked, Protocol.bitCheckSomeLinked, Check.at_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨x, a, b⟩ := e
  exact (bitCheck_one b m).imp fun _ y => ⟨y.1, x, a, y.2⟩
theorem bitCheckLinked_first {h : Hash} {links c files linkFiles kept keptLinks verdicts} (e : Check.at h (protocol.bitCheckLinked links c files linkFiles evidence kept keptLinks) = some verdicts) (k : ℕ) :
    Check.at h (protocol.bitCheckSomeLinked links c files linkFiles (evidence.take k) kept keptLinks) = some (verdicts.take k) := by
  simp only [Protocol.bitCheckLinked, Protocol.bitCheckSomeLinked, Check.at_bind, Option.bind_eq_some_iff] at e ⊢
  exact e.imp fun _ x => ⟨x.1, bitCheck_first x.2 k⟩
end
end OwnSlot
end FlashProve.Compiler
