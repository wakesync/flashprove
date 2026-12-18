-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceFile.lean: the files' layer for one-time files under a key. -/
import KL.DeskLink
import KL.PathsOnce
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function Paths
open Quick.Run (L)
variable {A : Type} {h : Hash} {s : List Bytes} {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
  (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
theorem with_kept {part : Committed ℕ A} {configuration label rounds more c w x} (e : Check.at h (firstWith { part with configuration, label, rounds } more s c w) = some x) :
    Check.at h (part.first s c w (some ((part.keep c w).evaluate h))) = some x := by
  simp only [firstWith, Committed.first, Reading.at_whole, Reading.at_bind, Reading.at_read, Reading.at_liftM, Reading.at_guard, Option.bind_some, if_true, reduceCtorEq, if_false, finished, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Reading.at_pure] at e ⊢
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, _, ⟨g, rfl⟩, _, -, rfl⟩, -, rfl⟩ := e
  exact ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, _, ⟨g, rfl⟩, ((), []), rfl, rfl⟩, rfl, rfl⟩
include hH
theorem link_rest (part : Committed ℕ A) (c n) : ∃ rest : Bytes × Bytes × Bytes → Check (Link ℕ), (∀ w k, part.check s c w (L n) k = part.first s c w k >>= rest) ∧
    ∀ configuration label q w more, let own := { part with configuration, label }; link H C own q c w n more = (first H C own q c w more).bind fun x => Check.at h (rest x) := by
  refine ⟨_, fun _ _ => rfl, fun _ _ _ _ _ => congrArg _ (funext fun q => Eq.symm ((Sim.whole (f := id) ?_).trans Option.map_id'))⟩
  exact Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (.guard .rfl) fun _ => .ask <| Sim.bind (pathL_sim hH _ _ _ _) fun _ =>
    Sim.bind (takeL_sim _) fun _ => Sim.bind (.guard .rfl) fun _ => .ask <| .ask <| .pure (by simp only [hashL_eq hH]; rfl)
include hC
theorem firstWith_eq (part : Committed ℕ A) {rounds} (e : ∀ o, part.rounds s o = (rounds o).rounds) (more c w) : Check.at h (firstWith part more s c (L w)) = first H C part rounds c w more := by
  have inj (d : Digest) : digestBytes d = digestBytes c ↔ d = c := ⟨fun e => HashCore.digOfDigest_injective <| BitVec.eq_of_toNat_eq <| by
    have := congrArg HashCore.ofLE e; simpa only [digestBytes_eq, HashCore.Dig.bytes, Quick.Run.ofLE_le, Nat.mod_eq_of_lt (BitVec.isLt _)] using this, fun e => e ▸ rfl⟩
  refine (Sim.whole (f := id) ?_).trans Option.map_id'
  refine Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => .ask <|
    Sim.bind (.guard ?_) fun _ => .ask <| Sim.bind (f := id) ?_ fun _ => .pure rfl
  · rw [← inj, hashL_eq hH, Committed.commitment, evaluate_bind, fileHashes_eq hH]; rfl
  · rw [fileHashes_eq hH, e]; exact Sim.bind (unsealed_sim hH _ _) fun _ => Sim.bind (start_sim hH hC _ _ _ _) fun _ => .guard .rfl
/-- **Under a key, the files give the link that the program finds with the key's root.** -/
theorem under_eq (K : Once ℕ) (part : Committed ℕ A) (l : LinkProof ℕ) {once again} (e : ∀ o, K.rounds s o = (once o).rounds) (e' : ∀ o, K.link s o = (again o).rounds) (c w later n) :
    ((Check.at h (K.under part l s c (L w) (Option.map L later))).bind fun q => Check.at h (part.check s c q.1 (L n) q.2)) =
      linked H C (K.tagged part) l.label once again c w later n [(K.name, K.shape, K.root)] := by
  have hd (a : ByteArray) : (L (a.extract 0 1)).head? = (L a).head? := by simp [L, ByteArray.extract, ByteArray.copySlice, List.head?_take]
  obtain ⟨rest, a, b⟩ := link_rest (s := s) (C := C) hH part c n
  have one := firstWith_eq hH hC (K.keyed part) e [(K.name, K.shape, K.root)] c w
  simp only [Once.under, Once.first, linked, hd, Check.at_bind, Check.at_guard]
  split; swap; rfl
  replace b := fun label => b K.configuration label
  cases later with
  | none =>
    refine Eq.trans ?_ ((b part.label once w _).trans (congrArg (Option.bind · _) one.symm)).symm
    cases x : Check.at h (firstWith (K.keyed part) [(K.name, K.shape, K.root)] s c (L w)); rfl
    simp only [Option.map_none, Option.bind_some, Check.at_bind, Check.at_liftM, Check.at_pure, a, with_kept (label := part.label) x]
  | some f =>
    rw [show first H C (K.tagged part) once c w _ = _ from one.symm]
    simp only [Option.map_some, Check.at_bind, Check.at_guard, Option.bind_some, Check.at_liftM, Check.at_pure]
    cases Check.at h (firstWith (K.keyed part) [(K.name, K.shape, K.root)] s c (L w)); · simp
    by_cases g : (L f).head? = some 1 <;> simp only [g, if_true, if_false, false_and, Option.bind_some, Option.bind_none, Option.isSome_some, and_self]
    refine Eq.trans ?_ ((b l.label again f []).trans (congrArg (Option.bind · _) (first_eq hH hC (K.linked part l) e' c f).symm)).symm
    cases x : Check.at h ((K.linked part l).first s c (L f) none); rfl
    simp only [Option.bind_some, a, Check.at_bind, with_kept (part := part) (configuration := K.configuration) (label := l.label) (rounds := K.link) (more := []) x]
end KL.File
