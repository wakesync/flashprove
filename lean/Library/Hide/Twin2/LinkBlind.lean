-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkBlind.lean: what a link makes public reads neither the labels nor the salts of the proofs' trees that stay unshown.
-/
import Hide.Twin2.LinkShown
import Hide.Twin2.HitsShownL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict : Type}

theorem shownLink_congr {Name Secret : Type} [DecidableEq Name] {ω ω' : At → Digest} {σ σ' : HeldKey → Bytes} (s : ℕ) (part : Committed Name Secret) (hashes : Bytes) (o : Offline Name)
    (other : ∀ a, whose a = s → (∀ k l, a ≠ trAddr (s, .proof k) l) → ω' a = ω a)
    (lab : ∀ k, ∀ y ∈ pubOf o.moves k, ∀ l, HashCore.Hide.Twin2.Seen y.1 y.2 l → ω (trAddr (s, .proof k) l) = ω' (trAddr (s, .proof k) l))
    (base : ∀ k, (∀ a b, k ≠ .proof a b) → σ k = σ' k) (salt : ∀ k, ∀ y ∈ pubOf o.moves k, y.1.rule.saltLength ≠ 0 → ∀ p ∈ y.2, σ (.proof k p) = σ' (.proof k p)) :
    shownLink ω s part hashes σ o = shownLink ω' s part hashes σ' o := by
  have tree : ∀ {i : Ad → At}, (∀ a, whose (i a) = s ∧ ∀ k l, i a ≠ trAddr (s, .proof k) l) → TL.of ω' i 0 = TL.of ω i 0 := fun h => TL.of_congr fun l => other _ (h _).1 (h _).2
  have anchor := tree (i := At.anchor s) fun _ => ⟨rfl, nofun⟩
  have sealed := tree (i := At.seal s) fun _ => ⟨rfl, nofun⟩
  have copy : copyRootAt ω' s part = copyRootAt ω s part := funext fun c => by rw [copyRootAt, copyRootAt, tree (i := At.copy s (c - 1 + 1)) fun _ => ⟨rfl, nofun⟩]
  have upper : upperAt ω' s part = upperAt ω s part := by
    rw [upperAt, copy]
    exact labRun_congr _ fun e m => by rcases upper_in ω s e m with ⟨_, q⟩ | ⟨_, q⟩ <;> rw [q] <;> exact other _ rfl nofun
  have sa : (fun p => σ (.anchor p)) = fun p => σ' (.anchor p) := funext fun p => base _ nofun
  have proof : shownProof ω s part hashes σ o = shownProof ω' s part hashes σ' o := by
    rw [shownProof, shownProof, upper, HashCore.Hide.Twin2.sealAt, HashCore.Hide.Twin2.sealAt, seenAt, seenAt, sealed, anchor, sa, base .sealed nofun]
    exact proofOf_congr _ _ (fun a h => other _ rfl fun k l e => h k l (by cases e; rfl)) (sameAt_refl ..) fun k y hy => ⟨lab k y hy, salt k y hy⟩
  simp only [shownLink, proof, upper, anchor, sealed, sa, base .sealed nofun]

/-- **What a link shows is blind** to what stays unshown of the proofs' trees. -/
theorem linkNowJ_blind (P : Protocol Weights Safeguard Verdict) (o : List (Offline P.Name)) {ω ω' : At → Digest} {σ σ' : Salts2} (lab : showL P o ω' = showL P o ω) (salt : showU P o σ' = showU P o σ)
    (hashes : Bytes × Bytes) : linkNowJ P ω' σ' (cutAt (fun _ _ => ∅) o) hashes = linkNowJ P ω σ (cutAt (fun _ _ => ∅) o) hashes := by
  obtain ⟨lab, salt⟩ := shown_fixes lab salt
  have key : ∀ s, ∀ p ∈ partAt P s, ∀ y ∈ (cutAt (fun _ _ => ∅) o)[s]?, shownLink ω' s p.2 (hashAt hashes s) (saltsFor σ' s) y = shownLink ω s p.2 (hashAt hashes s) (saltsFor σ s) y := fun s p hp y hy => by
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ o[s]?, z.at (fun _ => ∅) = y := by simpa [cutAt, List.getElem?_zipIdx, Function.comp_def] using hy
    have pub : ∀ k, startPub P o (s, .proof k) = pubOf z.moves k := fun k => by simp only [startPub, Option.mem_def.1 hp, Option.mem_def.1 hz, Option.bind_some, trPub]
    have salts : ∀ k, shownBy trAddr (proofPub P o) (.inl ((s, (keyTr k).1), (keyTr k).2)) → saltsFor σ' s k = saltsFor σ s k := fun k h => by simpa [toSalts, trKey_keyTr] using salt _ h
    refine shownLink_congr s p.2 _ _ (fun a sa x => (lab a fun ⟨⟨s', t⟩, y, hy, l, _, e, _⟩ => ?_).symm) (fun k y hy l sn => lab _ fun ⟨t', y', hy', l', _, e, no⟩ => ?_)
      (fun k no => salts k fun y hy => ?_) fun k y hy _ q hq => salts (.proof k q) fun y' hy' => ?_
    · obtain ⟨⟨k, rfl⟩, -⟩ := proofPub_mem.1 hy
      obtain rfl : s' = s := (whose_tr (s', .proof k) l).symm.trans (e ▸ sa)
      exact x k l e
    · obtain ⟨rfl, rfl⟩ := trAddr_inj e
      have := (proofPub_mem.1 hy').2
      rw [pub] at this; cases Option.mem_unique hy this; exact no sn
    · obtain ⟨⟨j, e⟩, -⟩ := proofPub_mem.1 hy
      cases k <;> first | exact (no _ _ rfl).elim | cases e
    · have := (proofPub_mem.1 hy').2
      erw [pub] at this; cases Option.mem_unique hy this; exact .inl hq
  have a := key 0 _ rfl
  have b := fun part (e : P.safeguard = some part) => key 1 ⟨_, part⟩ (by simp [partAt, e])
  simp only [hashAt, saltsFor, if_true, one_ne_zero, if_false, Option.mem_def] at a b
  unfold linkNowJ
  exact congrArg₂ _ (elim_congr.{0} _ _ _ _ fun y e => a y e) (elim_congr.{1} _ _ _ _ fun part z => elim_congr.{0} _ _ _ _ fun y e => b part z y e)

end FlashProve.Compiler.Twin2
