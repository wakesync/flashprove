-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
/- Names differ if their numbers do. -/
open KL KL.Spec
namespace Consts
noncomputable def fresh (l : List ℕ) : ℕ → Bool := List.rec (fun _ => true) (fun x _ ih seen => Bool.rec (ih (seen.lor (Nat.shiftLeft 1 x))) false (seen.testBit x)) l
theorem fresh_ok : ∀ {l seen}, fresh l seen → l.Nodup ∧ ∀ x ∈ l, ¬seen.testBit x
  | [], _, _ => ⟨.nil, nofun⟩
  | x :: l, seen, h => by
    change Bool.rec (fresh l (seen ||| 1 <<< x)) false (seen.testBit x) = true at h
    cases e : seen.testBit x <;> rw [e] at h; swap; · cases h
    obtain ⟨a, b⟩ := fresh_ok h; simp only [Nat.testBit_or, Nat.one_shiftLeft, Bool.or_eq_true, not_or, Nat.testBit_two_pow] at b
    exact ⟨List.nodup_cons.2 ⟨fun m => by simpa using (b x m).2, a⟩, List.forall_mem_cons.2 ⟨by simp [e], fun y m => (b y m).1⟩⟩
def nameCode (n : Nm) : ℕ := n.layer * 4093 + n.key.toByteArray.data.toList.foldl (fun a b => a * 256 + b.toNat) 0 % 4093
theorem apart {l : List Nm} (h : fresh (l.map nameCode) 0 = true) : l.Nodup := .of_map _ (fresh_ok h).1
end Consts
