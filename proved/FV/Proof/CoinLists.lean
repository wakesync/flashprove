-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- coin_lists.rs: lists that are made entry by entry, and many inverses at once. -/
import FV.Gen.Funs
import FV.Proof.FieldLoop
open Aeneas Aeneas.Std Result Tie fv FV.Field
namespace FV.CoinLists
variable {T C α : Type} {f : C}

/-- Seen through φ, the list is g 0, ..., g (n - 1). -/
def Has (φ : T → α) (l : List T) (n : ℕ) (g : ℕ → α) : Prop := l.map φ = (List.range n).map g

namespace Has
variable {φ : T → α} {l : List T} {n i : ℕ} {g : ℕ → α} {x : T}
theorem length (h : Has φ l n g) : l.length = n := by simpa using congrArg List.length h
theorem get (h : Has φ l n g) (e : l[i]? = some x) : φ x = g i := by
  have lt : i < n := h.length ▸ (List.getElem?_eq_some_iff.1 e).1
  simpa [e, lt] using congrArg (·[i]?) h
theorem push (h : Has φ l n g) (e : φ x = g n) : Has φ (l ++ [x]) (n + 1) g := by
  unfold Has at *; simp [List.range_succ, h, e]
end Has

theorem deref_val (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem listed_spec {I : core.ops.function.Fn C Usize T} {n : Usize} (φ : T → α) (g : ℕ → α)
    (hf : ∀ i : Usize, i.val < n.val → I.call f i ⦃ r => φ r = g i.val ⦄ok) : coin_lists.listed I n f ⦃ r => Has φ r.val n.val g ⦄ok := by
  refine for_inv (fun k s => Has φ s.val k g) rfl ?_
  rintro i s - le h
  unfold coin_lists.listed_loop.body; for_next hi
  · ob hf i hi => y hy; ob o_push _ _ => r hr; oend
    exact ⟨hi, ‹_›, rfl, hr ▸ h.push hy⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem append_spec {I : core.ops.function.Fn C Usize T} {out} {n : Usize} (φ : T → α) (g : ℕ → α)
    (hf : ∀ i : Usize, i.val < n.val → I.call f i ⦃ r => φ r = g i.val ⦄ok) :
    coin_lists.append I out n f ⦃ r => r.val.map φ = out.val.map φ ++ (List.range n.val).map g ⦄ok := by
  refine for_inv (fun k s => s.val.map φ = out.val.map φ ++ (List.range k).map g) (by simp) ?_
  rintro i s - le h
  unfold coin_lists.append_loop.body; for_next hi
  · ob hf i hi => y hy; ob o_push _ _ => r hr; oend
    exact ⟨hi, ‹_›, rfl, by simp [hr, h, hy, List.range_succ]⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem running_spec {I : core.ops.function.Fn C Usize field.F} {n : Usize} {start} (g : ℕ → Z)
    (hf : ∀ i : Usize, I.call f i ⦃ r => z r = g i.val ⦄ok) :
    coin_lists.running I start n f ⦃ r => Has z r.val (n.val + 1) fun j => z start * ∏ i ∈ Finset.range j, g i ⦄ok := by
  let G (j) := z start * ∏ i ∈ Finset.range j, g i
  unfold coin_lists.running
  ob o_add _ _ => m -
  refine ospec_bind (P := fun s => Has z s.1.val n.val G ∧ z s.2 = G n.val) ?_ ?_
  · refine for_inv (fun k s => Has z s.1.val k G ∧ z s.2 = G k) ⟨rfl, by simp [G]⟩ ?_
    rintro i ⟨s, last⟩ - le ⟨h, e⟩
    unfold coin_lists.running_loop.body; for_next hi
    · ob o_push _ _ => r hr; ob hf i => y hy; ob mul_spec _ _ => p hp; oend
      exact ⟨hi, ‹_›, rfl, hr ▸ h.push e, hp.trans (by rw [e, hy]; simp only [G, Finset.prod_range_succ, mul_assoc])⟩
    · oend; rw [show n.val = i.val by scalar_tac]; exact ⟨h, e⟩
  · rintro ⟨s, last⟩ ⟨h, e⟩
    exact ospec_mono (o_push _ _) fun r hr => hr ▸ h.push e

theorem around {K : Type} [CommMonoid K] (a : ℕ → K) {n j : ℕ} (h : j < n) :
    (∏ i ∈ Finset.range j, a i) * a j * ∏ i ∈ Finset.range (n - 1 - j), a (n - 1 - i) = ∏ i ∈ Finset.range n, a i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - 1 - j, by omega⟩
  rw [Finset.prod_range_add, Finset.prod_range_succ, ← Finset.prod_range_reflect _ m, show j + 1 + m - 1 - j = m by omega]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => congrArg a (by have := Finset.mem_range.1 hi; omega))

@[step] theorem inverses_spec (a : Slice field.F) : coin_lists.inverses a ⦃ r => Has z r.val a.val.length fun j => (zs a.val j)⁻¹ ⦄ok := by
  have : Fact HashCore.F128.p128.Prime := ⟨HashCore.F128.p128_prime⟩
  unfold coin_lists.inverses
  ob running_spec (zs a.val) (fun i => ospec_mono (o_sidx a i) fun _ h => (zs_of_some h).symm ▸ rfl) => left hl
  ob o_sidx _ _ => p hp; ob is_zero_spec _ => b hb; ob o_assert _ => _ ne; ob inverse_spec _ => q hq
  rw [deref_val] at hp
  have ne : z p ≠ 0 := by simpa [hb] using ne
  refine ospec_bind (running_spec (fun i => zs a.val (a.val.length - 1 - i)) fun i => ?_) fun right hr => ?_
  · closure; ob o_sub _ _ => m ⟨-, hm⟩; ob o_sub _ _ => k ⟨-, hk⟩
    exact ospec_mono (o_sidx _ _) fun y h => by rw [hk, hm] at h; exact zs_of_some h
  refine listed_spec (n := a.len) _ _ fun j (hj : _ < a.val.length) => ?_
  closure; ob o_sidx _ _ => x hx; ob o_sub _ _ => m ⟨-, (hm : _ = a.val.length - 1)⟩; ob o_sub _ _ => k ⟨-, hk⟩; ob o_sidx _ _ => y hy
  rw [deref_val] at hx hy
  refine ospec_mono (mul_spec _ _) fun r h => eq_inv_of_mul_eq_one_left (Eq.trans ?_ (inv_mul_cancel₀ ne))
  have whole : z p = 1 * ∏ i ∈ Finset.range a.val.length, zs a.val i := z_one ▸ hl.get hp
  rw [h, hl.get hx, hr.get hy, hk, hm, hq, z_one]
  generalize (z p)⁻¹ = u
  rw [whole, ← around _ hj]; ring
end FV.CoinLists
