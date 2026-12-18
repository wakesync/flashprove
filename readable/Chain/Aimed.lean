-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Whom the prover of long requests serves. -/
import Direct.HonestBatchKey
noncomputable section
namespace Readable.Chain
open KL Direct Roll Finset
local notation "𝔽" => Direct.F
variable [M : Far] [Setting] (Q : Seating.V) (own : String → Own)
def Served (h : Direct.Hid) (mine : Holder) : Prop := let a := mine.arrays own
  Rolled Q (h.leaves 14) a ∧ (∃ i < clients, ∃ bits : Bool, (∀ j < clients, a "number" [j] = (if j = i ∧ ¬bits then 1 else 0) ∧
    a "reveal" [j] = if j = i ∧ bits then 1 else 0) ∧ (¬bits → a "verdict" [] = 0)) ∧
  mine 0 [] = (["number", "reveal"].map fun name => ∑ r ∈ range clients,
    a name [r] * maskShare Setting.future (fun s i => h.tape (false, s, i)) name r).sum
def Aimed (A : Aim) (L : Direct.Ledger) : Prop := ∀ h, L.good h → ∀ mine, A.serves h mine → Served Q own h mine
variable {Q}
theorem aims (all : requests.V Q = clients) {J : Roll.Job} {m} :
    J.Aims m Q (Chain.readerMask Setting.future) (Served Q (ownOf Q)) := by
  intro R τ h a mine rig asks e _ seat ⟨held, mask⟩ same
  have number {i k} (u : M.terms.keys[i]? = some k) : (ownOf Q k).number = i + 1 :=
    (own_number u).2 ▸ ownOf_eq.2 k (List.mem_of_getElem? u)
  have arrays {i k} (u : M.terms.keys[i]? = some k) : mine.arrays (ownOf Q) k = a (ownNumber (i + 1)) := by
    rw [Holder.arrays, number u, same _ (rig.mem u)]
  have keys : ∀ q ∈ [(0, "number", [clients]), (9, "reveal", [clients]), (10, "verdict", [])],
      M.terms.keys[q.1]? = some q.2.1 ∧ (ownOf Q q.2.1).shape = q.2.2 := by
    replace asks : M.terms.question ≠ 0 := asks
    simp only [ownOf, ownArrays.V, Outline.terms, Ends.Terms.keys, if_neg asks, List.forall_mem_cons, all]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun⟩
  simp only [List.forall_mem_cons] at keys; obtain ⟨x, y, z, -⟩ := keys
  replace held := rig.listed.1 held
  obtain ⟨b, ⟨i, lt, bits, hot, client⟩, near⟩ := seat held
  replace near : ∀ i k, _ → ∀ l, _ → (b k l : 𝔽) = a _ l := inside_numbered.1 near
  have box {k j} (v : (ownOf Q k).shape = [clients]) (u : j < clients) : In [j] (tops (ownOf Q k).shape) :=
    v ▸ .cons (Nat.le_sub_one_of_lt u) .nil
  refine ⟨(rolled_iff fun _ _ u _ _ => congrFun (arrays u) _).2 held, ⟨i, all ▸ lt, bits, fun j u => ?_, fun u => ?_⟩, ?_⟩
  · rw [arrays x.1, arrays y.1, ← near _ _ x.1 _ (box x.2 u), ← near _ _ y.1 _ (box y.2 u)]; exact hot j
  · rw [arrays z.1, ← near _ _ z.1 _ (by rw [z.2]; exact .nil), (client u).1]
  rw [same 0 (rig.own ▸ .head _), show ownNumber 0 = KL.mask from rfl, mask _ (by rw [rig.flat]; exact .nil), e]
  have one {i : ℕ} {k} (u : M.terms.keys[i]? = some k ∧ (ownOf Q k).shape = [clients]) (n : k ≠ "verdict") (r)
    (c : r ∈ range clients) :
      Ken.cut ⟨R.maskKen, []⟩ (R.P.mix τ a) (ownNumber (M.terms.keys.idxOf k + 1)) [r] = mine.arrays (ownOf Q) k [r] := by
    rw [(own_number u.1).2, arrays u.1, Ken.cut, if_pos, Play.mix, if_pos (rig.mem u.1)]
    exact ⟨_, rig.ken _ (mem_numbered.2 ⟨_, _, u.1, rfl⟩) (by erw [key_at u.1]; simpa using n), box u.2 (mem_range.1 c)⟩
  simp +contextual only [Chain.readerMask, List.map, one x (by decide), one y (by decide)]
end Readable.Chain
