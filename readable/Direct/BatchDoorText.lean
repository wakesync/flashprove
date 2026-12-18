-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's layout and own arrays meet what the doors ask. -/
import Direct.BatchDoors
import Direct.BatchDoorInside
import Direct.LaidInside
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge
theorem snug_laidOut [M : Readable.Model] {T : Klv.Papers} {U a b c d} (fit : modelFits ∧ guardFits) (e : T.pair.shape = [a, b] ∧ T.pair.guard.shape = [c, d])
    (x : M.rowLength ≤ a + 1 ∧ M.cards * modelFrame.rows.sum ≤ b + 1) (y : 2 ^ 23 ≤ c + 1 ∧ 8 * guardLayout.rows ≤ d + 1) : Snug T ⟨laidOut, U⟩ :=
  ⟨rfl, .inl tidy_nil, empty_nil, List.forall_mem_singleton.2 (List.forall_mem_append.2 ⟨fun q m => ⟨fun _ => e.1 ▸ modelLaid_inside fit.1 x q m, fun k => by
      obtain ⟨r, u, rfl⟩ := laid_mem m; exact nomatch k.symm.trans (names_kind _ (spot_named u)).1⟩,
    fun q m => ⟨(nomatch ·.symm.trans (guardLaid_kind q m)), fun _ => e.2 ▸ guardLaid_inside fit.2 y q m⟩⟩)⟩
theorem single_ten {laid S} : Single ⟨⟨[], laid⟩, .ten S⟩ (.ofTen S) ⟨Ten.honest S, S.logit, Ten.blank S⟩ := ⟨rfl, rfl, rfl⟩
theorem single_every {laid S P n} : Single ⟨⟨[], laid⟩, .every S P n⟩ (.ofEvery S P n) ⟨Every.honest S P, S.1.logit, Ten.blank S⟩ := ⟨rfl, rfl, rfl⟩

/-- The own arrays in the order of their names. -/
def numbered (T : Ends.Terms) (shape : String → List ℕ) : Shapes := T.keys.mapIdx fun i k => (ownNumber (i + 1), shape k)
variable {T : Ends.Terms} {shape : String → List ℕ} {i : ℕ} {k : String}
theorem mem_numbered {q} : q ∈ numbered T shape ↔ ∃ i k, T.keys[i]? = some k ∧ q = (ownNumber (i + 1), shape k) := by
  simp only [numbered, List.mem_mapIdx, List.getElem?_eq_some_iff]; exact ⟨fun ⟨i, a, b⟩ => ⟨i, _, ⟨a, rfl⟩, b.symm⟩, fun ⟨i, _, ⟨a, b⟩, c⟩ => ⟨i, a, b ▸ c.symm⟩⟩
theorem numbered_ids : (numbered T shape).map (·.1) = (List.range' 1 T.keys.length).map ownNumber := by unfold numbered Terms.keys; split <;> rfl
theorem key_at (h : T.keys[i]? = some k) : T.keys[((numbered T shape).map (·.1)).idxOf (ownNumber (i + 1))]? = some k := by
  have : ∀ i < T.keys.length, ((List.range' 1 T.keys.length).map ownNumber).idxOf (ownNumber (i + 1)) = i := by unfold Terms.keys; split <;> decide
  rwa [numbered_ids, this i (List.getElem?_eq_some_iff.1 h).1]
theorem leavesOf_at (h : T.keys[i]? = some k) (a) : leavesOf T ((numbered T shape).map (·.1)) a (ownNumber (i + 1)) = a k := by
  rw [leavesOf, List.getD_eq_getElem?_getD, key_at h]; rfl
theorem inside_numbered {a mine} : Inside (numbered T shape) (leavesOf T ((numbered T shape).map (·.1)) a) mine ↔
    ∀ i k, T.keys[i]? = some k → ∀ l, In l (shape k) → a k l = mine (ownNumber (i + 1)) l :=
  ⟨fun h i k e l u => leavesOf_at e a ▸ h _ (mem_numbered.2 ⟨i, k, e, rfl⟩) l u, fun h q m l u => by
    obtain ⟨i, k, e, rfl⟩ := mem_numbered.1 m; exact (congrFun (leavesOf_at e a) l).trans (h i k e l u)⟩
theorem Accepts.named {hs R a} (h : Accepts T.keys.length (numbered T shape) hs R (leavesOf T ((numbered T shape).map (·.1)) a)) : ∃ h ∈ hs,
    (∃ h', R h' ∧ ∀ n ≤ T.keys.length, h' n = h n) ∧ ∀ i k, T.keys[i]? = some k → ∀ l, In l (shape k) → a k l = h (i + 1) l :=
  h.imp fun _ => .imp_right (.imp_right fun g i k e l u => leavesOf_at e a ▸ g _ (List.getElem?_eq_some_iff.1 e).1 _ (mem_numbered.2 ⟨i, k, e, rfl⟩) l u)
theorem brought_iff {i} : i ∈ mask :: (numbered T shape).map (·.1) ↔ ∃ n ≤ T.keys.length, i = ownNumber n := by
  rw [numbered_ids, show mask = ownNumber 0 from rfl, ← List.map_cons, ← List.range'_succ (step := 1)]; simp [eq_comm]
theorem told_last (q : T.question ≠ 0) : T.keys[((numbered T shape).map (·.1)).idxOf (ownNumber T.keys.length)]? = some "verdict" := by
  have := key_at (T := T) (shape := shape) (i := 10) (k := "verdict"); simp only [Terms.keys, if_neg q] at this ⊢; exact this rfl
theorem cut_numbered {S : Ends.Model} (h : ∀ k ∈ S.toTerms.keys, shape k = ownShape S k) : Cut S (numbered S.toTerms shape) := fun k m =>
  let ⟨i, e⟩ := List.getElem?_of_mem m; ⟨_, mem_numbered.2 ⟨i, k, e, rfl⟩, by rw [List.getD_eq_getElem?_getD, key_at e]; rfl, h k m⟩
end Readable.Roll
