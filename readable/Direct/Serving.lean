-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on registered oracles and words. -/
import Direct.Ground
import Direct.Take
import Direct.Last
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset Model
variable [Setting] {o : Oracles.V} {s : State} {μ : Meanings} {part n m : ℕ} {a b : ArrV} {words : List Words}
local notation "c" => cardCount
/-- Words as tensors, on (part, entry). -/
def wordsAt (μ : Meanings) (words : List Words) : Values := fun l => words[l[0]!]?.elim 0 fun w => let e := l[1]!
  μ w.key [e / w.width / w.places, e / w.width % w.places, e % w.width]
theorem wordsAt_congr {μ' : Meanings} (k : ∀ w ∈ words, μ' w.key = μ w.key) : wordsAt μ' words = wordsAt μ words := funext fun l => by
  unfold wordsAt; cases e : words[l[0]!]?; · rfl
  simp only [Option.elim, k _ (List.mem_of_getElem? e)]
theorem exact_takeWords [Judge] {w} (ha : a.shape = [c, n]) (hb : b.shape = [m]) : Exact (takeRows.V (.inr (.inl words)) part a b w) o s
    (fun μ => ∑ card ∈ range c, ∑ i ∈ range n, ∑ j ∈ range m, a [card, i] * b [j] * limbed w (wordsAt μ words) part (m * (n * card + i) + j)) 0
    fun _ o' s' => s' = s ∧ o' = { o with words := o'.words } ∧ part < words.length ∧ n = words[part]!.places ∧ m = words[part]!.width := by
  intro _ μ₀ h₀
  refine wp_bind (wp_lift (wp_require fun k => wp_bind (wp_lift (wp_define fun x sx ex => wp_bind (wp_lift (wp_define fun y sy ey => ?_))))))
  simp only [ha, hb, Arr.size.V, List.getElem!_cons_succ, List.getElem!_cons_zero, List.prod_singleton, decide_eq_true_eq, Option.isNone_iff_eq_none] at k sx sy ex ey
  obtain ⟨lt, rfl, rfl, rfl⟩ := k
  refine wp_mono (exact_claimWords (by simp [sx]) nofun (by simp [sy]) μ₀ h₀) fun _ _ q _ μ h => ?_
  obtain ⟨l, f, ⟨e, -, e'⟩, g⟩ := q μ h
  refine ⟨l, f, ⟨e, e', lt, rfl, rfl⟩, fun r => (g r).trans (by
    congr! 2; simp only [sx]
    refine sum_congr rfl fun card hc => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hc := mem_range.1 hc; have hi : i < words[part]!.places := mem_range.1 hi; have hj := mem_range.1 hj
    simp only [limbed_none, wordsAt, List.getElem!_cons_succ, List.getElem!_cons_zero, show words[part]? = some words[part]! by simp [lt], Option.elim, cut_up hj, cut_up hi, ← ex _ (.cons hc (.cons hi .nil)), ← ey _ (.cons hj .nil)]
    simp)⟩
variable {Ω : Hashes} {u : Low}
theorem serving_words (fixed : ∀ w ∈ words, Even w.key ∧ u.s.Fixed w.key) : Serving (wordsAt μ words) (takeRows.V (.inr (.inl words))) (pure ()) μ Ω u := by
  refine ⟨fun μ' _ v l part a b n m _ ha hb r h => (Exact.spec μ' fun [_] => exact_takeWords ha hb).use r h fun _ _ _ _ x y k e => ⟨_, x, y, trivial, ?_⟩,
    fun _ _ _ _ r h => wp_pure ⟨_, later_refl, h, trivial, (⟨·, trivial⟩)⟩, nofun⟩
  exact wordsAt_congr (fun w m => (l.keeps (fixed w m).2).2 (fixed w m).1) ▸ e
theorem stack_same {x y : Array Stack.V} (h : y.map (fun z => (z.oracle, z.width, z.limbs)) = x.map fun z => (z.oracle, z.width, z.limbs)) (i : ℕ) :
    y[i]!.oracle = x[i]!.oracle ∧ y[i]!.limbs = x[i]!.limbs := by
  have := congrArg (·[i]?) h
  simp only [Array.getElem?_map, getElem!_def] at this ⊢
  cases e : y[i]? <;> cases e' : x[i]? <;> simp_all
theorem serving_kept {k : Kept} {shapes T} (some : shapes ≠ []) : let z := u.o.stack[k.stack]!; 0 < z.limbs →
    (∀ part < shapes.length, ∀ n, T [part, n] = stackLimbs z k shapes part n 0) → (z.limbs = 4 → Units shapes.length T (stackLimbs z k shapes)) →
    Serving T (takeRows.V (.inl (k.plain, shapes))) (Kept.close.V k.plain) μ Ω u := fun limbs e four => by
  refine ⟨fun μ' _ v l part a b n m w ha hb r h => ?_, fun _ _ _ _ => (spec_close rfl).mono fun _ _ _ _ _ _ _ => trivial, nofun⟩
  obtain ⟨x, y⟩ := stack_same l.choose_spec.1.stack k.stack
  refine (Exact.spec μ' fun [_] => exact_takeRows ha hb (y ▸ limbs) some).use r h fun _ _ _ _ p q k g => ⟨_, p, q, trivial, ?_⟩
  simp only [← limbed_held e (k.2.1.imp (four <| y ▸ ·) fun q => ⟨q.1, q.2.2⟩), ← stackLimbs_congr x]; exact g
theorem serving_plain {k : Kept} {shapes T} (some : shapes ≠ []) : let z := u.o.stack[k.stack]!; z.limbs = 1 →
    (∀ part n, T [part, n] = stackRows z (k.entry c (z.oracle.code.length / c) part (volume shapes[part]!.columns) n)) →
    Serving T (takeRows.V (.inl (k.plain, shapes))) (Kept.close.V k.plain) μ Ω u :=
  fun one e => serving_kept some (by omega) (fun _ _ => e _) (by omega)
end Readable.Direct
