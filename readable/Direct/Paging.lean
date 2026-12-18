-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What labels of pages say. -/
import Direct.TensorTwin
import Direct.Alive
import Direct.Slab
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset
local notation "𝔽" => Direct.F
variable [Setting]
/-- Word j of a run. -/
def wordAt (name : String) (j : ℕ) : 𝔽 := wordNo (((Setting.parameters.words.lookup name).getD default).1 + j)
def Chunks.liveAt (x : Chunks) (n : ℕ) : 𝔽 := Chunks.over.V x 0 fun _ number => if number = n then 1 else 0
def Table.V.liveAt (t : Table.V) (n : ℕ) : 𝔽 := t.paged.elim 1 (·.liveAt n)
namespace Paged
variable (x : Paged)
def labelIs (page address : ℕ) : 𝔽 := ∏ b ∈ range x.bits, wordAt x.name (2 * (x.bits * page + b) + address / 2 ^ b % 2)
def Hot : Prop := ∀ page < x.pages, ∀ b < x.bits, let w e := wordAt x.name (2 * (x.bits * page + b) + e); Bit (w 0) ∧ w 0 + w 1 = 1
/-- Each live address labels one page, and the blank one all others. -/
def Counted : Prop := ∀ a < 2 ^ x.bits, ∑ page ∈ range x.pages, x.labelIs page a =
  Paged.live.V x (fun b => if b = a then 1 else 0) + if a = x.blank then x.pages - Paged.live.V x 1 else 0
/-- By page: its label, and the member and the number of the chunk that it holds, unless it is blank. -/
structure Dealt (label : ℕ → ℕ) (π : ℕ → Option (ℕ × ℕ)) : Prop where
  is : ∀ p < x.pages, label p < 2 ^ x.bits ∧ ∀ a < 2 ^ x.bits, x.labelIs p a = if a = label p then 1 else 0
  blank : ∀ p < x.pages, π p = none ↔ label p = x.blank
  once : ∀ p < x.pages, ∀ q < x.pages, π p ≠ none → π p = π q ∨ label p = label q → p = q
  inside : ∀ p < x.pages, ∀ y ∈ π p, y.1 < x.members.length ∧ y.2 < x.members[y.1]!.2.bounds.prod
  sums : ∀ i < x.members.length, ∀ e, Chunks.over.V x.members[i]!.2 x.members[i]!.1 e =
    ∑ p ∈ range x.pages, (π p).elim 0 fun y => if y.1 = i then e (label p) y.2 else 0
def dealing := Classical.epsilon fun y : _ × _ => x.Dealt y.1 y.2
def label := x.dealing.1
def deal := x.dealing.2
def OneToOne : Prop := x.Dealt x.label x.deal
/-- 1 if the page holds chunk n of member i. -/
def holds (i page n : ℕ) : 𝔽 := if x.deal page = some (i, n) then 1 else 0
def page (i n : ℕ) : ℕ := Classical.epsilon fun p => p < x.pages ∧ x.deal p = some (i, n)
def Seats (i : ℕ) : Prop := x.OneToOne ∧ i < x.members.length
variable {x} {i n p : ℕ}
theorem Seats.live (h : x.Seats i) : x.members[i]!.2.liveAt n = ind (∃ p < x.pages, x.deal p = some (i, n)) := by
  refine (h.1.sums i h.2 fun _ k => if k = n then 1 else 0).trans ?_
  rw [sum_congr rfl (g := (x.holds i · n)) fun p _ => by rw [holds]; rcases x.deal p with _ | ⟨a, b⟩ <;> simp [ite_and]]
  by_cases e : ∃ p < x.pages, x.deal p = some (i, n)
  · rw [ind_pos e]; obtain ⟨p, a, b⟩ := e
    refine (sum_eq_single_of_mem p (mem_range.2 a) fun q m ne => ?_).trans (if_pos b)
    exact if_neg fun c => ne (h.1.once q (mem_range.1 m) p a (by simp [c]) (.inl (c.trans b.symm)))
  · rw [ind_neg e]; exact sum_eq_zero fun p m => if_neg fun c => e ⟨p, mem_range.1 m, c⟩
/-- A live chunk has one page. -/
theorem Seats.page (h : x.Seats i) (l : x.members[i]!.2.liveAt n = 1) : x.page i n < x.pages ∧ x.deal (x.page i n) = some (i, n) :=
  Classical.epsilon_spec (ind_eq_one.1 (h.live.symm.trans l))
theorem Seats.deal (h : x.Seats i) (lt : p < x.pages) : x.deal p = some (i, n) ↔ x.members[i]!.2.liveAt n = 1 ∧ p = x.page i n :=
  ⟨fun e => have l := h.live.trans (ind_pos ⟨p, lt, e⟩); ⟨l, h.1.once p lt _ (h.page l).1 (by simp [e]) (.inl (e.trans (h.page l).2.symm))⟩,
    fun ⟨l, e⟩ => e ▸ (h.page l).2⟩
theorem Seats.sum (h : x.Seats i) (f : ℕ → 𝔽) :
    ∑ p ∈ range x.pages, x.holds i p n * f p = if x.members[i]!.2.liveAt n = 1 then f (x.page i n) else 0 := by
  rw [sum_congr rfl fun p m => by rw [holds, if_congr (h.deal (mem_range.1 m)) rfl rfl]]
  have := @h.page _ _ _ n; generalize Chunks.liveAt .. = P at *
  by_cases l : P = 1 <;> simp [l, this]
end Paged
def Paging : Prop := ∀ x ∈ Setting.parameters.forms, x.Hot ∧ x.Counted
/-- The chunk of the queried table that has chunk n of the source. -/
def Copy.V.pageOf (c : Copy.V) (n : ℕ) : ℕ := c.page.elim n fun x => x.1.page x.2 n
/-- The entry of a link, which in pages has the page first. -/
def Copy.V.through (c : Copy.V) (j1 : Axes) (e : Values) (is : List ℕ) : 𝔽 :=
  c.page.elim (e is) fun x => ∑ page ∈ range x.1.pages, x.1.holds x.2 page (flat.V j1 is.tail) * e (page :: is)
end Readable
