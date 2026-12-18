-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How a script grows along a run. -/
import Direct.Honest
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function

/-- Draws and messages; the number of a message or of opened columns; whether it has a cover. -/
def _root_.Readable.Step.loud : Step → Bool | .define .. | .ghost .. => false | _ => true
def _root_.Readable.Step.num : Step → Option ℕ | .send id _ | .commit id .. | .query id .. => some id | _ => none
def _root_.Readable.Step.said : Step → Option ℕ | .send id _ | .commit id .. => some id | _ => none
def draws (l : List Step) : ℕ := l.countP (· matches .draw)
namespace Script
variable (c : Script)
def loud : List Step := c.steps.toList.filter Step.loud
def nums : List ℕ := c.loud.filterMap Step.num
def all : List Step := c.steps.toList ++ c.indexSteps.toList
/-- What is loud ahead of the delegation point p. -/
def ahead (p : ℕ) : List Step := (c.steps.toList.take p).filter Step.loud
def Keyed : Prop := c.covers.toList.map (·.1) = c.loud.filterMap Step.said
structure Grows (c d : Script) : Prop where
  loud : c.loud <+: d.loud
  all : c.all ⊆ d.all
  covers : c.covers.toList ⊆ d.covers.toList
  checks : c.checks.toList ⊆ d.checks.toList
  notes : c.notes.toList ⊆ d.notes.toList
  data : c.data.toList ⊆ d.data.toList
  drawn : c.drawn.toList ⊆ d.drawn.toList
  foretold : ∀ key, ∀ l ∈ c.foretold key, l ∈ d.foretold key
  made : ∀ r : ℕ, ∀ t ∈ c.tosses[r]?, ∃ u ∈ d.tosses[r]?, t.made.toList ⊆ u.made.toList
  delegated : ∀ q ∈ c.delegated, q ∈ d.delegated ∧ c.steps.toList <+: d.steps.toList
  index : c.indexSteps ≠ #[] → d.indexSteps = c.indexSteps ∧ d.kinds = c.kinds ∧ d.positions = c.positions
  keyed : c.Keyed → d.Keyed
variable {c d e : Script}
theorem Grows.trans (a : c.Grows d) (b : d.Grows e) : c.Grows e :=
  ⟨a.1.trans b.1, List.Subset.trans a.2 b.2, List.Subset.trans a.3 b.3, List.Subset.trans a.4 b.4, List.Subset.trans a.5 b.5, List.Subset.trans a.6 b.6, List.Subset.trans a.7 b.7, fun k l m => b.8 k l (a.8 k l m),
    fun r t m => let ⟨u, x, y⟩ := a.9 r t m; let ⟨v, z, w⟩ := b.9 r u x; ⟨v, z, List.Subset.trans y w⟩,
    fun q m => ⟨(b.10 q (a.10 q m).1).1, (a.10 q m).2.trans (b.10 q (a.10 q m).1).2⟩,
    fun n => have x := a.11 n; have y := b.11 (x.1 ▸ n); ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩, b.12 ∘ a.12⟩
theorem made_modify (a : Array Toss) (k f) (up : ∀ t : Toss, t.made.toList ⊆ (f t).made.toList) (r : ℕ) (t) (m : a[r]? = some t) :
    ∃ u, (a.modify k f)[r]? = some u ∧ t.made.toList ⊆ u.made.toList := by
  rw [Array.getElem?_modify, m]; split; exacts [⟨_, rfl, up t⟩, ⟨_, rfl, fun _ => id⟩]
theorem quiet_loud (h : ∀ x ∈ c.steps, x matches .define ..) : c.loud = [] :=
  List.filter_eq_nil_iff.2 fun x m => by have := h x (by simpa using m); cases x <;> simp_all [Step.loud]
end Script
variable [Setting]
theorem Plays.grows {last result c ω t} (h : Plays last result c ω t) : c.Grows last := by
  induction h
  case accept => constructor <;> simp +contextual
  case any ih | tag ih | hint ih | tie ih | know ih => exact ih
  case listed ih => exact ih 0
  case index b _ _ _ ih =>
    have := Script.quiet_loud b
    refine .trans ?_ (ih 0 0); constructor <;> simp_all +contextual [Script.all, Script.Keyed, Script.loud]
  case strings ih => exact .trans (by constructor <;> first | exact Script.made_modify _ _ _ fun _ _ => id | simp [Script.run, Script.loud, Script.all, Script.Keyed]) (ih 0)
  case made ih => exact .trans (by constructor <;> first | exact Script.made_modify _ _ _ (by simp) | simp [Script.named, Script.loud, Script.all, Script.Keyed]) ih
  case draw ih =>
    refine .trans ?_ ih
    constructor <;> try simp +contextual [Script.emit, Script.loud, Script.all, Script.Keyed, Step.loud, Step.said, List.filter_cons, List.subset_def, or_imp]
    exact fun r t m => ⟨t, by rw [Array.getElem?_push, if_neg (Array.getElem?_eq_some_iff.1 m).1.ne, m], fun _ _ _ => id⟩
  case foretell n _ ih =>
    refine .trans ?_ ih
    constructor <;> try simp +contextual [Script.loud, Script.all, Script.Keyed]
    intro k l m; rwa [update_of_ne]; rintro rfl; cases n ▸ m
  all_goals
    rename_i ih; first | refine .trans ?_ (ih 0) | refine .trans ?_ ih
    constructor <;> simp_all +contextual [Script.emit, Script.named, Script.noted, Script.cover, Script.loud, Script.all, Script.Keyed, Step.loud, Step.said, List.filter_cons, List.subset_def, or_imp]
end Readable.Direct
