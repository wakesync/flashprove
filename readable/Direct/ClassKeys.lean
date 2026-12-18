-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps that state bounds by their keys. -/
import Direct.ClassTold
import Direct.ClassCells
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "𝔽" => Direct.F
local notation "up" m => StateT.lift (StateT.lift m)
/-- The bounds with these keys are met. -/
def Keys (A : List Ask) (ks : List String) (W : KL.Spec.World) : Prop := ∀ k ∈ ks, (pick A k).Met W
theorem keys_iff {A ks W} {qs : List Ask} (e : qs = ks.map (pick A)) : (∀ q ∈ qs, q.Met W) ↔ Keys A ks W := e ▸ List.forall_mem_map
variable [Setting] [Fact Sane] [M : Outline] [Stating] {c : Scene} {N : Knows} {A : List Ask} {key : String} {ks ks' : List String} {α β} {R : β → Prop} {X : KL.Spec.World → Prop}
theorem Adds.keys {m : GV α} {k : α → GV β} {Q} (h : Adds N m Q (Keys A ks)) (g : ∀ y, Q y → Adds N (k y) R fun W => Keys A ks' W ∧ X W) :
    Adds N (m >>= k) R fun W => Keys A (ks ++ ks') W ∧ X W := (h.bind g).congr fun _ _ _ => by simp only [Keys, List.forall_mem_append, and_assoc]
theorem Adds.byKey {m : GV Unit} {k : Unit → GV β} {q} (e : pick A key = q) (h : Says N m q.Met) (g : Adds N (k ()) R fun W => Keys A ks W ∧ X W) :
    Adds N (m >>= k) R fun W => Keys A (key :: ks) W ∧ X W := (h.next g).congr fun _ _ _ => by simp only [Keys, List.forall_mem_cons, and_assoc, e]
theorem Adds.aside {m : GV α} {k : α → GV β} {Y} (h : Says N m Y) (g : ∀ y, Adds N (k y) R fun W => Keys A ks W ∧ X W) :
    Adds N (m >>= k) R fun W => Keys A ks W ∧ Y W ∧ X W := (h.bind fun y _ => g y).congr fun _ _ _ => and_left_comm
theorem Adds.done {y} (h : R y) : Adds N (Pure.pure y) R fun W => Keys A [] W ∧ True := (pure h).congr (by simp [Keys])
theorem Adds.begin {m : GV β} (h : Adds N (m >>= Pure.pure) R fun W => Keys A ks W ∧ True) : Adds N m R (Keys A ks) := h.last.congr (by simp)
variable {k : Tensor.V → GV β} {C}
theorem Adds.isOn {name j B os} (s : Sited c name j B os) (g : ∀ a, (Sees c a [] [(999, j)] fun W => (c.ex (999, j)).val W) → Adds N (k a) R C) :
    Adds N ((up isOn.V name) >>= k) R C := .made s.number.isOn g
theorem sees_entries {B vs us gs} (_ : varsOn c.toGating B = vs) (_ : vs.map (·.name, 0) = us) (z : c.Sizes B us) (x : us.filter c.has = gs)
    (t : (spelt c.toGating (vs.map (·.name)) [] B [] us ∧ (listed c.toGating vs).map (·.1) = vs ∧ (bare B).Nodup ∧ ∀ u ∈ us, ∃ q ∈ c.D, q.1.name = u.1 : Bool)) :
    Makes (entries.V B) (Sees c · [] [] fun W => summed vs (c.gate W gs)) := by
  obtain ⟨s, e, n, u⟩ := of_decide_eq_true t; obtain ⟨-, -, -, p, -⟩ := of_decide_eq_true s
  refine (makes_entries (spelt_sized s z).1).mono fun _ h => h.sees fun θ W o _ he => ?_
  obtain ⟨η, m⟩ := c.valid.dict.place he
  rw [List.flatMap_nil, List.append_nil] at p
  rw [counted_eq n η, sumOn_same n (p.nodup_iff.1 n) fun _ => p.mem_iff, show summed vs = summed _ from congrArg _ e.symm]
  refine (m.over c.valid.dict part_sub fun ξ e' r _ => ?_ :)
  rw [Sees.alive z u o r, (c.right θ W o).gate r.ok fun u i => (List.mem_filter.1 (x ▸ i)).2, ← x]; simp +contextual [Gating.Open]
variable [Depth] (t : ∀ θ W, c.N θ W → Told W.weights)
include t
theorem Lone.model {a} (h : Lone a (numberOf ("model/" ++ key))) (m : key ∈ ["gain", "turn", "wide", "half_root"]) : Sees c a [] [] fun W => (KL.Sized.model key).val W :=
  h.sees fun θ W o e _ => ((t θ W o).number (by clear h; revert key; simp [modelNumbers])).one (by clear h; revert key; decide +kernel) e
theorem sees_model (m : key ∈ ["gain", "turn", "wide", "half_root"]) : Makes (fitted.V ("model/" ++ key) []) (Sees c · [] [] fun W => (KL.Sized.model key).val W) :=
  makes_number.mono fun _ h => h.model t m
theorem sees_squares {K n f} (h : Makes (entries.V channels) (Sees c · [] [] f)) : Makes (squares.V K n) (Sees c · [] [] fun W e =>
    let x := (n / 8 : ℕ) + (KL.Sized.model "half_root").val W e + (2 : ℕ); x * x + f W e * K.off) :=
  (sees_model (key := "half_root") t (by simp)).bind fun _ x => h.bind fun _ y => have z := (Sees.natCast.add x).add .ofNat; .pure ((z.mul z).add (y.mul .intCast))
omit t
/-- What is open of a class's outline. -/
class Frame where
  (terms : KL.Ends.Terms) (slots spans : ℕ)
@[reducible] def Frame.outline [Z : Frame] : Outline := outlined Z.terms Z.slots Z.spans
macro "counting" c:term:max : tactic => `(tactic| (apply sees_entries (c := $c); value; value; evident; value; evident))
/-- The next step is the bound with the next key. The goal on numbers comes first. -/
macro "upto" s:term:max : tactic => `(tactic| ((with_reducible apply Adds.byKey); value; bound' $s))
macro "keyed" s:term:max : tactic => `(tactic| (upto $s; focus (agree; done)))
end Readable.Menu.Said
