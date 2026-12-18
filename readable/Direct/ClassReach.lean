-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The reach of heads, in the families ints and wide. -/
import Direct.ClassGauge
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is gaugeAxis gaugeFine gaugeFinest pB cB pI cI)
open KL.Llama (pA cA member)
local notation "𝔽" => Direct.F
theorem first_mem {b} : "first_k" ∈ kinKeys b := by cases b <;> decide
@[simp] theorem moved_nil {v} : moved [] v = v := rfl
@[simp] theorem moved_cons {a b l v} : moved ((a, b) :: l) v = if v = a then b else moved l v := by by_cases h : v = a <;> simp [moved, List.lookup_cons, h, beq_false_of_ne]
theorem advice_plain [M : Outline] {limb : Axis} {A : Axes} (c : M.cards = 8) (h : A.any (·.size = 32) = true) :
    Format.adviceAxes limb A = A.filter (·.isCard) ++ limb :: A.filter (not ∘ (·.isCard)) := by
  obtain ⟨a, m, e⟩ := List.any_eq_true.1 h
  have d : M.cards ∣ volume (limb :: A) :=
    (c ▸ of_decide_eq_true e ▸ by decide : M.cards ∣ a.size).trans (List.dvd_prod (List.mem_map_of_mem (.tail _ m)))
  simp only [Format.adviceAxes, List.partition_eq_filter_filter, d, not_true, and_false, if_false]
variable [Setting] [Outline] [Stating] [Depth] {H} {b : Bool} {i : ℕ} {key : String} {weight} {N : Knows} [Fact Sane] [Menu.Reach] [Hybrid.Bounds] {c} (r : Ready H weight c)
  (lt : i < KL.Menu.layers) (h : ∀ θ W, N θ W → knows H (blockData b) θ W)
theorem says_reach (near : b → Depth.far = false) (m : key ∈ ["q", "k"]) {w : Atom.V} {y : Tensor.V} (e : Atom.sized.V w = laidOf b key i)
    (steady : ∀ θ W, N θ W → ∀ U, But (blockData b) ⟨.cell, i + 1, lead b ++ key ++ "/root"⟩ W U → N θ U) :
    let vs := lineVars b key ++ [gaugeAxis 3, ⟨8191, 6⟩]; let us := labelled b key vs; let g := gaugeOf b (i + 1) key
    y.axes = bare ((laidOf b key i).take ((laidOf b key i).length - 7) ++ axis "gauge3" 3 :: channels) →
    (Sees (r.at lt h key) y us us fun W => (KL.Ints.held (i + 1) (lead b ++ key ++ "/ints_gauge") (each vs)).val W) →
    Says N (reach.V (blockScope weight b i) key w y) fun W =>
      ∃ U, But (blockData b) ⟨.cell, i + 1, lead b ++ key ++ "/root"⟩ W U ∧ (∀ q ∈ g.core.within, Item.Holds q U) ∧ ∀ q ∈ g.asks.tail, q.Met U := by
  intro vs us g ax Y
  show Says (r.at lt h key).N _ _
  have p : Placed (r.at lt h key) .. := block_placed _ _ _ _ near; have t : Sited (r.at lt h key) .. := (block_sites _ _ _ _ weight).1
  obtain ⟨_, f, -⟩ := r.weighs (b := b) lt first_mem h
  have look : (blockScope weight b i).weights.lookup ("first_" ++ key) = if key = "k" then some (weight s!"{s!"layer{i}"}/{kin b}/{"first_k"}") else none := by
    fin_cases m <;> cases b <;> evident
  have root : g.core.within = [(⟨.cell, i + 1, lead b ++ key ++ "/root"⟩, each (KL.Nemotron.Axis.limb 6 :: (lineVars b key ++ [pB, cB])), 0, 127)] := by
    fin_cases m <;> cases b <;> evident
  simp only [reach.V, e, ax, look, root, show (blockScope weight b i).family = kin b by cases b <;> rfl, bind_assoc, pure_bind, List.forall_mem_singleton]
  let c' := r.at lt h key
  obtain ⟨a₁, a₂, a₃, rfl, -⟩ := r.sizes; let _ := outlined a₁ a₂ a₃
  have F := Weighs.sees (c := c') (labelled b "k" (lineVars b "k")) [] (rangeItem b (i + 1) "first_k").2.1 f (by cases b <;> evident) (by cases b <;> evident)
  generalize weight _ = first at F ⊢; simp only [c'] at F
  have eye {y us} (z : Sees c' y us [] fun _ e => if decide (129 ∣ (KL.radix [pA, cA, pB, cB]).val e) then 1 else 0) :
      Sees c' y us [] fun W => (datum (lead b ++ "head/eye") [pA, cA, pB, cB]).val W := z.congr fun θ W n e he _ => by
    have := he pA; have := he cA; have := he pB; have := he cB
    rw [(h θ W n).1.datum he (.tail _ (.head _))]; simp [KL.volume, KL.tops] at *; congr 1; apply propext
    exact ⟨fun ⟨k, _⟩ => by rcases lt_trichotomy k (64 * e pA + e cA) with _ | _ | _ <;> omega, by omega⟩
  let L := listed c'.toGating (lineVars b key ++ [pB, cB]); let pad := padOf b key; let P := c'.part pad; let ls := labelled b key (lineVars b key ++ [pB, cB])
  let ixs := each (lineVars b key ++ [pB, cB])
  fin_cases m <;> cases b <;> (
    simp only [kin, Bool.false_eq_true, if_true, if_false, String.reduceEq, Option.elim, map_eq_pure_bind, bind_assoc, pure_bind]
    word x; table z; replace z := eye z; word s; try word q; try word o
    apply Adds.cells (c := c'.and _) _ P L ((26, 0) :: ls) (of_decide_eq_true (by evident)) rfl (coherent_block _).1 (fun _ _ => And.intro) (fun _ _ k => k.1.1.small)
      (fun θ W n => ⟨(h θ W n.1).1, fun U u => ⟨steady θ W n.1 U u, n.2⟩⟩) (spelt_sized (c := c') (pad := pad) (ixs := ixs) (us := ls) (g := groupsIn c'.toGating ixs) (by evident) (by evident)).1 rfl
    iterate 2 exact of_decide_eq_true (by evident)
    iterate 2 focus (rw [advice_plain]; (first | exact of_decide_eq_true (by evident) | evident); rfl; evident)
    iterate 2 exact of_decide_eq_true (by evident)
    evident; value; intro _ _ R
    apply Adds.last; simp only [bind_assoc]; ordered [0, 1]
    iterate 2 apply Adds.next; apply t.left.left.atMost; seen; evident; apply Answers.found; value; apply Answers.gated; evident; evident; focus (agree; done)
    exact .pure trivial)
end Readable.Menu.Said
